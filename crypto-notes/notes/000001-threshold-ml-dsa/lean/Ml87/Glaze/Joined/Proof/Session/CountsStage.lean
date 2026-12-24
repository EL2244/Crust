import Ml87.Glaze.Joined.Proof.Session.CountsToss
-- A copy of `Glaze.Joined.Proof.Session.CountsStage` at the constants of ML-DSA-87.
/-! # Sessions: each hidden party opens, scores and answers each block at most once -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {J : Finset (Sid × Order Γ)} {e m : ℕ} {l : Ledger Γ} {id : Sid} {p : Held Γ}

/-- The calls that a block may still cause. -/
def ahead (K : ℕ) : Stage Γ → ℕ
  | .fresh | .committed => 2 * K + 1 | .bound _ => K + 1 | .scored .. | .proved .. => 1 | .used => 0
def owed (l : Ledger Γ) (id : Sid) (B : Order Γ) (b : ℕ) : ℕ :=
  (l.pools id).elim (2 * B.K + 1) fun p => if p.order = B then ahead B.K (p.stage b) else 0
def owes (J : Finset (Sid × Order Γ)) (l : Ledger Γ) : ℕ := ∑ x ∈ J, ∑ b ∈ range x.2.blocks, owed l x.1 x.2 b
/-- Each pool of the party is listed in `J`, and only its blocks are in use. -/
def Noted (J : Finset (Sid × Order Γ)) (l : Ledger Γ) : Prop :=
  ∀ id p, l.pools id = some p → (id, p.order) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.order.blocks
def Owing (J : Finset (Sid × Order Γ)) (e : ℕ) (l : Ledger Γ) (m : ℕ) : Prop := Noted J l ∧ owes J l + e ≤ m
theorem Owing.more (h : Owing J e l m) {m'} (a : m ≤ m') : Owing J e l m' := ⟨h.1, h.2.trans a⟩
theorem owed_le (l : Ledger Γ) (id B b) : owed l id B b ≤ 2 * B.K + 1 := by
  unfold owed; cases l.pools id
  · exact le_rfl
  · dsimp only [Option.elim]; split_ifs
    · generalize Held.stage _ b = s; cases s <;> simp only [ahead] <;> omega
    · exact Nat.zero_le _
theorem noted_update (h : Noted J l) (hp : (id, p.order) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.order.blocks) :
    Noted J { l with pools := update l.pools id (some p) } := fun id' p' e => by
  by_cases c : id' = id
  · subst c; dsimp only at e; rw [update_self] at e; exact Option.some.inj e ▸ hp
  · dsimp only at e; rw [update_of_ne c] at e; exact h _ _ e
theorem owed_update (h : ∀ b, ahead p.order.K (p.stage b) ≤ owed l id p.order b) (id' B b) :
    owed { l with pools := update l.pools id (some p) } id' B b ≤ owed l id' B b := by
  by_cases c : id' = id
  · subst c; rw [owed]; dsimp only; rw [update_self, Option.elim_some]
    split_ifs with e
    · subst e; exact h b
    · exact Nat.zero_le _
  · simp [owed, update_of_ne c]
theorem Owing.keep (h : Owing J e l m) (hp : (id, p.order) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.order.blocks)
    (t : ∀ b, ahead p.order.K (p.stage b) ≤ owed l id p.order b) : Owing J e { l with pools := update l.pools id (some p) } m :=
  ⟨noted_update h.1 hp, le_trans (Nat.add_le_add_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => owed_update t ..) e) h.2⟩
/-- A block that moves on frees its calls. -/
theorem Owing.staged (h : Owing J e l m) (hp : l.pools id = some p) {b} (hb : b < p.order.blocks) {s : Stage Γ} {d : ℕ}
    (a : ahead p.order.K s + d ≤ ahead p.order.K (p.stage b)) : d ≤ m ∧ Owing J e (l.staged id p b s) (m - d) := by
  have u := owed_update (l := l) (id := id) (p := { p with stage := update p.stage b s }) fun b' => by
    by_cases c : b' = b
    · subst c; simp only [owed, hp, update_self, Option.elim, if_true]; omega
    · simp [owed, hp, update_of_ne c]
  have : owes J (l.staged id p b s) + d ≤ owes J l :=
    sum_drop (fun _ _ => sum_le_sum fun _ _ => u ..) (h.1 id p hp).1 (sum_drop (fun _ _ => u ..) (mem_range.2 hb)
      (by simpa [owed, hp, Ledger.staged] using a))
  refine ⟨by have := h.2; omega, noted_update h.1 ⟨(h.1 id p hp).1, fun b' c => ?_⟩, by have := h.2; omega⟩
  by_cases c' : b' = b
  · exact c' ▸ hb
  · exact (h.1 id p hp).2 b' (by simpa [update_of_ne c'] using c)
theorem pays_control (hρ : Γ.OnLines) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (ok : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J)
    {len : Sid → ℕ} (hlen : ∀ id p, l.pools id = some p → len id ≤ p.order.K) (h : Owing J e l m) :
    Pays (veiled 0 1 len).at (control k i run x l) m fun r => Owing J e r.2 := by
  have st {id p b s s'} (hp : l.pools id = some p) (hs : p.stage b = s) (f : s ≠ .fresh) (d : ℕ)
      (a : ahead p.order.K s' + d ≤ ahead p.order.K s) :=
    h.staged hp ((h.1 id p hp).2 b (hs ▸ f)) (s := s') (d := d) (hs ▸ a)
  rcases x with x | x
  · cases x <;> simp only [control] <;> first | exact Pays.pure h | (split_ifs <;> exact Pays.pure h)
  cases x <;> simp only [control]
  · refine Pays.ite (fun a => Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.ite (fun _ => Pays.pure (Owing.more ?_ b))
      fun _ => Pays.pure (h.more b)) fun _ => Pays.pure h
    exact h.keep ⟨ok _ _ _ rfl, fun _ c => absurd rfl c⟩ fun _ => by simp [owed, a.1, ahead]
  · split
    · rename_i p hp
      refine Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.pure (Owing.more ?_ b)
      split_ifs
      · exact h.keep (h.1 _ p hp) fun _ => by simp [owed, hp]
      · exact h
    · exact Pays.pure h
  · split
    · rename_i p hp
      exact Pays.ite (fun a => Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.pure (Owing.more
        (h.staged hp a.2.1 (d := 0) (by rw [a.2.2]; exact le_rfl)).2 b)) fun _ => Pays.pure h
    · exact Pays.pure h
  · split
    · rename_i p M hp _
      refine Pays.ite (fun a => Pays.free_bind (Costs.digest (a := 0) (fun _ => costs_op le_rfl) ..) fun _ _ b =>
        Pays.free_bind (costs_op le_rfl) fun ct _ b' => ?_) fun _ => Pays.pure h
      have f (v) := st (s' := .bound v) hp a (by simp) p.order.K (by simp only [ahead]; omega)
      exact Pays.cost_bind (a := p.order.K) (costs_op ((Nat.mul_one _).le.trans (hlen _ p hp))) (b := m - p.order.K)
        (by have := (f ⟨[], [], 0, 0, 0⟩).1; omega) fun _ _ b'' => Pays.pure ((f _).2.more b'')
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ v a
        have f (u o) := st (s' := .scored v u o) hp a (by simp) p.order.K (by simp only [ahead]; omega)
        exact Pays.cost_bind (b := m - p.order.K) (Costs.each (a := 1) fun _ => Costs.free_bind (costs_op le_rfl) fun _ =>
          Costs.ite (costs_op le_rfl).map Costs.pure) (by have := (f (fun _ => none) 0).1; omega) fun _ _ b => Pays.pure ((f _ _).2.more b)
      · exact Pays.pure h
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ v kept o a
        have u := (st (s' := .used) hp a (by simp) 0 (by simp [ahead])).2
        refine Pays.ite (fun _ => Pays.free_bind ((costs_rebound hρ ..).mono (by simp [veiled])) fun _ _ b =>
          Pays.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ _ b' => Pays.free_bind (costs_steer ..) fun _ m' b'' => ?_)
          fun _ => Pays.pure h
        have c : m - 0 ≤ m' := by omega
        refine Pays.elim (fun _ => Pays.pure (u.more c)) fun x _ => Pays.ite (fun _ => Pays.map ((Pays.of_costs (a := 0) (b := m') (costs_op le_rfl)
          (by omega)).imp fun r _ c' => ?_)) fun _ => Pays.pure (u.more c)
        cases r
        · exact u.more (c.trans c')
        · exact (st hp a (by simp) 0 (by simp [ahead])).2.more (c.trans c')
      · exact Pays.pure h
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ ct n c os ℓ a
        have u := st (s' := .used) hp a (by simp) 1 (by simp [ahead])
        exact Pays.free_bind (costs_op le_rfl) fun _ _ _ => Pays.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ _ b =>
          Pays.ite (fun _ => Pays.free_bind (costs_op le_rfl) fun _ _ _ => Pays.cost_bind
            (a := 1) (costs_op le_rfl) (by have := u.1; omega) fun _ _ b' => Pays.pure (u.2.more b')) fun _ => Pays.pure (u.2.more (by omega))
      · exact Pays.pure h
    · exact Pays.pure h

/-! ## The simulator holds each pool of a ledger with its order -/
/-- Each pool that `E` names is there with its order. -/
def Stands (E : Sid → Order Γ → Prop) (z : Pools Γ) : Prop := ∀ id B, E id B → ∃ q, z id = some q ∧ q.order = B
/-- The pools of the ledgers. -/
def Booked (L : Party Γ.ρ → Ledger Γ) (id : Sid) (B : Order Γ) : Prop := ∃ i h, (L i).pools id = some h ∧ h.order = B
variable {E : Sid → Order Γ → Prop}
theorem Stands.update {z : Pools Γ} (h : Stands E z) {q : Pool Γ} (o : ∀ q', z id = some q' → q.order = q'.order) :
    Stands E (update z id (some q)) := fun id' B e => by
  obtain ⟨q', h1, h2⟩ := h id' B e
  by_cases c : id' = id
  · subst c; exact ⟨q, update_self .., (o q' h1).trans h2⟩
  · exact ⟨q', (update_of_ne c ..).trans h1, h2⟩
theorem runs_any {Q β : Type} {R : Q → Type} (q : Prog Q R β) {P : β → Prop} (h : ∀ b, P b) : Runs (fun _ => True) P q :=
  (Runs.all q).mono (fun _ h => h) fun b _ => h b
theorem Runs.and {Q β : Type} {R : Q → Type} {ok : Q → Prop} {P P' : β → Prop} {q : Prog Q R β} (h : Runs ok P q) (h' : Runs ok P' q) :
    Runs ok (fun x => P x ∧ P' x) q := by
  induction q with
  | ret x => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem serve_order {Q : Type} {R : Q → Type} {tossing dealing} (q : Pool Γ) (c x) :
    Runs (R := R) (fun _ => True) (fun r => r.2.order = q.order) (q.serve sample tossing dealing c x) := by
  rcases c with _ | i <;> cases x <;> simp only [Pool.serve]
  all_goals first
    | exact rfl
    | exact Runs.ite (fun _ => Runs.map (runs_any _ fun _ => rfl)) fun _ => rfl
    | exact Runs.elim (fun _ => rfl) fun _ _ => Runs.ite (fun _ => Runs.map (runs_any _ fun _ => rfl)) fun _ => rfl
    | exact Runs.elim (fun _ => rfl) fun _ _ => Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => rfl) fun _ => rfl
    | (refine Runs.pure ?_; split_ifs <;> rfl)
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
theorem holds_check {s : Sim Γ} (h : Stands E s.pools) (c x) : Runs (fun _ => True) (fun r => Stands E r.2.pools) (s.check U Z j c x) :=
  Runs.elim (fun _ => h) fun q hq => Runs.map ((serve_order q c x).mono (fun _ h => h) fun r e => h.update fun q' e' => by
    obtain rfl : q' = q := by cases x <;> simp_all [poolFor, Ask.pool]
    exact e)
theorem holds_ora {Q : Type} {R : Q → Type} (z : Ora Γ) {s : Sim Γ} (h : Stands E s.pools) :
    Runs (fun _ => True) (fun r => Stands E r.2.pools) (Sim.ora (R := R) z s) :=
  Runs.elim (fun _ => Runs.map fun _ => h) fun _ _ => h
theorem holds_pretend (o K i) (x : Op Γ) (s : Sim Γ) (h : Stands E s.pools) :
    Runs (fun _ => True) (fun r => Stands E r.2.pools) (pretend U Z j o K i x s) := by
  have served {Q β : Type} {R : Q → Type} {f : (x : Q) → Sim Γ → OnCore U Z (R x × Sim Γ)}
      (hf : ∀ x s, Stands E s.pools → Runs (fun _ => True) (fun r => Stands E r.2.pools) (f x s)) (q : Prog Q R β) {s : Sim Γ}
      (h : Stands E s.pools) : Runs (fun _ => True) (fun r => Stands E r.2.pools) (q.serve f s) :=
    ((Runs.all q).serve (J := fun s => Stands E s.pools) (fun x s _ => hf x s) h).mono (fun _ h => h) fun _ h => h.2
  cases x <;> simp only [pretend]
  · exact Runs.map (runs_any _ fun _ => h)
  · exact holds_ora _ h
  · exact (holds_check U Z j h ..).bind fun _ h => Runs.ite (fun _ => Runs.map (holds_check U Z j h ..)) fun _ => h
  · exact Runs.map (holds_check U Z j h ..)
  · exact (holds_check U Z j h ..).bind fun _ h => (Runs.all _).bind fun _ _ => h
  · refine Runs.sample_bind fun _ => ?_
    split
    · split
      · split
        · refine Runs.bind (Runs.foldlM (P := fun s : Sim Γ => Stands E s.pools) (fun s n h => ?_) h) fun _ h => Runs.pure h
          exact Runs.bind (P := fun r : _ × Sim Γ => Stands E r.2.pools) (Runs.elim (fun _ => Runs.map (runs_any _ fun _ => h)) fun _ _ =>
            (served (fun x s h => holds_ora x h) _ h).bind fun _ h => Runs.map (runs_any _ fun _ => h)) fun _ h => Runs.pure h
        · exact h
      · exact h
    · exact h
  · exact (holds_check U Z j h ..).bind fun _ h => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => h
  · rename_i id n ct c x
    refine (holds_check U Z j h ..).bind fun ⟨u, s⟩ h => Runs.pure ?_
    cases u
    · exact h
    dsimp only [Option.elim] at h ⊢
    rcases hz : s.pools id with _ | q
    · rw [Option.map_none, ← hz, update_eq_self]; exact h
    · exact h.update fun q' e => by cases hz.symm.trans e; rfl
  · exact Runs.map (holds_check U Z j h ..)
  · exact holds_check U Z j h (some i) (.check _ _)
  · exact (served (fun z s h => holds_ora z h) _ h).bind fun _ h => (Runs.all _).bind fun _ _ => h
theorem holds_join (o K i S B) (s : Sim Γ) : Runs (fun _ => True) (fun r => r.1 = true → Stands (fun id' B' => id' = id ∧ B' = B) r.2.pools)
    (pretend U Z j o K i (.join id S B) s) := by
  simp only [pretend]
  exact (join_order Z j i S B s).bind fun _ h => Runs.ite (fun e => Runs.map ((holds_check U Z j (E := fun id' B' => id' = id ∧ B' = B)
    (by rintro _ _ ⟨rfl, rfl⟩; exact h e) ..).mono (fun _ h => h) fun _ h _ => h)) fun _ => nofun
/-- A step other than Join keeps the orders of its ledger. -/
theorem control_orders (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (hx : ∀ id S B, x ≠ .inr (.join id S B)) (l : Ledger Γ) :
    Runs (fun _ => True) (fun r => ∀ id h, r.2.pools id = some h → ∃ h', l.pools id = some h' ∧ h'.order = h.order) (control k i run x l) := by
  have z (id h) (e : l.pools id = some h) : ∃ h', l.pools id = some h' ∧ h'.order = h.order := ⟨h, e, rfl⟩
  have up {id p p'} (hp : l.pools id = some p) (o : p.order = p'.order) (id' h) (e : update l.pools id (some p') id' = some h) :
      ∃ h', l.pools id' = some h' ∧ h'.order = h.order := by
    by_cases c : id' = id
    · subst c; rw [update_self] at e; cases e; exact ⟨p, hp, o⟩
    · exact z _ _ (by rwa [update_of_ne c] at e)
  rcases x with x | x
  · cases x <;> simp only [control] <;> first | exact z | (split_ifs <;> exact z)
  cases x <;> simp only [control]
  · exact absurd rfl (hx _ _ _)
  · split
    · rename_i p hp
      refine (Runs.all _).bind fun _ _ => Runs.pure ?_
      split_ifs; exacts [up hp rfl, z]
    · exact z
  · split
    · rename_i p hp
      exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => up hp rfl) fun _ => z
    · exact z
  · split
    · rename_i p _ hp _
      exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => up hp rfl) fun _ => z
    · exact z
  · split
    · rename_i p hp
      split
      · exact (Runs.all _).bind fun _ _ => up hp rfl
      · exact z
    · exact z
  · split
    · rename_i p hp
      split
      · exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => Runs.elim (fun _ => up hp rfl)
          fun _ _ => Runs.ite (fun _ => Runs.map (runs_any _ fun r => by cases r <;> exact up hp rfl)) fun _ => up hp rfl) fun _ => z
      · exact z
    · exact z
  · split
    · rename_i p hp
      split
      · exact (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ =>
          Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => up hp rfl) fun _ => up hp rfl
      · exact z
    · exact z
theorem holds_step (k o K i run x) {L : Party Γ.ρ → Ledger Γ} {s : Sim Γ} (h : Stands (Booked L) s.pools) :
    Runs (fun _ => True) (fun r => Stands (Booked (update L i r.1.2)) r.2.pools) ((control k i run x (L i)).serve (pretend U Z j o K i) s) := by
  have fin {l : Ledger Γ} {z : Pools Γ} (h : Stands (Booked L) z) (new : ∀ id p, l.pools id = some p → ∃ q, z id = some q ∧ q.order = p.order) :
      Stands (Booked (update L i l)) z := by
    rintro id _ ⟨i', p, e, rfl⟩
    by_cases c : i' = i
    · subst c; rw [update_self] at e; exact new id p e
    · rw [update_of_ne c] at e; exact h _ _ ⟨i', p, e, rfl⟩
  have old {z : Pools Γ} (h : Stands (Booked L) z) : Stands (Booked (update L i (L i))) z := by rwa [update_eq_self]
  by_cases hx : ∀ id S B, x ≠ .inr (.join id S B)
  · exact ((control_orders k i run x hx (L i)).serve (J := fun s => Stands (Booked L) s.pools)
      (fun y s _ => holds_pretend U Z j o K i y s) h).mono (fun _ h => h) fun r e => fin e.2 fun id p hp =>
        let ⟨p', h1, h2⟩ := e.1 id p hp; e.2 _ _ ⟨i, p', h1, h2⟩
  push Not at hx
  obtain ⟨id, S, B, rfl⟩ := hx
  simp only [control]
  split_ifs
  swap
  · exact old h
  simp only [op, serve_seq, serve_call]
  refine ((holds_pretend U Z j o K i _ s h).and (holds_join U Z j o K i S B s)).bind fun r e => ?_
  split_ifs with a
  · refine fin e.1 fun id' p hp => ?_
    by_cases c : id' = id
    · subst c; dsimp only at hp; rw [update_self] at hp; cases hp; exact e.2 a _ _ ⟨rfl, rfl⟩
    · dsimp only at hp; rw [update_of_ne c] at hp; exact e.1 _ _ ⟨i, p, hp, rfl⟩
  · exact old e.1

/-- The budget covers the blocks of joined pools and of the pools that the cap still admits, for each hidden party. -/
def StageBudget (Qa : ℕ) (g : Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ) (m : ℕ) : Prop :=
  ∑ p ∈ joins g.1, p.2.size ≤ Qa ∧ (∀ i, Noted (joins g.1) (g.2.1 i)) ∧
    ∑ i ∈ U.1ᶜ, (owes (joins g.1) (g.2.1 i) + 3 * (Qa - ∑ p ∈ joins g.1, p.2.size)) ≤ m ∧ Stands (Booked g.2.1) g.2.2.pools
theorem pays_stages (hρ : Γ.OnLines) (Qa Qs k o K x g m) (h : StageBudget U Qa g m) :
    Pays (coreWeight U Z 0 0 1) (simulating U Z j Qa Qs k o K x g) m fun r => StageBudget U Qa r.2 := by
  have free {α : Type} {q : OnCore U Z (α × Sim Γ)} (hq : Costs (coreWeight U Z 0 0 1) q 0)
      (hr : Runs (fun _ => True) (fun r => Stands (Booked g.2.1) r.2.pools) q) :
      Pays (coreWeight U Z 0 0 1) q m fun r => StageBudget U Qa (g.1, g.2.1, r.2) :=
    ((Pays.of_costs (b := m) hq (by omega)).and_runs hr).imp fun _ _ a => ⟨h.1, h.2.1, h.2.2.1.trans a.1, a.2⟩
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨Nat.zero_le _, fun _ => h⟩
  · exact Pays.map (free (costs_simOra ..) (holds_ora _ h.2.2.2))
  · refine Pays.ite (fun a => Pays.map ?_) fun _ => Pays.pure h
    have cap := joinsAfter_cap a.2.1 h.1
    have sub := joins_le_after g.1 x
    have hi : i ∈ U.1ᶜ := mem_compl.2 a.1
    have nt (l) : Noted (joinsAfter g.1 x) (g.2.1 l) := fun id p hp => ⟨sub (h.2.1 l id p hp).1, (h.2.1 l id p hp).2⟩
    have f : ∑ l ∈ U.1ᶜ, (owes (joinsAfter g.1 x) (g.2.1 l) + 3 * (Qa - ∑ p ∈ joinsAfter g.1 x, p.2.size)) ≤ m :=
      le_trans (sum_le_sum fun l _ => sum_room (fun y => (sum_le_card_nsmul _ _ _ fun b _ => owed_le ..).trans (by
        have := (block_sizes hρ y.2).2.2.2.1
        simp only [card_range, smul_eq_mul, Order.size]; nlinarith)) sub cap) h.2.2.1
    rw [← add_sum_erase _ _ hi, add_assoc] at f
    refine ((Pays.serve_costs (I := fun s => Stands (Booked g.2.1) s.pools) (fun y s hs => costs_pretend U Z j 0 1 o K i y s fun id q hq => ?_)
      (holds_pretend U Z j o K i) (pays_control hρ k i run x (fun id S B e => ?_) (len := fun id => ((g.2.1 i).pools id).elim 306 (·.order.K))
        (fun id p hp => by rw [hp]; exact le_rfl) ⟨nt i, f⟩) le_rfl h.2.2.2).and_runs (holds_step U Z j k o K i run x h.2.2.2)).imp ?_
    · rcases e : (g.2.1 i).pools id with _ | p
      · exact (block_sizes hρ _).2.2.2.2.1
      · obtain ⟨q', h1, h2⟩ := hs id _ ⟨i, p, e, rfl⟩
        cases h1.symm.trans hq; rw [h2]; exact le_rfl
    · rw [e]; exact mem_insert_self ..
    · rintro r m' ⟨⟨m'', b, r1, r2⟩, r3⟩
      unfold StageBudget; dsimp only; rw [joins_after_step]
      refine ⟨cap, fun l => ?_, ?_, r3⟩
      · by_cases c : l = i
        · rw [c, update_self]; exact r1
        · rw [update_of_ne c]; exact nt l
      · rw [← add_sum_erase _ _ hi, add_assoc, update_self, sum_congr (s₁ := U.1ᶜ.erase i) rfl fun l hl => by
          rw [update_of_ne (ne_of_mem_erase hl)]]
        exact r2.trans b
  · exact Pays.pure h
  · exact Pays.ite (fun _ => Pays.map (free (costs_simCheck ..) (holds_check U Z j h.2.2.2 ..))) fun _ => Pays.pure h
/-- One call asks for the key, and each hidden party causes at most three calls for each attempt. -/
theorem costs_stages (hρ : Γ.OnLines) (Qa Qs) (B : Adversary (scheme Γ) (Forgery (types Γ))) (o) :
    Costs (coreWeight U Z 0 0 1) (simulate U Z j Qa Qs B o) (1 + #U.1ᶜ * (3 * Qa)) :=
  Costs.bind (costs_core le_rfl) fun _ => Costs.sample_bind fun _ => Costs.bind_free (Pays.costs (Pays.serve (I := StageBudget U Qa)
    (fun x g m _ => pays_stages U Z j hρ Qa Qs _ o _ x g m) (Runs.all _) (by
      unfold StageBudget; dsimp only; rw [joins_first]; exact ⟨by simp, fun _ _ _ e => by simp at e, by simp [owes],
        fun _ _ ⟨_, _, e, _⟩ => by simp at e⟩)))
    fun _ => Costs.pure
theorem calling : Calling := fun Γ n C U j₀ A fit sub hA j o => by
  refine ⟨calling_hash Γ n C U j₀ A fit sub hA j o, Costs.calls (Costs.of_le (fun x => ?_)
    (((costs_tosses n.Z j fit.lines n.Qa n.Qs _ o).add (costs_stages U n.Z j fit.lines n.Qa n.Qs _ o)).mono ?_))⟩
  · rcases x with x | x
    · exact le_rfl
    · cases x <;> exact le_rfl
  · have e : #U.1ᶜ ≤ 9 := by rw [card_compl, U.2, Fintype.card_fin]; exact (block_sizes fit.lines 0).2.2.1
    have := Nat.mul_le_mul_right (3 * n.Qa) e
    unfold Numbers.moves; omega

end Glaze.Game.Joined.Sess
