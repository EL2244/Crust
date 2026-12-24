import Ml87.Glaze.Groups.Proof.Session.Counts
import Ml87.Glaze.Groups.Proof.Session.StepsPays
-- A copy of `Ml87.Glaze.Joined.Proof.Session.CountsToss` for keys on small groups.
/-! # Sessions: the simulator starts each block at most once -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {J : Finset (Sid × Order Γ)} {e m : ℕ} {z : Pools Γ} {id : Sid} {p : Pool Γ}

/-- One call is kept for each toss that was not read. -/
def unread (z : Pools Γ) (id : Sid) (n : ℕ) : ℕ := if ∀ p ∈ z id, p.spins n = none then 1 else 0
def tosses (J : Finset (Sid × Order Γ)) (z : Pools Γ) : ℕ := ∑ x ∈ J, ∑ n ∈ range x.2.blocks, unread z x.1 n
/-- A pool that was tossed or has an entry of a hidden member is listed in `J`. -/
def Listed (U : PieceSet Γ.ρ) (J : Finset (Sid × Order Γ)) (id : Sid) (p : Pool Γ) : Prop :=
  #p.set = p.order.line.T' ∧ ((p.tossed ≠ none ∨ ∃ l ∉ U.1, p.entries l ≠ none) → (id, p.order) ∈ J)
/-- The budget `m` covers the tosses that are left, with `e` to spare. -/
def Funded (U : PieceSet Γ.ρ) (J : Finset (Sid × Order Γ)) (e : ℕ) (z : Pools Γ) (m : ℕ) : Prop :=
  (∀ id p, z id = some p → Listed U J id p) ∧ tosses J z + e ≤ m
theorem Funded.more (h : Funded U J e z m) {m'} (l : m ≤ m') : Funded U J e z m' := ⟨h.1, h.2.trans l⟩
theorem listed_update (h : ∀ id p, z id = some p → Listed U J id p) (hp : Listed U J id p) :
    ∀ id' p', update z id (some p) id' = some p' → Listed U J id' p' := fun id' p' e => by
  by_cases c : id' = id
  · subst c; rw [update_self] at e; exact Option.some.inj e ▸ hp
  · rw [update_of_ne c] at e; exact h _ _ e
theorem unread_update (h : ∀ n, p.spins n = none → ∀ q ∈ z id, q.spins n = none) (id' n) :
    unread (update z id (some p)) id' n ≤ unread z id' n := by
  by_cases c : id' = id
  · subst c; unfold unread; rw [update_self]
    split_ifs with a b; exacts [le_rfl, absurd (h n (a p rfl)) b, Nat.zero_le _, le_rfl]
  · unfold unread; rw [update_of_ne c]
theorem Funded.keep (h : Funded U J e z m) (hp : Listed U J id p) (t : ∀ n, p.spins n = none → ∀ q ∈ z id, q.spins n = none) :
    Funded U J e (update z id (some p)) m :=
  ⟨listed_update h.1 hp, le_trans (Nat.add_le_add_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => unread_update t ..) e) h.2⟩
theorem Funded.same (h : Funded U J e z m) (hz : z id = some p) {p' : Pool Γ} (hp : Listed U J id p') (t : p'.spins = p.spins) :
    Funded U J e (update z id (some p')) m := h.keep hp fun n a q b => by
  rw [hz] at b; exact Option.some.inj b ▸ t ▸ a
theorem tosses_drop (hz : z id = some p) (hJ : (id, p.order) ∈ J) {n} (hn : n < p.order.blocks) (a : p.spins n = none)
    {p' : Pool Γ} (t : ∀ n', n' ≠ n → p'.spins n' = p.spins n') (t' : p'.spins n ≠ none) : tosses J (update z id (some p')) + 1 ≤ tosses J z := by
  have u := unread_update (z := z) (id := id) (p := p') fun n' a q b => by
    rw [hz] at b; obtain rfl := Option.some.inj b
    by_cases c : n' = n
    · subst c; assumption
    · rwa [t _ c] at a
  refine sum_drop (fun _ _ => sum_le_sum fun _ _ => u ..) hJ (sum_drop (fun _ _ => u ..) (mem_range.2 hn) ?_)
  simp [unread, hz, a, t']

variable {Q : Type} {R : Q → Type} {c : Q → ℕ}
theorem pays_spin (h : Funded U J e z m) (hz : z id = some p) (tag : p.tossed ≠ none) {n} (hn : n < p.order.blocks)
    {tossing : Prog Q R _} (ht : Costs c tossing 1) : Pays c (cell p.spins n tossing) m fun r m' =>
      ∀ p', Listed U J id p' → p'.spins = r.2 → Funded U J e (update z id (some p')) m' := by
  have hJ := (h.1 id p hz).2 (.inl tag)
  refine Pays.elim (fun a => Pays.map ((Pays.of_costs (b := m - 1) ht ?_).imp fun v m' l p' hp t => ⟨listed_update h.1 hp, ?_⟩))
    fun v _ => Pays.pure fun p' hp t => h.same hz hp t
  · have := tosses_drop hz hJ hn a (p' := { p with spins := update p.spins n (some (spun _ Γ.R 0).support_nonempty.choose) })
      (fun _ c => update_off c) (by simp)
    have := h.2; omega
  · dsimp only at t
    have := tosses_drop (p' := p') hz hJ hn a (fun _ c => by simp [t, c]) (by rw [t]; simp [update_on])
    have := h.2; omega
theorem pays_free {α : Type} {q : Prog Q R α} (hq : Costs c q 0) (h : Funded U J e z m) : Pays c q m fun _ => Funded U J e z :=
  (Pays.of_costs (b := m) hq (by omega)).imp fun _ _ => h.more
/-- The call is no entry of a hidden party to a pool that `J` does not list. -/
def Covered (U : PieceSet Γ.ρ) (J : Finset (Sid × Order Γ)) (z : Pools Γ) (caller : Option (Party Γ.ρ)) (x : Ask Γ) : Prop :=
  ∀ i id e, caller = some i → i ∉ U.1 → x = .enter id e → ∀ p ∈ z id, (id, p.order) ∈ J
theorem pays_poolServe (hρ : Γ.OnLines) {tossing dealing} (ht : ∀ p n, Costs c (tossing p n) 1) (hd : ∀ p τ n, Costs c (dealing p τ n) 0)
    {caller} {x : Ask Γ} (ok : Covered U J z caller x) (h : Funded U J e z m) (hz : z x.pool = some p) :
    Pays (R := R) c (p.serve sample tossing dealing caller x) m fun r => Funded U J e (update z x.pool (some r.2)) := by
  have hp := h.1 _ p hz
  have same := h.same hz hp rfl
  rcases caller with _ | i <;> cases x <;> simp only [Pool.serve] <;> try first
    | exact Pays.pure same
    | exact Pays.ite (fun a => Pays.map ((pays_spin h hz a.1 a.2 (ht ..)).imp fun r m' f => f _ hp rfl)) fun _ => Pays.pure same
    | (refine Pays.pure ?_; split_ifs <;> exact h.same hz (by exact hp) rfl)
  · refine Pays.ite (fun a => Pays.map ((Pays.of_costs (a := 0) (b := m) Costs.sample (by omega)).imp fun t m' l =>
      Funded.more (h.same hz ?_ (by rfl)) l)) fun _ => Pays.pure same
    obtain ⟨l, hl, hU⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := p.set) (by
      have := U.2; have := hp.1; have := (block_sizes hρ p.order).1; omega)
    exact ⟨hp.1, fun _ => hp.2 (.inr ⟨l, hU, a.2 l hl⟩)⟩
  · refine Pays.pure ?_
    split_ifs with a
    · refine h.same hz ⟨hp.1, ?_⟩ rfl
      rintro (t | ⟨l, hU, hl⟩)
      · exact hp.2 (.inl t)
      · by_cases b : l = i
        · exact ok _ _ _ rfl (b ▸ hU) rfl p hz
        · exact hp.2 (.inr ⟨l, hU, by simpa [update_of_ne b] using hl⟩)
    · exact same
  · exact Pays.elim (fun _ => Pays.pure same) fun _ _ => Pays.ite (fun _ => Pays.map ((Pays.of_costs (b := m) (Costs.cell (hd ..)) (by omega)).imp
      fun r m' l => Funded.more (h.same hz (by exact hp) (by rfl)) l)) fun _ => Pays.pure same
  · exact Pays.elim (fun _ => Pays.pure same) fun _ t => Pays.ite (fun a => (pays_spin h hz (by simp [t])
      (Nat.div_lt_of_lt_mul (a.2.2.trans_eq (Nat.mul_comm ..))) (ht ..)).bind fun w m' f => Pays.free_bind (Costs.cell (hd ..)) fun E m'' l =>
      Pays.pure (Funded.more (f _ (by exact hp) (by rfl)) l)) fun _ => Pays.pure same
theorem funded_poolFor (h : Funded U J e z m) {x : Ask Γ} (hp : poolFor z x = some p) : Funded U J e (update z x.pool (some p)) m := by
  have old (a : z x.pool = some p) := h.same a (h.1 _ p a) rfl
  cases x <;> try exact old hp
  rename_i id S B
  rcases a : z id with _ | q
  · simp only [poolFor, a, Option.none_or] at hp
    split_ifs at hp with b
    obtain rfl := Option.some.inj hp
    exact h.keep ⟨b.1, by simp⟩ fun n _ q hq => by simp [Ask.pool, a] at hq
  · simp only [poolFor, a, Option.some_or] at hp; exact old (a.trans hp)

variable (Z : ℝ) (j : Party Γ.ρ)
/-- A party that joins finds the order that it named. -/
theorem join_order (i : Party Γ.ρ) (S B) (s : Sim Γ) : Runs (fun _ => True) (fun r => r.1 = true → ∃ q, r.2.pools id = some q ∧ q.order = B)
    (s.check U Z j (some i) (.join id S B)) := by
  refine Runs.elim (fun _ => nofun) fun q _ => Runs.map (Runs.pure ?_)
  split_ifs with a
  · exact fun _ => ⟨_, update_self .., a.2.1⟩
  · nofun
variable (hρ : Γ.OnLines)
include hρ
theorem pays_simCheck {s : Sim Γ} {caller} {x : Ask Γ} (ok : Covered U J s.pools caller x) (h : Funded U J e s.pools m) :
    Pays (coreWeight U Z 0 1 0) (s.check U Z j caller x) m fun r => Funded U J e r.2.pools := by
  refine Pays.elim (fun _ => Pays.pure h) fun p hp => Pays.map ?_
  have := pays_poolServe hρ (costs_tossing U Z j 0 1 0 x.pool) (fun _ _ _ => Costs.sample (p := Common.unif _)) (fun i id e a b c q hq => by
    subst c; cases (update_self ..).symm.trans hq; exact ok i id e a b rfl p hp) (funded_poolFor h hp) (update_self ..)
  simpa only [update_idem] using this
omit hρ in
theorem pays_simOra (x : Ora Γ) {s : Sim Γ} (h : Funded U J e s.pools m) :
    Pays c (Sim.ora (R := R) x s) m fun r => Funded U J e r.2.pools :=
  Pays.elim (fun _ => Pays.map (Pays.sample_bind (f := pure) fun _ => Pays.pure h)) fun _ _ => Pays.pure h
omit hρ in
theorem pays_opening (i id b p ω sd padded last) (s : Sim Γ) (n) (h : Funded U J e s.pools m) :
    Pays (coreWeight U Z 0 1 0) (opening U Z i id b p ω sd padded last s n) m fun s => Funded U J e s.pools :=
  Pays.bind (P := fun r => Funded U J e r.2.pools) (Pays.elim (fun _ => Pays.map (pays_free (costs_core le_rfl) h)) fun _ _ => Pays.bind
    (Pays.serve (I := fun s => Funded U J e s.pools) (fun x _ _ _ h => pays_simOra x h) (Runs.all _) h) fun _ _ h => Pays.map
      (pays_free (costs_core le_rfl) h)) fun _ _ h => Pays.pure h
theorem pays_pretend (o K i) (x : Op Γ) (s : Sim Γ) (m) (ok : ∀ id S B, x = .join id S B → (id, B) ∈ J) (h : Funded U J e s.pools m) :
    Pays (coreWeight U Z 0 1 0) (pretend U Z j o K i x s) m fun r => Funded U J e r.2.pools := by
  have a {s : Sim Γ} {m} (x : Ask Γ) (hx : ∀ id e, x ≠ .enter id e) (h : Funded U J e s.pools m) :=
    pays_simCheck Z j hρ (caller := some i) (fun _ _ _ _ _ e => absurd e (hx _ _)) h
  cases x <;> simp only [pretend]
  · refine Pays.map (pays_free ?_ h); exact Costs.call le_rfl
  · exact pays_simOra _ h
  · refine ((a _ (by simp) h).and_runs (join_order Z j ..)).bind fun _ _ h => Pays.ite (fun t => Pays.map
      (pays_simCheck Z j hρ (fun _ _ _ _ _ e q hq => ?_) h.1)) fun _ => Pays.pure h.1
    obtain ⟨q', h1, h2⟩ := h.2 t
    cases e; cases h1.symm.trans hq; exact h2 ▸ ok _ _ _ rfl
  · exact Pays.map (a _ (by simp) h)
  · exact (a _ (by simp) h).bind fun _ _ h => Pays.free_bind Costs.sample.map fun _ _ l => Pays.pure (h.more l)
  · refine Pays.sample_bind fun _ => ?_
    split
    · split
      · split
        · exact (Pays.foldlM (P := fun s => Funded U J e s.pools) (fun _ _ _ h => pays_opening Z _ _ _ _ _ _ _ _ _ _ h) h).bind
            fun _ _ h => Pays.pure h
        · exact Pays.pure h
      · exact Pays.pure h
    · exact Pays.pure h
  · exact (a _ (by simp) h).bind fun _ _ h => Pays.free_bind (costs_core le_rfl) fun _ _ l =>
      Pays.free_bind (Costs.elim Costs.sample fun _ => Costs.pure) fun _ _ l' => Pays.pure ((h.more l).more l')
  · rename_i id n ct c x
    refine (a _ (by simp) h).bind fun ⟨u, s⟩ _ h => Pays.pure ?_
    cases u
    · exact h
    dsimp only [Option.elim] at h ⊢
    rcases hz : s.pools id with _ | p
    · rw [Option.map_none, ← hz, update_eq_self]; exact h
    · exact h.same hz (h.1 _ p hz) rfl
  · exact Pays.map (a _ (by simp) h)
  · exact a _ (by simp) h
  · exact (Pays.serve (I := fun s => Funded U J e s.pools) (fun x s m _ h => pays_simOra _ h) (Runs.all _) h).bind fun _ _ h =>
      Pays.free_bind (Costs.elim Costs.pure fun _ => Costs.ite (costs_core le_rfl).map Costs.sample) fun _ _ l => Pays.pure (h.more l)
omit hρ in
/-- A step asks to join only the pool that it names. -/
theorem control_joins (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (l : Ledger Γ) :
    Runs (fun y => ∀ id S B, y = .join id S B → x = .inr (.join id S B)) (fun _ => True) (control k i run x l) := by
  generalize hok : (fun y : Op Γ => ∀ id S B, y = .join id S B → x = .inr (.join id S B)) = ok
  have z {α : Type} {v : α} : Runs ok (fun _ => True) (pure v : Code Γ α) := trivial
  have b {α β : Type} {p : Code Γ α} {f : α → Code Γ β} (h : Runs ok (fun _ => True) p) (hf : ∀ v, Runs ok (fun _ => True) (f v)) :
      Runs ok (fun _ => True) (p >>= f) := h.bind fun v _ => hf v
  have a {y : Op Γ} (h : ∀ id S B, y ≠ .join id S B) : Runs ok (fun _ => True) (op y) :=
    Runs.call (hok ▸ fun _ _ _ e => absurd e (h _ _ _))
  have ea {α : Type} {n : ℕ} {g : Fin n → Code Γ α} (h : ∀ l, Runs ok (fun _ => True) (g l)) : Runs ok (fun _ => True) (each n g) :=
    (Runs.each (P := fun _ _ => True) h).mono (fun _ => id) fun _ _ => trivial
  have f {α : Type} {S : Finset (Party Γ.ρ)} {d : α} {g : Party Γ.ρ → Code Γ α} (h : ∀ l, Runs ok (fun _ => True) (g l)) :
      Runs ok (fun _ => True) (forMembers S d g) := ea fun l => Runs.ite (fun _ => h l) fun _ => z
  have dg (pk m) : Runs ok (fun _ => True) (digest (fun x => op (.hash x)) pk m) :=
    b (a (by simp)) fun _ => b (a (by simp)) fun _ => z
  have st (t mu y) : Runs ok (fun _ => True) (steer t k mu y) :=
    b (ea fun _ => a (by simp)) fun _ => b (ea fun _ => Runs.map (a (by simp))) fun _ => z
  have cl (d p x s) : Runs ok (fun _ => True) (HashTree.climb (fun l r => op (.ora (.sumTree l r))) d p x s) := by
    induction d generalizing p s with
    | zero => exact z
    | succ d ih =>
      cases s
      · exact z
      · exact b (ih ..) fun _ => Runs.elim (fun _ => z) fun _ _ => Runs.map (Runs.ite (fun _ => a (by simp)) fun _ => a (by simp))
  have rb (id p n m sum path sd) : Runs ok (fun _ => True) (rebound id p n m sum path sd) :=
    b (f fun _ => a (by simp)) fun _ => b (a (by simp)) fun _ => b (a (by simp)) fun _ => b (cl ..) fun _ =>
      Runs.elim (fun _ => z) fun _ _ => Runs.map (a (by simp))
  rcases x with x | x
  · cases x <;> exact z
  cases x <;> simp only [control]
  · exact Runs.ite (fun _ => Runs.call_bind (hok ▸ fun _ _ _ e => by cases e; rfl) fun _ => Runs.ite (fun _ => z) fun _ => z) fun _ => z
  · split
    · exact b (a (by simp)) fun _ => z
    · exact z
  · split
    · exact Runs.ite (fun _ => b (a (by simp)) fun _ => z) fun _ => z
    · exact z
  · split
    · exact Runs.ite (fun _ => b (dg ..) fun _ => b (a (by simp)) fun _ => b (a (by simp)) fun _ => z) fun _ => z
    · exact z
  · split
    · split
      · exact b (ea fun _ => b (a (by simp)) fun _ => Runs.ite (fun _ => Runs.map (a (by simp))) fun _ => z) fun _ => z
      · exact z
    · exact z
  · split
    · split
      · exact Runs.ite (fun _ => b (rb ..) fun _ => b (f fun _ => a (by simp)) fun _ => b (st ..) fun _ =>
          Runs.elim (fun _ => z) fun _ _ => Runs.ite (fun _ => Runs.map (a (by simp))) fun _ => z) fun _ => z
      · exact z
    · exact z
  · split
    · split
      · exact b (a (by simp)) fun _ => b (f fun _ => a (by simp)) fun _ =>
          Runs.ite (fun _ => b (a (by simp)) fun _ => b (a (by simp)) fun _ => z) fun _ => z
      · exact z
    · exact z
/-- The budget covers the tosses of joined pools and of the pools that the cap still admits. -/
def TossBudget (U : PieceSet Γ.ρ) (Qa : ℕ) (g : Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ) (m : ℕ) : Prop :=
  ∑ p ∈ joins g.1, p.2.size ≤ Qa ∧ Funded U (joins g.1) (1 * (Qa - ∑ p ∈ joins g.1, p.2.size)) g.2.2.pools m
theorem pays_simulating (Qa Qs k o K x g m) (h : TossBudget U Qa g m) :
    Pays (coreWeight U Z 0 1 0) (simulating U Z j Qa Qs k o K x g) m fun r => TossBudget U Qa r.2 := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine Pays.map (Pays.imp (pays_free ?_ h.2) fun _ _ l => ⟨h.1, l⟩); exact Costs.call le_rfl
  · exact Pays.map ((pays_simOra _ h.2).imp fun _ _ f => ⟨h.1, f⟩)
  · refine Pays.ite (fun a => Pays.map ?_) fun _ => Pays.pure h
    have cap := joinsAfter_cap a.2.1 h.1
    have sub := joins_le_after g.1 x
    have f : Funded U (joinsAfter g.1 x) (1 * (Qa - ∑ p ∈ joinsAfter g.1 x, p.2.size)) g.2.2.pools m :=
      ⟨fun id p hp => let l := h.2.1 id p hp; ⟨l.1, fun b => sub (l.2 b)⟩, le_trans (sum_room (fun y => ?_) sub cap) h.2.2⟩
    · refine (Pays.serve (I := fun s => Funded U _ _ s.pools) (fun y s m ok => pays_pretend Z j hρ o K i y s m fun id S B e => ?_)
        (control_joins k i run x _) f).imp fun r m f => ?_
      · rw [ok id S B e]; exact mem_insert_self ..
      · unfold TossBudget; dsimp only; rw [joins_after_step]; exact ⟨cap, f⟩
    · exact (sum_le_card_nsmul _ _ 1 fun n _ => by unfold unread; split_ifs <;> omega).trans (by
        simpa using Nat.le_mul_of_pos_right _ (block_sizes hρ y.2).2.2.2.1)
  · exact Pays.pure h
  · exact Pays.ite (fun a => Pays.map ((pays_simCheck Z j hρ (fun i _ _ e hU _ => absurd (a i e) hU) h.2).imp fun _ _ f => ⟨h.1, f⟩))
      fun _ => Pays.pure h
/-- The starts of blocks are at most as many as the attempts. -/
theorem costs_tosses (Qa Qs) (B : Adversary (scheme Γ) (Forgery (types Γ))) (o) :
    Costs (coreWeight U Z 0 1 0) (simulate U Z j Qa Qs B o) Qa :=
  Costs.free_bind (costs_core le_rfl) fun _ => Costs.sample_bind fun _ => Costs.bind_free (Pays.costs (Pays.serve (I := TossBudget U Qa)
    (fun x g m _ => pays_simulating Z j hρ Qa Qs _ o _ x g m) (Runs.all _) (by
      unfold TossBudget; dsimp only; rw [joins_first]; exact ⟨by simp, by simp, by simp [tosses]⟩))) fun _ => Costs.pure

end Glaze.Game.Joined.Sess
