import Glaze.Game.Quantum.Proof.Joined.FrugalTools
/-! # The join with the engine: the calls of a step that joins no pool -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function Sessions.Paid
open Finset hiding image
open Sess (Costs Pays)
variable {Γ : Setting} {big : ℕ}

/-- Weights of operations, of calls of the check and of calls of coins and board. The calls that join a pool weigh `big`. -/
def opCost (big : ℕ) : Op Γ → ℕ
  | .hash _ | .ora _ => 1 | .join .. => big | .commit .. => 751 | .prove .. => 2 ^ 20 + 3 | .check .. => 114841 | .respond .. => 20 | _ => 0
def askCost (big : ℕ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl _ | .inr (.twist ..) => 1 | .inr (.join ..) | .inr (.enter ..) => big | .inr (.prove ..) => 2 ^ 20 + 3 | .inr (.check ..) => 114841 | _ => 0
def boardCost (big : ℕ) : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → ℕ
  | .inl _ => 1 | .inr (.take ..) | .inr (.commit ..) => big | .inr (.prove ..) => 2 ^ 20 + 2 | .inr (.verify ..) => 114840 | _ => 0
variable (hK : Γ.ρ.K ≤ 375) (hN : Γ.ρ.N ≤ 20)
include hK hN
theorem control_costs (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (hx : ∀ id S B, x ≠ .inr (.join id S B)) (l : Ledger Γ) :
    Costs (opCost big) (control k i run x l) (3 * 2 ^ 20) := by
  have o (x : Op Γ) : Costs (opCost big) (op x) (opCost big x) := Costs.call le_rfl
  have h (y) : Costs (opCost big) (op (Γ := Γ) (.hash y)) 1 := o _
  have z (y) : Costs (opCost big) (op (Γ := Γ) (.ora y)) 1 := o _
  rcases x with x | x
  · cases x <;> exact Costs.pure
  cases x <;> simp only [control]
  · exact absurd rfl (hx _ _ _)
  · split
    · exact Costs.free_bind (o _) fun _ => Costs.pure
    · exact Costs.pure
  · split
    · exact Costs.ite (Costs.bind_free ((o _).mono (show 751 ≤ _ by norm_num)) fun _ => Costs.pure) Costs.pure
    · exact Costs.pure
  · split
    · refine Costs.ite (Costs.mono (a := 2 * 1 + (1 + 0)) ?_ (by norm_num)) Costs.pure
      exact Costs.bind (Costs.digest h ..) fun _ => Costs.bind (z _) fun _ => Costs.bind_free (o _) fun _ => Costs.pure
    · exact Costs.pure
  · split
    · split
      · refine Costs.mono (a := Γ.ρ.N * 1 + (2 * 1 + Γ.ρ.K * (Γ.ρ.N * 1 + (64 * 1 + 64 * 1 + 0)))) ?_ (by nlinarith)
        refine Costs.bind (Costs.forMembers fun _ => z _) fun _ => Costs.ite (Costs.bind (Costs.digest h ..) fun _ =>
          Costs.bind_free (Costs.each fun _ => Costs.bind (Costs.forMembers fun _ => z _) fun _ => Costs.bind ?_ fun _ =>
            Costs.map (Costs.elim Costs.pure fun _ => o _)) fun _ => Costs.pure) Costs.pure
        exact Costs.bind (Costs.each fun _ => h _) fun _ => Costs.bind_free (Costs.each fun _ => Costs.map (h _)) fun _ => Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · split
        · exact Costs.ite (Costs.bind_free ((o _).mono (show 2 ^ 20 + 3 ≤ _ by norm_num)) fun _ => Costs.ite Costs.pure Costs.pure) Costs.pure
        · exact Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · exact Costs.bind_le (b := 20) (Costs.forMembers (a := 114841) fun _ => o _) (fun _ =>
          Costs.ite (Costs.bind_free (o _) fun _ => Costs.pure) Costs.pure) (by omega)
      · exact Costs.pure
    · exact Costs.pure
theorem operate_costs (D : Draws Γ.ρ Γ.R) (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s) (hx : opCost big x < big) :
    Costs (askCost big) (D.operate k i x s) (opCost big x) := by
  have a (x : Ask Γ) : Costs (askCost big) (ask x) (askCost big (.inr x)) := Costs.call le_rfl
  have z (x : Ora Γ) : Costs (askCost big) (ora x) 1 := Costs.call le_rfl
  obtain ⟨s, t⟩ := s
  cases x <;> simp only [Draws.operate, operate]
  · exact Costs.map (Costs.map (Costs.call le_rfl))
  · exact (z _).map.map
  · exact absurd hx (lt_irrefl _)
  · exact (a _).map.map
  · refine Costs.sample_bind fun _ => Costs.bind_le (z _) (fun _ =>
      Costs.bind_free (Costs.each (a := 1 + 1) fun _ => Costs.bind (a _) fun _ => ?_) fun _ => Costs.pure) (show _ ≤ 751 by omega)
    split
    · exact Costs.sample_bind fun _ => Costs.bind_free (z _) fun _ => Costs.pure
    · exact Costs.pure
  · exact Costs.pure
  · refine Costs.free_bind (a _) fun _ => ?_
    split
    · exact Costs.sample.map
    · exact Costs.pure
  · exact (a _).map
  · exact (a _).map.map
  · exact Costs.bind_free ((Costs.masks fun _ => z _).mono (show _ ≤ 20 by omega)) fun _ => Costs.pure
omit hK hN
theorem costs_ora₂ (z : Ora₂ Γ) : Costs (boardCost big) (ora₂ z) 1 := Costs.call le_rfl
theorem costs_ask₂ (x : Ask₂ Γ) : Costs (boardCost big) (ask₂ x) (boardCost big (.inr x)) := Costs.call le_rfl
theorem kept {Q α σ : Type} {R : Q → Type} {c : Q → ℕ} {p : Prog Q R α} {n} (h : Costs c p n) (s : σ) :
    Pays c ((·, s) <$> p) n fun r _ => r.2 = s := Pays.map ((Pays.of_costs (b := 0) h le_rfl).imp fun _ _ _ => rfl)
theorem adapt_pays (i : Party Γ.ρ) (pair sent) (x) (s : Rounds Γ) (hx : askCost big x < big) :
    Pays (boardCost big) (adapt i pair sent x s) (askCost big x) fun r _ => r.2 = s := by
  rcases x with (x | x) | x
  · exact kept (Costs.call le_rfl) s
  · exact kept (Costs.call le_rfl) s
  cases x
  case join => exact absurd hx (lt_irrefl _)
  case enter => exact absurd hx (lt_irrefl _)
  case toss => exact rfl
  all_goals simp only [adapt]; generalize s (Ask.pool _) = y; rcases y with _ | p; · exact rfl
  · exact rfl
  · exact Pays.map ((Pays.of_costs (b := 0) (costs_ora₂ _) le_rfl).imp fun _ _ _ => rfl)
  · exact rfl
  · exact Pays.cost_bind (b := 2 ^ 20 + 2) (costs_ora₂ _) (show _ ≤ 2 ^ 20 + 3 by norm_num) fun _ _ l => kept ((costs_ask₂ _).mono l) s
  · exact Pays.elim (fun _ => rfl) fun _ _ =>
      Pays.cost_bind (b := 114840) (costs_ora₂ _) (show _ ≤ 114841 by norm_num) fun _ _ l => kept ((costs_ask₂ _).mono l) s
/-- The calls that pools before their fifth step still owe. -/
def due (p : Option (Round Γ)) : ℕ := p.elim 0 fun p => if p.step ≤ 4 then p.size else 0
def pending (s : Rounds Γ) : ℕ := ∑ id, due (s id)
theorem sum_updated {ι β : Type} [Fintype ι] {_ : DecidableEq ι} (f : β → ℕ) (s : ι → β) (i : ι) (b : β) :
    ∑ j, f (update s i b j) + f (s i) = ∑ j, f (s j) + f b := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => f (s j)) (mem_univ i), update_self,
    sum_congr (s₁ := univ.erase i) rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]]
  omega
theorem pending_update {_ : DecidableEq B32} (s : Rounds Γ) (id) (p : Option (Round Γ)) :
    pending (update s id p) + due (s id) = pending s + due p := sum_updated due s id p
theorem pending_step {i₀ : DecidableEq B32} (s : Rounds Γ) (id) (p : Option (Round Γ)) {e m} (h : pending s + due p + e ≤ m + due (s id)) :
    pending (update s id p) + e ≤ m := by have := @pending_update Γ i₀ s id p; omega
theorem term_le {ι : Type} [Fintype ι] (f : ι → ℕ) (i : ι) : f i ≤ ∑ j, f j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
theorem due_le (s : Rounds Γ) (id) : due (s id) ≤ pending s := by unfold pending; exact term_le (fun id => due (s id)) id
theorem sum_none {ι β : Type} [Fintype ι] (f : β → ℕ) (b : β) (h : f b = 0) : ∑ _j : ι, f b = 0 := by simp [h]
theorem pending_none : pending (Γ := Γ) (fun _ => none) = 0 := by unfold pending; exact sum_none due none rfl
attribute [irreducible] pending
include hK hN
theorem inner_pays (hb : 3 * 2 ^ 20 < big) (D : Draws Γ.ρ Γ.R) (i : Party Γ.ρ) (run : ℕ) (y : Inner Γ) (hy : ∀ id S B, y.2.1 ≠ .inr (.join id S B)) (t)
    {n e} (le : 3 * 2 ^ 20 + e ≤ n) : Pays (boardCost big) (D.inner i run y t) n fun r m => r.1.2.2 = y.2.2.2 ∧ e ≤ m := by
  refine Pays.map ((pays_light (I := fun s => s = y.2.2.2) (n₀ := 3 * 2 ^ 20) (fun x s l u => u ▸ adapt_pays i _ _ x s (l.trans_lt hb))
    (Pays.of_costs (b := 0) (costs_light (fun x s l => operate_costs hK hN D _ i x s (l.trans_lt hb)) (control_costs hK hN _ i run _ hy _) le_rfl _) le_rfl)
    le_rfl rfl le).imp ?_)
  rintro r m ⟨⟨m', -, l⟩, u⟩
  exact ⟨u, by omega⟩
omit hK
theorem next_pays (tr pair) (i : Party Γ.ρ) (p : Round Γ) (x : In₂ Γ) {n e} (le : 50 + due (some p) + e ≤ n) :
    Pays (boardCost big) (p.next tr pair i x) n fun r m => due (some (r.elim p (·.2))) + e ≤ m := by
  have z (z : Ora₂ Γ) := costs_ora₂ (big := big) z
  have all {α} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Calls₂ Γ α} (hf : ∀ l, Costs (boardCost big) (f l) 1) : Costs (boardCost big) (forMembers S d f) 20 :=
    (Costs.forMembers hf).mono (by omega)
  have same {m} (l : due (some p) + e ≤ m) : Pays (boardCost big) (pure none : Calls₂ Γ (Option (Said₂ Γ × Round Γ))) m
    fun r m => due (some (r.elim p (·.2))) + e ≤ m := l
  cases x <;> simp only [Round.next] <;> try exact same (by omega)
  · refine Pays.ite (fun c => Pays.cost_bind (b := due (some p) + e) (all fun _ => (costs_ask₂ _).mono (Nat.zero_le _)) (by omega) fun _ _ l => ?_)
      fun _ => same (by omega)
    exact Pays.pure (by simpa [due, c.1] using l)
  · refine Pays.cost_bind (b := 2 + due (some p) + e) (all fun _ => z _) (by omega) fun _ _ l => Pays.ite (fun c => Pays.cost_bind (b := 1 + due (some p) + e)
      (z _) (by omega) fun _ _ l => Pays.cost_bind (b := due (some p) + e) (z _) (by omega) fun _ _ l => ?_) fun _ => same (by omega)
    exact Pays.pure (by simpa [due, c.1] using l)
  · refine Pays.pure ?_
    split_ifs with c
    · simp only [due, c, Option.elim] at le ⊢; simp at le ⊢; omega
    · show due (some p) + e ≤ n; omega
  · refine Pays.cost_bind (b := 23 + due (some p) + e) (all fun _ => z _) (by omega) fun _ _ l => Pays.ite (fun c => ?_) fun _ => same (by omega)
    have d : due (some p) = p.size := by simp [due, c.1]
    refine Pays.cost_bind (b := 22 + p.size + e) (z _) (by omega) fun _ _ l => Pays.cost_bind (b := 22 + e) (Costs.each fun _ => z _) (by omega)
      fun _ _ l => Pays.cost_bind (b := 21 + e) (z _) (by omega) fun _ _ l => Pays.cost_bind (b := 1 + e) (all fun _ => z _) (by omega)
      fun _ _ l => Pays.sample_bind fun _ => Pays.cost_bind (b := e) (z _) l fun _ _ l => ?_
    exact Pays.pure (by simpa [due] using l)
  · refine Pays.pure ?_
    split_ifs with c
    · simp only [due, Option.elim]; simp; omega
    · show due (some p) + e ≤ n; omega
  · refine Pays.cost_bind (b := due (some p) + e) (all fun _ => z _) (by omega) fun _ _ l => Pays.pure ?_
    split_ifs with c c'
    · simp only [due, Option.elim]; simp; omega
    · simp only [due, Option.elim]; simp; omega
    · exact l
omit hN in
theorem pays_passed {Q Q₂ α σ : Type} {R : Q → Type} {R₂ : Q₂ → Type} {c : Q → ℕ} {h : (x : Q ⊕ Q₂) → σ → Prog Q R (Two R R₂ x × σ)}
    (hh : ∀ y t, h (.inl y) t = (·, t) <$> call y) {p : Prog Q R α} {n P} (hp : Pays c p n P) (t) :
    Pays c ((p.via fun y => call (R := Two R R₂) (.inl y)).serve h t) n fun r => P r.1 := by
  induction p generalizing n with
  | ret a => exact hp
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    show Pays c (h (.inl x) t >>= _) _ _
    rw [hh]; exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem pool_pays (i : Party Γ.ρ) (s : State₂ Γ) (id) (y : In₂ Γ) {e n} (le : 51 + pending s.2 + e ≤ n) :
    Pays (boardCost big) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i y) n
      fun r m => pending r.2.2 + e ≤ m := by
  refine Pays.elim (fun _ => show pending s.2 + e ≤ n by omega) fun p hp => ?_
  have d := due_le s.2 id
  rw [hp] at d
  refine Pays.cost_bind (a := 1) (b := 50 + pending s.2 + e) (Costs.map (Costs.call le_rfl)) (by omega) fun tr m l => Pays.map
    ((next_pays hN tr _ i p y (e := pending s.2 - due (some p) + e) (by omega)).imp ?_)
  rintro (_ | r) m l
  · show pending s.2 + e ≤ m
    simp only [Option.elim] at l; omega
  · refine pending_step s.2 id (some r.2) ?_
    rw [hp]
    simp only [Option.elim] at l; omega
theorem step_of {b : ℕ} (D : Draws Γ.ρ Γ.R) (i : Party Γ.ρ) (run : ℕ) (inner : ∀ sent y, (∀ id S B, y ≠ .inr (.join id S B)) → ∀ (s : State₂ Γ) t {n},
      b + pending s.2 ≤ n → Pays (boardCost big) (D.inner i run (sent, y, s) t) n fun r m => pending r.1.2.2 ≤ m)
    (x) (hx : ∀ id S B, x ≠ .inr (.pool1 id S B)) (s : State₂ Γ) (t) {n} (le : b + 51 + pending s.2 ≤ n) :
    Pays (boardCost big) (D.step₂ i run x s t) n fun r m => pending r.1.2.2 ≤ m := by
  unfold Draws.step₂
  rcases x with x | x
  · simp only [outer, serve_map, serve_call]
    exact Pays.map (inner _ _ (by rintro _ _ _ ⟨⟩) _ _ (by omega))
  cases x <;> simp only [outer, serve_map, serve_call, serve_seq]
  case pool1 => exact absurd rfl (hx _ _ _)
  case pool7 id y =>
    exact (pays_passed (fun _ _ => rfl) (pool_pays hN i s id _ (e := b) (by omega)) t).bind fun r m l =>
      Pays.map (inner _ _ (by rintro _ _ _ ⟨⟩) _ _ (by omega))
  case pool2 | pool3 | pool4 | pool5 | pool6 =>
    exact (pays_passed (fun _ _ => rfl) (pool_pays hN i s _ _ (e := 0) (by omega)) t).imp fun _ _ l => Nat.le_of_add_right_le l
  all_goals exact Pays.map (inner _ _ (by rintro _ _ _ ⟨⟩) _ _ (by omega))
include hK in
/-- A step that joins no pool pays from its weight and from what the pools owe. -/
theorem step_pays (hb : 3 * 2 ^ 20 < big) (D : Draws Γ.ρ Γ.R) (i : Party Γ.ρ) (run : ℕ) (x) (hx : ∀ id S B, x ≠ .inr (.pool1 id S B)) (s : State₂ Γ) (t)
    {n} (le : 3 * 2 ^ 20 + 51 + pending s.2 ≤ n) : Pays (boardCost big) (D.step₂ i run x s t) n fun r m => pending r.1.2.2 ≤ m :=
  step_of hN D i run (fun sent y hy s t _ le => (inner_pays hK hN hb D i run (sent, y, s) hy t le).imp fun r m u => by
    rw [u.1]; exact u.2) x hx s t le
end Glaze.Game.Quantum.Joining
