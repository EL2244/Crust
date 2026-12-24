import RobustTables.Witness.Controls.Audit
import RobustTables.Witness.Controls.Met

/-! # Control: a party gives an account only of values that it has sent -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (few Same Steady)
open MoulinTables.Wire.Witness.Controls (drawn)
variable {X : Firm (few 0)} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c c' : Chal}

/-- A dispute on a view with one Mask, under a challenge `c'` that the adversary names. -/
def madeUp (l : Listing (few 0)) (c' : Chal) : X.Dispute := ⟨⟨l, 0, [([], 1)]⟩, [c'], 0, 0⟩
/-- The statement that the coin of the list is `κ` and that this Mask is `D`. -/
def guess (l : Listing (few 0)) (c' : Chal) (κ : Toss) (D : Fp) : X.Aft := .row (madeUp l c') (X.R.enc κ, 0, Pi.single 0 D, 0, 0) 0
theorem guess_holds (hR : X.R.Ok ε) {l : Listing (few 0)} (hS : l.signers = {0}) (W : Desk X.R) (V : Vault (few 0)) (D : Fp)
    (hω : (G.late (.inl (.weights (madeUp l c'))) : X.Weights).2.2.1 0 ≠ 0) : let x := l.positions.getD 0 ⟨0, 0, 0⟩
    ∃ t : Prop, fixed G.rear ((guess l c' (V.coins l.coin) D).holds ∅ key W V 0) = .pure t ∧
      (t ↔ D = statistic key.2 (V.nonces x.attempt) c' + (V.kits x.kit).mask) := by
  intro x
  refine ⟨_, by simp only [guess, Aft.holds, fixed_bind, fixed_secrets, PMF.pure_bind]; exact (PMF.pure_bind _ _).trans (PMF.pure_bind _ _), ?_⟩
  have m (i : Fin 16) : Masked (⟨l, 0, [([], 1)]⟩ : View (few 0)) i ↔ i = 0 := by simp [Masked, done]
  have n (i : Fin 16) : ¬ Wire.Released (⟨l, 0, [([], 1)]⟩ : View (few 0)) i := by simp [Wire.Released, done]
  have e : terms ∅ W (values key V) (drawn G.table ⟨l, 0, [([], 1)]⟩) ⟨l, 0, [([], 1)]⟩ [c'] 0 = (X.R.enc (V.coins l.coin), 0,
      Pi.single 0 (statistic key.2 (V.nonces x.attempt) c' + (V.kits x.kit).mask), 0, 0) := by
    have k := (Sums.shares_masked (C' := ∅) ⟨W.setting [c'], values key V, 0, 0⟩ hR ⟨l, 0, [([], 1)]⟩ 0).interpolate (P := {0}) (Set.subset_univ _) (by simp)
    have v : Job.number ⟨W.setting [c'], values key V, 0, 0⟩ ⟨l, 0, [([], 1)]⟩ 0 = statistic key.2 (V.nonces x.attempt) c' + (V.kits x.kit).mask := by
      simp only [Job.number, Desk.setting, values, statistic, List.getD_cons_zero]
      push_cast; simp only [mul_sum, mul_left_comm]; rfl
    rw [sum_singleton, v] at k
    simp only [terms, gathered, trail, upTo, List.length_singleton, List.range'_one, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.sum_cons, List.sum_nil, add_zero, spread, Label.gather, m, n, hS]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)))
    · simp [term, Points.weight, Points.fill, Points.phi, values]
    · ext; simp [done]
    · by_cases z : i = 0
      · subst z; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, term, Fin.val_zero, k, hR.back]; simp
      · simp [z]
    · ext i; by_cases z : i = 0 <;> simp [done, sent, z]
    · ext; simp
  simp only [rowSum, madeUp, e, hS, erase_singleton, sum_empty, add_zero, dot, Firm.below, Prod.ext_iff]
  simp [Pi.single_apply, ← Pi.single_sub, apply_ite X.R.up]
  refine (or_iff_right hω).trans ?_
  rw [← map_add, ← map_sub, map_eq_zero_iff _ (LeftInverse.injective hR.back), sub_eq_zero]; exact eq_comm

/-- A list on attempt 0 and kit 0, and then an account of the statement that the Mask under `c'` is the reported number plus `δ`. -/
def testGuess (msg : Bytes) (c' : Chal) (δ : Fp) : X.Player Prop := do
  let y ← serveOn 0 (auditedList msg) 1
  let t ← late (.judge 0 (guess (auditedList msg) c' y.1.toss (reported y.1 0 + δ)))
  pure t
/-- **Played with accounts of values that were not sent.** One holder signs alone, and the message has the challenge `c`. The weight of the first Mask in a
made-up dispute is not zero. Then one account tests a guess `δ` of `T(c') - T(c)`, a value modulo `P` that reads the nonce and the key, for a `c'` that the adversary
names. In the game, on one move from any state, an honest party is not cleared on a statement that it has not made. -/
theorem told_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c)
    (hω : (G.late (.inl (.weights (madeUp (auditedList msg) c'))) : X.Weights).2.2.1 0 ≠ 0) (δ : Fp) :
    (∀ y ∈ (fixed G.all (runBy { told := False } ∅ ∅ 1 key (do stockUp 0 (fun _ => ∅) 1; testGuess msg c' δ) ({}, {}, {}))).support,
      y.1 ↔ δ = statistic key.2 (y.2.2.2.nonces 0) c' - statistic key.2 (y.2.2.2.nonces 0) c) ∧
    ∀ (W : X.Held) V z, z ∉ W.told 0 → ∀ y ∈ (fixed G.rear (step ∅ ∅ 1 key (.judge 0 z) (W, V))).support, ¬ y.1 := by
  refine ⟨ends_then (P := fun (z : Prop) s => z ↔ δ = statistic key.2 (s.2.2.nonces 0) c' - statistic key.2 (s.2.2.nonces 0) c)
    (stockUp_ends (K := fun _ => ∅) ok three (notMem_empty 0) hk (by simp) (le_refl 1)) fun _ F W V h => ?_, fun W V z hz y hy => ?_⟩
  · replace h : Stocked key 0 (fun _ => ∅) 1 1 F W := h
    refine ends_then (on_serve (l := auditedList msg) ok.ok.profile ok.ok.rings rfl hc h.keyed rfl (by simp [auditedList])
      (by simp [Allows, makers, three.crew]) (by simp [auditedList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
    obtain ⟨D, hv⟩ := s.view
    have same : Same V V₁ := s.same
    have toss : y.1.toss = V₁.coins (auditedList msg).coin := by rw [hv, same.2.2]; rfl
    have num : reported y.1 0 = statistic key.2 (V₁.nonces 0) c + (V₁.kits 0).mask := by
      rw [s.true 0 one_pos, hv, same.1, same.2.1]
      simp only [Job.number, jobOn, Desk.setting, values, statistic, List.replicate_one, List.getD_cons_zero]
      push_cast; simp only [mul_sum, mul_left_comm]; rfl
    obtain ⟨t, e, ht⟩ := guess_holds (key := key) ok.ok.rings (l := auditedList msg) rfl W₁.desk V₁ (reported y.1 0 + δ) hω
    refine late_gives trivial (by simp only [stepBy, fixed_map, toss, e, PMF.pure_map]; rfl) (ends_pure ((and_iff_left False.elim).trans (ht.trans ?_)))
    rw [num]
    simp only [auditedList, List.getD_cons_zero]
    exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
  · simp only [step, fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨t, -, rfl⟩ := hy
    exact fun a => a.2.elim (notMem_empty _) hz
/-- The premise on the weight can be met beside each hash. -/
theorem told_met (X : Firm (few 0)) (H : Bytes → Out) : ∃ G : Fix X, G.H = H ∧ ∀ d, (G.late (.inl (.weights d)) : X.Weights).2.2.1 0 ≠ 0 :=
  let ⟨G, e⟩ := fix_with X H
  ⟨{ G with late := fun | .inl (.weights _) => (1 : X.Weights) | z => G.late z }, e, fun _ => one_ne_zero⟩

end RobustTables.Witness.Controls
