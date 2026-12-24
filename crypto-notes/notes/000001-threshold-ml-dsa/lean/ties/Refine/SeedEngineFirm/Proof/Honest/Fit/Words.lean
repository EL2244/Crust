import Refine.SeedEngineFirm.Proof.Honest.Fit.Seeds
/-! # Words fit, and cancel on the slots of their ask -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Fit
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open seed_engine.firm.words (Ask)
open Common (Bytes)
variable {t : keys.Terms} {setup : Bytes} {seed : ℕ → Bytes} {A l : ℕ} {k : ℕ → keys.Keys} {R : Type} [CommRing R] {ring : program.Ring}

/-- The polynomial z_U r_U of a set, from the coefficients r, for b slots from a on. -/
def wordPoly (V : View t ring R) (P a b U : ℕ) (r : ℕ → R) : R[X] := ∑ d ∈ range #(members P), if b + #(members (U &&& P)) + d < #(members P) then
  ((∏ s ∈ Ico a (a + b), (X - C (V.ρ (slotAt t s)))) * ∏ u ∈ members (U &&& P), (X - C (V.x u))) * X ^ d * C (r d) else 0
variable (V : View t ring R) (P a b U : ℕ) (r : ℕ → R)
theorem wordPoly_eval (z : R) : (wordPoly V P a b U r).eval z = ∑ d ∈ range #(members P), if b + #(members (U &&& P)) + d < #(members P) then
    ((∏ s ∈ Ico a (a + b), (z - V.ρ (slotAt t s))) * ∏ u ∈ members (U &&& P), (z - V.x u)) * z ^ d * r d else 0 := by
  rw [wordPoly, eval_finsetSum]
  exact sum_congr rfl fun d _ => by split <;> simp only [eval_prod, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_zero]
theorem wordPoly_degree : (wordPoly V P a b U r).natDegree ≤ #(members P) - 1 := natDegree_sum_le_of_forall_le _ _ fun d _ => by
  have deg (s : Finset ℕ) (c : ℕ → R) : (∏ u ∈ s, (X - C (c u))).natDegree ≤ #s :=
    (natDegree_prod_le _ _).trans (by rw [card_eq_sum_ones]; exact sum_le_sum fun u _ => natDegree_X_sub_C_le _)
  split
  · refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := natDegree_mul_le.trans (Nat.add_le_add (deg (Ico a (a + b)) fun s => V.ρ (slotAt t s)) (deg (members (U &&& P)) V.x))
    have h2 := natDegree_X_pow_le (R := R) d
    rw [Nat.card_Ico] at h1
    omega
  · simp
theorem wordPoly_slot {s : ℕ} (h1 : a ≤ s) (h2 : s < a + b) : (wordPoly V P a b U r).eval (V.ρ (slotAt t s)) = 0 := by
  rw [wordPoly_eval]
  exact sum_eq_zero fun d _ => by rw [prod_eq_zero (mem_Ico.2 ⟨h1, h2⟩) (sub_self _)]; simp
theorem wordPoly_mem {j : ℕ} (h : j ∈ members (U &&& P)) : (wordPoly V P a b U r).eval (V.x j) = 0 := by
  rw [wordPoly_eval]
  exact sum_eq_zero fun d _ => by rw [prod_eq_zero h (sub_self _)]; simp

/-- Coefficient d of the set U with the seed s, in lane c of ask i. -/
def wordRow (aes : Cipher) (t : keys.Terms) (setup label : Bytes) (P : ℕ) (asks : List Ask) (i U : ℕ) (s : Bytes) (d : ℕ) : Vec :=
  rowOf (degreeOf t) (askRing asks[i]!) asks[i]!.count.val true fun u =>
    unitAt aes t.long (Mldsa.read (prf s "seed-engine/firm-word" (setup ++ le 4 U ++ label)) 0 64) (classNo asks[i]!.«class»)
      (wordUnit (degreeOf t) asks #(members P) #(members (U &&& P)) i d + u)
theorem word_lane {aes label P} {asks : List Ask} {i c : ℕ} (V : View t (askRing asks[i]!) R) (O : OneSetup t setup seed A k) (hl : l ∈ members A)
    (hc : c < asks[i]!.count.val) (j : ℕ) : (V.val (wordOf aes (k l) label P asks i j)).getD c 0 =
      (spread t V.x (V.x j) fun U => (wordPoly V P asks[i]!.slots.1.val (askSpan asks[i]!) U fun d =>
        (V.val (wordRow aes t setup label P asks i U (seed U) d)).getD c 0).eval (V.x j)).eval (V.x l) := by
  obtain ⟨-, e1, e2, e3, -⟩ := O.2 l hl
  rw [← held_point O hl fun U s => (wordPoly V P asks[i]!.slots.1.val (askSpan asks[i]!) U fun d =>
    (V.val (wordRow aes t setup label P asks i U s d)).getD c 0).eval (V.x j)]
  simp only [wordOf]
  rw [V.lane hc, sum_filter, sum_product]
  simp only [wordPoly_eval, mul_sum, e1, e2, e3, streamKey, meetsAt, wordRow, wordWeight, V.mul, V.prod,
    V.sub, V.inv, V.pow, phi, View.x, mul_ite, mul_zero, mul_assoc]

theorem wordsCancel : WordsCancel := fun aes t setup seed A k label P asks h O ok i hi => by
  have big := (ok.2.2 _ (at_mem hi)).1
  have few := (ok.2.2 _ (at_mem hi)).2
  have hr : Viewed (askRing asks[i]!) ∧ askRing asks[i]! ≠ .Large ∧ askRing asks[i]! ≠ .Large6 := by
    unfold askRing
    cases c : asks[i]!.«class»
    case Large => exact absurd c big
    case Wide => exact ⟨⟨⟨nofun, nofun⟩, fun n e => by rcases e with e | e <;> cases e; decide⟩, nofun, nofun⟩
    all_goals exact ⟨⟨⟨nofun, nofun⟩, nofun⟩, nofun, nofun⟩
  obtain ⟨R, _, ⟨V⟩⟩ := exists_view h hr.1
  refine ⟨fun j _ => (V.lie' ..).2 fun c hc => ⟨_, spread_degree _, fun l hl => (word_lane V O hl hc j).symm⟩, fun sub s h1 h2 => ?_⟩
  rw [V.comb, V.zero]
  refine congrArg _ ((List.map_congr_left (g := fun _ => 0) fun c hc => ?_).trans (by simp))
  have hc := List.mem_range.1 hc
  let G := ∑ U ∈ allSets t, wordPoly V P asks[i]!.slots.1.val (askSpan asks[i]!) U fun d =>
    (V.val (wordRow aes t setup label P asks i U (seed U) d)).getD c 0
  have deg : G.natDegree < #(members P) :=
    (natDegree_sum_le_of_forall_le _ _ fun _ _ => wordPoly_degree ..).trans_lt (by omega)
  have ap := V.apart.mono (members_range ok.1)
  calc _ = lagr V.x (members P) (V.ρ (slotAt t s)) fun j => G.eval (V.x j) := sum_congr rfl fun j hj => ?_
    _ = G.eval (V.ρ (slotAt t s)) := lagr_eval ap deg (fun _ _ => rfl) _
    _ = 0 := by rw [eval_finsetSum]; exact sum_eq_zero fun U _ => wordPoly_slot _ _ _ _ _ _ h1 h2
  rw [V.weights hr.2.1 hr.2.2, word_lane V O (sub hj) hc j, spread_eval]
  refine congrArg _ ((sum_congr rfl fun U hU => ?_).trans (eval_finsetSum ..).symm)
  by_cases m : j ∈ members U
  · rw [wordPoly_mem _ _ _ _ _ _ (by rw [members_and]; exact mem_inter.2 ⟨m, hj⟩), mul_zero]
  · rw [phi, SeedEngine.Interp.prod_self _ _ _ fun u hu => V.apart j (members_range ok.1 hj) u
      (members_range (mem_range.1 (mem_filter.1 hU).1) hu) fun e => m (e ▸ hu), one_mul]

end Refine.SeedEngineFirm.Honest.Fit
