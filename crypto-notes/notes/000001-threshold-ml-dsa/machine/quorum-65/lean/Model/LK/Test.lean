import Model.LK.Defs
import Model.LK.TestA
/-! The two sums are 1 exactly if the key passes its test. -/
namespace LK
open Lean.Grind MM Fields E2E LK.Tst
open Sig (NP sumTo iv sum127 sumTo_congr sumTo_nonneg mul_self_nonneg')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

theorem bits_sum (p : Nat → Prop) [DecidablePred p] {n : Nat} (hn : n ≤ 100) (c : FP) (hc : ((n : Int) : FP) = c + 1) :
    sumTo n (fun i => (iv (p i) : FP)) - c = 1 ↔ ∀ i, i < n → p i := by
  have e : sumTo n (fun i => (iv (p i) : FP)) = ((sumTo n (fun i => (iv (p i) : Int)) : Int) : FP) := by
    rw [(Sig.NP.isHom_intCast (S := FP)).map_sumTo]
    exact sumTo_congr fun i _ => (Sig.Circ.intCast_iv _).symm
  obtain ⟨a, b, d⟩ := count p n
  rw [e, ← d]
  generalize sumTo n (fun i => (iv (p i) : Int)) = S at a b
  constructor
  · intro h
    have h' : (S : FP) = ((n : Int) : FP) := by rw [hc, ← h]; grind
    have := (Sig.ZP.intCast_eq_iff (p := P) S n).1 h'
    have q : ((P : Nat) : Int) = 16291530649 := rfl
    rw [q] at this
    omega
  · intro h
    rw [h, hc]; grind

def Bit (s : Nat → Int) (n : Nat) : Prop := testVal s n % 16291530649 ≤ testCap n
theorem testSum_all (s : Nat → Int) : (testSum s 0 = 1 ∧ testSum s 1 = 1) ↔ ∀ n, n < 73 → Bit s n := by
  have a := bits_sum (fun n => testVal s n % 16291530649 ≤ testCap n) (n := 37) (by omega) 36 (by decide +kernel)
  have b := bits_sum (fun n => testVal s (37 + n) % 16291530649 ≤ testCap (37 + n)) (n := 36) (by omega) 35 (by decide +kernel)
  unfold testSum
  rw [if_pos rfl, if_neg (by decide), a, b]
  refine ⟨fun h n hn => ?_, fun h => ⟨fun n hn => h n (by omega), fun n hn => h _ (by omega)⟩⟩
  by_cases c : n < 37
  · exact h.1 n c
  · have := h.2 (n - 37) (by omega)
    rwa [show 37 + (n - 37) = n by omega] at this

def wG (i : Nat) : Int := if i < 5 then 2 else 9
theorem gam_eq (s : Nat → Int) : rowL.Gam s = acs 11 wG (polys s) := by
  have w : ∀ i, i < 11 → (((rowL.part (256 * i)).G / 2 : Nat) : Int) = wG i := by decide
  exact sumTo_congr (n := 11) fun i hi => congrArg (fun x => NP.C x * (polys s i * (polys s i).conj)) (w i hi)
theorem gam1_eq (s : Nat → Int) : rowL.Gam1 s = acs 5 (fun _ => 1) (polys s) :=
  sumTo_congr (n := 5) fun i _ => (Semiring.one_mul (polys s i * (polys s i).conj)).symm
theorem pairSq_eq (s : Nat → Int) (m : Nat) : pairSq s m = (rowL.Gam s).coeff m * (rowL.Gam s).coeff m +
    if m < 64 then (rowL.Gam s).coeff (128 - m) * (rowL.Gam s).coeff (128 - m) else 0 := by
  have sq : ∀ x : Int, x ^ 2 = x * x := fun x => by grind
  unfold pairSq; rw [sq, sq]
theorem pairSq_nonneg (s : Nat → Int) (m : Nat) : 0 ≤ pairSq s m := by
  rw [pairSq_eq]
  have := mul_self_nonneg' ((rowL.Gam s).coeff m); have := mul_self_nonneg' ((rowL.Gam s).coeff (128 - m))
  split <;> omega
theorem pairSq_le (s : Nat → Int) {m : Nat} (hm : m ≤ 128) : pairSq s m ≤ (rowL.Gam s).coeff 0 * (rowL.Gam s).coeff 0 := by
  have h := acs_pair' 11 wG (fun i _ => by unfold wG; split <;> omega) (polys s) hm
  rw [← gam_eq] at h
  rw [pairSq_eq]
  have := mul_self_nonneg' ((rowL.Gam s).coeff (128 - m))
  split <;> omega
theorem total_eq (s : Nat → Int) : sum127 (rowL.Gam s) (rowL.Gam s) = sumTo 64 fun j => pairSq s (j + 1) :=
  (fold127 fun m => (rowL.Gam s).coeff m * (rowL.Gam s).coeff m).trans (sumTo_congr fun j _ => (pairSq_eq s (j + 1)).symm)

theorem tv0 (s : Nat → Int) : testVal s 0 = (rowL.Gam s).coeff 0 := if_pos rfl
theorem tv1 (s : Nat → Int) {n : Nat} (h0 : 1 ≤ n) (h : n ≤ 64) : testVal s n = pairSq s n ∧ testCap n = 1045557020 := by
  unfold testVal testCap
  rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]; exact ⟨rfl, rfl⟩
theorem tv2 (s : Nat → Int) {g : Nat} (h : g < 5) : testVal s (65 + g) =
    sumTo (if g = 4 then 4 else 15) (fun j => pairSq s (15 * g + j + 1)) ∧ testCap (65 + g) = 1045557020 := by
  unfold testVal testCap
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (show ¬ 65 + g = 0 by omega), if_pos (show 65 + g ≤ 70 by omega)]
  refine ⟨?_, rfl⟩
  rw [show (if 65 + g = 69 then 4 else 15) = (if g = 4 then 4 else 15) by split <;> split <;> omega]
  exact sumTo_congr fun j _ => congrArg _ (by omega)
theorem tv3 (s : Nat → Int) : testVal s 70 = sumTo 64 (fun j => pairSq s (j + 1)) ∧ testVal s 71 = (rowL.Gam1 s).coeff 0 ∧
    testVal s 72 = sum127 (rowL.Gam1 s) (rowL.Gam1 s) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold testVal
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem keyTest_iff (s : Nat → Int) : rowL.KeyTest s ↔ (rowL.Gam s).coeff 0 ≤ 114679 ∧
    sum127 (rowL.Gam s) (rowL.Gam s) ≤ 1045557020 ∧ (rowL.Gam1 s).coeff 0 ≤ 9204 ∧ sum127 (rowL.Gam1 s) (rowL.Gam1 s) ≤ 11500000 :=
  Iff.rfl

attribute [local irreducible] pairSq testVal Lighter.Row.Gam Lighter.Row.Gam1 in
theorem testSum_iff {s : Nat → Int} (hs : ∀ n, n < 2816 → -4 ≤ s n ∧ s n ≤ 4) :
    (testSum s 0 = 1 ∧ testSum s 1 = 1) ↔ rowL.KeyTest s := by
  have sh : ∀ i, i < 11 → ∀ j, j < 256 → -4 ≤ (polys s i).coeff j ∧ (polys s i).coeff j ≤ 4 := fun i hi j hj => by
    rw [polys, NP.coeff_ofCoeffs _ hj]; exact hs _ (by omega)
  have g0 := acs_zero_le (n := 11) (by omega) wG (fun i _ => by unfold wG; split <;> omega) (polys s) sh
  have g1 := acs_zero_le (n := 5) (by omega) (fun _ => 1) (fun i _ => by omega) (polys s) fun i hi => sh i (by omega)
  have y1 := acs_127 5 (fun _ => 1) (fun i _ => by omega) (polys s)
  rw [← gam_eq] at g0
  rw [← gam1_eq] at g1 y1
  have y0 : 0 ≤ sum127 (rowL.Gam1 s) (rowL.Gam1 s) := Sig.sumSq_nonneg _ _
  have nn : ∀ n (a : Nat → Nat), 0 ≤ sumTo n fun j => pairSq s (a j) := fun n a => sumTo_nonneg fun _ _ => pairSq_nonneg s _
  obtain ⟨t70, t71, t72⟩ := tv3 s
  have c0 : testCap 0 = 114679 := rfl
  have c70 : testCap 70 = 1045557020 := rfl
  have c71 : testCap 71 = 9204 := rfl
  have c72 : testCap 72 = 11500000 := rfl
  rw [testSum_all, keyTest_iff, total_eq]
  constructor
  · intro h
    have b0 := h 0 (by omega); have b70 := h 70 (by omega); have b71 := h 71 (by omega); have b72 := h 72 (by omega)
    unfold Bit at b0 b70 b71 b72
    rw [tv0, c0] at b0; rw [t70, c70] at b70; rw [t71, c71] at b71; rw [t72, c72] at b72
    have a0 : (rowL.Gam s).coeff 0 ≤ 114679 := by omega
    have sq0 := Int.mul_le_mul a0 a0 g0.1 (by omega)
    have one : ∀ m, 1 ≤ m → m ≤ 64 → pairSq s m ≤ 1045557020 := fun m h1 h2 => by
      have b := h m (by omega)
      unfold Bit at b
      rw [(tv1 s h1 h2).1, (tv1 s h1 h2).2] at b
      have := pairSq_le s (m := m) (by omega); have := pairSq_nonneg s m
      omega
    have grp : ∀ g, g < 5 → sumTo (if g = 4 then 4 else 15) (fun j => pairSq s (15 * g + j + 1)) ≤ 1045557020 := fun g hg => by
      have b := h (65 + g) (by omega)
      unfold Bit at b
      rw [(tv2 s hg).1, (tv2 s hg).2] at b
      have n0 := nn (if g = 4 then 4 else 15) fun j => 15 * g + j + 1
      have n1 := (Sig.sumTo_abs_le (n := if g = 4 then 4 else 15) (f := fun j => pairSq s (15 * g + j + 1)) (b := 1045557020)
        fun j hj => ⟨by have := pairSq_nonneg s (15 * g + j + 1); omega, one _ (by omega) (by split at hj <;> omega)⟩).2
      have n2 : (if g = 4 then 4 else 15) ≤ 15 := by split <;> omega
      generalize (if g = 4 then 4 else 15) = k at b n0 n1 n2 ⊢
      omega
    have sp := split64 fun j => pairSq s (j + 1)
    have q0 : sumTo 15 (fun j => pairSq s (0 + j + 1)) ≤ 1045557020 := grp 0 (by omega)
    have q1 : sumTo 15 (fun j => pairSq s (15 + j + 1)) ≤ 1045557020 := grp 1 (by omega)
    have q2 : sumTo 15 (fun j => pairSq s (30 + j + 1)) ≤ 1045557020 := grp 2 (by omega)
    have q3 : sumTo 15 (fun j => pairSq s (45 + j + 1)) ≤ 1045557020 := grp 3 (by omega)
    have q4 : sumTo 4 (fun j => pairSq s (60 + j + 1)) ≤ 1045557020 := grp 4 (by omega)
    have n64 := nn 64 fun j => j + 1
    have a1 : (rowL.Gam1 s).coeff 0 ≤ 9204 := by omega
    have sq1 := Int.mul_le_mul a1 a1 g1.1 (by omega)
    exact ⟨a0, by omega, a1, by omega⟩
  · rintro ⟨a0, a1, a2, a3⟩ n hn
    have n64 := nn 64 fun j => j + 1
    unfold Bit
    by_cases e0 : n = 0
    · subst e0; rw [tv0, c0]; omega
    by_cases e1 : n ≤ 64
    · rw [(tv1 s (by omega) e1).1, (tv1 s (by omega) e1).2]
      have := one_le (n := 64) (a := n - 1) (f := fun j => pairSq s (j + 1)) (fun _ _ => pairSq_nonneg s _) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      have := pairSq_nonneg s n
      omega
    by_cases e2 : n < 70
    · obtain ⟨g, rfl⟩ : ∃ g, n = 65 + g := ⟨n - 65, by omega⟩
      rw [(tv2 s (by omega)).1, (tv2 s (by omega)).2]
      have n0 := nn (if g = 4 then 4 else 15) fun j => 15 * g + j + 1
      have n1 := part_le (n := 64) (a := 15 * g) (b := if g = 4 then 4 else 15) (f := fun j => pairSq s (j + 1))
        (fun _ _ => pairSq_nonneg s _) (by split <;> omega)
      omega
    have : n = 70 ∨ n = 71 ∨ n = 72 := by omega
    rcases this with rfl | rfl | rfl
    · rw [t70, c70]; omega
    · rw [t71, c71]; omega
    · rw [t72, c72]; omega
end LK
