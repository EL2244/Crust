import Proof.Math.DsaWindows
import Proof.Math.DsaHints
/-! # One attempt of Algorithm 7, in terms of the values that the code computes -/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa
variable [π : Perm]

def Valid (P : Params) : Prop := P = mldsa44 ∨ P = mldsa65 ∨ P = mldsa87

/-- The hints for the low part l, the high part h and e = c·t₀. -/
def hints (γ2 : Nat) (l h e : Poly) : Poly := poly fun k =>
  let x := l.at k + e.at k
  if x > γ2 ∨ x < -γ2 ∨ (x = -γ2 ∧ h.at k ≠ 0) then 1 else 0

variable {π}

theorem normGe_range (n b : Nat) (f : Nat → Poly) :
    normGe ((List.range n).map f) b = true ↔ ∃ i < n, ∃ k < 256, b ≤ (modPM ((f i).at k) q).natAbs := by
  simp [normGe, toList_eq]

theorem as_range {α : Type} [Zero α] {l : List α} {n : Nat} (h : l.length = n) : l = (List.range n).map (l.getD · 0) :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by simp [h1]

theorem each2_range (g : Int → Int → Int) (n : Nat) (u v : Nat → Poly) :
    each2 g ((List.range n).map u) ((List.range n).map v) = (List.range n).map fun i => Poly.map2 g (u i) (v i) := by
  simp [each2, List.zipWith_map]

theorem each_range (g : Int → Int) (n : Nat) (u : Nat → Poly) :
    each g ((List.range n).map u) = (List.range n).map fun i => (u i).map g := by simp [each]

variable [π]

/-- What an attempt works on: the key, the masks y, w = A·y and the challenge as offsets. -/
structure Attempt (P : Params) (s : SecretKey) (A : List (List Poly)) (μ ρ : List Byte) (κ : Nat) where
  (s1 s2 t0 y w : Nat → Poly)
  os : List Nat
  valid : Valid P
  hs1 : s.s1 = (List.range P.l).map s1
  hs2 : s.s2 = (List.range P.k).map s2
  ht0 : s.t0 = (List.range P.k).map t0
  small1 : ∀ j < P.l, Below (P.η + 1) (s1 j)
  small2 : ∀ i < P.k, Below (P.η + 1) (s2 i)
  small0 : ∀ i < P.k, Below 4097 (t0 i)
  hy : expandMask P ρ κ = (List.range P.l).map y
  smally : ∀ j < P.l, Below (P.γ1 + 1) (y j)
  hw : (matrixVectorNTT A ((expandMask P ρ κ).map ntt)).map nttInv = (List.range P.k).map w
  ball : sampleInBall P (H (μ ++ w1Encode P ((List.range P.k).map fun i => (w i).map (highBits P.γ2))) (P.lam / 4)) = some (ofOffsets os)
  count : os.length = P.τ
  range : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512

namespace Attempt
variable {P s A μ ρ κ} (a : Attempt P s A μ ρ κ)

def high (i : Nat) : Poly := (a.w i).map (highBits P.γ2)
def tilde : List Byte := H (μ ++ w1Encode P ((List.range P.k).map a.high)) (P.lam / 4)
def low (i : Nat) : Poly := Poly.map2 (· - ·) ((a.w i).map (lowBits P.γ2)) (windowSum a.os (a.s2 i))
def z (j : Nat) : Poly := Poly.map2 (· + ·) (a.y j) (windowSum a.os (a.s1 j))
def e (i : Nat) : Poly := windowSum a.os (a.t0 i)
def h (i : Nat) : Poly := hints P.γ2 (a.low i) (a.high i) (a.e i)

def First : Prop := (∀ i < P.k, Below (P.γ2 - P.β) (a.low i)) ∧ ∀ j < P.l, Below (P.γ1 - P.β) (a.z j)
def Second : Prop := (∀ i < P.k, Below P.γ2 (a.e i)) ∧ ones ((List.range P.k).map a.h) ≤ P.ω

/-- ⟨⟨c f⟩⟩ -/
def times (f : Poly) : Poly := nttInv (multiplyNTT (ntt (ofOffsets a.os)) (ntt f))

variable {π}

include a in
theorem facts : Gamma P.γ2 ∧ P.β ≤ 1000 ∧ P.γ1 ≤ 2 ^ 19 ∧ P.τ ≤ 60 := by
  rcases a.valid with rfl | rfl | rfl <;> refine ⟨?_, by decide, by decide, by decide⟩
  · exact .inl (by decide)
  · exact .inr (by decide)
  · exact .inr (by decide)

theorem z_eq {j k : Nat} (hj : j < P.l) (hk : k < 256) :
    modPM ((Poly.map2 (· + ·) (a.y j) (a.times (a.s1 j))).at k) q = (a.z j).at k := by
  have p := product_windows a.range (a.s1 j) hk
  have b := windowSum_le (a.small1 j hj) hk _ a.range
  have y := a.smally j hj k hk
  have f := a.facts
  rw [a.count, ← Params.β] at b
  rw [z, at_map2 _ _ _ hk, at_map2 _ _ _ hk]
  exact modPM_of_small (by rw [Int.add_emod, times, p, ← Int.add_emod]) (by omega) (by omega)

theorem e_le {i k : Nat} (hi : i < P.k) (hk : k < 256) : ((a.e i).at k).natAbs ≤ P.τ * 4096 :=
  a.count ▸ windowSum_le (a.small0 i hi) hk _ a.range

theorem e_eq {i k : Nat} (hi : i < P.k) (hk : k < 256) : modPM ((a.times (a.t0 i)).at k) q = (a.e i).at k := by
  have b := a.e_le hi hk
  have f := a.facts
  exact modPM_of_small (product_windows a.range _ hk) (by omega) (by omega)

theorem low_facts {i k : Nat} (hi : i < P.k) (hk : k < 256) :
    let r := (Poly.map2 (· - ·) (a.w i) (a.times (a.s2 i))).at k
    (P.γ2 - P.β ≤ (modPM (lowBits P.γ2 r) q).natAbs ↔ P.γ2 - P.β ≤ ((a.low i).at k).natAbs) ∧
      (((a.low i).at k).natAbs < P.γ2 - P.β → decompose P.γ2 r = ((a.high i).at k, (a.low i).at k)) := by
  have b := windowSum_le (a.small2 i hi) hk _ a.range
  rw [a.count, ← Params.β] at b
  simp only [low, high, at_map2 _ _ _ hk, at_map _ _ hk]
  exact low_check a.facts.1 a.facts.2.1 b (by rw [Int.sub_emod, times, product_windows a.range _ hk, ← Int.sub_emod])

open Classical in
/-- The outcome of the checks and the signature. -/
theorem result : attempt P s A μ ρ κ = some (if a.First ∧ a.Second then
    some (sigEncode P a.tilde ((List.range P.l).map a.z) ((List.range P.k).map a.h)) else none) := by
  have t (n : Nat) (f : Nat → Poly) : (scalarVectorNTT (ntt (ofOffsets a.os)) (((List.range n).map f).map ntt)).map nttInv =
      (List.range n).map fun i => a.times (f i) := by simp [scalarVectorNTT, times]
  have first : (normGe ((List.range P.l).map fun j => Poly.map2 (· + ·) (a.y j) (a.times (a.s1 j))) (P.γ1 - P.β) ||
      normGe ((List.range P.k).map fun i => (Poly.map2 (· - ·) (a.w i) (a.times (a.s2 i))).map (lowBits P.γ2)) (P.γ2 - P.β)) = true ↔
      ¬ a.First := by
    rw [Bool.or_eq_true, normGe_range, normGe_range, First, not_and_or, or_comm]
    simp only [Below, not_forall, Nat.not_lt, exists_prop]
    refine or_congr (exists_congr fun i => and_congr_right fun hi => exists_congr fun k => and_congr_right fun hk => ?_)
      (exists_congr fun j => and_congr_right fun hj => exists_congr fun k => and_congr_right fun hk => ?_)
    · rw [at_map _ _ hk]; exact (a.low_facts hi hk).1
    · rw [a.z_eq hj hk]
  have big : normGe ((List.range P.k).map fun i => a.times (a.t0 i)) P.γ2 = true ↔ ¬ ∀ i < P.k, Below P.γ2 (a.e i) := by
    rw [normGe_range]
    simp only [Below, not_forall, Nat.not_lt, exists_prop]
    exact exists_congr fun i => and_congr_right fun hi => exists_congr fun k => and_congr_right fun hk => by rw [a.e_eq hi hk]
  simp only [attempt, a.hw, each_range, a.ball, Option.bind_eq_bind, Option.bind_some, a.hs1, a.hs2, a.ht0, t, each2_range]
  rw [a.hy, each2_range]
  by_cases c1 : a.First
  · rw [ite_eq_right (mt first.1 (not_not.2 c1))]
    by_cases c2 : ∀ i < P.k, Below P.γ2 (a.e i)
    · have hh : ((List.range P.k).map fun i => Poly.map2 (makeHint P.γ2) ((a.times (a.t0 i)).map (- ·))
          (Poly.map2 (· + ·) (Poly.map2 (· - ·) (a.w i) (a.times (a.s2 i))) (a.times (a.t0 i)))) = (List.range P.k).map a.h :=
        List.map_congr_left fun i hi => poly_ext fun k hk => by
          have hi := List.mem_range.1 hi
          have l := c1.1 i hi k hk
          rw [at_map2 _ _ _ hk, at_map _ _ hk, at_map2 (· + ·) _ _ hk, h, hints, at_poly _ hk]
          exact hint_form a.facts.1 ((a.low_facts hi hk).2 l) (by omega) (c2 i hi k hk) (product_windows a.range _ hk)
      have zz : ((List.range P.l).map fun j => (Poly.map2 (· + ·) (a.y j) (a.times (a.s1 j))).map (modPM · q)) =
          (List.range P.l).map a.z := List.map_congr_left fun j hj => poly_ext fun k hk => by
        rw [at_map _ _ hk, a.z_eq (List.mem_range.1 hj) hk]
      rw [hh, each_range, zz, Bool.eq_false_iff.2 (mt big.1 (not_not.2 c2))]
      by_cases c3 : ones ((List.range P.k).map a.h) ≤ P.ω
      · rw [ite_eq_right (by simpa using c3), ite_eq_left ⟨c1, c2, c3⟩]; rfl
      · rw [ite_eq_left (by simpa using c3), ite_eq_right fun x => c3 x.2.2]; rfl
    · rw [big.2 c2, Bool.true_or, ite_eq_left rfl, ite_eq_right fun x => c2 x.2.1]; rfl
  · rw [ite_eq_left (first.2 c1), ite_eq_right fun x => c1 x.1]; rfl

end Attempt

variable {π}

/-- The loop gives the signature of the first attempt that is accepted. -/
theorem signLoop_eq {P : Params} {s A μ ρ σ} (n : Nat) : ∀ κ : Nat, (∀ m < n, attempt P s A μ ρ (κ + m * P.l) = some none) →
    attempt P s A μ ρ (κ + n * P.l) = some (some σ) → signLoop P s A μ ρ κ = some σ := by
  induction n with
  | zero => intro κ _ h; rw [Nat.zero_mul, Nat.add_zero] at h; rw [signLoop, h]; rfl
  | succ n ih =>
    intro κ r h
    have r0 := r 0 (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at r0
    rw [signLoop, r0]
    exact ih _ (fun m hm => by rw [← r (m + 1) (by omega), Nat.succ_mul, Nat.add_assoc, Nat.add_comm P.l])
      (by rw [← h, Nat.succ_mul, Nat.add_assoc, Nat.add_comm P.l])

end PQ.Math.Dsa
