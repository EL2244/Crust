import MoulinProg.KNoiseA
/-! Contracts: steps on groups of comparisons. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {lt eq x y w : Vec} {u : Nat → FP}
theorem mul_step {a i m : Nat} (h : i < m) : a * i + a ≤ a * m := by have := Nat.mul_le_mul_left a (show i + 1 ≤ m from h); rwa [Nat.mul_succ] at this
theorem row_dm {n k t : Nat} (h : t < n) : (n * k + t) / n = k ∧ (n * k + t) % n = t :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem stepP_congr {f g : Nat → FP} {S : SV} {a o j : Nat} (h : ∀ k, k < a + 1 → f (o + k) = S.1 k ∧ g (o + k) = S.2 k) (hj : j < a) :
    stepP (fun k => f (o + k), fun k => g (o + k)) j = stepP S j := by
  simp only [stepP]
  rw [(h _ (by omega)).2]
  split
  · rw [(h _ (by omega)).1]
  · rw [(h _ (by omega)).2]
theorem stepV_congr {f g w w' : Nat → FP} {S : SV} {a o k : Nat} (h : ∀ k, k < a + 1 → f (o + k) = S.1 k ∧ g (o + k) = S.2 k)
    (hw : ∀ j, w j = w' j) : (stepV (a + 1) (fun k => f (o + k), fun k => g (o + k)) w).1 k = (stepV (a + 1) S w').1 k ∧
      (stepV (a + 1) (fun k => f (o + k), fun k => g (o + k)) w).2 k = (stepV (a + 1) S w').2 k := by
  simp only [stepV, hw]
  split
  · rw [(h _ (by omega)).1]; exact ⟨rfl, rfl⟩
  · exact ⟨(h _ (by omega)).1, (h _ (by omega)).2⟩
section
variable {c m a : Nat} {S : Nat → SV} (hs : IsSeg lt eq c m (fun _ => a + 1) S) (hc : 24 * m ≤ c) (hc' : c < 2 ^ 20) (ha : a ≤ 22)
include hs hc hc' ha
theorem lessP_spec (hx : x.size = a * m) (hy : y.size = a * m) :
    j_lessP.Does O [m, a] [x, y, lt, eq] fun _ out => ∃ p q, IsP (out 0) (a * m) p ∧ IsP (out 1) (a * m) q ∧
      ∀ i j, i < m → j < a → (p (a * i + j), q (a * i + j)) = stepP (S i) j := by
  obtain ⟨f, g, h1, h2, h3⟩ := hs
  have s1 := h1.1
  have s2 := h2.1
  have m1 : a * m ≤ 22 * m := Nat.mul_le_mul_right _ ha
  let X : Nat → FP × FP := fun n => stepP (S (n / a)) (n % a)
  have X1 : ∀ i j, i < m → j < a → X (a * i + j) = stepP (S i) j := fun i j hi hj => by simp only [X, row_dm hj]
  generalize X = X at X1
  vc_start
  vc_for ∀ n, n < a * i → rd x n = (X n).1.val ∧ rd y n = (X n).2.val
  · intro n hn; omega
  · have l := mul_step (a := a) hi_i
    vc_call fun (x y : Vec) (hx : x.size = a) (hy : y.size = a) => stepP_spec O (IsV.slice h1 (o := 24 * i) (m := 24) (by omega))
      (IsV.slice h2 (o := 24 * i) (m := 24) (by omega)) hx hy ha
    vc
    intro n hn
    rw [Nat.mul_succ] at hn
    by_cases c : n < a * i
    · rw [rd_splice_out (.inl c), rd_splice_out (.inl c)]; exact inv n c
    · obtain ⟨j, rfl⟩ : ∃ j, n = a * i + j := ⟨n - a * i, by omega⟩
      rw [rd_splice_add (by omega) (by omega), rd_splice_add (by omega) (by omega), X1 i j hi_i (by omega),
        ← stepP_congr (fun k hk => h3 i hi_i k hk) (show j < a by omega)]
      exact h_j_stepP j (by omega)
  · vc
    exact ⟨fun n => (X n).1, fun n => (X n).2, ⟨by omega, fun n hn => (inv n hn).1⟩, ⟨by omega, fun n hn => (inv n hn).2⟩, X1⟩
theorem lessV_spec (hw : IsP w (a * m) u) :
    j_lessV.Does O [m, a] [lt, eq, w] fun _ out => IsSeg (out 0) (out 1) c m (fun _ => (a + 2) / 2)
      fun i => stepV (a + 1) (S i) fun j => u (a * i + j) := by
  obtain ⟨f, g, h1, h2, h3⟩ := hs
  have s1 := h1.1
  have s2 := h2.1
  have sw := hw.1
  have m1 : a * m ≤ 22 * m := Nat.mul_le_mul_right _ ha
  generalize hT : (fun i => stepV (a + 1) (S i) fun j => u (a * i + j)) = T
  let I := fun (i : Nat) (lt eq : Vec) => Bnd lt 16291530649 ∧ Bnd eq 16291530649 ∧
    (∀ n, 24 * i ≤ n → n < c → rd lt n = (f n).val ∧ rd eq n = (g n).val) ∧
    ∀ j, j < i → ∀ n, n < (a + 2) / 2 → rd lt (24 * j + n) = ((T j).1 n).val ∧ rd eq (24 * j + n) = ((T j).2 n).val
  have cut : ∀ i (lt eq : Vec), lt.size = c → eq.size = c → i < m → I i lt eq →
      IsP (slice lt (24 * i) 24) 24 (fun n => f (24 * i + n)) ∧ IsP (slice eq (24 * i) 24) 24 fun n => g (24 * i + n) := fun i lt eq z1 z2 hi h =>
    ⟨⟨size_slice (by omega), fun n hn => by rw [rd_slice_lt hn]; exact (h.2.2.1 _ (by omega) (by omega)).1⟩,
     ⟨size_slice (by omega), fun n hn => by rw [rd_slice_lt hn]; exact (h.2.2.1 _ (by omega) (by omega)).2⟩⟩
  have put : ∀ i (lt eq lt' eq' : Vec), lt.size = c → eq.size = c → lt'.size = 24 → eq'.size = 24 → i < m → I i lt eq →
      (Bnd lt' 16291530649 ∧ Bnd eq' 16291530649 ∧ ∀ n, n < (a + 2) / 2 → rd lt' n = ((T i).1 n).val ∧ rd eq' n = ((T i).2 n).val) →
      I (i + 1) (splice lt (24 * i) lt') (splice eq (24 * i) eq') := fun i lt eq lt' eq' z1 z2 z3 z4 hi h h' =>
    ⟨h.1.splice h'.1, h.2.1.splice h'.2.1, fun n a b => by
      rw [rd_splice_out (.inr (by omega)), rd_splice_out (.inr (by omega))]; exact h.2.2.1 n (by omega) b, fun j hj n hn => by
      by_cases z : j = i
      · subst z; rw [rd_splice_add (by omega) (by omega), rd_splice_add (by omega) (by omega)]; exact h'.2.2 n hn
      · rw [rd_splice_out (.inl (by omega)), rd_splice_out (.inl (by omega))]; exact h.2.2.2 j (by omega) n hn⟩
  have fin : ∀ lt eq : Vec, lt.size = c → eq.size = c → I m lt eq → IsSeg lt eq c m (fun _ => (a + 2) / 2) T := fun lt eq z1 z2 h =>
    isSeg_of z1 z2 h.1 h.2.1 h.2.2.2
  have ini : I 0 lt eq := ⟨IsV.bnd h1, IsV.bnd h2, fun n _ hn => ⟨IsV.get h1 hn, IsV.get h2 hn⟩, fun j hj => by omega⟩
  generalize I = I at cut put fin ini
  vc_start
  vc_for I i lt eq
  · exact ini
  · have l := mul_step (a := a) hi_i
    have z := cut i lt eq (by omega) (by omega) (by omega) inv
    vc_call stepV_spec O z.1 z.2 (IsV.slice hw (o := a * i) (m := a) (by omega)) ha
    vc
    refine put i _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) inv ⟨h_j_stepV.1, h_j_stepV.2.1, fun n hn => ?_⟩
    subst hT
    have v := stepV_congr (k := n) (w := fun j => u (a * i + j)) (fun k hk => h3 i hi_i k hk) fun _ => rfl
    dsimp only
    rw [← v.1, ← v.2]; exact h_j_stepV.2.2 n hn
  · vc; exact fin _ _ (by omega) (by omega) inv
end
end Threshold.JPf
