import Refine.Glaze.Proof.KeyCheck.Tests
/-! # Gamma -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (adjoint wideOf get_fin ofFn_get sq_range fits128 wide_val wide_ext mass)
open Mldsa.Verifier (slice_read)

variable {X : List R} {D : ℤ} {l k : ℕ}
/-- The rest has l + k polynomials, and its values over D are at most 2^12 in size. -/
structure Short (X : List R) (D : ℤ) (n : ℕ) : Prop where
  length : X.length = n ∧ n ≤ 15
  scale : 1 ≤ D ∧ D < 2 ^ 20
  size : ∀ x ∈ X, ∀ v ∈ x, |v| ≤ 2 ^ 12 * D
theorem Short.get {n} (h : Short X D n) {j : ℕ} (hj : j < n) (i : ℕ) (hi : i < 256) : |(X[j]!)[i]!| ≤ 2 ^ 12 * D := by
  rw [getElem!_pos X j (h.length.1 ▸ hj), getElem!_pos _ i hi]
  exact h.size _ (List.getElem_mem _) _ (Vector.getElem_mem _)
theorem Short.term {n} (h : Short X D n) {j : ℕ} (hj : j < n) (i : ℕ) (hi : i < 256) :
    mass X[j]! (adjoint X[j]!) i ≤ 2 ^ 32 * D ^ 2 := by
  have a := Nonce.sq_le_of (a := X[j]!) (s := 1) (M := 2 ^ 12 * D) zero_le_one fun i hi => by simpa using h.get hj i hi
  have b := Nonce.sq_nonneg' X[j]!
  have := Nonce.mass_le (a := X[j]!) (b := adjoint X[j]!) (s := 1) (C := (16 * (2 ^ 12 * D)) ^ 2) i hi (by positivity) (by
    rw [Nonce.sq_adjoint]
    simp only [one_pow, one_mul] at a ⊢
    rw [← _root_.sq]
    exact pow_le_pow_left₀ b a 2)
  linarith
theorem Short.part {n} (h : Short X D n) (a b : ℕ) (hb : b ≤ n) (i : Fin 256) : |part X a b i| ≤ 2 ^ 36 * D ^ 2 := by
  rw [KeyCheck.part]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 32 * D ^ 2) fun j hj => ?_).trans ?_)
  · rw [get_fin]
    exact (Nonce.product_le _ _ _ i.isLt).trans (h.term (by have := (mem_Ico.1 hj).2; omega) _ i.isLt)
  · have := h.length.2
    have : ((b - a : ℕ) : ℤ) ≤ 15 := by omega
    rw [Nat.card_Ico, nsmul_eq_mul]; nlinarith [sq_nonneg D]
theorem Short.sq {n} (h : Short X D n) : 1 ≤ D ^ 2 ∧ D ^ 2 ≤ 2 ^ 40 := by have := h.scale; constructor <;> nlinarith

theorem part_sums_spec (L : Usize) (x : Slice Ints) (hl : L.val = l) (hx : x.val.map ip = X) (h : Short X D (l + k)) :
    key.part_sums L x x ⦃ s => ∀ i : Fin 256,
      ((s.val[0]!).val[i.val]!).val = part X 0 l i ∧ ((s.val[1]!).val[i.val]!).val = part X l (l + k) i ⦄ := by
  have hN := N_val
  have hD := h.sq
  have lx : x.val.length = l + k := by rw [← h.length.1, ← hx, List.length_map]
  unfold key.part_sums key.part_sums_loop0
  refine index_loop _ (fun j s => ∀ i : Fin 256, ((s.val[0]!).val[i.val]!).val = part X 0 (min l j) i ∧
    ((s.val[1]!).val[i.val]!).val = part X l (min (l + k) j) i) _ _ _ _ (by simp) (fun i => ?_) ?_ ?_
  · rw [repeat_get _ _ 0 (by simp), repeat_get _ _ 1 (by simp), repeat_get _ _ _ (by simp)]
    simp [part]
  · intro j it it' s hj e hs
    have hj : j.val < l + k := by simpa [lx] using hj
    simp only [key.part_sums_loop0.body, e, bind_tc_ok]
    have pick : (if j < L then ok 0#usize else ok 1#usize : Result Usize) ⦃ p => p.val = if j.val < l then 0 else 1 ⦄ := by
      by_cases c : j.val < l
      · rw [if_pos (by scalar_tac), if_pos c]; simp
      · rw [if_neg (by scalar_tac), if_neg c]; simp
    step with pick as ⟨p, ep⟩
    have p2 : p.val < 2 := by rw [ep]; split_ifs <;> omega
    step with slice_read x j (by omega) as ⟨a, ea⟩
    step with slice_read x j (by omega) as ⟨b, eb⟩
    have ea : ip a = X[j.val]! := by rw [← hx, Nonce.map_ip _ _ (by omega), ea]
    have eb : ip b = X[j.val]! := by rw [← hx, Nonce.map_ip _ _ (by omega), eb]
    step with Nonce.adjoint_spec b (small_iff.2 fun i hi => by
      have := h.get hj i hi
      have := h.scale
      rw [eb, ← getElem!_pos _ i hi]; omega) as ⟨c, ec⟩
    rw [eb] at ec
    step with Nonce.mul_ints_spec a c (fun i hi => by rw [ea, ec]; have := h.term hj i hi; omega) as ⟨m, em⟩
    rw [ea, ec] at em
    have next (i : Fin 256) : part X 0 (min l (j.val + 1)) i = part X 0 (min l j.val) i + (if p.val = 0 then (m.val[i.val]!).val else 0) ∧
        part X l (min (l + k) (j.val + 1)) i = part X l (min (l + k) j.val) i + (if p.val = 1 then (m.val[i.val]!).val else 0) := by
      rw [part, part, part, part, Nonce.Ico_succ, Nonce.Ico_succ, ← wide_val m _ i.isLt, em, ep, ← get_fin]
      generalize (intProduct (adjoint X[j.val]!) X[j.val]!)[i] = z
      by_cases c : j.val < l
      · simp [c, show ¬ l ≤ j.val by omega]
      · simp [c, show l ≤ j.val by omega, hj]
    have inner : key.part_sums_loop0_loop0 ⟨0#usize, ring.N⟩ s p m ⦃ r => ∀ a < 2, ∀ i < 256, ((r.val[a]!).val[i]!).val =
        ((s.val[a]!).val[i]!).val + if p.val = a then (m.val[i]!).val else 0 ⦄ := by
      unfold key.part_sums_loop0_loop0
      refine index_loop _ (fun u r => ∀ a < 2, ∀ i < 256, ((r.val[a]!).val[i]!).val =
        ((s.val[a]!).val[i]!).val + if p.val = a ∧ i < u then (m.val[i]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' r hi e hr
        have hi : i.val < 256 := hN ▸ hi
        simp only [key.part_sums_loop0_loop0.body, e, bind_tc_ok]
        step with read_spec m i (by simpa using hi) as ⟨u, eu⟩
        step with read_spec r p (by simpa using p2) as ⟨w, ew⟩
        step with read_spec w i (by simpa using hi) as ⟨o, eo⟩
        have : |o.val + u.val| < 2 ^ 127 := by
          have h0 := hr _ p2 _ hi
          rw [if_neg (by omega), add_zero] at h0
          have h1 := hs ⟨_, hi⟩
          have h2 := next ⟨_, hi⟩
          have h3 := h.part 0 (min l (j.val + 1)) (by omega) ⟨_, hi⟩
          have h4 := h.part l (min (l + k) (j.val + 1)) (by omega) ⟨_, hi⟩
          rw [eo, ew, h0, eu]
          dsimp only at h1 h2
          by_cases c : p.val = 0
          · rw [c, h1.1]; rw [h2.1, if_pos c] at h3; omega
          · have c : p.val = 1 := by omega
            rw [c, h1.2]; rw [h2.2, if_pos c] at h4; omega
        have := fits128 this
        step as ⟨v, ev⟩
        step as ⟨w', back, ew', eb'⟩
        step as ⟨z, ez⟩
        refine ⟨_, rfl, fun a ha c hc => ?_⟩
        have ew' : w' = w := by rw [ew', ew, getElem!_pos]
        rw [eb', set_get r p z a (by simpa using p2)]
        by_cases d : a = p.val
        · rw [if_pos d, ez, ew', set_get w i v c (by simpa using hi)]
          by_cases f : c = i.val
          · rw [if_pos f, if_pos ⟨d.symm, by omega⟩, ev, eo, ew, eu, hr _ p2 _ hi, if_neg (by omega), add_zero, d, f]
          · rw [if_neg f, ew, ← d, hr a ha c hc]
            split_ifs <;> first | rfl | omega
        · rw [if_neg d, hr a ha c hc]
          split_ifs <;> first | rfl | omega
      · intro it it' r e hr
        simp only [key.part_sums_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨r, rfl, fun a ha i hi => ?_⟩
        rw [hr a ha i hi]
        split_ifs <;> first | rfl | omega
    step with inner as ⟨r, hr⟩
    refine ⟨r, rfl, fun i => ?_⟩
    rw [hr 0 (by omega) _ i.isLt, hr 1 (by omega) _ i.isLt, (hs i).1, (hs i).2, (next i).1, (next i).2]
    exact ⟨rfl, rfl⟩
  · intro it it' s e hs
    simp only [key.part_sums_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun i => ?_⟩
    have := hs i
    rwa [show (Slice.len x).val = l + k by simpa using lx, min_eq_left (by omega), min_self] at this

theorem variances_spec (d : params.Derived) (hd : RowIn d) :
    key.draw_variances d ⦃ a => pairs a.val = [(rowOf d).v₁, (rowOf d).v₂] ⦄ := by
  have h1 := hd.2.2.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have h2 := hd.2.2.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  unfold key.draw_variances
  simp only [rowOf]
  generalize d.var1 = u at *
  generalize d.var2 = v at *
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  dsimp only at h1 h2
  step as ⟨r, er⟩
  have er' : r.val = 256 := by simpa using er
  step as ⟨a, ea⟩
  rw [er'] at ea
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  rw [er'] at ec
  step as ⟨d, ed⟩
  simp [pairs, eb, ed, ea, ec]


end Refine.Glaze.KeyCheck
