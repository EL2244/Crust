import Aggregate.Circuit.Proof.Fidelity.LinkAlg
import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Unregistered.Statement.Fidelity.LinkDefs
import Aggregate.Unregistered.Statement.Inner.Link
open Aggregate.Iop.Fidelity.Walk

open Finset hiding toList
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem mix_three {n : ℕ} (hn : 6 ≤ n) (low : ℕ → E) (s0 s1 hf x y z : E) :
    Any.XLink.mix n low s0 s1 hf x y z = (1 + s1) * ((1 + s0) * (1 + low (n - 4)) * x +
      s0 * ((1 + low (n - 6)) * (1 + low (n - 5)) * (1 + low (n - 4))) * y) + s1 * (1 + hf) * z := by
  unfold Any.XLink.mix
  rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, show n - 3 - (n - 4) = 1 by omega,
    show n - 3 - (n - 6) = 3 by omega]
  simp only [prod_range_succ, prod_range_zero, one_mul, add_zero, show n - 6 + 1 = n - 5 by omega,
    show n - 6 + 2 = n - 4 by omega]

theorem v_sides (n : ℕ) (low : Pt R) (s0 s1 hf v0 v1 v2 want : Lc R) :
    Spec X σ (sides X.O n low s0 s1 hf v0 v1 v2 want) fun _ => 6 ≤ n → ∀ low' : ℕ → E, Ag φ σ (n - 3) low' low →
      Walk.val φ σ want = Any.XLink.mix n low' (Walk.val φ σ s0) (Walk.val φ σ s1) (Walk.val φ σ hf) (Walk.val φ σ v0) (Walk.val φ σ v1)
        (Walk.val φ σ v2) := by
  refine (bindM (v_prod (φ := φ) _) fun a => bindM (v_prod (φ := φ) _) fun b =>
    bindM (v_mulAdd (φ := φ) s0 _ a) fun old => bindM (v_mulAdd (φ := φ) hf v2 v2) fun new =>
    v_assertMul (φ := φ) s1 _ _).mono ?_
  rintro - h1 ⟨a, ha, b, hb, old, ho, new, hw, h⟩ hn low' hl
  simp only [val_add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, val_compl h1] at ha hb ho h
  rw [mix_three hn, hl _ (by omega), hl _ (by omega), hl _ (by omega)]
  rw [ho, hw, ha, hb] at h
  linear_combination -h - (Walk.val φ σ s0 * ((1 + Walk.val φ σ (low (n - 4))) * Walk.val φ σ v0 +
    (1 + Walk.val φ σ (low (n - 6))) * (1 + Walk.val φ σ (low (n - 5))) * (1 + Walk.val φ σ (low (n - 4))) * Walk.val φ σ v1) +
    (1 + Walk.val φ σ (low (n - 4))) * Walk.val φ σ v0) * two_E X φ

theorem v_twist [Fintype E] (P : Paths.RoundClaims X σ) (g h : Lc R) (y0 : List (Lc R))
    (fs r pt sp : Pt R) (value claim p a : Lc R) :
    Spec X σ (twist X.O g h y0 fs r pt sp value claim p a) fun _ => y0.length = 25 →
      Walk.val φ σ value + 1 = ∑ o : Fin 25, eqv 5 (pv φ σ fs) o * Walk.val φ σ (y0.getD o []) ∧
      Walk.val φ σ claim = Any.XLink.wp (Walk.val φ σ g) (Walk.val φ σ h) (pv φ σ r) (pv φ σ pt) (pv φ σ sp) *
        Walk.val φ σ a * (Walk.val φ σ p + 1) := by
  refine (bindM (v_rungs (φ := φ) g r pt [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13]) fun w =>
    bindM (v_mul (φ := φ) h (w.getD 5 [])) fun t =>
    bindM (spec_each _ (fun (x : List (Lc R) × Pt R) c => x.1.length = 25 →
      Walk.val φ σ c = ∑ o ∈ range 25, eqv 5 (pv φ σ x.2) o * Walk.val φ σ (x.1.getD o []))
      [(y0, fs), (w ++ [t], sp)] fun x _ => v_slots P x.1 x.2) fun two =>
    bindM (v_assertEq (φ := φ) (two.getD 0 []) (compl X.O value)) fun _ =>
    bindM (v_mul (φ := φ) (two.getD 1 []) a) fun u =>
    v_assertMul (φ := φ) u (compl X.O p) claim).mono ?_
  rintro - h1 ⟨w, ⟨hl, hw⟩, t, ht, two, h2, _, he, u, hu, hc⟩ hy
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h2
  obtain ⟨s0, _, e0, ⟨s1, _, e1, rfl, rfl⟩, rfl⟩ := h2
  simp only [List.getD_cons_zero, List.getD_cons_succ] at he hu
  rw [val_compl h1] at he hc
  refine ⟨?_, ?_⟩
  · rw [add_comm, ← he, e0 hy]
    exact (Fin.sum_univ_eq_sum_range (fun o => eqv 5 (pv φ σ fs) o * Walk.val φ σ (y0.getD o [])) 25).symm
  · rw [← hc, hu, e1 (by simp [hl]), add_comm 1]
    congr 2
    refine sum_congr rfl fun o ho => ?_
    have ho' := mem_range.1 ho
    have all (e : ℕ) : ([5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13].map
        (factor (pv φ σ r) (pv φ σ pt) e)).prod = ∏ k ∈ range 14, factor (pv φ σ r) (pv φ σ pt) e k := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, prod_range_succ,
        prod_range_zero]
      ring
    rw [mul_assoc, List.getD_eq_getElem?_getD]
    congr 1
    by_cases h24 : o = 24
    · subst h24
      rw [List.getElem?_append_right (by omega), hl]
      show Walk.val φ σ t = _
      rw [ht, hw 5 (by norm_num), all, XLink.cs, if_neg (by norm_num), ← mul_assoc, mul_comm (Walk.val φ σ h)]
      rfl
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hw o (by omega), all,
        XLink.cs, if_pos (by omega), ex, if_neg h24]
      rfl

theorem v_merged (n : ℕ) (tp rt : Pt R) (dv : Lc R) : Spec X σ (merged X.O n tp rt dv) fun o =>
    ∀ tp' rt' : ℕ → E, Ag φ σ (n + 8) tp' tp → Ag φ σ (n + 8) rt' rt →
      ∏ k ∈ range (n + 8), (1 + tp' k + rt' k) ≠ 0 ∧
      Tree.St φ σ (n + 4) o (Walk.val φ σ dv * (∏ k ∈ range (n + 8), (1 + tp' k + rt' k))⁻¹,
        XLink.cat (n + 1) (fun k => tp' k * rt' k * (1 + tp' k + rt' k)⁻¹)
          (XLink.frm (n + 5) fun k => tp' k * rt' k * (1 + tp' k + rt' k)⁻¹)) := by
  let I (i : ℕ) (s : Lc R × Pt R) : Prop :=
    Walk.val φ σ s.1 = ∏ k ∈ range i, (1 + Walk.val φ σ (tp k) + Walk.val φ σ (rt k)) ∧ ∀ k < i,
      Walk.val φ σ (s.2 k) * (1 + Walk.val φ σ (tp k) + Walk.val φ σ (rt k)) = Walk.val φ σ (tp k) * Walk.val φ σ (rt k)
  have step : ∀ i < n + 8, ∀ b, Spec X σ (mergeAt X.O tp rt b i) fun c => I i b → I (i + 1) c := by
    intro i _ b
    refine (bindM (v_mul (φ := φ) (tp i) (rt i)) fun m => bindM spec_hintE fun o =>
      bindM (v_assertMul (φ := φ) o (eq1 X.O (tp i) (rt i)) m) fun _ =>
      bindM (v_mul (φ := φ) b.1 (eq1 X.O (tp i) (rt i))) fun k => pureM (k, Tree.put b.2 i o)).mono ?_
    rintro - h1 ⟨m, hm, o, -, _, ho, k, hk, rfl⟩ ⟨e1, e2⟩
    rw [val_eq1 h1] at ho hk
    refine ⟨by rw [hk, e1, prod_range_succ], fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [Tree.put, if_true]; rw [ho, hm]
    · simp only [Tree.put, if_neg hji]; exact e2 j (by omega)
  refine (bindM (fold_range _ I (n + 8) (one X.O, fun _ => []) step) fun s =>
    bindM (v_inv (φ := φ) s.1) fun _ => bindM spec_hintE fun claim =>
    bindM (v_assertMul (φ := φ) claim s.1 dv) fun _ =>
    pureM (claim, cat (n + 1) s.2 (frm (n + 5) s.2))).mono ?_
  rintro - h1 ⟨s, hs, _, h0, claim, -, _, hc, rfl⟩ tp' rt' a1 a2
  obtain ⟨e1, e2⟩ := hs ⟨by simp [val_one h1], fun k hk => by omega⟩
  have e : ∏ k ∈ range (n + 8), (1 + tp' k + rt' k) = Walk.val φ σ s.1 := by
    rw [e1]; exact prod_congr rfl fun k hk => by rw [a1 k (mem_range.1 hk), a2 k (mem_range.1 hk)]
  have q : ∀ k < n + 8, tp' k * rt' k * (1 + tp' k + rt' k)⁻¹ = Walk.val φ σ (s.2 k) := fun k hk => by
    have := prod_ne_zero_iff.1 (e1 ▸ h0) k (mem_range.2 hk)
    rw [a1 k hk, a2 k hk, ← e2 k hk, mul_inv_cancel_right₀ this]
  refine ⟨e ▸ h0, by rw [e, ← hc, mul_inv_cancel_right₀ h0], fun k hk => ?_⟩
  simp only [XLink.cat, XLink.frm, cat, frm]
  split_ifs with h
  · exact q k (by omega)
  · exact q _ (by omega)

end Aggregate.Iop.Fidelity.Link.Any
