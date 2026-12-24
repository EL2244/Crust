import MoulinMajority.Proof.AlgFit
import MoulinHelped.Model.Selection
import MoulinHelped.Proof.AlgSeats
import MoulinHelped.Proof.Game.Run.CopyDecodeEq
import MoulinHelped.Proof.Game.Run.CopyJudge
open Common Moulin MoulinMajority
namespace MoulinHelped
open Finset Moulin.Proof Shared.Games
variable {G : Setup} (ρ : ℕ)

variable (p : Selector G)
theorem valueC_eq (f : ℕ) (c : Array Twin) (e : ℕ) : valueC f c e = curve f (rd c) e := by
  rw [valueC, foldl_add_eq, zero_add, sum_range_list]; rfl
theorem curve_congr'' {f : ℕ} {c c' : ℕ → Twin} (h : ∀ k ≤ f, c k = c' k) (e : ℕ) : curve f c e = curve f c' e :=
  sum_congr rfl fun k hk => by rw [h k (Nat.le_of_lt_succ (mem_range.1 hk))]
theorem offC_eq (v : Party G → Twin) (c : Array Twin) (c' : ℕ → Twin) (h : ∀ k ≤ G.f ρ, c' k = rd c k) (s : List (Party G)) :
    offC ρ v c s = off ρ v c' s := by
  unfold offC off
  exact List.filter_congr fun i _ => by simp only [valueC_eq, curve_congr'' h]
theorem basis_deg {ι K : Type} [_root_.Field K] (d : DecidableEq ι) {s : Finset ι} {v : ι → K} {i : ι} (h : Set.InjOn v s) (hi : i ∈ s) :
    (@Lagrange.basis _ _ _ d s v i).natDegree = #s - 1 := Lagrange.natDegree_basis h hi
variable {ρ} (hG : G.Ok) {s : List (Party G)} (hs : s.Nodup) (hon : ∀ i ∈ s, i ∈ G.members ρ)
include hG hon
theorem on_injOn : Set.InjOn G.point s.toFinset := (point_injOn hG ρ).mono fun i hi => hon i (List.mem_toFinset.1 hi)
include hs
theorem near_unique {v : Party G → Twin} {c c' : ℕ → Twin} (hf : G.f ρ < s.length)
    (h : (off ρ v c s).length ≤ (s.length - G.f ρ - 1) / 2) (h' : (off ρ v c' s).length ≤ (s.length - G.f ρ - 1) / 2) :
    ∀ k ≤ G.f ρ, c k = c' k := by
  let T := s.toFinset.filter fun i => curve (G.f ρ) c (G.point i) = v i ∧ curve (G.f ρ) c' (G.point i) = v i
  have hcov : s.toFinset ⊆ T ∪ (off ρ v c s).toFinset ∪ (off ρ v c' s).toFinset := fun i hi => by
    have hi' := List.mem_toFinset.1 hi
    by_cases h1 : curve (G.f ρ) c (G.point i) = v i <;> by_cases h2 : curve (G.f ρ) c' (G.point i) = v i <;>
      simp [T, off, hi', h1, h2]
  have hcard := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [List.toFinset_card_of_nodup hs] at hcard
  have h1 := List.toFinset_card_le (off ρ v c s)
  have h2 := List.toFinset_card_le (off ρ v c' s)
  refine curve_unique (s := T) ((on_injOn hG hon).mono (coe_subset.2 (filter_subset _ _))) (fun a _ => (hG.1 a).2) (by omega)
    fun j hj => ?_
  obtain ⟨-, e1, e2⟩ := mem_filter.1 hj
  rw [e1, e2]
theorem decodeC_some {v : Party G → Twin} {c : Array Twin} (h : decodeC ρ v s = some c) :
    ∃ c', decode ρ v s = some c' ∧ ∀ k ≤ G.f ρ, c' k = rd c k := by
  unfold decodeC at h
  dsimp only at h
  split_ifs at h with hf
  split at h
  · split_ifs at h with ho
    obtain rfl := Option.some.inj h
    rw [offC_eq ρ v _ _ fun _ _ => rfl] at ho
    have he : G.f ρ < s.length ∧ ∃ c, (off ρ v c s).length ≤ (s.length - G.f ρ - 1) / 2 := ⟨hf, _, ho⟩
    exact ⟨_, dif_pos he, near_unique hG hs hon hf he.2.choose_spec ho⟩
  · exact absurd h (by simp)
omit hG hon hs in
open Polynomial in
theorem candidate_half {K : Type} [_root_.Field K] [DecidableEq K] (x y : Party G → K) (hx : (s.map x).Nodup) {f : ℕ}
    (hf : f < s.length) (c : ℕ → K) (o : List (Party G)) (ho : o.length ≤ (s.length - f - 1) / 2) (p : Party G → Bool)
    (hp : o = s.filter p) (hc : ∀ j, p j = false → ∑ k ∈ range (f + 1), x j ^ k * c k = y j) :
    ∃ a, candidateC (·⁻¹) (s.map fun j => (x j, y j)) f = some a ∧ ∀ k ≤ f, rd a k = c k := by
  let A : K[X] := ∑ k ∈ range (f + 1), C (c k) * Polynomial.X ^ k
  have hA : A.natDegree ≤ f := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.1 hk))
  have hm : Judge.misses A (s.map fun j => (x j, y j)) ≤ o.length := by
    rw [Judge.misses, List.filter_map, List.length_map, hp]
    refine (List.monotone_filter_right s fun j hj => ?_).length_le
    by_contra hn
    have e : A.eval (x j) = y j := by
      rw [← hc j (by simpa using hn), eval_finsetSum]
      exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    simp [e] at hj
  obtain ⟨a, h1, h2⟩ := candidateC_eq (Judge.decode_eq (pts := s.map fun j => (x j, y j)) (by simpa [Function.comp_def] using hx)
    (by simpa using hf) hA (by rw [List.length_map]; exact hm.trans ho))
  refine ⟨a, h1, fun k hk => (h2 k hk).trans ?_⟩
  simp [A, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_of_le hk]
theorem decodeC_none {v : Party G → Twin} (h : decodeC ρ v s = none) : decode ρ v s = none := by
  unfold decode
  split_ifs with he
  · exfalso
    obtain ⟨hf, c, hc⟩ := he
    have hv (j : Party G) (hj : decide (curve (G.f ρ) c (G.point j) ≠ v j) = false) : curve (G.f ρ) c (G.point j) = v j := by simpa using hj
    have ho : off ρ v c s = s.filter fun j => decide (curve (G.f ρ) c (G.point j) ≠ v j) := by unfold off; congr!
    obtain ⟨a, ha, ha'⟩ := candidate_half (K := Fp) (fun j => (G.point j : Fp)) (fun j => (v j).1)
      (hs.map_on fun i hi j hj e => injOn_P (on_injOn hG hon) (fun a _ => (hG.1 a).2) (by simpa using hi) (by simpa using hj) e)
      hf (fun k => (c k).1) _ hc _ ho fun j hj => by rw [← hv j hj]; simp [curve, Prod.fst_sum]
    obtain ⟨b, hb, hb'⟩ := candidate_half (K := Fq) (fun j => (G.point j : Fq)) (fun j => (v j).2)
      (hs.map_on fun i hi j hj e => injOn_q (on_injOn hG hon) (fun a _ => (hG.1 a).2) (by simpa using hi) (by simpa using hj) e)
      hf (fun k => (c k).2) _ hc _ ho fun j hj => by rw [← hv j hj]; simp [curve, Prod.snd_sum]
    unfold decodeC at h
    dsimp only at h
    rw [if_pos hf] at h
    erw [ha, hb] at h
    dsimp only at h
    rw [if_pos] at h
    · exact absurd h (by simp)
    · rwa [offC_eq ρ v _ c fun k hk => by rw [rd_tab, if_pos (Nat.lt_succ_of_le hk), ha' k hk, hb' k hk]]
  · rfl
theorem fit_ne_none (v : Party G → Twin) : fit G.point s.toFinset (G.f ρ) v ≠ none ↔
    ∀ j ∈ s, through G.point (s.take (G.f ρ + 1)).toFinset v (G.point j) = v j := by
  have hsub : (s.take (G.f ρ + 1)).toFinset ⊆ s.toFinset := fun a ha =>
    List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 ha))
  have hx := (on_injOn hG hon).mono (coe_subset.2 hsub)
  have h128 : ∀ a ∈ (s.take (G.f ρ + 1)).toFinset, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hcard : #(s.take (G.f ρ + 1)).toFinset = min (G.f ρ + 1) s.length := by
    rw [List.toFinset_card_of_nodup (hs.sublist (List.take_sublist _ _)), List.length_take]
  rw [← Option.isSome_iff_ne_none, fit_isSome]
  constructor
  · rintro ⟨c, hc⟩ j hj
    by_cases hl : s.length ≤ G.f ρ + 1
    · exact through_at hx h128 v (by rw [List.take_of_length_le hl]; exact List.mem_toFinset.2 hj)
    · rw [hc j (List.mem_toFinset.2 hj), ← through_curve hx h128 (by omega) c]
      exact sum_congr rfl fun a ha => by rw [hc a (hsub ha)]
  · intro h
    refine ⟨fun k => ∑ a ∈ (s.take (G.f ρ + 1)).toFinset, coefW G.point (s.take (G.f ρ + 1)).toFinset k a • v a, fun j hj => ?_⟩
    rw [← h j (List.mem_toFinset.1 hj), through, curve]
    simp only [smul_sum, ← mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [weight_fst, Polynomial.eval_eq_sum_range' (n := G.f ρ + 1)]
      · simp [coefW, Prod.fst_sum, mul_comm]
      · rw [basis_deg _ (injOn_P hx h128) ha]; omega
    · rw [weight_snd, Polynomial.eval_eq_sum_range' (n := G.f ρ + 1)]
      · simp [coefW, Prod.snd_sum, mul_comm]
      · rw [basis_deg _ (injOn_q hx h128) ha]; omega
end MoulinHelped
