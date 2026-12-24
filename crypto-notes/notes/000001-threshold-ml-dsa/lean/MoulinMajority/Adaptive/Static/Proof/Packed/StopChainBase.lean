-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.StopChainBase`.
import MoulinMajority.Proof.AlgVals
import MoulinMajority.Adaptive.Static.Proof.Packed.Plan
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.Packed.StopDefs
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Halt.Chn
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G}

theorem mem_seats {b : Bool} {j : Party G} : j ∈ holders t b ↔ j ∈ (if b then t.signers else t.parties) := Finset.mem_sort _
theorem seats_old {b : Bool} {j : Party G} (h : j ∈ holders t b) : j ∈ t.parties := by
  rw [mem_seats] at h
  cases b
  · exact h
  · exact t.keepers_subset h
theorem core_sub {b : Bool} {j : Party G} (h : j ∈ core t b) : j ∈ holders t b ∧ j ∉ G.corrupt := by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
  exact ⟨this.1, by simpa using this.2⟩
theorem honest_length (hG : G.Ok) (ht : t.Ok) {l : List (Party G)} (hl : l.Nodup) (hs : ∀ j ∈ l, j ∈ t.parties)
    {n : ℕ} (hn : n + t.f ≤ l.length) (p : Party G → Bool) (hp : ∀ j, p j = false → j ∈ G.corrupt) : n ≤ (l.filter p).length := by
  have e := List.length_eq_length_filter_add (l := l) p
  have h : (l.filter fun j => !p j).length ≤ t.f := by
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    refine (card_le_card fun j hj => ?_).trans (corrupt_le hG ht)
    have := List.mem_filter.1 (List.mem_toFinset.1 hj)
    exact mem_inter.2 ⟨hs j this.1, hp j (by simpa using this.2)⟩
  omega
theorem core_card (hG : G.Ok) (ht : t.Ok) (hS : Sized t) (b : Bool) : #(core t b) = degree t b + 1 := by
  have nd : (holders t b).Nodup := sort_nodup _ _
  have hl : (holders t b).length = #(if b then t.signers else t.parties) := length_sort _
  obtain ⟨h1, h2, -, h4, -, h6, -⟩ := hS.sizes
  rw [core, List.toFinset_card_of_nodup ((nd.filter _).sublist (List.take_sublist _ _)), List.length_take]
  refine min_eq_left (honest_length hG ht nd (fun j hj => seats_old hj) ?_ _ fun j h => by simpa using h)
  cases b
  · simp only [degree, deg, Bool.false_eq_true, if_false] at hl h4 ⊢; omega
  · simp only [degree, if_true] at hl ⊢; omega
theorem seats_take (hk : t.slots ≠ 0) (hS : Sized t) : (holders t true).take (2 * t.f + 1) = t.dealers := by
  have h6 := hS.sizes.2.2.2.2.2.1
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  have sorted : ((S.sort (· ≤ ·)).take w).Pairwise (· ≤ ·) := (pairwise_sort S _).sublist (List.take_sublist _ _)
  have nd : ((S.sort (· ≤ ·)).take w).Nodup := (sort_nodup _ _).sublist (List.take_sublist _ _)
  have e : holders (Task.batch S key ⟨K, k + 1, w⟩ : Task G) true = (S.sort (· ≤ ·)).take w :=
    (List.toFinset_sort (· ≤ ·) nd).2 sorted
  have c : #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers ≤ w :=
    (List.toFinset_card_le _).trans (List.length_take_le _ _)
  rw [e, List.take_take, min_eq_left (by omega)]
  rfl
theorem core_base (hG : G.Ok) (ht : t.Ok) (hk : t.slots ≠ 0) (hS : Sized t) {j : Party G} (h : j ∈ core t true) :
    j ∈ t.dealers.toFinset := by
  have e := seats_take hk hS
  have hd := dealers_ge hG ht
  rw [core, List.mem_toFinset, ← List.take_append_drop (2 * t.f + 1) (holders t true), e, List.filter_append,
    List.take_append_of_le_length (honest_length hG ht (dealers_nodup t) (fun j hj => dealers_subset t (List.mem_toFinset.2 hj))
      (by simp only [degree, if_true]; omega) _ fun j h => by simpa using h)] at h
  exact List.mem_toFinset.2 (List.mem_filter.1 (List.mem_of_mem_take h)).1

section
variable (hG : G.Ok) {ρ : ℕ} {K : Finset (Party G)} (hK : K ⊆ G.members ρ)
include hG hK
theorem inj : Set.InjOn G.point K := (point_injOn hG ρ).mono fun _ hj => hK hj
theorem interp {n : ℕ} (hc : #K = n + 1) {L X : Party G → Vals} {c : ℕ → Vals} (hfit : ∀ j ∈ K, L j = curve n c (G.point j))
    (hLX : ∀ j ∈ K, L j = X j) (e : ℕ) : curve n c e = through G.point K X e := by
  rw [← through_curve (inj hG hK) (fun a _ => (hG.1 a).2) (by omega) c e]
  exact sum_congr rfl fun a ha => by simp only; rw [← hLX a ha, hfit a ha]
theorem weights_one (hne : K.Nonempty) (e : ℕ) : ∑ a ∈ K, (weight G.point K a e).1 = 1 := by
  simpa [Prod.fst_sum] using congrArg Prod.fst (weights_sum hne (inj hG hK) (fun a _ => (hG.1 a).2) e)
end
theorem weight_deg {ι : Type} (x : ι → ℕ) {s : Finset ι} {a : ι} (ha : a ∈ s) : Deg (#s - 1) (weight x s a) := by
  have key (u : Finset ι) : Deg #u fun e : ℕ => ∏ b ∈ u, ((e : Twin) - x b) * ((x a : Twin) - x b)⁻¹ := by
    induction u using Finset.induction_on with
    | empty => simpa using Deg.const 0 (1 : Twin)
    | insert b u hb ih =>
      have one : Deg 1 fun e : ℕ => ((e : Twin) - x b) * ((x a : Twin) - x b)⁻¹ :=
        ⟨fun m => if m = 0 then -(x b : Twin) * ((x a : Twin) - x b)⁻¹ else ((x a : Twin) - x b)⁻¹, fun e => by
          simp [curve, Finset.sum_range_succ]; ring⟩
      simp only [prod_insert hb, card_insert_of_notMem hb]
      exact (one.mul ih).mono (by omega)
  rw [← card_erase_of_mem ha]
  exact key _
theorem through_isCurve {K : Finset (Party G)} {n : ℕ} (hc : #K = n + 1) (v : Party G → Vals) : Deg n (through G.point K v) := by
  have e : through G.point K v = ∑ a ∈ K, fun e => weight G.point K a e • v a := by funext e; simp [through, Finset.sum_apply]
  rw [e]
  refine Deg.sum _ fun a ha => ?_
  have h := (weight_deg G.point ha).map (LinearMap.toSpanSingleton Twin Vals (v a))
  rw [hc] at h
  simpa using h
theorem curve_zero (n : ℕ) (c : ℕ → Vals) : curve n c 0 = c 0 := by simp [curve, Finset.sum_range_succ']
theorem through_mapL (F : Vals →ₗ[Twin] Vals) (s : Finset (Party G)) (v : Party G → Vals) (e : ℕ) :
    through G.point s (fun j => F (v j)) e = F (through G.point s v e) := by
  simp only [through, map_sum, map_smul]
theorem through_fst (s : Finset (Party G)) (u : Party G → Vals) (e n : ℕ) :
    (through G.point s u e n).1 = ∑ a ∈ s, (weight G.point s a e).1 * (u a n).1 := by
  simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
theorem quad_through (s : Finset (Party G)) (u : Party G → Vals) (e n : ℕ) :
    quad (through G.point s u e) n = ∑ a ∈ s, (weight G.point s a e).1 • quad (u a) n := by
  rw [quad, ← skipL_apply, ← through_mapL]
  simp only [through, wide_sum, wide_smul, skipL_apply, quad, Prod.fst_sum]
theorem wideq_through (s : Finset (Party G)) (u : Party G → Vals) (e : ℕ) (m : ℕ × ℕ) :
    (wide (skip m (through G.point s u e))).2 = ∑ a ∈ s, (weight G.point s a e).2 • (wide (skip m (u a))).2 := by
  rw [← skipL_apply, ← through_mapL]
  simp only [through, wide_sum, wide_smul, skipL_apply, Prod.snd_sum]

theorem quad_ext {u v : Vals} {m n : ℕ} (h : ∀ c < 8, (u (m + c)).1 = (v (n + c)).1) : quad u m = quad v n :=
  congrArg ofCoords (funext fun c => h c c.2)
theorem quad_narrow (x : Kp × Kq) : quad (narrow x) 0 = x.1 := by
  have : skip (0, 0) (narrow x) = narrow x := by funext n; simp [skip]
  rw [quad, this, wide_narrow]
theorem quad_quads (x : ℕ → Kp) (i : ℕ) : quad (ofP (flatten x)) (8 * i) = x i := by
  have hv : (fun c : Fin 8 => (skip (8 * i, 0) (ofP (flatten x)) c).1) = coords (x i) := by
    funext c
    have h2 : (8 * i + c.val) / 8 = i := by omega
    have h3 : (Fin.ofNat 8 (8 * i + c.val) : Fin 8) = c := by ext; simp [Fin.ofNat]
    simp only [skip, ofP, flatten, h2, h3]
  rw [quad, wide]
  simp only [hv]
  exact coords.symm_apply_apply (x i)
def fitVecL (t : Task G) (r : Kp × Kq) (b : Bool) : Vals →ₗ[Twin] Vals where
  toFun := fitVec t r b
  map_add' u v := by
    simp only [fitVec, ordered, ← fitSumL_apply, ← skipL_apply, map_add, cat_add]
  map_smul' c u := by
    simp only [fitVec, ordered, ← fitSumL_apply, ← skipL_apply, map_smul, cat_smul, RingHom.id_apply]
theorem fitVecL_apply (r : Kp × Kq) (b : Bool) (u : Vals) : fitVecL t r b u = fitVec t r b u := rfl
theorem fitVec_fst (r : Kp × Kq) (b : Bool) (u : Vals) : (wide (fitVec t (r.1, 0) b u)).1 = quad (fitVec t r b u) 0 := by
  rw [fitVec, fitVec, fitSum, fitSum, quad_narrow, wide_narrow]
  rfl
theorem fitVec_snd (r : Kp × Kq) (b : Bool) (u : Vals) : (wide (fitVec t (0, r.2) b u)).2 = (wide (fitVec t r b u)).2 := by
  rw [fitVec, fitVec, fitSum, fitSum, wide_narrow, wide_narrow]
  rfl
end MoulinMajority.Adaptive.Packed.Halt.Chn
