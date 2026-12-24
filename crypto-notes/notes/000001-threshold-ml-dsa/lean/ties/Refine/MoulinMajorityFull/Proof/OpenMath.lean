import Refine.MoulinMajorityFull.Proof.PointsRead
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset MoulinMajority Moulin.Proof
open Common (q Fq)
variable {ι : Type} [DecidableEq ι]

theorem curve_apply (f : ℕ) (c : ℕ → Vals) (x n : ℕ) :
    curve f c x n = ∑ k ∈ range (f + 1), (x : Twin) ^ k * c k n := by
  simp [curve, Finset.sum_apply]

omit [DecidableEq ι] in
theorem fit_isSome_halves (x : ι → ℕ) (s : Finset ι) (f : ℕ) (l : ι → Vals) :
    (fit x s f l).isSome ↔
      (∀ n, ∃ c : ℕ → Fp, ∀ j ∈ s, (l j n).1 = ∑ m ∈ range (f + 1), ((x j : ℕ) : Fp) ^ m * c m) ∧
      (∀ n, ∃ c : ℕ → Fq, ∀ j ∈ s, (l j n).2 = ∑ m ∈ range (f + 1), ((x j : ℕ) : Fq) ^ m * c m) := by
  rw [fit_isSome]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun n => ⟨fun m => (c m n).1, fun j hj => ?_⟩, fun n => ⟨fun m => (c m n).2, fun j hj => ?_⟩⟩
    · rw [hc j hj, curve_apply]; simp [Prod.fst_sum]
    · rw [hc j hj, curve_apply]; simp [Prod.snd_sum]
  · rintro ⟨h1, h2⟩
    choose c1 hc1 using h1
    choose c2 hc2 using h2
    refine ⟨fun m n => (c1 n m, c2 n m), fun j hj => funext fun n => Prod.ext ?_ ?_⟩
    · rw [curve_apply, hc1 n j hj]; simp [Prod.fst_sum]
    · rw [curve_apply, hc2 n j hj]; simp [Prod.snd_sum]

theorem numL_nodup_fst {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls})
    (h128 : ∀ j ∈ ls, x j ≤ 128) : (numL (ls.map x) : List Fp).Nodup := by
  have hx' : Set.InjOn x (ls.toFinset : Set ι) := fun a ha b hb => hx (by simpa using ha) (by simpa using hb)
  have hv := injOn_P hx' (fun j hj => h128 j (by simpa using hj))
  simp only [numL, List.map_map]
  exact hls.map_on fun a ha b hb e => hv (by simpa using ha) (by simpa using hb) e

theorem numL_nodup_snd {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls})
    (h128 : ∀ j ∈ ls, x j ≤ 128) : (numL (ls.map x) : List Fq).Nodup := by
  have hx' : Set.InjOn x (ls.toFinset : Set ι) := fun a ha b hb => hx (by simpa using ha) (by simpa using hb)
  have hv := injOn_q hx' (fun j hj => h128 j (by simpa using hj))
  simp only [numL, List.map_map]
  exact hls.map_on fun a ha b hb e => hv (by simpa using ha) (by simpa using hb) e

theorem fitted_zero_fst {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls})
    (h128 : ∀ j ∈ ls, x j ≤ 128) {f : ℕ} (hf : f + 1 ≤ ls.length) {l : ι → Vals} {c : ℕ → Vals}
    (h : fit x ls.toFinset f l = some c) (n : ℕ) :
    weighL (lagrL ((numL (ls.map x) : List Fp).take (f + 1)) 0) ((ls.map fun j => (l j n).1).take (f + 1)) =
      (c 0 n).1 := by
  refine weighL_zero_of_curve (ps := numL (ls.map x)) (vs := ls.map fun j => (l j n).1) (c := fun m => (c m n).1) (numL_nodup_fst hls hx h128) (by simpa [numL] using hf) (by simpa using hf) ?_
  intro j hj
  have hjl : j < ls.length := by omega
  have e := fit_spec h (ls[j]) (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
    Option.getD_some, numL]
  rw [e, curve_apply]; simp [Prod.fst_sum]

theorem fitted_zero_snd {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls})
    (h128 : ∀ j ∈ ls, x j ≤ 128) {f : ℕ} (hf : f + 1 ≤ ls.length) {l : ι → Vals} {c : ℕ → Vals}
    (h : fit x ls.toFinset f l = some c) (n : ℕ) :
    weighL (lagrL ((numL (ls.map x) : List Fq).take (f + 1)) 0) ((ls.map fun j => (l j n).2).take (f + 1)) =
      (c 0 n).2 := by
  refine weighL_zero_of_curve (ps := numL (ls.map x)) (vs := ls.map fun j => (l j n).2) (c := fun m => (c m n).2) (numL_nodup_snd hls hx h128) (by simpa [numL] using hf) (by simpa using hf) ?_
  intro j hj
  have hjl : j < ls.length := by omega
  have e := fit_spec h (ls[j]) (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
    Option.getD_some, numL]
  rw [e, curve_apply]; simp [Prod.snd_sum]

end Refine.MoulinMajorityFull
