import Graupel.Proof.NoiseHotRows
import Graupel.Proof.NoiseHotSlide
noncomputable section
namespace Graupel.Proof.Noise.Slots.OneHot
open Finset Graupel.Proof.Rows

theorem hop_eq (a : Fin 256) : hop a 0 = a ∧ hop a 1 = rotate a (2 ^ 5) ∧ hop a 2 = rotate a (2 ^ 6) ∧ hop a 3 = rotate a 96 ∧
    hop a 4 = a + 128 := by simp [hop, along_zero]
variable [hF : Fact First] {r : Run} {a : Ct} {l e : ℕ} {f : U} {n m k : Slot → ℤ} {u c : Slot → ZMod P4}
omit hF in
theorem near_mask (hu : ∀ s, u s = m s) : Near e (slots (plain e u r.E)) (whole m) :=
  (near_plain e u).trans (.of_eq (funext fun s => by rw [hu, map_intCast]; rfl))
theorem gives_mask (h : Has r a l f e (whole n)) (hu : ∀ s, u s = m s) :
    Gives r (ptdot a [(a, plain e u)]) (Has r · l f e (whole (m * n))) :=
  (gives_ptmul h (near_mask hu) near_zero).mono fun _ x => x.cast rfl rfl (by rw [whole_mul, add_zero])
theorem gives_affine (h : Has r a l f e (whole n)) (hu : ∀ s, u s = m s) (hc : ∀ s, c s = k s * f) :
    Gives r (ptdot a [(a, plain e u)] (plain e c)) (Has r · l f e (whole (m * n + k))) :=
  (gives_ptmul h (near_mask hu) (c := whole k) ((near_plain e c).trans (.of_eq (funext fun s => by
    rw [hc, map_mul, map_intCast, mul_comm, ← Algebra.smul_def]; rfl)))).mono
    fun _ x => x.cast rfl rfl (by rw [whole_mul, whole_add])
theorem gives_run (h : Has r a l f e (whole n)) (he : e ≤ 4) :
    Gives r (loop (fun k y => do add y (← apply y (.rs k))) a 5) (Has r · l f e (whole (run n))) := by
  refine (Gives.loop (fun k y => Has r y l f e (∑ d ∈ range (2 ^ k), slide d (whole n)))
    (h.cast rfl rfl (by simp [slide_zero])) 5 fun k hk y hy => ?_).mono fun _ x => x.cast rfl rfl (funext fun s => by
      simp only [slide, whole, run, Finset.sum_apply, Int.cast_sum]; rfl)
  refine (gives_slide hy he (by omega)).bind fun b hb => (gives_add hy hb).mono fun _ x => x.cast (min_self _) rfl ?_
  rw [pow_succ, mul_two, sum_range_add, slide_sum]
  simp only [slide_slide]
open Classical in
theorem gives_hot : Hot := fun r x σ hσ hx => by
  have one : 1 ≤ 4 := by norm_num
  refine (gives_rescale hx one 1).bind fun x hx => (gives_rs hx one (by norm_num : 0 < 9)).bind fun x' hx' =>
    (gives_mul hx hx' one 1 _).bind fun bits hb => ?_
  replace hb : Has r bits 12 bitFactor 1 (whole fun s => bit σ s.2) :=
    hb.cast rfl rfl (whole_mul (fun s => σ s.2) fun s => σ (partner 0 s.2))
  refine .bind (.each (p := fun g c => Has r c 12 bitFactor 1 (whole (group (bit σ) g))) fun g =>
    .bind (gives_mask hb (m := fun s => if Picks g s then 1 else 0) fun s => ?_) fun c hc => ?_) fun c hc => ?_
  · by_cases h : Picks g s
    · exact (if_pos h).trans (by simp [h])
    · exact (if_neg h).trans (by simp [h])
  · replace hc : Has r c 12 bitFactor 1 (whole (kept (bit σ) g)) :=
      hc.cast rfl rfl (congrArg whole (funext fun s => by simp [kept]))
    obtain rfl | rfl | rfl := (by decide : ∀ g : Fin 3, g = 0 ∨ g = 1 ∨ g = 2) g
    · exact .pure (hc.cast rfl rfl (funext fun s => by simp [whole, group, along_zero]))
    · exact (gives_z4 hc one).bind fun _ h => gives_slide h one (by norm_num : 1 < 7)
    · exact (gives_z2 hc one).bind fun _ h => gives_slide h one (by norm_num : 2 < 7)
  refine (gives_add (hc 0) (hc 1)).bind fun _ h1 => (gives_add h1 (hc 2)).bind fun _ h2 =>
    (gives_run (n := ∑ g, group (bit σ) g) (l := 12)
      (h2.cast rfl rfl (by rw [whole_add, whole_add, Fin.sum_univ_three])) one).bind fun y hy => ?_
  have last := product hσ
  generalize run (∑ g, group (bit σ) g) = Y at hy last
  refine .bind (.each (p := fun i c => Has r c 12 bitFactor 1 (whole fun s => Y (s.1, s.2.1, hop s.2.2 i.succ)))
    fun i => ?_) fun image hi => ?_
  · obtain rfl | rfl | rfl | rfl := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i <;>
      simp only [Fin.reduceSucc, hop_eq]
    exacts [(gives_slide hy one (by norm_num : 5 < 7) :), (gives_slide hy one (by norm_num : 6 < 7) :),
      (gives_k96 hy one :), (gives_flip hy one :)]
  have all (i : Fin 5) : Has r (![y, image 0, image 1, image 2, image 3] i) 12 bitFactor 1
      (whole fun s => Y (s.1, s.2.1, hop s.2.2 i)) := by
    obtain rfl | rfl | rfl | rfl | rfl := (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
    exacts [hy.cast rfl rfl (by simp only [hop_eq]), hi 0, hi 1, hi 2, hi 3]
  refine .bind (.each (p := fun i c => Has r c 11 (bitFactor / gone 12 1) 1 (whole (factorAt Y i))) fun i =>
    .bind (gives_affine (all i) (k := fun s => if Inside s then 385 else 0)
      (m := fun s => if Inside s then (if s.2.2.val / 2 ^ (4 - i.val) % 2 = 0 then 385 else 384) else 0)
      (fun s => ?_) fun s => ?_) fun _ hc => (gives_rescale hc one 1).mono fun _ x => x.cast rfl rfl
      (congrArg whole (funext fun s => by by_cases h : Inside s <;> simp [factorAt, half, h]))) fun c hc => ?_
  · by_cases h : Inside s
    · exact (if_pos h).trans (by simp only [if_pos h]; split_ifs <;> norm_num)
    · exact (if_neg h).trans (by simp [h])
  · by_cases h : Inside s
    · exact (if_pos h).trans (by simp [h, hy.factor])
    · exact (if_neg h).trans (by simp [h])
  exact (gives_mul (hc 0) (hc 1) one 1 _).bind fun _ ha => (gives_mul (hc 2) (hc 3) one 1 _).bind fun _ hb =>
    (gives_mul ha hb one 1 _).bind fun _ hab => (gives_mul hab (hc 4) one 2 _).mono fun _ x =>
    ⟨lastFactor, last_factor, (x.cast rfl rfl (by simp only [whole_mul])).congr (near_whole last)⟩
end Graupel.Proof.Noise.Slots.OneHot
