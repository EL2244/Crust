import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Lift
open Graupel.Proof.Rows
variable [hF : Fact First]

theorem wires_give : Wired := fun r T n h => by
  refine (Gives.each fun i : Fin 3 => gives_add (h _) (h _)).bind fun p hp =>
    (Gives.each fun i => gives_z2 (hp i) le_rfl).bind fun o ho => (Gives.each fun i => gives_z4 (hp i) le_rfl).bind fun t ht =>
    (gives_add (hp 0) (ho 0)).bind fun a ha => (gives_add (ht 0) (hp 1)).bind fun b hb =>
    (gives_add (ho 1) (ht 1)).bind fun c hc => (gives_add (hp 2) (ho 2)).bind fun d hd => .pure fun j => ?_
  fin_cases j
  exacts [ha.cast rfl rfl (funext fun s => by simp [whole, wired]), hb.cast rfl rfl (funext fun s => by simp [whole, wired]),
    hc.cast rfl rfl (funext fun s => by simp [whole, wired]), hd.cast rfl rfl (funext fun s => by simp [whole, wired]),
    (ht 2).cast rfl rfl (funext fun s => by simp [whole, wired])]

theorem gives_scale {r a l f e v} (h : Has r a l f e v) (he : e ≤ 4) (k : ZMod P4) (l' f') :
    Gives r (lincomb [(a, k)] 0 l' f' e e) (Has r · l' f' e (k • v)) :=
  (gives_lincomb _ _ _ _ he).mono fun _ x => x.congr (by simpa using h.near.smul k)
omit hF in
theorem gone_two : gone 16 2 = gone 16 1 * gone 15 1 := Units.ext (by
  rw [Units.val_mul, gone_coe, gone_coe, gone_coe]; decide +kernel)
theorem coset_gives {r c f} {σ : Slot → ℤ} (h : Has r c 16 f 1 (whole σ)) :
    Gives r (cosetProduct c) (Has r · 14 1 1 (alike fun s => ∏ z, σ (z, s))) := by
  refine (gives_z2 h (by decide)).bind fun one h1 => (gives_z4 h (by decide)).bind fun two h2 =>
    (gives_mul h h1 (by decide) 1 _).bind fun first hf => (gives_scale h2 (by decide) _ _ _).bind fun a ha =>
    (gives_rescale ha (by decide) 1).bind fun b hb => (gives_mul hf hb (by decide) 1 _).mono fun x hx => ?_
  rw [h.level, hf.factor] at hx
  refine hx.cast rfl (by simp [gone_two, div_div]) (funext fun ⟨z, s⟩ => ?_)
  fin_cases z <;> simp [whole, alike, Fin.prod_univ_three] <;> ring

theorem signs_give : Paired := fun r u c hc h => by
  refine (gives_mul h h (by decide) 1 _).bind fun u2 h2 => (gives_scale h (by decide) _ _ _).bind fun a ha =>
    (gives_rescale ha (by decide) 1).bind fun odd ho => (gives_scale h (by decide) _ _ _).bind fun rest hr =>
    (gives_mulSum _ _ _ _ _ _ (by decide) (by simp [ho.factor]) (by simp [hr.factor])).bind fun first hf => ?_
  have four (s) : c s = 0 ∨ c s = 1 ∨ c s = 2 ∨ c s = 3 := by have := hc s; omega
  let u : Slot → ℤ := fun s => 707 ^ (c s).toNat
  have k1 : Near 1 (whole fun s => u s * u s * (354 * u s) + 416 * u s) (whole fun s => 1 - 2 * (c s / 2)) :=
    near_whole fun s => by rcases four s with k | k | k | k <;> simp only [u, k] <;> decide +kernel
  have k2 : Near 1 (whole fun s => u s * u s) (whole fun s => 1 - 2 * (c s % 2)) :=
    near_whole fun s => by rcases four s with k | k | k | k <;> simp only [u, k] <;> decide +kernel
  have hf := (hf.congr (.trans ?_ k1)).cast (show _ = 16 by rw [h2.level]; rfl) rfl rfl
  · refine (coset_gives hf).bind fun x hx => (gives_truncate (h2.congr (.trans (.of_eq ?_) k2)) _).bind fun v hv =>
      (coset_gives (hv.cast hf.level rfl rfl)).bind fun y hy => .pure ⟨hx, hy⟩
    exact funext fun s => by simp [whole, u]
  · refine .trans (by simpa using (h2.near.mul ho.near).add hr.near) (.of_eq (funext fun s => ?_))
    simp [whole, u, Algebra.smul_def, map_ofNat]; ring
end Graupel.Proof.Noise.Slots.Lift
