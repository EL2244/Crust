import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Lift
open Finset Graupel.Proof.Rows
open Graupel (Spot)

theorem cycle_zero (s : Spot) : shiftRow 0 s = s := Prod.ext (Fin.ext (by simp [shiftRow]; omega)) rfl
theorem cycle_five (i : Fin 10) (s : Spot) : shiftRow i (shiftRow 5 s) = shiftRow (i + 5) s :=
  Prod.ext (Fin.ext (by simp [shiftRow, Fin.val_add]; omega)) rfl
def shifted (a b : Spot → ℤ) (i : Fin 10) (s : Spot) : ℤ := (if i.val < 5 then a else b) (shiftRow (.ofNat 10 (i % 5)) s)
def half (a b : Spot → ℤ) (q : Fin 4) (s : Spot) : ℤ :=
  ∑ i : Fin 10, mixerSign (q / 2) (i / 5) (.ofNat 10 (i % 5 + 5 * (q % 2))) * shifted a b i s
theorem halves (a b : Spot → ℤ) : golayStage (a, b) = (fun s => half a b 0 s + half a b 1 (shiftRow 5 s),
    fun s => half a b 2 s + half a b 3 (shiftRow 5 s)) := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
    simp [golayStage, half, shifted, mixerSign, cycle_five, Fin.sum_univ_succ, Fin.ofNat] <;> ring
def folded (m : ArrayPair) (i : ℕ) : ArrayPair := (List.range i).foldl (fun m k => butterfly m (.ofNat 9 k)) m
theorem folded_succ (m) {i} (hi : i < 9) : folded m (i + 1) = butterfly (folded m i) ⟨i, hi⟩ := by
  rw [← show Fin.ofNat 9 i = ⟨i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]; simp only [folded, List.range_succ, List.foldl_concat]
theorem folded_nine (m) : folded m 9 = (List.finRange 9).foldl butterfly m := by
  rw [show List.finRange 9 = (List.range 9).map (Fin.ofNat 9) by decide, List.foldl_map, folded]
def Both (r : Run) (m : Ct × Ct) (M : Fin 3 → ArrayPair) : Prop :=
  Has r m.1 9 1 4 (whole fun s => (M s.1).1 s.2) ∧ Has r m.2 9 1 4 (whole fun s => (M s.1).2 s.2)
variable [hF : Fact First]
attribute [local irreducible] mul each rescale Gives gone add sub apply down loop combine emit ptdot
theorem mix_gives {r x y} {a b : Slot → ℤ} (hx : Has r x 9 1 4 (whole a)) (hy : Has r y 9 1 4 (whole b)) : Gives r (mix x y)
    (Both r · fun z => (List.finRange 9).foldl butterfly (golayStage (fun q => a (z, q), fun q => b (z, q)))) := by
  have sx : slots (r.vs x.wire) = whole a := by simpa [Run.val, hx.factor] using hx.val
  have sy : slots (r.vs y.wire) = whole b := by simpa [Run.val, hy.factor] using hy.val
  refine (Gives.each (p := fun (i : Fin 10) w => slots (r.vs w) =
    whole fun s => shifted (fun q => a (s.1, q)) (fun q => b (s.1, q)) i s.2) fun i => ?_).bind fun shift hs =>
    (Gives.each (p := fun (q : Fin 4) c => Has r c 9 1 4 (whole fun s => half (fun q => a (s.1, q)) (fun q => b (s.1, q)) q
      (if q.val % 2 = 1 then shiftRow 5 s.2 else s.2))) fun q => ?_).bind fun part hp =>
    (gives_add (hp 0) (hp 1)).bind fun u hu => (gives_add (hp 2) (hp 3)).bind fun v hv => ?_
  · refine (gives_emit _).mono fun w hw => funext fun s => ?_
    have src : slots (r.vs (if i.val < 5 then x.wire else y.wire)) = whole (if i.val < 5 then a else b) := by
      split_ifs; exacts [sx, sy]
    by_cases k : i.val % 5 = 0
    · rw [if_pos k] at hw
      rw [show r.vs w = _ from hw, src]
      simp only [whole, shifted, k]; split_ifs <;> simp [cycle_zero]
    · rw [if_neg k] at hw
      have lt : i.val % 5 < 5 := by omega
      have := (moves (r.vs (if i.val < 5 then x.wire else y.wire)) s.1 s.2).2.1 ⟨i % 5, by omega⟩ (by simp; omega) (by simp; omega)
      simp only [Step.Clear, (by decide : ∀ k < 5, (Name.gol k).sub = false) _ lt, Bool.false_eq_true, if_false] at hw
      rw [hw]
      refine this.trans ?_
      rw [src]
      simp only [whole, shifted, Fin.ofNat, Nat.mod_eq_of_lt (show i.val % 5 < 10 by omega)]; split_ifs <;> rfl
  · refine (gives_combine _ _).bind fun w hw => (gives_down (a := { x with wire := w }) (v := whole fun s =>
      half (fun q => a (s.1, q)) (fun q => b (s.1, q)) q s.2) ⟨hx.level, hx.factor, hx.power, .of_eq ?_⟩ le_rfl 0).bind fun c hc => ?_
    · rw [Run.val, hx.factor, hw, slots_eq, List.map_ofFn, List.sum_ofFn]
      simp only [slots_eq] at hs
      exact funext fun s => by simp [hs, whole, half]
    · replace hc := hc.cast (show _ = 9 from rfl) (show _ = 1 by simp) rfl
      split_ifs
      exacts [gives_gol5 hc le_rfl, .pure hc]
  refine (Gives.loop (fun i m => Both r m fun z => folded (golayStage (fun q => a (z, q), fun q => b (z, q))) i) ?_ 9
    fun i hi m hm => ?_).mono fun m hm => by simpa only [folded_nine] using hm
  · exact ⟨hu.cast rfl rfl (funext fun s => by simp [whole, folded, halves]),
      hv.cast rfl rfl (funext fun s => by simp [whole, folded, halves])⟩
  · exact (gives_rs hm.2 le_rfl hi).bind fun g hg => (gives_sub hm.1 hg).bind fun d hd => (gives_add hm.1 hg).bind fun e he =>
      .pure ⟨he.cast rfl rfl (funext fun s => by simp [whole, folded_succ _ hi, butterfly]),
        hd.cast rfl rfl (funext fun s => by simp [whole, folded_succ _ hi, butterfly])⟩

open Classical in
theorem mask_gives {r s w} {σ : Spot → ℤ} (h : Has r s 10 signFactor 4 (alike σ)) {β} {k : Ct → Build β} {p}
    (hk : ∀ c, Has r { c with factor := s.factor } 9 signFactor 4 (whole fun z => if Used w z then σ z.2 else 0) → Gives r (k c) p) :
    Gives r (ptdot s [(s, plain 4 fun z => if Used w z then gone s.level 1 else 0)] >>= fun x => rescale x 1 >>= k) p := by
  refine (gives_ptmul h (near_plain _ _) near_zero).bind fun x hx => (gives_rescale hx le_rfl 1).bind fun c hc => hk c ?_
  refine (hc.relabel (.of_eq (funext fun z => ?_))).cast rfl h.factor rfl
  rw [h.factor, h.level]
  generalize gone 10 1 = g
  by_cases u : Used w z <;> simp [u, whole, alike, div_eq_mul_inv, ← Algebra.smul_def, smul_smul]
open Classical in
theorem nonce_gives : Mixed := fun r t sign n σ ht hs => by
  refine (mix_gives (ht 0) (ht 1)).bind fun m hm => (mix_gives (ht 2) (ht 3)).bind fun m' hm' => Gives.each
    (p := fun w x => Has r x 7 xFactor 4 (whole fun s =>
      if Used w s then Graupel.mix (fun j q => n j.castSucc (s.1, q)) w s.2 * σ w s.2 else 0)) fun w => ?_
  dsimp only
  refine mask_gives (hs w) fun c hc => ?_
  have last {x} {M : Slot → ℤ} (hx : Has r x (min 9 9) 1 4 (whole M)) : Gives r (mul x { c with factor := (sign w).factor } 2)
      (Has r · 7 xFactor 4 (whole fun s => if Used w s then M s * σ w s.2 else 0)) :=
    (gives_mul hx hc le_rfl 2 _).mono fun y hy => hy.cast rfl (by simp [xFactor]) (funext fun s => by simp [whole])
  fin_cases w
  exacts [(gives_add hm.1 hm'.1).bind fun x hx => last (hx.cast rfl rfl (funext fun s => by simp [whole, Graupel.mix])),
    (gives_add hm.2 hm'.2).bind fun x hx => last (hx.cast rfl rfl (funext fun s => by simp [whole, Graupel.mix])),
    (gives_sub hm.1 hm'.1).bind fun x hx => last (hx.cast rfl rfl (funext fun s => by simp [whole, Graupel.mix])),
    (gives_sub hm.2 hm'.2).bind fun x hx => last (hx.cast rfl rfl (funext fun s => by simp [whole, Graupel.mix]))]
end Graupel.Proof.Noise.Slots.Lift
