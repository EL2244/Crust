import Block.Engine.Proof.BaseEach
import Block.Engine.Proof.SoundPlan
import Moulin.Proof.Engine.SoundDrawn
open Common Common.Coin Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Dist.small Dist.small_size Dist.wide In_poly In_zero Part.sk Part.stride Part.uk Relation.stride
  Sound.len2_append Sound.mean_family_append Sound.mean_family_pair co_poly co_zero lawOf_elt_family lawOf_pure
  mem_support_family size_le_iff)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {Q' ι β : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))

def ownList (x : FirstDraws G) : Fin 4 → O := Fin.append (Fin.append ![x.w .sk, x.w .uk] x.e0) x.e1
theorem mean_drawn (exact : Bool) (j : Party G) {blk : Bool} (g : (Fin 4 → O) → (Fin 656 → O) → ℝ≥0∞) :
    mean (lawD exact (drawn j blk)) (fun x => g (ownList x) x.nz) =
      mean (lawD (G := G) exact (family fun _ : Fin 4 => elt 1 (draw .small))) fun v =>
        mean (lawD (G := G) exact (family fun _ : Fin 656 => elt 1 (draw (.wide 16 9062201101803)))) (g v) := by
  simp only [lawD_eq]
  rw [mean_family_append _ 3 1, mean_family_append _ 2 1]
  simp only [drawn, secrets, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const, ownList]
  rw [mean_family_pair (portLaw exact) _ (show Part.uk ≠ (Part.sk : Part G) by simp) (fun x y =>
    mean (lawOf (portLaw exact) (family fun _ : Fin 656 => elt 1 (draw (G := G) (Dist.wide 16 9062201101803)))) fun n =>
    mean (lawOf (portLaw exact) (family fun _ : Fin 1 => elt 1 (draw (G := G) Dist.small))) fun a2 =>
    mean (lawOf (portLaw exact) (family fun _ : Fin 1 => elt 1 (draw (G := G) Dist.small))) fun a3 =>
      g (Fin.append (Fin.append ![x, y] a2) a3) n)]
  have two (f : (Fin 2 → O) → ℝ≥0∞) : mean (lawOf (portLaw exact) (family fun _ : Fin 2 => elt 1 (draw (G := G) Dist.small))) f =
      mean (lawOf (portLaw exact) (elt 1 (draw (G := G) Dist.small))) fun x =>
        mean (lawOf (portLaw exact) (elt 1 (draw (G := G) Dist.small))) fun y => f ![x, y] := by
    rw [← mean_family_pair (portLaw exact) (fun _ : Fin 2 => elt 1 (draw (G := G) Dist.small)) (show (1 : Fin 2) ≠ 0 by simp)
      (fun x y => f ![x, y])]
    exact mean_congr _ fun u _ => congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [two]
  simp only [Part.stride, if_true]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun a2 _ => ?_
  rw [mean_comm]
theorem narrow_chance (exact : Bool) (D : Scene G) (j : Party G) :
    mean (lawD exact (drawn j D.L.block)) (fun x => if Narrow D x then 0 else 1) = long exact D.s := by
  have h0 (x : FirstDraws G) : ownList x 0 = x.w .sk := by
    show Fin.append _ _ (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 2))) = _
    simp only [Fin.append_left]; rfl
  have hl (x : FirstDraws G) : len2 (ownList x) = len2 ![x.w .sk, x.w .uk] + len2 x.e0 + len2 x.e1 := by
    rw [ownList, len2_append, len2_append]
  refine Eq.trans (mean_congr _ fun x _ => ?_) ((mean_drawn exact j fun v nz =>
    if Brief (fun k => nz k - cen π0 (pos Q (D.s.a k * v 0 + nz k))) ∧ len2 v ≤ 1120 ^ 2
    then (0 : ℝ≥0∞) else 1).trans ?_)
  · exact if_congr (by rw [Narrow, h0, hl]; rfl) rfl rfl
  rw [long, lawD_bind, mean_bind]
  refine mean_congr _ fun v _ => ?_
  rw [lawD_bind, mean_bind]
  exact mean_congr _ fun nz _ => by rw [lawD_pure, mean_pure]
theorem small_elt {d : ℕ} (hd : d ∣ 16384) (p : Prop) {y : O}
    (hy : y ∈ (lawOf (portLaw false) (if p then elt d (draw (G := G) .small) else pure 0)).support) :
    (In d y ∧ size y ≤ 48) ∧ (¬ p → y = 0) := by
  split_ifs at hy with hp
  · rw [lawOf_elt_family, PMF.mem_support_map_iff] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨⟨In_poly hd _, size_le_iff.2 fun i => ?_⟩, fun h => (h hp).elim⟩
    rw [co_poly]
    split_ifs with hi
    · have := (mem_support_family _).1 hv ⟨i / d, hi.2⟩
      rw [draw, lawOf_call] at this
      rw [nth, dif_pos hi.2]
      exact Dist.small_size this
    · simp
  · obtain rfl : y = 0 := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨⟨In_zero hd, size_le_iff.2 fun i => by simp [co_zero]⟩, fun _ => rfl⟩
theorem small_of_drawn (j : Party G) {blk : Bool} {x : FirstDraws G} (hx : x ∈ (lawD false (drawn j blk)).support) : Small j x := by
  simp only [lawD_eq, drawn, secrets, lawOf_bind, lawOf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨_, ⟨w, hw, e, he, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hx
  have hw := (mem_support_family _).1 hw
  have he := (mem_support_family _).1 he
  exact ⟨fun p => (small_elt (by cases p <;> simp [Part.stride]) _ (hw p)).1,
    fun l => (small_elt (by cases l <;> simp [Relation.stride]) _ (he l)).1,
    fun i hi e => (small_elt (by simp [Part.stride]) _ (hw (.rk i e))).2 hi⟩
theorem drawnHolds : Drawn := fun _ j => ⟨fun _ _ => small_of_drawn j, fun D => (narrow_chance false D j).le⟩
end MoulinBlock.Engine.Sound
