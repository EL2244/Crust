import Block.Engine.Proof.FactsMapsQuad
import Moulin.Proof.Engine.SoundOpenLin
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.Lin Sound.Lin.minus Sound.Lin.plus Sound.lin1_fold Sound.lin1_lift Sound.lin1_low
  Sound.lin1_mul_left Sound.lin1_strand Sound.lin_at Sound.lin_ite Sound.lin_sum Sound.lin_zero)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {ι κ : Type} {N : ℕ}

variable {f f' : (ι → O) → O} {g : O → O}

attribute [local irreducible] strand low fold lift Z onCo uncell invQ
variable (D : Scene G)
theorem lin_plain (l : Relation G) : Lin fun w => D.plain w l := by
  cases l with
  | ua j i => exact lin_sum _ fun e _ => (lin_at _).times _
  | ub g =>
    exact (lin_sum _ fun j _ => lin_sum _ fun e _ => (lin_at _).times _).plus
      (((lin_ite _ (lin_at _) (lin_at _)).comp (lin1_strand (by norm_num) (Nat.mod_lt _ (by norm_num)))).smul _)
  | ca => exact (lin_at _).times _
  | cb g => exact (((lin_at _).times _).comp (lin1_low g)).plus ((lin_at _).smul _)
  | ko r => exact (((lin_at _).times _).plus ((lin_at _).times _)).plus ((lin_at _).smul _)
  | cl c => exact lin_zero
theorem lin_hide (k : Fin 42) : Lin fun w => D.hide w k := (((lin_at _).times _).comp (lin1_low k)).plus (lin_at _)
theorem lin_secret (s : Slot G) : Lin fun w => D.secret w s := by
  cases s with
  | ph k => exact ((lin_at _).times _).neg
  | sk => exact lin_at _
  | uk => exact lin_at _
  | e0 r => exact ((lin_at _).times _).neg
  | e1 r => exact (((lin_at _).smul _).minus ((lin_at _).times _)).neg
  | rk j i => exact lin_at _
  | e2 j i => exact (lin_plain D _).neg
  | e3 g => exact (lin_plain D _).neg
theorem lin_J (p : Fin 728) {sk : (ι → O) → O} {lk : Fin 1 → (ι → O) → O} (hs : Lin sk) (h : ∀ r, Lin (lk r)) :
    Lin fun w => D.J (sk w) (fun r => lk r w) p :=
  ((((hs.times _).times _).neg).minus ((hs.times _).comp (lin1_mul_left _))).minus ((h 0).times _)
theorem lin_weigh (l d : ℕ) {J : Fin 728 → (ι → O) → O} {ph : Fin 656 → (ι → O) → O} (hJ : ∀ p, Lin (J p))
    (h : ∀ k, Lin (ph k)) : Lin fun w => D.weigh l d (fun p => J p w) fun k => ph k w :=
  ((lin_sum _ fun p _ => (hJ p).times _).plus (lin_ite _ (lin_sum _ fun k _ => (h k).times _) lin_zero)).comp lin1_fold
theorem lin_map (l : Relation G) : Lin fun w => D.map w l := by
  cases l with
  | cl c =>
    refine Lin.minus (lin_ite _ (Lin.plus (lin_sum _ fun k _ => (lin_hide D _).neg.comp (lin1_lift _))
      (lin_sum _ fun s _ => (lin_secret D s).comp (lin1_lift _))) ?_) (lin_hide D _)
    exact lin_weigh D _ _ (fun p => lin_J D p (lin_at _) fun r => lin_at _) fun k => ((lin_at _).times _).neg
  | ua j i => exact lin_plain D (.ua j i)
  | ub k => exact lin_plain D (.ub k)
  | ca => exact lin_plain D .ca
  | cb k => exact lin_plain D (.cb k)
  | ko r => exact lin_plain D (.ko r)
end MoulinBlock.Engine.Sound
