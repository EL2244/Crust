import Refine.OgiveGame.Proof.Opens.Open
/-! # Open and Take in both games -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval eval_map)
open Opens

theorem Three.same_take (b) : Three.Same (.take b) := fun _ _ g a x _ _ _ _ σ i R hi => by
  obtain ⟨e, o⟩ := takes_same (W := R.world) (R.holds i hi) (R.tidy i) (Three.answers a x) (Three.wire i) σ
    (fun k => { σ with keepers := update σ.keepers i k }) b fun pid c d sd =>
      (Three.ev_move g a x _ σ).trans (Three.ev_at g σ i (Ogive.takeBlock · pid c d sd))
  rw [← R.notes i] at e o
  refine ⟨(congrArg Prod.fst e :), ?_⟩
  rcases o with ⟨z, H⟩ | ⟨k, z, H⟩
  · exact z.symm ▸ R.still (.take b) (congrArg Prod.snd e :) H
  · exact z.symm ▸ R.at (.take b) (congrArg Prod.snd e :) H
theorem Three.same_open (b) : Three.Same (.open b) := fun _ _ g a x _ _ _ _ σ i R hi => by
  obtain ⟨e, o⟩ := opens_same (W := R.world) (R.holds i hi) (R.tidy i) (Three.answers a x) (Three.wire i) σ
    (fun _ k => { σ with keepers := update σ.keepers i k }) b fun cm sum _ =>
      (Three.ev_move g a x _ σ).trans (Three.ev_at g σ i (Ogive.open i · _ _ _ cm sum))
  rw [← R.notes i] at e o
  refine ⟨(congrArg Prod.fst e :), ?_⟩
  rcases o with ⟨-, z, H⟩ | ⟨k, z, H⟩
  · exact z.symm ▸ R.still (.open b) (congrArg Prod.snd e :) H
  · exact z.symm ▸ R.at (.open b) (congrArg Prod.snd e :) H
theorem Pairs.same_take (b) : Pairs.Same (.take b) := fun _ _ _ g a x _ _ _ _ σ i R hi _ => by
  obtain ⟨e, o⟩ := takes_same (W := R.world) (R.holds i hi) (R.tidy i) (Pairs.answers a x) (Pairs.wire i) σ
    (fun k => { σ with keepers := update σ.keepers i k }) b fun pid c d sd =>
      (Pairs.ev_move g a x _ σ).trans (Pairs.ev_at g σ i (Ogive.takeBlock · pid c d sd))
  rw [← R.notes i] at e o
  refine ⟨(congrArg Prod.fst e :), ?_⟩
  rcases o with ⟨z, H⟩ | ⟨k, z, H⟩
  · exact z.symm ▸ R.still (.take b) (R.used rfl _) (congrArg Prod.snd e :) H
  · exact z.symm ▸ R.at (.take b) (R.used rfl _) (congrArg Prod.snd e :) H
theorem Pairs.same_open (b) : Pairs.Same (.open b) := fun _ _ _ g a x _ _ s _ σ i R hi cap => by
  have same : s.attempts = σ.attempts := R.ideal.2.2.2.1
  obtain ⟨e, o⟩ := opens_same (W := R.world) (R.holds i hi) (R.tidy i) (Pairs.answers a x) (Pairs.wire i) σ
    (fun ok k => { σ with
      keepers := update σ.keepers i k, attempts := if ok then Pairs.opened (s.keepers i) s.attempts (.open b) else s.attempts }) b
    fun cm sum lk => (Pairs.ev_move g a x _ σ).trans (by
      rw [Ogive.Pairs.answer, if_pos (same ▸ cap), eval_map, Pairs.ev_at, same]
      show (_, if (eval g (openM i (σ.keepers i) _ _ _ cm sum lk)).1.isSome then _ else _) = _
      split <;> rfl)
  rw [← R.notes i] at e o
  refine ⟨(congrArg Prod.fst e :), ?_⟩
  rcases o with ⟨no, z, H⟩ | ⟨k, z, H⟩
  · exact z.symm ▸ R.still (.open b) ⟨same.symm.trans (if_neg fun c => Bool.false_ne_true ((congrArg Option.isSome no).symm.trans c)).symm,
      by split; exacts [cap, same ▸ R.capped]⟩ (congrArg Prod.snd e :) H
  · exact z.symm ▸ R.update (.open b) ⟨rfl, rfl, rfl⟩ ⟨rfl, by split; exacts [cap, same ▸ R.capped]⟩ (fun _ c => update_of_ne c ..)
      (congrArg Prod.snd e :) (by dsimp only; rw [update_self]; exact H) (R.log.more _)
end Refine.Ogive.Play
