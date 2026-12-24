import Refine.MoulinSealedBound.Moves.Filed.Witness
import Refine.MoulinSealedBound.Moves.Filed.Proof
import Refine.MoulinSealedBound.Moves.Witness.Limits
/-! # The witness and the controls hold -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.Making.Filed (Notes Holds Moving serve stepping)
open Refine.Moulin (Tables part)
variable {G : Setup} {β γ : Type} {T : Site} {X : Tables}
set_option exponentiation.threshold 2100
theorem met_holds : Met := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨Limits.big, ⟨fun _ => List.replicate 96 0, .ofNat 256⟩, ByteMove.Wit.plainKem, ⟨big_laid, fun _ => List.length_replicate,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩, fun _ => (by decide : 0 < 128), ByteMove.Wit.plain_fail, plain_spread,
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e), fun ρ h => ?_, rfl, rfl, rfl,
    ⟨⟨big_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, Limits.big]⟩, by norm_num [own, Limits.big]⟩⟩
  · have := Limits.big_mem hi; have := Limits.big_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · interval_cases ρ
    exacts [⟨Limits.big_card.1, rfl, Limits.big_card.2.2.1⟩, ⟨Limits.big_card.2.1, rfl, Limits.big_card.2.2.2⟩]
variable (T X) in
abbrev law (p : Moving T X.K G β) (w : World G) : PMF (β × World G) := lawWith (fun x w => .pure (World.move T X x w)) (p.via (lower T X.K)) w
theorem law_low (p : Moulin.Proof.Box.X β) (k : β → Moving T X.K G γ) (w : World G) :
    law T X (Making.Filed.asking ((low (G := G) p).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) >>= k) w = (fixed (table (G := G) X) (low p)).bind fun a => law T X (k a) w := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => law T X (k a) w).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z f ih => exact (PMF.pure_bind ..).trans (ih _)
theorem law_fn (f : Fun) (k : f.Ans → Moving T X.K G γ) (w : World G) : law T X (Making.Filed.asking (fn f) >>= k) w = law T X (k (X.fn f)) w := PMF.pure_bind ..
theorem law_step (i run x) (s : Notes) (w : World G) : let y := World.move T X (.step i run x) w
    law T X (stepping i run x s >>= back) w = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·)).toList ++ s.seen }), y.2) :=
  (PMF.pure_bind ..).trans (by cases (World.move T X (.step i run x) w).1 <;> rfl)
theorem tests : Tests := fun G T X w s i run p task period seed key => by
  refine ⟨fun known report σ => ?_, ?_, fun r h => ?_⟩
  · intro v
    have e : law T X (serve false (.join i run p task period seed key known report σ) s >>= back) w = v.bind fun a =>
        law T X ((if ¬ (false ∧ s.bad.isSome) ∧ a ∧ Brief [report] ∧ (∃ z ∈ s.seen, z.2 = known) ∧ Holds s.cx report (part task 5, key) then
          Making.Filed.starting false i run (.open p task period seed <| some ·) (part task 5, key)
            ⟨known, report, (s.filed.lookup (255 :: List.ofFn (X.hashOf "holds" [report]))).getD report, X.hashOf "holds" [report], σ, s.cx⟩ s else pure (none, s)) >>= back) w :=
      (congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))
    refine ⟨fun h => ?_, fun h c b k u m => ?_⟩
    · rw [served, offer]; split
      swap; · rfl
      refine e.trans (h.elim (fun h => ?_) fun h => ?_)
      · rw [h, PMF.pure_bind, if_neg (by simp)]; rfl
      · refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..)
        rw [if_neg fun u => by obtain ⟨z, m, e⟩ := u.2.2.2.1; exact h z m e]; rfl
    · rw [served, offer, if_pos c]
      refine e.trans ?_
      rw [h, PMF.pure_bind, if_pos ⟨by simp, trivial, b, k, u⟩, Making.Filed.starting, if_pos m]
      exact law_step i run (.inr (.open p task period seed (some key))) s w
  · rw [served, offer]; split
    swap; · rfl
    show law T X (serve false (.move (.step i run _)) s >>= back) w = _
    rw [serve, if_pos (.inr (.inl rfl))]; rfl
  · rw [served, offer]; split
    swap; · rfl
    show law T X (serve false (.move (.step i run _)) s >>= back) w = _
    rw [serve, if_pos (.inr (.inr ⟨r, rfl, h⟩))]; rfl
theorem tells : Tells := fun G T X w s i run => by
  dsimp only
  refine ⟨fun p task period seed key known report σ => ⟨fun h => ?_, fun v c b k u => ⟨fun n => ?_, fun z n f => ?_⟩⟩, fun r report => ⟨fun h => ?_, fun h => ?_⟩, fun r h => ?_, fun x c h => ?_,
    fun _ => PMF.pure_bind .., fun _ => PMF.pure_bind .., fun _ => PMF.pure_bind ..⟩
  · rw [served, offer]; split
    swap; · rfl
    refine ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..))
    rw [if_neg fun u => h u.2.2.2.2]; rfl
  · rw [served, offer, if_pos c]
    refine ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))).trans ?_
    erw [v, PMF.pure_bind]
    rw [if_pos ⟨by simp, trivial, b, k, u⟩, Making.Filed.starting]
    erw [if_neg (show (part task 5, key) ∉ s.seen from fun m => n _ m u), (List.find?_eq_none.2 fun z m => by simpa using n z m : s.seen.find? (Holds s.cx report ·) = none)]
    exact law_step i run (.inr (.open p task period seed (some key))) _ w
  · rw [served, offer, if_pos c]
    refine ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))).trans ?_
    erw [v, PMF.pure_bind]
    rw [if_pos ⟨by simp, trivial, b, k, u⟩, Making.Filed.starting]
    erw [if_neg n, f]
    exact law_step i run (.inr (.open p task period seed (some z.2))) _ w
  · show law T X (serve false (.approve i run r report) s >>= back) w = _
    refine ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_fn ..)).trans ?_
    dsimp only
    rw [if_neg fun u => h u.2]; rfl
  · show law T X (serve false (.approve i run r report) s >>= back) w = _
    refine ((congrArg (law T X · w) (LawfulMonad.bind_assoc ..)).trans (law_fn ..)).trans ?_
    dsimp only
    rw [if_pos ⟨by simp, h⟩]
    exact law_step i run (.inl (.sign r)) _ w
  · rw [served, offer, if_pos (show Short (G := G) (.inl (.sign r)) from trivial)]
    show law T X (serve false (.move (.step i run _)) s >>= back) w = _
    rw [serve, if_neg (by simp [joining, h])]
    exact law_step i run (.inl (.sign r)) s w
  · rw [served, offer, if_pos c]
    show law T X (serve false (.move (.step i run _)) s >>= back) w = _
    rw [serve, if_neg (by simp [h])]
    exact law_step i run (.inr x) s w
end Refine.MoulinSealedBound.Moves.Filed
