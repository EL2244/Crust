import Refine.MoulinHelpedSealed.ChosenMoves.Filed.Witness
import Refine.MoulinHelpedSealed.ChosenMoves.Filed.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Limits
/-! # The witness and the controls hold -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed (Notes Holds Shows Moving stepping)
open Refine.Helped (Tables part)
variable {G : Setup} {β γ : Type} {X : Tables}
set_option exponentiation.threshold 2100
abbrev roomy : Setup := { Limits.big with maxReshares := 2 ^ 64 }
theorem met_holds : Met := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨roomy, ⟨.ofNat 256⟩, ByteMove.Wit.plainKem, ⟨⟨big_laid.ok, big_laid.dense⟩,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_, fun _ => (by decide : 0 < 128), ByteMove.Wit.plain_fail, plain_spread,
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e), fun ρ h => ?_, rfl, rfl, rfl,
    ⟨⟨big_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, Limits.big]⟩, by norm_num [own, Limits.big]⟩⟩
  · have := Limits.big_mem hi; have := Limits.big_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · interval_cases ρ
    exacts [⟨Limits.big_card.1, rfl, Limits.big_card.2.2.1⟩, ⟨Limits.big_card.2.1, rfl, Limits.big_card.2.2.2⟩]
variable (X) in
abbrev law (p : Moving X.K G β) (w : World X.K G) : PMF (β × World X.K G) := lawWith (fun x w => .pure (World.move X x w)) (p.via (lower X.K)) w
theorem law_low (p : Moulin.Proof.Box.X β) (k : β → Moving X.K G γ) (w : World X.K G) :
    law X (Making.Filed.asking ((low (G := G) p).via (Making.oracle (fun _ => []) fun _ => [])) >>= k) w = (fixed (table (G := G) X) (low p)).bind fun a => law X (k a) w := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => law X (k a) w).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z f ih => exact (PMF.pure_bind ..).trans (ih _)
theorem law_fn (f : Fun) (k : f.Ans → Moving X.K G γ) (w : World X.K G) : law X (Making.Filed.asking (fn f) >>= k) w = law X (k (X.fn f)) w := PMF.pure_bind ..
theorem law_step (i run x) (s : Notes) (w : World X.K G) : let y := World.move X (.step i run x) w
    law X (stepping i run x s >>= back) w = .pure ((y.1, { s with seen := (y.1.bind fun z => z.stored.map (z.name, ·, z.about)).toList ++ s.seen }), y.2) :=
  (PMF.pure_bind ..).trans (by cases (World.move X (.step i run x) w).1 <;> rfl)
theorem tests : Tests := fun G X w s i run p task period seed key old new => by
  refine ⟨fun known report σ => ?_, ?_, fun r h => ?_⟩
  · intro v
    have e : law X (Making.Filed.serve false (.join i run p task period seed key known old report σ new) s >>= back) w = v.bind fun a =>
        law X ((if ¬ (false ∧ s.bad.isSome) ∧ a ∧ Brief [report, old] ∧ cohortIn report = List.ofFn (X.hashOf "cohort" [old]) ∧ (∃ z ∈ s.seen, z.2.1 = known) ∧ Holds report (part task 5) key then
          Making.Filed.starting false i run (fun k => .open p task period seed (some k) old new) (part task 5, key, old)
            ⟨known, old, report, ((s.filed.lookup (255 :: List.ofFn (X.hashOf "holds" [report]))).getD (old, report)).1, ((s.filed.lookup (255 :: List.ofFn (X.hashOf "holds" [report]))).getD (old, report)).2,
              X.hashOf "holds" [report], σ⟩ s else pure (none, s)) >>= back) w :=
      (congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans
        ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))))
    refine ⟨fun h => ?_, fun h c b o k u m => ?_⟩
    · rw [served, offer]; split
      swap; · rfl
      refine e.trans (h.elim (fun h => ?_) fun h => ?_)
      · rw [h, PMF.pure_bind, if_neg (by simp)]; rfl
      · refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..)
        rw [if_neg fun u => h.elim (fun h => by obtain ⟨z, m, e⟩ := u.2.2.2.2.1; exact h z m e) fun h => h u.2.2.2.1]; rfl
    · rw [served, offer, if_pos c]
      refine e.trans ?_
      rw [h, PMF.pure_bind, if_pos ⟨by simp, trivial, b, o, k, u⟩, Making.Filed.starting, if_pos m]
      exact law_step i run (.inr (.open p task period seed (some key) old new)) s w
  · rw [served, offer]; split
    swap; · rfl
    show law X (Making.Filed.serve false (.move (.step i run _)) s >>= back) w = _
    rw [Making.Filed.serve, if_pos (.inr (.inl rfl))]; rfl
  · rw [served, offer]; split
    swap; · rfl
    show law X (Making.Filed.serve false (.move (.step i run _)) s >>= back) w = _
    rw [Making.Filed.serve, if_pos (.inr (.inr ⟨r, rfl, h⟩))]; rfl
theorem tells : Tells := fun G X w s i run => by
  dsimp only
  refine ⟨fun p task period seed key known old report σ new => ⟨fun h => ?_, fun v c b o k u => ⟨fun n => ?_, fun z n f => ?_⟩⟩, fun r about report => ⟨fun h => ?_, fun h => ?_⟩, fun r h => ?_, fun x c h => ?_,
    fun _ => PMF.pure_bind .., fun _ => PMF.pure_bind .., fun _ => PMF.pure_bind ..⟩
  · rw [served, offer]; split
    swap; · rfl
    refine ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))))).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..))
    rw [if_neg fun u => h u.2.2.2.2.2]; rfl
  · rw [served, offer, if_pos c]
    refine ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))))).trans ?_
    erw [v, PMF.pure_bind]
    rw [if_pos ⟨by simp, trivial, b, o, k, u⟩, Making.Filed.starting]
    erw [if_neg (show (part task 5, key, old) ∉ s.seen from fun m => n _ m ⟨rfl, u⟩), (List.find?_eq_none.2 fun z m => by simpa using n z m : s.seen.find? (Shows old report ·) = none)]
    exact law_step i run (.inr (.open p task period seed (some key) old new)) _ w
  · rw [served, offer, if_pos c]
    refine ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_low ..)))))).trans ?_
    erw [v, PMF.pure_bind]
    rw [if_pos ⟨by simp, trivial, b, o, k, u⟩, Making.Filed.starting]
    erw [if_neg n, f]
    exact law_step i run (.inr (.open p task period seed (some z.2.1) old new)) _ w
  · show law X (Making.Filed.serve false (.approve i run r about report) s >>= back) w = _
    refine ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_fn ..)))).trans ?_
    rw [if_neg fun u => h u.2]; rfl
  · show law X (Making.Filed.serve false (.approve i run r about report) s >>= back) w = _
    refine ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans ((law_fn ..).trans ((congrArg (law X · w) (LawfulMonad.bind_assoc ..)).trans (law_fn ..)))).trans ?_
    rw [if_pos ⟨by simp, h⟩]
    exact law_step i run (.inl (.sign r)) _ w
  · rw [served, offer, if_pos (show Short (G := G) (.inl (.sign r)) from trivial)]
    show law X (Making.Filed.serve false (.move (.step i run _)) s >>= back) w = _
    rw [Making.Filed.serve, if_neg (by simp [joining, h])]
    exact law_step i run (.inl (.sign r)) s w
  · rw [served, offer, if_pos c]
    show law X (Making.Filed.serve false (.move (.step i run _)) s >>= back) w = _
    rw [Making.Filed.serve, if_neg (by simp [h])]
    exact law_step i run (.inr x) s w
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
