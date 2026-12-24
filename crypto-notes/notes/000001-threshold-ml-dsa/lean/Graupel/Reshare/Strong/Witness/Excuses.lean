import Graupel.Reshare.Strong.Witness.Marks
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: for each adversary, a release excuses a point -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_skip sure_all chance_zero)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q : Type} {R : Q → Type}
attribute [local irreducible] rings Tamper.Short AfterKeygen.dealing
set_option maxRecDepth 100000
theorem excuses_of (G : Course F R) (I : ((z : Oracles) → z.Ans) → G.σ → Prop) (start : ∀ g k κ x, I g (G.start k κ x).2)
    (move : ∀ g x s, I g s → Sure g (G.answer x s) fun r => I g r.2)
    (ends : ∀ g s, I g s → ∀ e ∈ G.ended s, ∃ W l, Whole g W l ∧ e = ⟨F, W.log, l⟩) (A) : G.success signedBare A = 0 := by
  have run (g) (p : Prog Q R (Forgery (types L kem.EK))) : ∀ s, I g s → Sure g (p.serve G.answer s) fun r => I g r.2 := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (move g x s u).bind fun r e => ih _ _ e
  have all (g) : Sure g (played G A) fun r => I g r.2 := sure_skip fun k => sure_skip fun y => run g _ _ (start ..)
  refine (success_played ..).trans (chance_zero _ fun g => (all g).bind fun r u => ?_)
  unfold ending
  cases e : G.ended r.2 with
  | none => exact id
  | some x =>
    obtain ⟨W, l, w, rfl⟩ := ends g _ u x e
    exact sure_map.2 ((sure_picked ..).mono fun _ e ⟨a, b, c⟩ => picks_some w.1 w.2 a b (e ▸ c))
theorem Dealt.excuses : Dealt.Excuses := fun _ _ _ F C A =>
  excuses_of (Strong.Dealt.course F C (Strong.Dealt.onCiphertexts F)) (fun g s => Whole g s.2.1 s.2.2) (fun _ _ _ _ => ⟨.cores F _ _ _, nofun⟩)
    (fun _ x s u => sure_map.2 ((u.move x (e := Release.entries F (fun i => (s.2.1.state i).1) x) fun _ => alive_dealt).mono fun _ v => v.1))
    (fun _ s u _ m => ⟨_, _, u, (Option.some.inj m).symm⟩) A
theorem Generated.excuses : Generated.Excuses := fun _ _ _ F C test A => by
  refine excuses_of (Strong.Generated.course F C test) (fun g s => ∀ κ h w l f, s.2 = .running κ h w l f → Whole g w l)
    (fun _ _ _ _ => nofun) (fun g x s u => ?_) (fun g s u e m => ?_) A
  · obtain ⟨⟨k, y⟩, s⟩ := s
    refine sure_map.2 ?_
    rcases x with (x | d) | c <;> rcases s with κ | κ | ⟨κ, h, w, l, f⟩
    · exact sure_map.2 (sure_all _ fun _ => nofun)
    · exact sure_map.2 (sure_all _ fun _ => nofun)
    · exact sure_map.2 (((u _ _ _ _ _ rfl).move x (e := AfterKeygen.entries F test κ (fun i => (w.state i).1) x) fun _ => alive_of).mono
        fun _ v _ _ _ _ _ e => by cases e; exact v.1)
    · exact u
    · rintro _ _ _ _ _ ⟨⟩
      refine ⟨?_, nofun⟩
      show Traced g _ (AfterKeygen.machines F _ _ _ _)
      rw [AfterKeygen.machines_naming]
      exact .cores ..
    · exact u
    exacts [fun _ _ => nofun, u, u]
  · obtain ⟨k, κ | κ | ⟨κ, h, w, l, f⟩⟩ := s
    · cases m
    · cases m
    simp only [Strong.Generated.course, Option.mem_def] at m
    split_ifs at m
    exact ⟨_, _, u _ _ _ _ _ rfl, (Option.some.inj m).symm⟩
end Graupel.Reshare.Strong.Control
