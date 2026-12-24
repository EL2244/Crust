import MoulinMajority.Proof.Findings.GoodSure
import MoulinMajority.Proof.Programs.MakeNum
noncomputable section
namespace MoulinMajority.Find
open Classical Finset
open Moulin (Fp)
variable {β : Type} {v : Dealt}

theorem sureW_of_sem {last : List (List Fp) → Prop → β → Prop} : ∀ {p : Program Affine β}, SureW v (fun _ => True) p →
    p.Sem v last → SureW v (fun b => ∃ ys P, P ∧ last ys P b) p
  | .done _, _, hs => ⟨[], True, trivial, hs⟩
  | .fail, h, _ => h.elim
  | .step _ _, h, hs => fun r h1 h2 => SureW.mono (fun _ ⟨_, _, hP, hl⟩ => ⟨_, _, ⟨h2, hP⟩, hl⟩)
      (sureW_of_sem (h r h1 h2) (hs r h1))

theorem sure_round : ∀ l : List (Affine × Affine), SureW v (fun _ => True) (mergeRound l)
  | _ :: _ :: l => SureW.map (fun _ _ => trivial) (SureW.par (SureW.mono (fun _ _ => trivial) sureW_times) (sure_round l))
  | [] => trivial
  | [_] => trivial

theorem sure_rounds : ∀ (r : ℕ) (l : List (Affine × Affine)), SureW v (fun _ => True) (mergeRounds r l)
  | 0, _ => trivial
  | r + 1, l => SureW.bind (fun l' _ => sure_rounds r l') (sure_round l)

theorem sure_less (x : Num Affine) (k : ℕ) : SureW v (fun _ => True) (x.less k) :=
  SureW.map (fun _ _ => trivial) (sure_rounds 5 _)

theorem less_post (x : Num Affine) (k : ℕ) :
    SureW v (fun z => read v z = ((roundV^[5] ((x.segments k).map (progEvalPair v))).headD 0).1) (x.less k) :=
  SureW.mono (fun _ ⟨_, _, _, h⟩ => h) (sureW_of_sem (sure_less x k) (sem_less x k fun _ _ _ _ _ h => h))

end MoulinMajority.Find
