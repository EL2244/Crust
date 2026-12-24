import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.KeptBlocks
import Cost.Statement.Terms
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Cost Cost.Kept
noncomputable section
namespace Rime.Counted.Kept.Library.Sound
open Classical Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit
variable {β γ : Type} {E : Library} {w : Table} {b c c' : Code} {v : Val}

theorem fixed_eq (f : Val ⊕ ℕ × Val → Val) (p : Run β) : Kept.fixed (some ∘ f) p = fixedBy f p := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask x _ ih => exact ih _
theorem fixed_bind (p : Run β) (k : β → Run γ) : Kept.fixed w (p.bind k) = (Kept.fixed w p).bind fun b => Kept.fixed w (k b) := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask x k ih =>
    change (w x).bind _ = ((w x).bind _).bind _
    rcases w x with _ | r
    exacts [rfl, ih r]
theorem fst_pair (a b : Val) : (pair a b).fst = a := rfl
theorem snd_pair (a b : Val) : (pair a b).snd = b := rfl
theorem value_id : value E w .id v = some v := rfl
theorem value_fst : value E w .fst v = some v.fst := rfl
theorem value_snd : value E w .snd v = some v.snd := rfl
theorem value_num (n : ℕ) : value E w (.num n) v = some (num n) := rfl
theorem value_op (o : _root_.Cost.Op) : value E w (.op o) v = some (o.run v.fst v.snd).1 := rfl
theorem value_ask : value E w .ask v = w (.inl v) := by
  change Option.map _ ((w _).bind _) = _
  rcases w (.inl v) with _ | _ <;> rfl
theorem value_keep (j : ℕ) : value E w (.keep j) v = w (.inr (j, v)) := by
  change Option.map _ ((w _).bind _) = _
  rcases w (.inr (j, v)) with _ | _ <;> rfl
theorem value_comp : value E w (.comp c c') v = (value E w c' v).bind (value E w c) := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases Kept.fixed w (run E c' v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  change _ = Option.map _ (Kept.fixed w (run E c x))
  rcases Kept.fixed w (run E c x) with _ | _ <;> rfl
theorem value_pair : value E w (.pair c c') v = (value E w c v).bind fun x => (value E w c' v).map (pair x) := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases Kept.fixed w (run E c v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  rcases Kept.fixed w (run E c' v) with _ | _ <;> rfl
theorem value_ite : value E w (.ite b c c') v = (value E w b v).bind fun x => if x = num 0 then value E w c' v else value E w c v := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases Kept.fixed w (run E b v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  change _ = ite _ _ _
  by_cases h : x = num 0
  · simp only [h, if_true]; rcases Kept.fixed w (run E c' v) with _ | _ <;> rfl
  · simp only [h, if_false]; rcases Kept.fixed w (run E c v) with _ | _ <;> rfl
end Rime.Counted.Kept.Library.Sound
