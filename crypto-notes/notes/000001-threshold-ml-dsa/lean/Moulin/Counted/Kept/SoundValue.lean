import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.KeptBlocks
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
namespace Cost.Kept.Sound
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit
variable {β γ : Type} {E : Library} {w : Table} {b c c' : Code} {v : Val}

theorem fixed_bind (p : Run β) (k : β → Run γ) : fixed w (p.bind k) = (fixed w p).bind fun b => fixed w (k b) := by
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
theorem value_op (o : Op) : value E w (.op o) v = some (o.run v.fst v.snd).1 := rfl
theorem value_ask : value E w .ask v = w (.inl v) := by
  change Option.map _ ((w _).bind _) = _
  rcases w (.inl v) with _ | _ <;> rfl
theorem value_keep (j : ℕ) : value E w (.keep j) v = w (.inr (j, v)) := by
  change Option.map _ ((w _).bind _) = _
  rcases w (.inr (j, v)) with _ | _ <;> rfl
theorem value_comp : value E w (.comp c c') v = (value E w c' v).bind (value E w c) := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases fixed w (run E c' v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  change _ = Option.map _ (fixed w (run E c x))
  rcases fixed w (run E c x) with _ | _ <;> rfl
theorem value_pair : value E w (.pair c c') v = (value E w c v).bind fun x => (value E w c' v).map (pair x) := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases fixed w (run E c v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  rcases fixed w (run E c' v) with _ | _ <;> rfl
theorem value_ite : value E w (.ite b c c') v = (value E w b v).bind fun x => if x = num 0 then value E w c' v else value E w c v := by
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  unfold value
  rcases fixed w (run E b v) with _ | ⟨x, m⟩
  · rfl
  refine (congrArg (Option.map _) (fixed_bind ..)).trans ?_
  change _ = ite _ _ _
  by_cases h : x = num 0
  · simp only [h, if_true]; rcases fixed w (run E c' v) with _ | _ <;> rfl
  · simp only [h, if_false]; rcases fixed w (run E c v) with _ | _ <;> rfl
theorem rows_at {t : Shape} : ∀ {n i : ℕ} {v : Val}, (rows n t).Holds v → i < n → t.Holds (snd^[i] v).fst
  | _ + 1, 0, .pair .., h, _ => h.1
  | n + 1, i + 1, .pair _ y, h, e => rows_at (n := n) (i := i) (v := y) h.2 (Nat.lt_of_succ_lt_succ e)
  | _ + 1, _, .num _, h, _ => h.elim
theorem poly_holds {ρ : ℕ} {A : Val} (h : (answer ρ 1).Holds A) (i : Val) : (rows 256 (.bits 23)).Holds (poly i A) :=
  rows_at (n := 5) (rows_at (n := 6) h (by omega)) (by omega)
end Cost.Kept.Sound
