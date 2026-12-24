import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufCount
import Rime.Estimates.Repair.Statement.Identity
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {free : Bool}
theorem served_eq (c : Call T) (h : ∀ n o q, c ≠ .spare n o q) (s : Now T) : served free c s = Shell.serve c s := by
  cases c <;> first | rfl | exact (h _ _ _ rfl).elim
theorem served_cases (c : Call T) (s : Now T) : served free c s = Shell.serve c s ∨
    ∃ n o q, ∃ e : c = .spare n o q, served free c s = e ▸ pure (s.1.spared True n o q, s) := by
  cases c
  case spare n o q => cases free; exacts [.inl rfl, .inr ⟨n, o, q, rfl, rfl⟩]
  all_goals exact .inl rfl
theorem toEufAt_false : toEufAt false T = toEuf T :=
  congrArg (fun h => ({ toEuf T with host := h } : ToEuf T)) (funext₂ fun x s => by cases x <;> rfl)
theorem cnt_served (fit : Keygen.Fit T C' ld w) (x : Call T) (s : Now T) : Cnt (served free x s) (work G w) 1 := by
  obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := free) x s <;> rw [e]
  exacts [cnt_serve fit x s, cnt_pure _]
theorem lift_one (x : Call T) (m : ℕ) (c) : Law.Calls (fun _ => true) (liftR (T := T) (if x.isOra then call else fresh m) c) 1 ∧
    Law.Calls (onBelow fun _ => true) (liftR (T := T) (if x.isOra then call else fresh m) c) (onBelow (fun _ => true) c).toNat := by
  rcases c with c | z
  · exact ⟨fun _ _ => calls_one _, fun _ _ => calls_one _⟩
  · split_ifs
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
    · simp only [liftR]; unfold fresh; split <;> first | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem freshShape (fit : Keygen.Fit T C' ld w) :
    (toRedraw free T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
    (toRedraw free T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
    (toRedraw free T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1 := by
  obtain ⟨a, b, c⟩ := eufShape G T C' ld w fit
  refine ⟨⟨fun s x o => ?_, a.weigh⟩, ⟨b.first, fun x s _ _ => ?_, b.last⟩, ⟨c.first, fun x s _ _ => ?_, c.last⟩⟩
  · cases x
    case ora z => exact congrArg (Prog.via (liftR call)) (a.host s _ o)
    all_goals cases o
  · exact spends_of (calls_less (Law.calls_mono (calls_via (k := 1) (cnt_served fit x s).1 fun c => (lift_one x _ c).1) (by omega)))
      (leaves_true _)
  · exact spends_of (calls_via (k := 1) (cnt_served fit x s).3 fun c => Law.calls_mono (lift_one x _ c).2 (by omega)) (leaves_true _)
end Rime.Estimates.Repair.Still.Identity
