import Rime.BoundSessions.Proof.Bound.RowKey
import Rime.BoundSessions.Proof.ExpandA.Plan
import Rime.Proof.ExpandA.ShapeBase
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Data)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (mark)
export Common.Hop (spends_mono)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (Full Off Spot expand_calls of off_bind off_each off_via read spends_after spends_fmap spends_via)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {α β : Type}
abbrev Under' (T : Signer G) := Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G
def Slot (z : Ora T ⊕ Cell G) : Prop := ∃ rho, z = .inl (.a rho)
def Slot' (z : Under' T) : Prop := ∃ rho, z = .inr (.inr (.inl (.a rho)))
theorem via_off {rho₀ : Key} {p : Prog (Under' T) (Two Dealt.Call.Reply (Two Nothing (Below T))) α} (h : Off Slot' p) :
    p.via (streamed rho₀) = right (V₀ := fun _ : Spot => Full) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask y k ih =>
    have e := funext fun r => ih r (h.2 r)
    rcases y with y | e' | z | z
    · exact congrArg (Prog.ask _) e
    · exact e'.elim
    · cases z
      case a rho => exact (h.1 ⟨rho, rfl⟩).elim
      all_goals exact congrArg (Prog.ask _) e
    · exact congrArg (Prog.ask _) e
theorem off_base {x : Point G} : Off Slot (base (T := T) (.h x)) := ⟨nofun, fun _ => trivial⟩
theorem off_cell {x : Cell G} : Off Slot (cell (T := T) x) := ⟨nofun, fun _ => trivial⟩
theorem off_image (lv V j x) : Off Slot (readImage (T := T) lv V j x) := by
  unfold readImage; split_ifs
  · exact off_bind off_base fun _ => off_bind off_cell fun _ => trivial
  · exact off_base
theorem off_read (lv) (s : Box' T) (x : Point G) : Off Slot (Keygen.read C' ld lv s x) := by
  cases x <;> simp only [Keygen.read] <;> first | exact off_base | skip
  case rho V c =>
    split
    · split_ifs
      · refine off_bind (off_each fun j => ?_) fun _ => ?_ <;> split_ifs <;> first | trivial | exact off_base | exact off_cell
      · exact off_cell
      · exact off_base
    · exact off_base
  all_goals (repeat' split) <;> first | exact off_base | exact off_cell | exact off_image .. | trivial
theorem off_right {p : End T α} (h : Off (fun y => ∃ z, y = .inr z ∧ Slot z) p) : Off Slot' (right (V₀ := Nothing) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with y | z
    · exact ⟨nofun, fun r => ih r (h.2 r)⟩
    · exact ⟨fun ⟨rho, e⟩ => h.1 ⟨z, rfl, rho, by injection e with e; injection e⟩, fun r => ih r (h.2 r)⟩
theorem off_reads (d : Data G) (z : Ora T) (h : Plain (.ora z)) : Off Slot' (readsOf C' ld d (.ora z)) := by
  refine off_right ?_
  cases z
  case a rho => exact (h rho rfl).elim
  case h x => exact off_via (off_read ..) fun y u => ⟨fun ⟨z, e, v⟩ => u (by cases e; exact v), fun _ => trivial⟩
  all_goals exact ⟨nofun, fun _ => trivial⟩
theorem streamed_all (o : Dealt.Call T → Bool) (rho₀ : Key) (y : Under' T) :
    Law.Calls (Sum.elim o fun _ => true) (streamed rho₀ y) (30 * (Sum.elim o (fun _ => true) y).toNat) := by
  rcases y with y | e | z | z
  · exact ⟨by simp only [Sum.elim_inl]; omega, fun _ => trivial⟩
  · exact e.elim
  · cases z
    case a rho =>
      simp only [streamed]; split_ifs
      · exact ⟨by simp, fun _ => trivial⟩
      · exact expand_calls (n := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) rho
    all_goals exact ⟨by simp, fun _ => trivial⟩
  · exact ⟨by simp, fun _ => trivial⟩
theorem streamed_below (o : Dealt.Call T → Bool) (rho₀ : Key) (y : Under' T) :
    Law.Calls (onBelow o) (streamed rho₀ y) (1 * (onBelow o y).toNat) := by
  rcases y with y | e | z | z
  · exact ⟨by simp, fun _ => trivial⟩
  · exact e.elim
  · cases z
    case a rho =>
      simp only [streamed]; split_ifs
      · exact ⟨by simp, fun _ => trivial⟩
      · exact expand_calls (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) rho
    all_goals exact ⟨by simp, fun _ => trivial⟩
  · exact ⟨by simp, fun _ => trivial⟩
theorem patch_calls (c : Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Bool) {k : ℕ} (u : ∀ z, (c (.inr z)).toNat ≤ k) (rho A) :
    Law.Calls c ((patch (T := T) rho A).via (R' := Two Dealt.Call.Reply (Side T)) fun z => .ask (.inr z) .ret) (k * 30) :=
  calls_via (c := fun _ => true) (n := 6 * (5 * 1)) (calls_each fun _ => calls_each fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    fun z => by exact ⟨by simpa using u z, fun _ => trivial⟩
theorem planted_steps {r : ℕ} {Inv} {c c' k n} (e : ℕ) (v : ∀ z, (c' (.inr z)).toNat ≤ e)
    (u : ∀ rho₀ y, Law.Calls c' (streamed (T := T) rho₀ y) (k * (c y).toNat))
    (h : (toDealt T C' ld r).Steps Call.isOra c Inv n) : (planted T C' ld r).Steps mark c' (Inv ·.1) (e * 30 + k * n) :=
  ⟨fun i => spends_after (patch_calls c' v ..) fun _ => spends_fmap (spends_via (u _) (h.first i)), fun
    | .x _, _, e, _ => (e rfl).elim
    | .send y _, s, e, v => spends_mono (spends_fmap (spends_via (u _) (h.host y s.1 e v))) (by omega),
    fun a s v => Law.calls_mono (calls_via (h.last a s.1 v) (u _)) (by omega)⟩
end Rime.BoundSessions.Wide
