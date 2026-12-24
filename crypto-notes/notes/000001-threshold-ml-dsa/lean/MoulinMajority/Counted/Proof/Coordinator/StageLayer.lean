import MoulinMajority.Counted.Proof.Coordinator.StageLaw
import MoulinMajority.Proof.Combined.MetLayer
open Common Common.Hop Cost MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Log Play Question Aim End passed meet meeting)
variable {G : Setup} {α : Type} (k : Kit G)

abbrev Now (G : Setup) := Stage G × ByteBlame.CoordRuns G × Log G
def told (o : Out G) (m : ByteBlame.CoordRuns G) : Account G := ((o.1, o.2.1, o.2.2.1, m.2), o.2.2.2)
def Stage.hub (s : Stage G) (m : ByteBlame.CoordRuns G) : CoordinatorProg G (Account G × List ℕ) := (s.rest m).bind fun y => .ret (told y.1 y.2, y.2.1)
def Stage.question (m : ByteBlame.CoordRuns G) : Stage G → Option (Question G) | done _ => none | s => some (m, s.view)
def Stage.account (m : ByteBlame.CoordRuns G) : Stage G → Option (Account G) | done o => some (told o m) | _ => none
def Next.go (m : ByteBlame.CoordRuns G) (s : Log G) : Next G → Down G (Now G)
  | stop y => pure (y, m, s)
  | gather b l v opens x o => (fun r => (.gathered b l v opens r.1 o, r.2)) <$> sendLow k l.task x m s
def Stage.plan (a : ByteBlame.CorruptReply G) (s : Stage G) : Acts G (Next G) := s.step a >>= Entry.enter
def cutIn (a : ByteBlame.CorruptReply G) (s : Log G) : ByteBlame.CorruptReply G := { a with mute := a.mute ∪ s.cut }
def runOn (a : ByteBlame.CorruptReply G) (z : Now G) : Down G (Now G) :=
  (z.1.plan a).serve (logged k) { z.2.2 with cut := ∅ } >>= fun r => r.1.go k (z.1.mark a z.2.1) r.2
def resume (a : ByteBlame.CorruptReply G) (z : Now G) : Down G (Now G) := match z.1 with | .done _ => pure z | _ => runOn k (cutIn a z.2.2) z
def served : (x : Play G) → Now G → Down G (Play.Reply x × Now G)
  | .inl x, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> passed k z.2.1.1 x z.2.2
  | .inr a, z => (fun y => (y.1.question y.2.1, y)) <$> resume k a z
def staged (n : ℕ) : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim (Party G → Bytes) (Approvals.Reply (G := G)) (End G) where
  σ := Now G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, .first n, ([], ∅), {})
  host x z := (served k x z).via fun y => .ask (.inl y) .ret
  last a z := pure (a, z.1.account z.2.1, z.2.2.odd)

theorem hub_eq (n : ℕ) : coordinator n = (Stage.first (G := G) n).hub ([], ∅) := by
  refine congrArg (Prog.ask _) (funext fun a => ?_)
  change (Prog.bind _ _).bind _ = (Prog.bind (Prog.bind _ _) _)
  rw [bind_bind, bind_bind]; rfl
variable (f : CoordinatorProg G (Account G × List ℕ) → Log G → Down G α)
theorem upTo_hub (y : Stage G) (m s) : OnBytes.upTo k f (y.hub m) s = f (y.hub m) s := by cases y <;> rfl
theorem upTo_run (a : ByteBlame.CorruptReply G) (z : Now G) : OnBytes.upTo k f (((onLow (z.1.step a) >>= Entry.rest) (z.1.mark a z.2.1)).bind
    fun y => .ret (told y.1 y.2, y.2.1)) { z.2.2 with cut := ∅ } = (runOn k a z).bind fun y => f (y.1.hub y.2.1) y.2.2 := by
  rw [show (onLow (z.1.step a) >>= Entry.rest) = onLow (z.1.plan a) >>= Next.rest from by
    rw [Stage.plan, onLow_bind, LawfulMonad.bind_assoc]; exact bind_congr enter_eq]
  refine (congrArg (OnBytes.upTo k f · _) (bind_bind ..)).trans ((upTo_low ..).trans (Eq.trans ?_ (bind_bind ..).symm))
  refine congrArg _ (funext fun ⟨r, s⟩ => ?_)
  cases r with
  | stop y => exact upTo_hub ..
  | gather b l v opens x o =>
    exact (congrArg (OnBytes.upTo k f · _) (bind_bind ..)).trans ((upTo_sends ..).trans (Eq.symm ((bind_bind ..).trans
      (congrArg _ (funext fun r : Round G => (upTo_hub k f (.gathered b l v opens r.1 o) r.2.1 r.2.2).symm)))))
theorem meet_staged (p : Prog (Play G) Play.Reply α) (z : Now G) :
    meet k p (z.1.hub z.2.1) z.2.2 = (p.serve (served k) z).bind fun r => .ret (r.1, r.2.1.account r.2.2.1, r.2.2.2.odd) := by
  induction p generalizing z with
  | ret a => obtain ⟨y, m, s⟩ := z; cases y <;> rfl
  | draw p g ih => exact congrArg _ (funext fun b => ih b z)
  | ask x g ih =>
    refine Eq.trans ?_ (bind_bind ..).symm
    rcases x with x | a
    · refine (meet_call ..).trans (Eq.trans ?_ (bind_bind ..).symm)
      rw [show links (z.1.hub z.2.1) = z.2.1.1 from by obtain ⟨y, m, s⟩ := z; cases y <;> rfl]
      exact congrArg _ (funext fun r => ih r.1 (z.1, z.2.1, r.2))
    · refine Eq.trans ?_ (bind_bind ..).symm
      have e (y : Now G) : meet k (g (OnBytes.asked (y.1.hub y.2.1))) (y.1.hub y.2.1) y.2.2 = _ :=
        (congrArg (fun q => meet k (g q) _ _) (show OnBytes.asked (y.1.hub y.2.1) = y.1.question y.2.1 from by
          obtain ⟨y, m, s⟩ := y; cases y <;> rfl)).trans (ih _ y)
      obtain ⟨y, m, s⟩ := z
      cases y
      case done o => exact ih none (.done o, m, s)
      all_goals exact (upTo_run k (fun h s => meet k (g (OnBytes.asked h)) h s) _ (_, m, s)).trans (congrArg _ (funext e))
theorem staged_run (n : ℕ) (A : (Party G → Bytes) → Prog (Play G) Play.Reply Aim) : (staged k n).run A = fun pk => meet k (A pk) (coordinator n) {} := by
  funext pk
  have := meet_staged k (A pk) (.first n, ([], ∅), {})
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  rw [hub_eq, this]
  exact ((Hop.via_bind ..).trans (by rw [Hop.via_serve]; rfl)).symm
end MoulinMajority.Counted.Cheaters.Coordinator
