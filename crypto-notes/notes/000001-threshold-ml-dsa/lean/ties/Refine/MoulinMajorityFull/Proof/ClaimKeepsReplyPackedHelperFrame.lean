import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

structure FrameAtH (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (X : Tables) (h : Party G) (y : Handle)
    (cm pr : Bytes) (n : ℕ) (t : Beside k N fin out last) (u : Fin 3 → Sixty) (p : Proc G) (rn : RunOf G)
    (ch : Chain (DutyQ B W)) (h1 : Host) (c : ℕ) (shown : Shown) (s' : St G) (d' : Hosts G) (b' : Lower k last)
    (pts : List Point) {γ : Type} (P : Prg (γ × Here G)) (pp : Paused G γ)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop)
    (view : γ → Ending) (dL : Duty G) (tL : MoulinMajority.Task G) (ch0 : Chooser) (key : Bytes) : Prop where
  hR : ∀ t L b, R t L b → ∃ o, t = .Ok o
  meets : ∀ past h, ShortPast (Line.start past (some h)) →
    Meets X id endKindQ (pq.run X ch.duty (Line.start past (some h))) P (Line.start past (some h)) R
  risky : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z
  noSpent : NoSpent P.run
  short : ShortWords P.run
  listed : rn.ListedAll t.st.committees tL
  tape : ShortPast (Line.start ch.tape none)
  joined0 : JoinedH k.K (outOf view) t.below rn.c pp
  helper : Linking.Helper pp.H.l.task pp.H.l.party
  run : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round + 1 ≤ packedPassAt
  noWait : rn.round + 1 = packedPassAt → ∀ m q l', next X (pp.prog (some (cm, pr, n))) (stepLine h1) ≠ .wait m q l'
  viewOf : ViewOf pq X rn R view
  writes : rn.Writes t.st.committees dL tL
  hmax : n < Aeneas.Std.Usize.max
  short1 : ShortPast (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1))
  meets1 : Meets X id endKindQ (pq.run X ch.duty (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1))) P
    (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1)) R
  good1 : ∀ z ∈ pointsAsked X P.run (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1)), Risky z → ¬ Bad X z
  at' : ChainAt X P ch pp
  joined : JoinedH k.K (outOf view) (t.below.hedged p.hedge (upTo 3 c)) rn.c pp
  plan : RoundPlanAll X view dL tL rn pp.prog
  place : rn.At tL pp.H
  below : b' = (((replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.1, ((), (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.1)),
    (((replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.2.1, (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.2.u),
      (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.2.2))
  points : ∃ q0 q1, pts = q0 ++ (wireAtT k X (fun i _ p => ch0 i p) (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)).1.1
    (((feedBelow t u).hedged p.hedge (upTo 3 c)).1.2.2, ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.1,
      ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.2) ⟨((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.2, 0⟩).2 ++ q1
  respond : ∃ l2, RespondPost k last X rn.c cm pr t.held ((feedBelow t u).hedged p.hedge (upTo 3 c)) []
    (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).1 d' b' l2
  settles : Settles X view dL tL (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } y.2
    (rn.heard X cm pr) key h1 (Closed rn.c (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c))) (shown, s')
    (next X (pp.prog (some (cm, pr, n))) (stepLine h1))
  agree : Agree k (outOf view) tL.attempts h1 (fun s' p' => JoinedH k.K (outOf view) s' rn.c p')
    (fun s' _ _ => ∃ l, s'.1.1.links[rn.c]? = some l ∧ l.isOpen = false)
    (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)) (next X (pp.prog (some (cm, pr, n))) (stepLine h1))
  fine : FineAll X rn.c pp cm pr n h1 (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c))
  pointsIn : PointsIn X (pp.prog (some (cm, pr, n))) (stepLine h1)
    (wireAtT k X (fun i _ p => ch0 i p) (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)).1.1
      (((feedBelow t u).hedged p.hedge (upTo 3 c)).1.2.2, ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.1,
        ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.2) ⟨((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.2, 0⟩).2
  qstep : match next X (pp.prog (some (cm, pr, n))) (stepLine h1) with
    | .wait m _ l' => ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.waiting m, { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none }, l'.host.getD h1)
    | .done (.ok b) l' => ∃ o', ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.done o', { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, l'.host.getD h1) ∧
        R (.Ok o') l' b
    | .done (.error e') l' => ∃ y', ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.ended y', { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, l'.host.getD h1) ∧
        endKindQ (B := B) (.Err y') e'
    | _ => False

end Refine.MoulinMajorityFull
