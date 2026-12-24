import Common.Threshold.Abort
/-! # Each clause of the goals of one signing session decides some play: statements

The machines of the toy note what the network tells them, so the network can write each log that the relay lets through. A
signature is the pair of key and message. Each claim names plays that differ in one step and have different verdicts, or a play
that a narrower goal would miss. The plays are those of two of three, on the relay, with party 3 corrupt from the start.
The claims read the goals play by play, and do not say that a scheme meets them. -/
noncomputable section
namespace Common.Threshold.Sessions
open Classical Finset Function Common

abbrev toy : Types := { Id := ℕ, Card := ℕ, Pub := Unit, Key := ℕ, Msg := ℕ, Sig := ℕ × ℕ, Aux := Option ℕ, Token := ℕ }
/-- Any two of the parties 1 to 3 sign under the key `k`. The keys 0 and 1 are dealt. -/
def held (k : ℕ) (label : ℕ := 0) : Holding toy := ⟨k, 2, {1, 2, 3}, label⟩
/-- A message names its sender, if any, and the notes to make. A request may echo a token for party 2. -/
abbrev parrot : Scheme toy Empty fun _ => Unit where
  In := Option ℕ × List (Note toy)
  Out := Unit
  State := Unit
  setup := pure ((), fun _ => (), ())
  card _ i := i
  given _ h := h = held 0 ∨ h = held 1
  coins := .pure ()
  step _ _ x _ _ := pure (((), x.elim (fun _ => []) (·.2)), ())
  ideal _ _ x _ := x.elim
  verify _ k m s := pure (s = (k, m))
  echo aux c := if c = 2 then aux else none
/-- A step in a run with the number 5 sends one message to run 0 of machine 9. -/
def wire : Wire parrot := ⟨fun j run _ => if run = 5 then [(9, 0, some j, [])] else [], (·.1), (none, [])⟩
def relay : Model parrot := (Model.adaptive fun c => c.T - 1).over wire
/-- The chance of the play that makes the moves in order and gives the output `a`. -/
def chance {α : Type} (win : Goal parrot α) (moves : List (Move parrot)) (a : α) : ℝ :=
  relay.adv .closed {3} win fun _ => moves.foldr (fun x k => .ask x fun _ => k) (.ret a)
def tell (i run : ℕ) (t : Command toy) : Move parrot := .step i run (.inl t)
def note (i run : ℕ) (l : List (Note toy)) : Move parrot := .step i run (.inr (none, l))
def tick (run : ℕ := 0) : Move parrot := note 9 run []
/-- A request on the message 7. -/
def ask (D : Finset ℕ := {1, 2, 3}) (h : Holding toy := held 0) (aux : Option ℕ := none) : Request toy := ⟨h, D, 7, aux⟩
/-- Machine 9 starts to coordinate the request in run 0, and the parties of `l` approve it. -/
def opening (r : Request toy := ask) (l : List ℕ := [1, 2]) : List (Move parrot) :=
  tell 9 0 (.coordinate r) :: l.map fun i => tell i 1 (.sign r)
/-- The session of this run, under the key that was born in `h`. -/
def session (r : Request toy := ask) (h : Holding toy := held 0) : Session toy × Request toy := (⟨h, 9, 0⟩, r)
def signs (k : ℕ := 0) (m : ℕ := 7) (run : ℕ := 0) : Move parrot := note 9 run [.signature (k, m)]

/-! ## The positive goal -/
/-- **A signature is delivered** if it is on the key and the message of the request and is noted in the run of the session. A
corrupt signer counts toward the threshold. -/
def Delivered : Prop := let win := chance relay.delivered
  win (opening ++ [signs]) session = 1 ∧ win (opening (ask {1, 3}) [1] ++ [signs]) (session (ask {1, 3})) = 1 ∧
  win (opening ++ [signs 1]) session = 0 ∧ win (opening ++ [signs 0 8]) session = 0 ∧
  win (opening ++ [tell 9 1 (.other none), signs 0 7 1]) session = 0
/-- **The error is the chance of failure.** A network that tosses a coin, and lets the run sign on one side alone, reaches a signature except with chance
`ε` exactly from `ε = 1/2` on. -/
def Half : Prop := ∀ ε, relay.Reaches .closed {3} (fun _ => .draw (unif Bool) fun b =>
  (opening ++ if b then [signs] else []).foldr (fun x k => .ask x fun _ => k) (.ret session)) ε ↔ 1 / 2 ≤ ε
/-- **A signature outside a live session is not delivered.** An honest signer did not approve, approved for other signers, erased its
share or did not issue the echoed token. The signers are too few or leave the committee. The run did not begin on this request. The request
is under another key than the one named. The coordinator, or a second party, is corrupt. -/
def NotLive : Prop := ∀ x ∈ [(opening ask [1], session), (opening ask [1] ++ [tell 2 1 (.sign (ask {1, 2}))], session),
    (opening ++ [note 2 1 [.erased (held 0)]], session), (opening (ask (aux := some 4)), session (ask (aux := some 4))),
    (opening (ask {1}) [1], session (ask {1})), (opening (ask {1, 2, 4}) [1, 2, 4], session (ask {1, 2, 4})),
    (tell 9 0 (.other none) :: opening.tail, session), (opening (ask (h := held 1)), session (ask (h := held 1)))],
  chance relay.delivered (x.1 ++ [signs x.2.2.share.key]) x.2 = 0 ∧
    ∀ i ∈ [9, 2], chance relay.delivered (opening ++ [signs, .corrupt i]) session = 0
/-- The parties 1 and 2 generate the key 5. -/
def making : List (Move parrot) :=
  [tell 1 2 (.keygen (held 5).com none), note 1 2 [.key 5], tell 2 2 (.keygen (held 5).com none), note 2 2 [.key 5]]
/-- The parties 1 and 2 refresh the key 0 under the label 1. -/
def moving : List (Move parrot) :=
  [tell 1 2 (.reshare (held 0) (held 0 1).com none), note 1 2 [.key 0], tell 2 2 (.reshare (held 0) (held 0 1).com none), note 2 2 [.key 0]]
/-- **What keeps a session live**, for the positive goal and for robustness: an issued token, an erasure of another holding, a
generated key and a moved key. If party 2 did not note the key, the session is not live. -/
def StaysLive : Prop :=
  (∀ x ∈ [(opening (ask (aux := some 4)) ++ [note 2 1 [.token 4]], session (ask (aux := some 4))),
      (opening ++ [note 2 1 [.erased (held 1)]], session), (making ++ opening (ask (h := held 5)), session (ask (h := held 5)) (held 5)),
      (moving ++ opening (ask (h := held 0 1)), session (ask (h := held 0 1)))],
    chance relay.delivered (x.1 ++ [signs x.2.2.share.key]) x.2 = 1 ∧ chance (relay.stalled wire 1) (x.1 ++ [tick]) x.2 = 1) ∧
  chance relay.delivered (making.dropLast ++ opening (ask (h := held 5)) ++ [signs 5]) (session (ask (h := held 5)) (held 5)) = 0 ∧
  chance relay.delivered (moving.dropLast ++ opening (ask (h := held 0 1)) ++ [signs]) (session (ask (h := held 0 1))) = 0

/-! ## Robustness and blame -/
/-- **A stall.** It counts beside a corrupt signer if two signers are honest, and not if one is. At a bound of two rounds it
counts at the second tick of the run, or at once if the run gives up. A signature helps before that moment and not after it. -/
def Stalls : Prop := let win (B : ℕ) := chance (relay.stalled wire B)
  win 1 (opening ++ [tick]) session = 1 ∧ win 1 (opening (ask {1, 3}) [1] ++ [tick]) (session (ask {1, 3})) = 0 ∧
  win 2 (opening ++ [tick]) session = 0 ∧ win 2 (opening ++ [tick, tick]) session = 1 ∧
  win 2 (opening ++ [tick, tell 9 1 (.other none), tick 1]) session = 0 ∧ win 2 (opening ++ [note 9 0 [.abort]]) session = 1 ∧
  win 2 (opening ++ [tick, signs, tick]) session = 0 ∧ win 2 (opening ++ [tick, tick, signs]) session = 1
/-- **An abort is explained** by a blame of a signer in this run up to the abort, and not by a later one or one in another run. -/
def Explains : Prop := let r := ask {1, 3}; let win (l) := chance (relay.unexplained wire 2) (opening r [1] ++ l) (session r)
  win [note 9 0 [.abort]] = 1 ∧ win [note 9 0 [.abort, .blame 3 ()]] = 0 ∧ win [note 9 0 [.abort], note 9 0 [.blame 3 ()]] = 1 ∧
  win [tell 9 1 (.other none), note 9 1 [.blame 3 ()], note 9 0 [.abort]] = 1 ∧ win [note 9 0 [.abort], signs] = 1
/-- **A blame frames** an honest party that approved, beside a corrupt party and also in a session that signs. A judge that accepts each
proof is slandered beside a corrupt party. Neither goal counts once the committee has two corrupt parties. -/
def Frames : Prop := let win (l) := chance relay.framed (opening ++ l) (session, 2, ())
  let judged (l) := chance (relay.slandered ⟨fun _ _ _ _ => pure True⟩) l (ask, 2, ())
  win [note 9 0 [.blame 2 ()]] = 1 ∧ win [signs, note 9 0 [.blame 2 ()]] = 1 ∧ win [note 9 0 [.blame 1 ()]] = 0 ∧
  win [tell 9 1 (.other none), note 9 1 [.blame 2 ()]] = 0 ∧ win [note 9 0 [.blame 2 ()], .corrupt 1] = 0 ∧
  judged [] = 1 ∧ judged [.corrupt 1] = 0
/-- **The side conditions of a claim are needed, and a claim bounds its goals.** At a bound of zero rounds no session counts, in each
scheme. No claim holds at this bound, or in a model whose own rule bars a message. -/
def SideConditions : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (W : Wire S) E C ε,
  (∀ x g, Leaves Not (M.stalled W 0 x g) ∧ Leaves Not (M.unexplained W 0 x g)) ∧ ¬ M.Robust W E C 0 ε ∧ ¬ M.Blames W E C 0 ε ∧
  ∀ B, ((∃ w i run y, ¬ M.allows w i run (.inr y)) → ¬ M.Robust W E C B ε ∧ ¬ M.Blames W E C B ε) ∧
    (M.Robust W E C B ε → ∀ A, (M.over W).adv E C ((M.over W).stalled W B) A ≤ ε) ∧ (M.Blames W E C B ε → ∀ A A',
      (M.over W).adv E C (M.over W).framed A ≤ ε ∧ (M.over W).adv E C ((M.over W).unexplained W B) A' ≤ ε) ∧
    ∀ A, M.Reaches E C A ε → 1 - ε ≤ M.adv E C M.delivered A
/-- **Under mobile corruption a session still counts each party that fell.** On a written log, party 2 erases its share and is corrupted. The
key stays protected, and the session is not live. -/
def Fallen : Prop := let M : Model parrot := .roaming fun c => c.T - 1
  let w : Log parrot := ⟨(), [.corrupt 2, .step 2 1 (.inr (none, [.erased (held 0)])) () [.erased (held 0)], .step 2 1 (.inl (.other none)) () [],
    .step 1 1 (.inl (.sign ask)) () [], .step 9 0 (.inl (.coordinate ask)) () [], .corrupt 3]⟩
  M.Protects w false (held 0) ∧ w.Ready true ask ∧ ¬ M.Live w true session.1 ask

/-! ## The relay -/
/-- The last move got an answer. -/
def passes (moves : List (Move parrot)) (i run : ℕ) (x : parrot.In) : ℝ :=
  chance (fun _ g => pure (g.log.events.head? = some (.step i run (.inr x) () x.2))) (moves ++ [.step i run (.inr x)]) ()
/-- **What the relay carries.** Party 1 has sent its message. It reaches its run and, again, another run of its machine, and no other
machine or run that has not begun. Messages in the name of the corrupt party or of nobody pass, and one in the name of an honest party
that sent nothing does not. -/
def Carries : Prop := let l := [tell 9 0 (.other none), tell 9 1 (.other none), tell 8 0 (.other none), tell 1 5 (.other none)]
  passes l 9 0 (some 1, []) = 1 ∧ passes l 9 1 (some 1, []) = 1 ∧ passes l 8 0 (some 1, []) = 0 ∧ passes l 9 2 (some 1, []) = 0 ∧
  passes l 8 0 (some 3, []) = 1 ∧ passes l 8 0 (none, [.abort]) = 1 ∧ passes l 9 0 (some 2, []) = 0
/-- **A faithful wire names true senders and routes no tick.** This wire does. One that names nobody, or whose message is the tick, does not. -/
def Faithful : Prop := wire.Faithful () ∧ ¬ { wire with sender _ := none }.Faithful () ∧ ¬ { wire with tick := (some 1, []) }.Faithful ()
/-- **When a tick may come.** It waits, at each machine, for a message to a run that has begun at an honest machine. It does not wait for a
message to a run that has not begun or to a machine that is now corrupt. A delivery to another run does not count. -/
def Ticks : Prop := let l := [tell 8 0 (.other none), tell 1 5 (.other none)]; let go := tell 9 0 (.other none)
  passes (go :: l) 8 0 wire.tick = 0 ∧ passes (go :: l ++ [.step 9 0 (.inr (some 1, []))]) 8 0 wire.tick = 1 ∧
  passes l 8 0 wire.tick = 1 ∧ passes (go :: l ++ [.corrupt 9]) 8 0 wire.tick = 1 ∧
  passes (go :: l ++ [tell 9 1 (.other none), .step 9 1 (.inr (some 1, []))]) 8 0 wire.tick = 0
end Common.Threshold.Sessions
