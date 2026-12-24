import Common.Channels.Statement.Goals
/-! # Channels when the two sides of a pair hold different keys

A network that changes or crosses ciphertexts in the exchange of keys leaves two honest parties with different keys. Here each
stream names its reader, and the adversary may *cut* any side of any pair at any time. From then on that party reads the streams
of this key name from a random function of its own, and its peer goes on with the common one. The claim is that the compiled
protocol still realizes the board: a cut party accepts no reply that needs a tag of its peer, but for a guess, and its pads and
tags toward that peer are fresh uniform values. The simulator is that of `Realizes` with these two changes.

Streams are a random function of side, handle and input, with the view not hashed. The steps from keys and from digests to such a
function belong to the user of the claim. All else is as `Statement` and `Statement/Wire` list it. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O X α : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-! ## Streams that name their reader -/
/-- An adversary on real messages with further calls `X`. -/
abbrev Beside (P : Protocol τ O RO ρ) (Γ : Suite ρ) (RX : X → Type) (α : Type) :=
  τ.Pub × (τ.Id → Option (Real P Γ).State) → Prog (Move (Real P Γ) ⊕ X) (Two Move.Reply RX) α
/-- A party, if any, with a handle and an input. -/
abbrev Point (Γ : Suite ρ) := Option τ.Id × Γ.Handle × Γ.Input
/-- The party whose code runs in a move. -/
def mover {S : Scheme τ O RO} : Move S → Option τ.Id | .step i .. => some i | _ => none
/-- The protocol on real messages with the streams of honest pairs left open, as in `openGame`. -/
abbrev Unkeyed (P : Protocol τ O RO ρ) (Γ : Suite ρ) := P.onWire Γ (RO' := Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream)
  (fun x => .ask (.inl x) .ret) ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev Reading (RO : O → Type) (RX : X → Type) (Γ : Suite ρ) := Prog ((O ⊕ X) ⊕ Point Γ) (Two (Two RO RX) fun _ => Γ.Stream)
/-- A move is answered as in that game, and each stream gets the name of the party that moves. -/
def reading (M : Model P.onBoard) : (x : Move (Real P Γ) ⊕ X) → Config (Unkeyed P Γ) →
    Reading RO RX Γ (Two Move.Reply RX x × Config (Unkeyed P Γ))
  | .inl x, g => ((carry x).serve (wired M).answer g).via fun
      | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (mover x, y)) .ret
  | .inr y, g => .ask (.inl (.inr y)) fun r => .ret (r, g)
/-- The game `openGame`, where each stream names the party that reads it and the further calls are left open. -/
def readGame (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Beside P Γ RX α) : Reading RO RX Γ Prop := do
  let (pub, state, shared) ← P.setup.via fun y => .ask (.inl (.inl y)) .ret
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i, .init Γ) else none)).serve (reading M)
    ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (state i, .init Γ), shared, .init Γ, ()⟩
  (win a (plain g.log)).via fun y => .ask (.inl (.inl y)) .ret
/-- The stream is read by one of the two parties that its input names, under the handle of this input. -/
def Point.Fits (y : Point Γ) : Prop := y.2.1 = Γ.handle y.2.2.2.1 y.2.2.2.2.1 y.2.2 ∧ y.2.2.2.1 ≠ y.2.2.2.2.1 ∧
  (y.1 = some y.2.2.2.1 ∨ y.1 = some y.2.2.2.2.1)
/-- **The names of readers change nothing else.** Without them the game is `openGame`, and each name fits its stream. -/
def Readers : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O X α : Type) (RO : O → Type) (RX : X → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α),
  (∀ (A : Adversary (Real P Γ) α) (g : (y : X) → RX y),
    ((readGame (RX := RX) M C win fun w => (A w).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl y) => .ask (.inl y) .ret | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr y.2) .ret) = openGame M C win A) ∧
  ∀ A : Beside P Γ RX α, (readGame M C win A).Calls (Sum.elim (fun _ => false) fun y => decide ¬ y.Fits) 0

namespace Apart
/-! ## The game -/
/-- A set of sides, each a party with the handle of one of its keys. -/
abbrev Cut (Γ : Suite ρ) := τ.Id → Γ.Handle → Prop
abbrev Cutter (P : Protocol τ O RO ρ) (Γ : Suite ρ) (α : Type) := Beside P Γ (fun _ : Cut Γ => Unit) α
/-- A side that is cut reads under its own name, and any other side under none. -/
def cutting : (y : (O ⊕ Cut Γ) ⊕ Point Γ) → Cut Γ →
    Prog (O ⊕ Point Γ) (Two RO fun _ => Γ.Stream) (Two (Two RO fun _ => Unit) (fun _ => Γ.Stream) y × Cut Γ)
  | .inl (.inl y), c => .ask (.inl y) fun r => .ret (r, c)
  | .inl (.inr p), c => pure ((), c ⊔ p)
  | .inr y, c => .ask (.inr (y.1.filter (c · y.2.1), y.2)) fun r => .ret (r, c)
def game (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Cutter P Γ α) :
    Prog (O ⊕ Point Γ) (Two RO fun _ => Γ.Stream) Prop := Prod.fst <$> (readGame M C win A).serve cutting ⊥

/-! ## The simulator -/
/-- The sides that are cut, and the tags of their empty echoes by sender, receiver, place and openings. -/
structure Extra (Γ : Suite ρ) where (cut : Cut Γ) (tags : τ.Id × τ.Id × ρ.At × List Γ.Rnd → Option Γ.Tag)
variable (bad : τ.Id → Prop)
/-- Party `i` is cut from its honest peer `j` under the key that serves `a`. -/
def Alone (c : Cut Γ) (i : τ.Id) (a : ρ.At) (j : τ.Id) : Prop := ¬ bad j ∧ c i (Γ.keyOf a.1, min i j, max i j)
def Lonely (c : Cut Γ) (i : τ.Id) (a : ρ.At) : Prop := ∃ j ∈ a.2.erase i, Alone bad c i a j
def place : Γ.Proof → Option ρ.At | .none => none | .commitments a .. | .openings a .. | .passed a .. => some a
/-- A reply whose tags a cut side would test is dropped. -/
def screen (c : Cut Γ) (i : τ.Id) (e : Γ.Proof) : Γ.Proof := if ∃ a ∈ place e, Lonely bad c i a then .none else e
section
variable {Q : Type} {R : Q → Type}
/-- Fresh tags to the receivers in `T` from which `i` is cut. -/
def afresh (c : Cut Γ) (i : τ.Id) (a : ρ.At) (T : Finset τ.Id) (ts : List Γ.Tag) : Prog Q R (List Γ.Tag) :=
  (((T.erase i).sort (· ≤ ·)).zip ts).mapM fun y => if Alone bad c i a y.1 then sample (unif Γ.Tag) else pure y.2
/-- The same from a table, since an empty echo may be sent again on the same openings `r`. -/
def again (i : τ.Id) (a : ρ.At) (r : List Γ.Rnd) : List (τ.Id × Γ.Tag) → Extra Γ → Prog Q R (List Γ.Tag × Extra Γ)
  | [], w => pure ([], w)
  | y :: l, w => do
    let (t, U) ← if Alone bad w.cut i a y.1 then lookup w.tags (i, y.1, a, r) else pure (y.2, w.tags)
    (fun z => (t :: z.1, z.2)) <$> again i a r l { w with tags := U }
/-- The message of party `i` for an act after the reply `e`, with fresh values where it is cut. -/
def remake (i : τ.Id) (e : Γ.Proof) (w : Extra Γ) : Act ρ Unit Unit → Γ.Msg → Prog Q R (Γ.Msg × Extra Γ)
  | .send a _, .padded m => if Lonely bad w.cut i a then (.padded ·, w) <$> sample (unif ρ.V) else pure (.padded m, w)
  | .commit a _, .commitment c ts => (.commitment c ·, w) <$> afresh bad w.cut i a a.2 ts
  | .release a, .opening r ts => (.opening r ·, w) <$> afresh bad w.cut i a a.2 ts
  | .passes a, .passed ts => (fun z => (.passed z.1, z.2)) <$>
      again bad i a (match e with | .openings _ r _ => listOf a.2 r | _ => []) ((((ρ.watchers a.1).erase i).sort (· ≤ ·)).zip ts) w
  | _, m => pure (m, w)
end
def emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : Sim Γ × Extra Γ) (x : Act ρ Unit Unit) : Looks ρ (Γ.Msg × Sim Γ × Extra Γ) := do
  let (m, s') ← s.1.emit bad i n e x
  (fun r => (r.1, s', r.2)) <$> remake bad i e s.2 x m
/-- A step as in `Sim.answer`, on the screened reply and with remade messages. -/
def answer (b : ℕ) : (x : Move (Real P Γ) ⊕ Cut Γ) → Sim Γ × Extra Γ → Moves P (Two Move.Reply (fun _ => Unit) x × Sim Γ × Extra Γ)
  | .inr p, s => pure ((), s.1, { s.2 with cut := s.2.cut ⊔ p })
  | .inl (.step i n x), s => do
    let e := screen bad s.2.cut i (x.elim (fun _ => .none) (·.2))
    let (_, s') ← looking (s.1.hear bad i e)
    let some (out, notes) ← (.ask (.step i n (x.map id (·.1))) .ret : Moves P _) | pure (none, s)
    let (msgs, s') ← looking do emitAll (emit bad i n e) ((← look .heads).take b) (s', s.2)
    pure (some ((out, msgs), notes), s')
  | .inl (.oracle x), s => (fun r => (r.1, r.2, s.2)) <$> Sim.answer bad b (.oracle x) s.1
  | .inl (.corrupt i), s => (fun r => (r.1, r.2, s.2)) <$> Sim.answer bad b (.corrupt i) s.1
  | .inl (.ideal c x), s => (fun r => (r.1, r.2, s.2)) <$> Sim.answer bad b (.ideal c x) s.1
def simulator (b : ℕ) (A : Cutter P Γ α) : Adversary P.onBoard α := fun w =>
  Prod.fst <$> (A (w.1, fun i => (w.2 i).map (·, .init Γ))).serve (answer (fun i => (w.2 i).isSome) b) (.init, ⟨⊥, fun _ => none⟩)

/-! ## The claims -/
/-- The adversary makes `n` steps and `q` calls of `G` at most, and a step makes `b` acts at most. Cuts are not counted. -/
structure Budget (A : Cutter P Γ α) (n q b : ℕ) : Prop where
  steps : ∀ w, (A w).Calls (· matches .inl (.step ..)) n
  hashes : ∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) q
  acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b
/-- **Channels with cut sides realize the board**, at one more guess of a tag for each step. -/
def Realizes : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α)
  (A : Cutter P Γ α) (n q b : ℕ), Budget A n q b →
  E.Pr (aside (fun _ => unif Γ.Stream) (game M C win A)) ≤
    M.adv E C win.onBoard (simulator b A) + guesses Γ n q b + n / Fintype.card Γ.Tag
/-- **The simulator is cheap.** It calls the oracles, the parties and the other resources as often as the adversary does, and it makes
at most `b + 3` steps and looks for each step of the adversary. -/
def SameCalls : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (A : Cutter P Γ α) (b m : ℕ),
  (∀ o step a, (∀ w, (A w).Calls (Sum.elim (realMoves o step a) fun _ => false) m) → ∀ w, (simulator b A w).Calls (marks o step a) m) ∧
  ((∀ w, (A w).Calls (· matches .inl (.step ..)) m) →
    ∀ w, (simulator b A w).Calls (· matches .step .. | .ideal _ (.inr _)) ((b + 3) * m))
end Apart
end Common.Channels
