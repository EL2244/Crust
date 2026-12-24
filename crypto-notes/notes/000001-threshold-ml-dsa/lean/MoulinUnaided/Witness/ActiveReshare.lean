import MoulinUnaided.Statement.Active
import MoulinUnaided.Witness.WholePlay
/-! # A resharing can be played in the game with an active network

Parties 0, 1 and 2 generate a key at `T = 2` and move it to a committee of the parties 2 and 3. Party 2 is corrupt in both committees. The
network first hands the three honest pairs their true ciphertexts, so each honest membership gets two encapsulations and makes two
keys. Both sessions then pass the engine under the relay of `EnginePlayed`. In the later rounds parties 0 and 1 use the key of their
session and then the stored key, and party 3 tests their two empty echoes under the keys that it made with each of them, and stores
its share. In these rounds the coordinator replies with fixed values, party 2 draws its check shares at random, and party 3 catches
up after the old parties have ended. So the path tests the keys and the channels and not the values. The chance is shown to be positive
and no more. It is 0 if party 3 has no key toward party 1. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closed)
open OneKey.Played (com pick)
open EngineWire (Limits)
open EngineWire.Played (session nonces)

/-- The memberships 0 to 2 form the first committee, and the memberships 3 and 4 of the parties 2 and 3 form the second. -/
@[reducible] def quad : Members := ⟨5, ![0, 0, 0, 1, 1], ![0, 1, 2, 2, 3], fun _ => 2⟩
abbrev G₅ := quad.setup {2} 256
def caps : Caps := ⟨1, 0, 0, 1⟩
def limits : Limits := ⟨0, 2⟩
def next : Committee τ := ⟨2, {2, 3}, 1⟩
abbrev made : Job quad {2} 256 := ⟨.make 0⟩
abbrev moved (old : ℕ) : Job quad {2} 256 := ⟨.hand {0, 1, 2} 0 old 1⟩
def key : Key := keyOf 0 0
variable (T : Tools G₅)
abbrev Moves := Prog (Move (Real (closed caps T limits 5) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev Net := OptionT (Moves T)
variable {T}

/-! ## Moves -/
def resource (y : JoinedWhole.Want caps T.engine ⊕ T.suite.Prim) : Moves T (Option ((Real (closed caps T limits 5) T.suite).Ans y)) :=
  call (Move.ideal (S := Real (closed caps T limits 5) T.suite) none y)
abbrev Asked (T : Tools G₅) := EngineWire.Move (rest caps quad {2} 256).face T.engine ⊕ EngineWire.Small T.engine
/-- A value in place of a reply that the game refuses. -/
def idle : (y : Asked T) → PMF (EngineWire.Asking _ _ y)
  | .inl (.base _) | .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..) => .pure none
  | .inl (.start ..) => .pure false | .inl (.key ..) => .pure ()
  | .inl (.G (.commit ..)) => .pure (0, 0) | .inl (.G (.toss ..)) => .pure EngineWire.Value.none.1 | .inl (.G (.crs _)) => .pure 0
  | .inr y => (T.engine.tables.σ y.1).β y.2
def inEngine (y : Asked T) : Moves T (EngineWire.Asking _ _ y) := do (← resource (.inl (.engine y))).join.elim (sample (idle y)) pure
/-- A step of party `i` in its run `n`: its messages and its notes. -/
def go (i n : ℕ) (x : Command τ ⊕ In) (e : T.suite.Proof) : Net T (List T.suite.Msg × List (Note τ)) :=
  .mk (Option.map (fun r => (r.1.2, r.2)) <$> call (Move.step (S := Real (closed caps T limits 5) T.suite) i n (x.map id (·, e))))
def need {β : Type} (x : Option β) : Net T β := .mk (pure x)

/-! ## The later rounds -/
def known (x : T.suite.Input) : T.suite.Stream := T.suite.F default (T.suite.hashed x)
def vowOf : List T.suite.Msg → Option (T.suite.Com × T.suite.Tag) | [.commitment c (t :: _)] => some (c, t) | _ => none
def openingOf : List T.suite.Msg → Option (T.suite.Rnd × T.suite.Tag) | [.opening r (t :: _)] => some (r, t) | _ => none
/-- The tag of an empty echo to party 3, the last of the parties that watch. -/
def echoOf : List T.suite.Msg → Option T.suite.Tag | .passed ts :: _ => ts.getLast? | _ => none
/-- A step of both old parties, and their messages. -/
def both (n : ℕ) (x : Command τ ⊕ In) (e : ℕ → T.suite.Proof) : Net T (List T.suite.Msg × List T.suite.Msg) := do
  let m ← go 0 n x (e 0); let m' ← go 1 n x (e 1); pure (m.1, m'.1)
/-- A check at the view `v` up to the openings. It gives the reply for each old party and the new history. -/
def vow (n : ℕ) (x : In) (v : T.suite.View) : Net T ((ℕ → T.suite.Proof) × T.suite.Hist) := do
  let m ← both n (.inr x) fun _ => .none
  let y ← need (vowOf m.1); let y' ← need (vowOf m.2)
  let g ← OptionT.mk (resource (.inr (.G (rounds.ctx v.1.1) 2 default))); let own ← OptionT.lift (sample (unif F))
  let c : T.suite.Com := (g.1, g.2 + shareBits own); let L := pick y.1 y'.1 c
  let m ← both n (.inr .committed) fun i => .commitments v.1 L (pick y.2 y'.2 (known (.commitment c, 2, i, v)).2.2)
  let u ← need (openingOf m.1); let u' ← need (openingOf m.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 u'.1 default
  pure (fun i => .openings v.1 r (pick u.2 u'.2 (known (.opening default, 2, i, v.1, h)).2.2), h ++ [.inr (listOf v.1.2 r)])
/-- The views at the two checks. -/
abbrev seeded : List In := [.seed 0, .sums 0 0 0]
abbrev shown : List In := .opened 0 (bitsOf (true, true)) 0 :: .go :: .committed :: seeded
/-- What the old parties sent when a check passed, with the history that their tags cover. -/
abbrev Passed (T : Tools G₅) := (List T.suite.Msg × List T.suite.Msg) × T.suite.Hist
/-- The old parties in their run `n` of the session `sid` on the task `t`, which the command `c` starts. -/
def dealing (n sid : ℕ) (t : Task) (c : Command τ) : Net T (Passed T × Passed T) := do
  let _ ← both n (.inl c) fun _ => .none; let _ ← both n (.inr (.sums 0 0 0)) fun _ => .none
  let (e, h) ← vow n (.seed 0) (Place.at ⟨sid, t, none, seeded⟩, [])
  let m ← both n (.inr .go) e
  let (e', h') ← vow n (.opened 0 (bitsOf (true, true)) 0) (Place.at ⟨sid, t, none, shown⟩, h)
  pure ((m, h), ← both n (.inr (.listed 0)) e', h')
/-- Party 3 gets the view `L` and the empty echo of the check at `p`. -/
def echo (L : List In) (p : Place) (m : Passed T) : Net T (List (Note τ)) := do
  let t ← need (echoOf m.1.1); let t' ← need (echoOf m.1.2)
  pure (← go 3 0 (.inr (.view L)) (.passed p.at (pick t t' (known (.passed, 2, 3, p.at, m.2)).2.2) m.2)).2

/-! ## The whole run -/
variable (T) (old sid : ℕ)
/-- The numbers name the two sessions, and the first cites the seed of the key generation. -/
def Names : Prop := T.name old = (made, nonces made 0) ∧ T.name sid = (moved old, nonces (moved old) 2) ∧ old % 3 = 1
/-- The relay ends in the word that party 3 noted the key, which a party does when it stores its share. -/
def relay : Moves T Prop := (· = some [.key key]) <$> OptionT.run do
  let s ← OptionT.mk (resource (.inl .crs))
  need (← OptionT.lift ((session T.wider made 0 s (rules 5) 21 fun _ => (⟨old, key, 0, 0⟩ : Entry)).via inEngine)).1
  let _ ← dealing 0 old (.keygen com) (.keygen com (.keygen old))
  need (← OptionT.lift ((session T.wider (moved old) 2 s (rules 5) 9 fun _ => (⟨sid, key, 0, 0⟩ : Entry)).via inEngine)).1
  let t := Task.reshare old ⟨key, com⟩ {0, 1, 2} next; let c (new) := Command.reshare ⟨key, com⟩ next (Aux.reshare sid old {0, 1, 2} new)
  let (m, m') ← dealing 1 sid t (c false)
  let _ ← go 3 0 (.inl (c true)) .none; let _ ← echo seeded ⟨sid, t, none, seeded⟩ m
  echo (.listed 0 :: shown) ⟨sid, t, none, shown⟩ m'
variable {T} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The two sides of a session encapsulate in the slots `a` and `b`, and each gets the ciphertext of the other. -/
def exchange (s : (plan T).S) (a b : Fin σ.n) : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
  .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
    .ask (.inr ((s, true), b, σ.host a, c)) .ret
/-- The three exchanges on the slots `a`. -/
def exchanges (a : Fin 6 → Fin σ.n) : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit := do
  exchange (T.name old, 0, 1) (a 0) (a 1); exchange (T.name sid, 0, 4) (a 2) (a 3); exchange (T.name sid, 1, 4) (a 4) (a 5)
/-- The network makes the calls `q` to the exchange, and then it runs the relay. -/
def moving (q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit) : Player caps T limits 5 κ σ X Prop := fun _ => do
  q.via fun y => .ask (.inr y) .ret
  (relay T old sid).via fun y => .ask (.inl y) .ret
/-- Six different slots go to the memberships 1, 0, 4, 0, 4 and 1. -/
def Laid (party : Fin σ.U → Fin 5) (a : Fin 6 → Fin σ.n) : Prop := Injective a ∧ ∀ k, party (σ.host (a k)) = ![1, 0, 4, 0, 4, 1] k

/-- **A key generation and a resharing pass when each party makes its own keys**, if the KEM fails with a chance below one sixth. The goal
reads the word of the relay. -/
def Passes : Prop := ∀ T old sid (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a, Names T old sid → Laid party a →
  κ.failure < 1 / 6 → 0 < chance party F₀ Ψ (fun r _ => pure r) (moving old sid (exchanges old sid a))
/-- **Control.** If party 3 gets no ciphertext for its key with party 1, the relay never meets the goal, whatever else the network exchanges.
The run is then lost by the rule on a read with no key, so this control tests no tag. -/
def Needed : Prop := ∀ T old sid (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ q,
  Prog.Calls (Sum.elim (fun _ => false) fun y => y.1 = ((T.name sid, 1, 4), true)) q 0 → chance party F₀ Ψ (fun r _ => pure r) (moving old sid q) = 0
/-- **The premises can be met**, with a corrupt party in both committees, one KEM key for each membership and two slots to one key. -/
def Meets : Prop := quad.Ok {2} ∧ quad.com 0 = com ∧ quad.com 1 = next ∧ (∃ T old sid, Names T old sid ∧ Nonempty (MadeKeys.Storing T)) ∧
  ∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 5) (a : Fin 6 → Fin σ.n), Injective party ∧ Laid party a ∧
    σ.host (a 1) = σ.host (a 3) ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240)
end MoulinUnaided.Active.Reshared
