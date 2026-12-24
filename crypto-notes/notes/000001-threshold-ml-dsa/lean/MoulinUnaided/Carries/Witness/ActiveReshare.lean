import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Carries.Witness.EnginePlayed
import MoulinUnaided.Witness.ActiveReshare
/-! # A resharing can be played in the game with an active network

Parties 0, 1 and 2 generate a key at `T = 2` and move it to a committee of the parties 2 and 3. Party 2 is corrupt in both committees. The
network first hands the three honest pairs their true ciphertexts, so each honest membership gets two encapsulations and makes two
keys. Both sessions then pass the engine under the relay of `EnginePlayed`. In the later rounds parties 0 and 1 use the key of their
session and then the stored key, and party 3 tests their two empty echoes under the keys that it made with each of them, and stores
its share. In these rounds the coordinator replies with fixed values, party 2 draws its check shares at random, and party 3 catches
up after the old parties have ended. So the path tests the keys and the channels and not the values. The chance is shown to be positive
and no more. It is 0 if party 3 has no key toward party 1.
Each definition repeats the one whose name lacks the last letter `C`. No claim says that a carry on these paths is other than 0. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closedC)
open OneKey.Played (com pick)
open EngineWire (Limits)
open EngineWire.Played (sessionC nonces)

variable (T : Tools G₅)
abbrev MovesC := Prog (Move (Real (closedC caps T limits 5) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev NetC := OptionT (MovesC T)
variable {T}

/-! ## Moves -/
def resourceC (y : JoinedWhole.Want caps T.engine ⊕ T.suite.Prim) : MovesC T (Option ((Real (closedC caps T limits 5) T.suite).Ans y)) :=
  call (Move.ideal (S := Real (closedC caps T limits 5) T.suite) none y)
def inEngineC (y : Asked T) : MovesC T (EngineWire.Asking _ _ y) := do (← resourceC (.inl (.engine y))).join.elim (sample (idle y)) pure
/-- A step of party `i` in its run `n`: its messages and its notes. -/
def goC (i n : ℕ) (x : Command τ ⊕ In) (e : T.suite.Proof) : NetC T (List T.suite.Msg × List (Note τ)) :=
  .mk (Option.map (fun r => (r.1.2, r.2)) <$> call (Move.step (S := Real (closedC caps T limits 5) T.suite) i n (x.map id (·, e))))
def needC {β : Type} (x : Option β) : NetC T β := .mk (pure x)

/-! ## The later rounds -/
/-- A step of both old parties, and their messages. -/
def bothC (n : ℕ) (x : Command τ ⊕ In) (e : ℕ → T.suite.Proof) : NetC T (List T.suite.Msg × List T.suite.Msg) := do
  let m ← goC 0 n x (e 0); let m' ← goC 1 n x (e 1); pure (m.1, m'.1)
/-- A check at the view `v` up to the openings. It gives the reply for each old party and the new history. -/
def vowC (n : ℕ) (x : In) (v : T.suite.View) : NetC T ((ℕ → T.suite.Proof) × T.suite.Hist) := do
  let m ← bothC n (.inr x) fun _ => .none
  let y ← needC (vowOf m.1); let y' ← needC (vowOf m.2)
  let g ← OptionT.mk (resourceC (.inr (.G (rounds.ctx v.1.1) 2 default))); let own ← OptionT.lift (sample (unif F))
  let c : T.suite.Com := (g.1, g.2 + shareBits own); let L := pick y.1 y'.1 c
  let m ← bothC n (.inr .committed) fun i => .commitments v.1 L (pick y.2 y'.2 (known (.commitment c, 2, i, v)).2.2)
  let u ← needC (openingOf m.1); let u' ← needC (openingOf m.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 u'.1 default
  pure (fun i => .openings v.1 r (pick u.2 u'.2 (known (.opening default, 2, i, v.1, h)).2.2), h ++ [.inr (listOf v.1.2 r)])
/-- The old parties in their run `n` of the session `sid` on the task `t`, which the command `c` starts. -/
def dealingC (n sid : ℕ) (t : Task) (c : Command τ) : NetC T (Passed T × Passed T) := do
  let _ ← bothC n (.inl c) fun _ => .none; let _ ← bothC n (.inr (.sums 0 0 0)) fun _ => .none
  let (e, h) ← vowC n (.seed 0) (Place.at ⟨sid, t, none, seeded⟩, [])
  let m ← bothC n (.inr .go) e
  let (e', h') ← vowC n (.opened 0 (bitsOf (true, true)) 0) (Place.at ⟨sid, t, none, shown⟩, h)
  pure ((m, h), ← bothC n (.inr (.listed 0)) e', h')
/-- Party 3 gets the view `L` and the empty echo of the check at `p`. -/
def echoC (L : List In) (p : Place) (m : Passed T) : NetC T (List (Note τ)) := do
  let t ← needC (echoOf m.1.1); let t' ← needC (echoOf m.1.2)
  pure (← goC 3 0 (.inr (.view L)) (.passed p.at (pick t t' (known (.passed, 2, 3, p.at, m.2)).2.2) m.2)).2

/-! ## The whole run -/
variable (T) (old sid : ℕ)
/-- The relay ends in the word that party 3 noted the key, which a party does when it stores its share. -/
def relayC : MovesC T Prop := (· = some [.key key]) <$> OptionT.run do
  let s ← OptionT.mk (resourceC (.inl .crs))
  needC (← OptionT.lift ((sessionC T.wider made 0 s (rules 5) 21 fun _ => (⟨old, key, 0, 0⟩ : Entry)).via inEngineC)).1
  let _ ← dealingC 0 old (.keygen com) (.keygen com (.keygen old))
  needC (← OptionT.lift ((sessionC T.wider (moved old) 2 s (rules 5) 9 fun _ => (⟨sid, key, 0, 0⟩ : Entry)).via inEngineC)).1
  let t := Task.reshare old ⟨key, com⟩ {0, 1, 2} next; let c (new) := Command.reshare ⟨key, com⟩ next (Aux.reshare sid old {0, 1, 2} new)
  let (m, m') ← dealingC 1 sid t (c false)
  let _ ← goC 3 0 (.inl (c true)) .none; let _ ← echoC seeded ⟨sid, t, none, seeded⟩ m
  echoC (.listed 0 :: shown) ⟨sid, t, none, shown⟩ m'
variable {T} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The network makes the calls `q` to the exchange, and then it runs the relay. -/
def movingC (q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit) : PlayerC caps T limits 5 κ σ X Prop := fun _ => do
  q.via fun y => .ask (.inr y) .ret
  (relayC T old sid).via fun y => .ask (.inl y) .ret

/-- **A key generation and a resharing pass when each party makes its own keys**, if the KEM fails with a chance below one sixth. The goal
reads the word of the relay. -/
def PassesC : Prop := ∀ T old sid (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a, Names T old sid → Laid party a →
  κ.failure < 1 / 6 → 0 < chanceC party F₀ Ψ (fun r _ => pure r) (movingC old sid (exchanges old sid a))
/-- **Control.** If party 3 gets no ciphertext for its key with party 1, the relay never meets the goal, whatever else the network exchanges.
The run is then lost by the rule on a read with no key, so this control tests no tag. -/
def NeededC : Prop := ∀ T old sid (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ q,
  Prog.Calls (Sum.elim (fun _ => false) fun y => y.1 = ((T.name sid, 1, 4), true)) q 0 → chanceC party F₀ Ψ (fun r _ => pure r) (movingC old sid q) = 0
end MoulinUnaided.Active.Reshared
