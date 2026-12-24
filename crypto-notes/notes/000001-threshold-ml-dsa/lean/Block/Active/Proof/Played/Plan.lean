import Block.Active.Witness.Play
import Block.Active.Proof.Played.Ties
import Block.Active.Proof.Played.Engine
import Block.Joined.Proof.Path.Values
import Block.Joined.Proof.Path.Real
import MoulinUnaided.Proof.Played.Made
/-! # The parts of the path through the whole game -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
section
variable (T : Tools G₃)
abbrev Opened := Flat.Ora G₃ ⊕ T.suite.Handle × T.suite.Input
abbrev Opened.Ans : Opened T → Type := Two (Flat.Ora.Ans _) fun _ => T.suite.Stream
/-- The protocol on real messages, with all streams of honest pairs left open. -/
abbrev Wired : Scheme τ (Opened T) (Opened.Ans T) := (Flat.opened caps T limits 4).onWire T.suite (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev rulesOf : Model (Wired T) := wired (τ := τ) (Flat.board caps T limits 4)
end
/-- The signature of the pick `p` on the nonce 0. -/
def sig (A : Mat) (s : Pair) (p : Pick) : Sig := let z := offsetVec p.offset + scale p.c (modq s.1)
  ⟨p.ct, z, hintsFor ⟨0, A, high (image A s)⟩ p.c z (bucket (offsetBy A 0 p.offset))⟩
/-- The table gives one matrix, the key is short and kept under each mask of its quotient, the pick at the commitment 0 is `p`, the test
accepts at the noise `2^41`, and the signature verifies. -/
structure Fine (g : Table) (A : Mat) (s : Pair) (msg : Bytes) (p : Pick) : Prop where
  mat : ∀ rho, g (.expandA rho) = A
  short : size s.1 ≤ 4
  bits : testBits s = (true, true)
  kept : ∀ κ, (∀ c, (maskedImage A s κ c).val < 2 ^ 20 * q) ∧ reduceQ (maskedImage A s κ) = image A s
  pick : ∀ rho, pickAt g (rho, high (image A s)) msg 0 = some p
  gate : Accepts row ((linearForm p.c (cross row 0 s) (gram row s) : ℤ) + 2 ^ 41) 0
  valid : ∀ rho, Hop.eval g (accepts (call <| Oracle.hash ·) 55 ⟨rho, A, high (image A s)⟩ msg (sig A s p))
def bump (k : ℕ → ℕ) (i : ℕ) (x : Command τ ⊕ In) : ℕ → ℕ := if x.isLeft then update k i (k i + 1) else k
theorem bump_two (n) (t : Command τ) : bump (bump (upto n) 0 (.inl t)) 1 (.inl t) = upto (n + 1) := by
  funext i; rcases i with _ | _ | i <;> simp [bump, upto]
abbrev Said := List (Act rounds Val F)

/-- The values of key generation, with the matrix and the key. -/
structure Draw extends Keying where (A : Mat) (s : Pair)
def keyOn (x : Draw) : Key := keyOf x.sd (maskedImage x.A x.s x.κ)
/-- The shares of the three parties sum to the values of `x`. -/
structure Keyed (f : ℕ → Fetched) (me : Fetched) (x : Draw) : Prop where
  sum : (f 0).keying + (f 1).keying + me.keying = (0, 0, (x.total x.s).2.2)
  key : x.M = authOf x.s x.M.2.1
  wide : ∀ i ≤ 1, (f i).wide = 0 ∧ (f i).dealt = (x.M, 0)
  own : me.wide = 0 ∧ me.dealt.2 = 0
abbrev bat (x : Draw) (old : ℕ) : Task := .batch old ⟨keyOn x, com⟩ {0, 1} Witness.level
/-- What the two sessions of the engine hand to the parties, on the string `str` that gives the key `s`. -/
def Values (str : Crs G₃) (s : Pair) : Prop :=
  Ends (scene (rules 4) str made) (fun a out => ∀ e, Holds (scene (rules 4) str made) a out e → ∀ (v : Entry) A,
    ∃ f ∈ (handed v (MoulinBlock.Engine.honestPart e)).support, ∃ x, Keyed f (mine str (some (a 2))) ⟨x, A, s⟩) ∧
  ∀ old, Ends (scene (rules 4) str (loaded old)) fun a out => ∀ e, Holds (scene (rules 4) str (loaded old)) a out e → ∀ x, coinOf e.told = Witness.level ∧
    Live (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧ ∃ g ∈ (handed ⟨2, keyOn x, 0, 0⟩ (MoulinBlock.Engine.honestPart e)).support,
      (g 0).pub (0 : Fin 238) = pubOf (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧ ∃ X, Tried (0 : Fin 238) g X ∧
        (X.tries (0 : Fin 238)).E = 2 ^ 41

abbrev Cfg (T : Tools G₃) := Config (Wired T)
variable {T : Tools G₃}
/-- How the game answers a move of the relay. -/
def host (x : Move (Real (closed caps T limits 4) T.suite)) (c : Cfg T) : Prog (Opened T) (Opened.Ans T) (x.Reply × Cfg T) :=
  ((Flat.up x).via (carry (τ := τ))).serve (rulesOf T).answer c
variable (T) in
/-- The table of the oracles, the streams on the path, and the handles under which they may be read. -/
structure Streams where
  (tab : Table)
  (g : MoulinBlock.EngineWire.Handle G₃ × Early G₃ → (Octets 32 × MoulinBlock.Engine.Dealt) × MoulinBlock.EngineWire.Pad) (ok : MoulinBlock.EngineWire.Handle G₃ → Prop)
  (fl : T.suite.Handle × T.suite.Input → T.suite.Stream) (ok' : T.suite.Handle → Prop)
variable (σ : Streams T)
def rel : Host (Opened.Ans T) Unit
  | .inl (.inl z), _, r, _ => r = σ.tab z
  | .inl (.inr y), _, r, _ => σ.ok y.1 ∧ r = σ.g y
  | .inr y, _, r, _ => σ.ok' y.1 ∧ r = σ.fl y
def Can {α : Type} (p : Moves T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := ∃ a c', Walk (rel σ) (p.serve host c) () (a, c') () ∧ P a c'
/-- The same for a relay that may stop, and does not. -/
def Gets {α : Type} (p : Net T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := Can σ p.run c fun r c' => ∃ a, r = some a ∧ P a c'
/-- The log: party 2 is corrupt, party `i` started the runs below `k i` on the commands `cmd`, and the notes. -/
structure Told (cmd : ℕ → Command τ) (w : Log (Wired T)) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = (· = 2)
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
def cmd (x : Draw) (old : ℕ) (msg : Bytes) : ℕ → Command τ
  | 0 => .keygen com (.keygen old) | 1 => .other (.coin 2 old) | 2 => .other (.batch 2 old {0, 1} Witness.level)
  | 3 => .sign (request (keyOn x) msg)
  | _ => .coordinate (request (keyOn x) msg)
omit σ
variable {α : Type}
/-- The key of parties 0 and 1 in key generation, and that of the share which the session `old` stored. -/
def first : MoulinBlock.EngineWire.Handle G₃ := (.inr (made, nonces made 0), 0, 1)
def stored (old : ℕ) : MoulinBlock.EngineWire.Handle G₃ := (.inl (0, old), 0, 1)
/-- On any streams, the open game has a path to the goal that reads under these two keys alone. -/
def Reaches (ω : Table) (win : Goal (Wired T) α) (p : Moves T α) : Prop := ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧
  ∀ (ok : MoulinBlock.EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
    (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
    Walk (rel ⟨ω, g, ok, fl, ok'⟩) ((rulesOf T).game {2} win fun w => (Flat.lifted (fun _ => p) w).via (carry (τ := τ))) () True ()
def isStored : PairKey T → Bool | .inl (.inl _, _) => true | _ => false
end Block.Active.Played
