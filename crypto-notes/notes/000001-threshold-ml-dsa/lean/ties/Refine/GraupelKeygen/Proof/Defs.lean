import Refine.GraupelKeygen.Statement.Reading
import Rust.Std.Spec
/-! # Relations that only the proofs read -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

/-- Claim number n. -/
def ClaimIs (c : upload.Claim) (n : ℕ) : Prop :=
  c.prime.val = (target n).p ∧ c.digits.val = (target n).digits ∧ c.on_shares = decide (188 ≤ n)
def ClaimsAre (l : List upload.Claim) : Prop := List.Forall₂ ClaimIs l (List.range 248)
/-- The streams of s are the lines of x, or each call gives the abort of x. -/
def LinesAre {S : Type} (I : draws.Streams S) (s : S) (x : Except Abort Lines) : Prop :=
  ∀ (step : Slice U8) (n : U16) l, l < 256 → bytes step.val = Wire.ascii "u" ++ Wire.le 1 l → I.stream s step n ⦃ r => match r, x with
    | .Ok t, .ok f => Yields t (f l n.val) | .Err a, .error b => a = b | _, _ => False ⦄
/-- What the claims read, from round 27 on. -/
structure PublicIs (p : claims.Public) (v : Public) : Prop where
  (sid : bytes p.sid.val = v.sid) (omega : Holding p.omega.val v.omega) (three : 36 ≤ v.omega.length)
  (rho : fixed 32 p.rho.val = v.rho) (table : bytes p.table.val = v.table)
  (limbs : List.Forall₂ (fun (f : Form) v => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus) limbForms v.limbs)
  (t : Below q p.t.val v.t) (shown : IntsAre p.projected.val (flat v.shown)) (short : ∀ b r, |v.shown b r| < 2 ^ 50)
/-- The groups and quarters of the rows. -/
def GroupsAre (l : List (Array Usize 2#usize)) : Prop :=
  l.map (nats ·.val) = upTo 72 fun r => [offset r / 61440, offset r % 61440 / 15360]
/-- The entries of the matrix whose rows the streams give. -/
def entryOf (row : ℕ → Stream) (k i : ℕ) : ℤ := Projection.ternary (![0, 2, 1, 3] (.ofNat 4 ((row k (i / 4)).val / 4 ^ (i % 4))))
/-- The state after the reply l has come through the channel and the number has moved on. The code's state is that of st but
for these two, and the specification's is { st with ch, round := st.round + 1 }. -/
def Moved (U : Outside) (s : late.Late) (st : Late) (ch : Chan) (L : moulin_mpc.channel.Landed) (l : Landed) : Prop :=
  ∃ s₀, LateIs U s₀ st ∧ s = { s₀ with channel := s.channel, round := s.round } ∧ s.round.val = st.round + 1 ∧
    ChannelIs s.channel ch ∧ ch = { st.ch with dg := ch.dg } ∧ Heard ch (ofAll st.round) L l
/-- A step gives the move and the state of the specification, or its abort. -/
def Stepped (U : Outside) (r : core.result.Result late.Step Stop × late.Late) (z : Except Stop (Move × Option Late)) : Prop :=
  Gives (fun x y => MoveIs x y.1 ∧ ∃ st ∈ y.2, LateIs U r.2 st) r.1 z
/-- The state before a round leaves through the channel: LateIs holds once the channel awaits the reply. -/
def Leaving (U : Outside) (s : late.Late) (st : Late) : Prop :=
  ChannelIs s.channel st.ch ∧ st.ch.party ∧ st.ch.parties = first st.com.N ∧ st.com.Valid U ∧ s.round.val = st.round ∧
  ∀ c r, ChannelIs c st.ch.sent → Awaits c st.ch.sent r → r.fields = ofAll st.round →
    LateIs U { s with channel := c } { st with ch := st.ch.sent, waiting := r }
omit X in theorem up_keep {m p q : Prop} {a b : ℕ} (h : m ↔ a < 26 ∧ p) (hab : a < 26 ↔ b < 26) (hp : p ↔ q := by rfl) : m ↔ b < 26 ∧ q := by
  rw [← hab, ← hp]; exact h
end Refine.GraupelKeygen
