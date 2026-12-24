-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- Trait declaration: [core::ops::arith::Sub]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Sub (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  sub : Self → Rhs → Result Self_Output

/-- [aggregate_flat_verify::e::E]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.e.E := Array Std.U64 4#usize

/-- [aggregate_flat_verify::e::PlainAcc]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.e.PlainAcc := Array Std.U128 4#usize

/-- [aggregate_flat_verify::boolean::forms::Drawn]
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
structure boolean.forms.Drawn where
  lag : alloc.vec.Vec e.E
  al : alloc.vec.Vec e.E
  rt : alloc.vec.Vec e.E
  zt : alloc.vec.Vec e.E
  zy : alloc.vec.Vec e.E
  wb1 : alloc.vec.Vec e.E

/-- [aggregate_flat_verify::transcript::subfield::Reader]
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
structure transcript.subfield.Reader where
  outer : aggregate_verify.outer.shared.Transcript
  fresh : Bool
  missed : Bool
  first : Bool

/-- [aggregate_flat_verify::check::Check]
    Source: 'aggregate/flat-verify/src/check.rs' -/
inductive check.Check where
| ClaimShape : check.Check
| ClaimOnWords : check.Check
| Layer : check.Check
| Alignment : check.Check
| Pole : check.Check
| Unweighed : check.Check
| Carried : check.Check
| Closing : check.Check
| Grinding : check.Check
| LastEvaluation : check.Check
| RingSwitch : check.Check
| Root : check.Check
| Ball : check.Check
| SlotTable : check.Check
| ExponentBits : check.Check
| NonceBlock : check.Check
| BlockChallenge : check.Check
| ClassShape : check.Check
| FoldsOverF : check.Check
| FoldsOverFp : check.Check
| FourLeaves : check.Check
| KeyRoot : check.Check
| Leaves : check.Check
| ExponentLeaves : check.Check
| PointLength : check.Check
| LowerLayer : check.Check
| ObjectShort : check.Check
| Opening : check.Check
| ProofLong : check.Check
| ProofShort : check.Check
| RowsOverF : check.Check
| RowsOverFp : check.Check
| Split : check.Check
| ThreeSides : check.Check
| TwistEnd : check.Check
| UpperLayer : check.Check
| Zerocheck : check.Check
| Slices : check.Check
| OpeningNonce : check.Check
| OpeningPaths : check.Check
| OpeningEnd : check.Check
| FirstNonce : check.Check
| PointNonce : check.Check
| RingNonce : check.Check
| LinkNonce : check.Check
| ZerocheckNonce : check.Check
| SkipNonce : check.Check
| NoncesLeft : check.Check
def _root_.aggregate_flat_verify.check.Check.read_discriminant (x : check.Check) : Std.Isize :=
  match x with
  | check.Check.ClaimShape .. => 0#isize
  | check.Check.ClaimOnWords .. => 1#isize
  | check.Check.Layer .. => 2#isize
  | check.Check.Alignment .. => 3#isize
  | check.Check.Pole .. => 4#isize
  | check.Check.Unweighed .. => 5#isize
  | check.Check.Carried .. => 6#isize
  | check.Check.Closing .. => 7#isize
  | check.Check.Grinding .. => 8#isize
  | check.Check.LastEvaluation .. => 9#isize
  | check.Check.RingSwitch .. => 10#isize
  | check.Check.Root .. => 11#isize
  | check.Check.Ball .. => 12#isize
  | check.Check.SlotTable .. => 13#isize
  | check.Check.ExponentBits .. => 14#isize
  | check.Check.NonceBlock .. => 15#isize
  | check.Check.BlockChallenge .. => 16#isize
  | check.Check.ClassShape .. => 17#isize
  | check.Check.FoldsOverF .. => 18#isize
  | check.Check.FoldsOverFp .. => 19#isize
  | check.Check.FourLeaves .. => 20#isize
  | check.Check.KeyRoot .. => 21#isize
  | check.Check.Leaves .. => 22#isize
  | check.Check.ExponentLeaves .. => 23#isize
  | check.Check.PointLength .. => 24#isize
  | check.Check.LowerLayer .. => 25#isize
  | check.Check.ObjectShort .. => 26#isize
  | check.Check.Opening .. => 27#isize
  | check.Check.ProofLong .. => 28#isize
  | check.Check.ProofShort .. => 29#isize
  | check.Check.RowsOverF .. => 30#isize
  | check.Check.RowsOverFp .. => 31#isize
  | check.Check.Split .. => 32#isize
  | check.Check.ThreeSides .. => 33#isize
  | check.Check.TwistEnd .. => 34#isize
  | check.Check.UpperLayer .. => 35#isize
  | check.Check.Zerocheck .. => 36#isize
  | check.Check.Slices .. => 37#isize
  | check.Check.OpeningNonce .. => 38#isize
  | check.Check.OpeningPaths .. => 39#isize
  | check.Check.OpeningEnd .. => 40#isize
  | check.Check.FirstNonce .. => 41#isize
  | check.Check.PointNonce .. => 42#isize
  | check.Check.RingNonce .. => 43#isize
  | check.Check.LinkNonce .. => 44#isize
  | check.Check.ZerocheckNonce .. => 45#isize
  | check.Check.SkipNonce .. => 46#isize
  | check.Check.NoncesLeft .. => 47#isize
instance check.Check.discriminant : Discriminant (check.Check) Std.Isize := ⟨check.Check.read_discriminant⟩

/-- [aggregate_flat_verify::Refusal]
    Source: 'aggregate/flat-verify/src/lib.rs' -/
@[reducible]
def Refusal := check.Check

/-- [aggregate_flat_verify::pins::Level]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Level where
  fold : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize

/-- [aggregate_flat_verify::pins::Few]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Few (T : Type) (N : Std.Usize) where
  items : Array T N
  len : Std.Usize

/-- [aggregate_flat_verify::pins::Schedule]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Schedule where
  row_slot_bits : Std.Usize
  column_word_bits : Std.Usize
  word_blocks : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize
  levels : pins.Few pins.Level 3#usize
  grinding : pins.Few Std.U32 4#usize

/-- [aggregate_flat_verify::pins::Rounding]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
inductive pins.Rounding where
| Rounded : pins.Rounding
| Unrounded : pins.Rounding
| Absent : pins.Rounding
def _root_.aggregate_flat_verify.pins.Rounding.read_discriminant (x : pins.Rounding) : Std.Isize :=
  match x with
  | pins.Rounding.Rounded .. => 0#isize
  | pins.Rounding.Unrounded .. => 1#isize
  | pins.Rounding.Absent .. => 2#isize
instance pins.Rounding.discriminant : Discriminant (pins.Rounding) Std.Isize := ⟨pins.Rounding.read_discriminant⟩

/-- [aggregate_flat_verify::pins::Form]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
inductive pins.Form where
| Whole : pins.Form
| Half : pins.Form
def _root_.aggregate_flat_verify.pins.Form.read_discriminant (x : pins.Form) : Std.Isize :=
  match x with
  | pins.Form.Whole .. => 0#isize
  | pins.Form.Half .. => 1#isize
instance pins.Form.discriminant : Discriminant (pins.Form) Std.Isize := ⟨pins.Form.read_discriminant⟩

/-- [aggregate_flat_verify::pins::Pin]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Pin where
  byte : Std.U8
  form : pins.Form
  digest : pins.Rounding
  n : Std.Usize
  row_bits : Std.Usize
  grind_first : Std.U32
  grind_roots : Std.U32
  opening : pins.Schedule

/-- [aggregate_flat_verify::keys::Key]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
structure keys.Key where
  rows : alloc.vec.Vec Std.U8
  matrix : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize

/-- [aggregate_flat_verify::keys::Held]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
structure keys.Held where
  keys : alloc.vec.Vec aggregate_flat_verify.keys.Key
  digest : Array Std.U64 8#usize

/-- [aggregate_flat_verify::statement::held::Statement]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
structure statement.held.Statement where
  pin : pins.Pin
  held : keys.Held
  bitmap : Slice Std.U8
  indices : Slice Std.Usize
  mu : Slice (Array Std.U8 64#usize)
  w1 : Slice (Array Std.U8 768#usize)
  challenges : Slice (Array Std.U8 48#usize)
  ct : Slice Std.U8

/-- [aggregate_flat_verify::link::BitClaim]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.BitClaim where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bit : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::claims::Sample]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
structure claims.Sample where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::claims::BitWeights]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
inductive claims.BitWeights where
| Eq : alloc.vec.Vec e.E → claims.BitWeights
| Word : claims.BitWeights
def _root_.aggregate_flat_verify.claims.BitWeights.read_discriminant (x : claims.BitWeights) : Std.Isize :=
  match x with
  | claims.BitWeights.Eq .. => 0#isize
  | claims.BitWeights.Word .. => 1#isize
instance claims.BitWeights.discriminant : Discriminant (claims.BitWeights) Std.Isize := ⟨claims.BitWeights.read_discriminant⟩

/-- [aggregate_flat_verify::claims::Claim]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
structure claims.Claim where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bits : claims.BitWeights
  value : e.E

/-- [aggregate_flat_verify::boolean::Middle]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
structure boolean.Middle where
  zo : alloc.vec.Vec e.E
  zt : alloc.vec.Vec e.E
  lanes : alloc.vec.Vec e.E
  ends : Array e.E 4#usize
  cb : e.E
  moved : alloc.vec.Vec e.E

/-- [aggregate_flat_verify::boolean::Carried]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
structure boolean.Carried where
  slot : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::fp::Fp]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.fp.Fp := Array Std.U64 4#usize

/-- [aggregate_flat_verify::fq::F]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.fq.F := Array Std.U32 6#usize

/-- [aggregate_flat_verify::statement::held::Hashed]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
structure statement.held.Hashed where
  mu : alloc.vec.Vec (Array Std.U8 64#usize)
  challenges : alloc.vec.Vec (Array Std.U8 48#usize)

/-- Trait declaration: [aggregate_flat_verify::statement::held::Texts]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
structure statement.held.Texts (Self : Type) where
  count : Self → Result (Option Std.Usize)
  of : Self → Std.Usize → Result (Slice Std.U8)

/-- [aggregate_flat_verify::Refused]
    Source: 'aggregate/flat-verify/src/lib.rs' -/
inductive Refused where
| KeyLength : Std.Usize → Refused
| Unsupported : Refused
| Length : Refused
| Address : Refused
| Proof : check.Check → Refused
def _root_.aggregate_flat_verify.Refused.read_discriminant (x : Refused) : Std.Isize :=
  match x with
  | Refused.KeyLength .. => 0#isize
  | Refused.Unsupported .. => 1#isize
  | Refused.Length .. => 2#isize
  | Refused.Address .. => 3#isize
  | Refused.Proof .. => 4#isize
instance Refused.discriminant : Discriminant (Refused) Std.Isize := ⟨Refused.read_discriminant⟩

/-- Trait declaration: [aggregate_flat_verify::run::Runner]
    Source: 'aggregate/flat-verify/src/run.rs' -/
structure run.Runner (Self : Type) where

/-- [aggregate_flat_verify::pins::Digits]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Digits where
  log_ciphertexts : Std.Usize
  bits : Std.Usize
  dropped : Array Std.U32 2#usize
  errors : pins.Few (Std.Usize × Std.U64) 13#usize

/-- [aggregate_flat_verify::run::Checked]
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.run.Checked (R : Type) := R

/-- [aggregate_flat_verify::pins::level1::Kind]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
inductive pins.level1.Kind where
| WithDigest : pins.level1.Kind
| NoDigest : pins.level1.Kind
| WithDigestSmall : pins.level1.Kind
| NoDigestSmall : pins.level1.Kind
def _root_.aggregate_flat_verify.pins.level1.Kind.read_discriminant (x : pins.level1.Kind) : Std.Isize :=
  match x with
  | pins.level1.Kind.WithDigest .. => 0#isize
  | pins.level1.Kind.NoDigest .. => 1#isize
  | pins.level1.Kind.WithDigestSmall .. => 2#isize
  | pins.level1.Kind.NoDigestSmall .. => 3#isize
instance pins.level1.Kind.discriminant : Discriminant (pins.level1.Kind) Std.Isize := ⟨pins.level1.Kind.read_discriminant⟩

/-- [aggregate_flat_verify::object::Object]
    Source: 'aggregate/flat-verify/src/object.rs' -/
structure object.Object where
  pin : pins.Pin
  indices : alloc.vec.Vec Std.Usize
  bitmap : Slice Std.U8
  w1 : Slice (Array Std.U8 768#usize)
  ct : Slice Std.U8
  long : Bool
  proof : alloc.vec.Vec Std.U64

/-- [aggregate_flat_verify::link::Point]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Point (T : Type) where
  slot : alloc.vec.Vec T
  coefficient : alloc.vec.Vec T

/-- [aggregate_flat_verify::primes::Carried]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Carried where
  from_ct : fp.Fp
  rest : fp.Fp

/-- [aggregate_flat_verify::primes::Bound]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Bound where
  ring : fq.F
  digest : primes.Carried
  xs : alloc.vec.Vec fq.F
  ys : alloc.vec.Vec fp.Fp

/-- [aggregate_flat_verify::primes::Round]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Round where
  ring : Array fq.F 2#usize
  digest : Array fp.Fp 2#usize
  x : fq.F
  y : fp.Fp

/-- [aggregate_flat_verify::primes::Rounds]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Rounds where
  ring : link.Point fq.F
  digest : link.Point fp.Fp
  digit : alloc.vec.Vec fp.Fp
  transform : alloc.vec.Vec fq.F
  ring_point : fp.Fp
  ring_claim : fq.F
  digest_from_ct : fp.Fp
  digest_rest : fp.Fp

/-- [aggregate_flat_verify::primes::held::Sides]
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
structure primes.held.Sides where
  ring_weights : alloc.vec.Vec fq.F
  digit_weights : alloc.vec.Vec fp.Fp
  ring_want : fq.F
  side : fp.Fp
  digest_claim : fp.Fp

/-- [aggregate_flat_verify::transcript::subfield::Map]
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[reducible]
def _root_.aggregate_flat_verify.transcript.subfield.Map := aggregate_verify.outer.shared.Projection

/-- [aggregate_flat_verify::link::plain::Generators]
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
structure link.plain.Generators where
  eta : Array e.E 10#usize
  tables : alloc.vec.Vec (alloc.vec.Vec e.E)

/-- [aggregate_flat_verify::link::LeafClaim]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.LeafClaim where
  generators : link.plain.Generators
  point : alloc.vec.Vec e.E
  value : e.E
  map : Option transcript.subfield.Map

/-- [aggregate_flat_verify::link::held::Link]
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
structure link.held.Link where
  ring_rows : fq.F
  digest_rows : fp.Fp
  bits : link.BitClaim
  leaves : link.LeafClaim

/-- [aggregate_flat_verify::primes::held::OverRing]
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
structure primes.held.OverRing where
  keys : Array fq.F 6#usize
  sum : fq.F
  clear : Array fq.F 2#usize
  set : fq.F

/-- [aggregate_flat_verify::primes::ErrorDigit]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.ErrorDigit where
  slot : Std.Usize
  digit : Std.Usize
  ciphertext : Std.Usize
  half : Std.Usize
  residue : Std.Usize
  weight : Std.U64

/-- [aggregate_flat_verify::link::Shape]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Shape where
  n : Std.Usize
  r : Std.Usize
  slots : Std.Usize

/-- [aggregate_flat_verify::link::tree::Bits]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Bits where
  row : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bit : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::link::tree::Leaves]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Leaves where
  weight : Array e.E 4#usize
  first : alloc.vec.Vec e.E
  second : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::link::tree::Level]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Level where
  row : alloc.vec.Vec e.E
  position : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify::planes::Part]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
structure planes.Part where
  plane : Std.Usize
  segment : Std.Usize
  weight : Std.U32

/-- [aggregate_flat_verify::link::Share]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Share (T : Type) where
  parts : alloc.vec.Vec planes.Part
  weights : alloc.vec.Vec T
  entry : alloc.vec.Vec T

/-- [aggregate_flat_verify::link::Side]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Side where
  plane : alloc.vec.Vec e.E
  entry : alloc.vec.Vec e.E
  vectors : Std.Usize
  ring : link.Share fq.F
  digest : link.Share fp.Fp

/-- [aggregate_flat_verify::link::plain::Weights]
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
structure link.plain.Weights where
  planes : alloc.vec.Vec e.E
  entries : alloc.vec.Vec e.E
  count : Std.Usize

/-- [aggregate_flat_verify::matrix::Matrix]
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
structure matrix.Matrix where
  a : alloc.vec.Vec Std.U64
  b : alloc.vec.Vec Std.U64

/-- [aggregate_flat_verify::statement::held::Messages]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
inductive statement.held.Messages where
| One : Slice Std.U8 → statement.held.Messages
| ByIndex : Slice (Slice Std.U8) → statement.held.Messages
def _root_.aggregate_flat_verify.statement.held.Messages.read_discriminant (x : statement.held.Messages) : Std.Isize :=
  match x with
  | statement.held.Messages.One .. => 0#isize
  | statement.held.Messages.ByIndex .. => 1#isize
instance statement.held.Messages.discriminant : Discriminant (statement.held.Messages) Std.Isize := ⟨statement.held.Messages.read_discriminant⟩

end aggregate_flat_verify
