-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- Trait declaration: [core::ops::arith::Add]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Add (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  add : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Sub]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Sub (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  sub : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Mul]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Mul (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  mul : Self → Rhs → Result Self_Output

/-- [aggregate_flat_verify_203::e::E]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.E := Array Std.U64 4#usize

/-- [aggregate_flat_verify_203::e::PlainAcc]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.PlainAcc := Array Std.U128 4#usize

/-- [aggregate_flat_verify_203::boolean::forms::Drawn]
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
structure boolean.forms.Drawn where
  lag : alloc.vec.Vec e.E
  al : alloc.vec.Vec e.E
  rt : alloc.vec.Vec e.E
  zt : alloc.vec.Vec e.E
  zy : alloc.vec.Vec e.E
  wb1 : alloc.vec.Vec e.E

/-- [aggregate_flat_verify_203::oracle::plain::keyed::Chain]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
structure oracle.plain.keyed.Chain where
  key : Array Std.U64 8#usize
  «class» : Std.U8
  round : Std.U16
  cv : Array Std.U64 8#usize
  «open» : alloc.vec.Vec Std.U64
  last : alloc.vec.Vec Std.U8
  out : Array Std.U64 8#usize
  block : Std.U32
  read : Std.Usize
  fresh : Bool

/-- [aggregate_flat_verify_203::transcript::whole::Reader]
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
structure transcript.whole.Reader where
  chain : oracle.plain.keyed.Chain
  rest : Slice Std.U64

/-- [aggregate_flat_verify_203::check::Check]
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
def _root_.aggregate_flat_verify_203.check.Check.read_discriminant (x : check.Check) : Std.Isize :=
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

/-- [aggregate_flat_verify_203::Refusal]
    Source: 'aggregate/flat-verify/src/lib.rs' -/
@[reducible]
def Refusal := check.Check

/-- [aggregate_flat_verify_203::pins::Level]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Level where
  fold : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize

/-- [aggregate_flat_verify_203::pins::Few]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Few (T : Type) (N : Std.Usize) where
  items : Array T N
  len : Std.Usize

/-- [aggregate_flat_verify_203::pins::Schedule]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Schedule where
  row_slot_bits : Std.Usize
  column_word_bits : Std.Usize
  word_blocks : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize
  levels : pins.Few pins.Level 3#usize
  grinding : pins.Few Std.U32 4#usize

/-- [aggregate_flat_verify_203::pins::Rounding]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
inductive pins.Rounding where
| Rounded : pins.Rounding
| Unrounded : pins.Rounding
| Absent : pins.Rounding
def _root_.aggregate_flat_verify_203.pins.Rounding.read_discriminant (x : pins.Rounding) : Std.Isize :=
  match x with
  | pins.Rounding.Rounded .. => 0#isize
  | pins.Rounding.Unrounded .. => 1#isize
  | pins.Rounding.Absent .. => 2#isize
instance pins.Rounding.discriminant : Discriminant (pins.Rounding) Std.Isize := ⟨pins.Rounding.read_discriminant⟩

/-- [aggregate_flat_verify_203::pins::Form]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
inductive pins.Form where
| Whole : pins.Form
| Half : pins.Form
def _root_.aggregate_flat_verify_203.pins.Form.read_discriminant (x : pins.Form) : Std.Isize :=
  match x with
  | pins.Form.Whole .. => 0#isize
  | pins.Form.Half .. => 1#isize
instance pins.Form.discriminant : Discriminant (pins.Form) Std.Isize := ⟨pins.Form.read_discriminant⟩

/-- [aggregate_flat_verify_203::pins::Pin]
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

/-- [aggregate_flat_verify_203::keys::Key]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
structure keys.Key where
  rows : alloc.vec.Vec Std.U8
  matrix : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize

/-- [aggregate_flat_verify_203::keys::Held]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
structure keys.Held where
  keys : alloc.vec.Vec aggregate_flat_verify_203.keys.Key
  digest : Array Std.U64 8#usize

/-- [aggregate_flat_verify_203::statement::held::Statement]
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

/-- [aggregate_flat_verify_203::link::BitClaim]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.BitClaim where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bit : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::claims::Sample]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
structure claims.Sample where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::claims::BitWeights]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
inductive claims.BitWeights where
| Eq : alloc.vec.Vec e.E → claims.BitWeights
| Word : claims.BitWeights
def _root_.aggregate_flat_verify_203.claims.BitWeights.read_discriminant (x : claims.BitWeights) : Std.Isize :=
  match x with
  | claims.BitWeights.Eq .. => 0#isize
  | claims.BitWeights.Word .. => 1#isize
instance claims.BitWeights.discriminant : Discriminant (claims.BitWeights) Std.Isize := ⟨claims.BitWeights.read_discriminant⟩

/-- [aggregate_flat_verify_203::claims::Claim]
    Source: 'aggregate/flat-verify/src/claims.rs' -/
structure claims.Claim where
  slot : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bits : claims.BitWeights
  value : e.E

/-- [aggregate_flat_verify_203::boolean::Middle]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
structure boolean.Middle where
  zo : alloc.vec.Vec e.E
  zt : alloc.vec.Vec e.E
  lanes : alloc.vec.Vec e.E
  ends : Array e.E 4#usize
  cb : e.E
  moved : alloc.vec.Vec e.E

/-- [aggregate_flat_verify_203::boolean::Carried]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
structure boolean.Carried where
  slot : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::pins::Layout]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Layout where
  slot_bits : Std.Usize
  word_bits : Std.Usize
  row_slot_bits : Std.Usize
  column_word_bits : Std.Usize
  word_blocks : Std.Usize

/-- [aggregate_flat_verify_203::fp::Fp]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.fp.Fp := Array Std.U64 5#usize

/-- [aggregate_flat_verify_203::fq::F]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.fq.F := Array Std.U32 9#usize

/-- [aggregate_flat_verify_203::statement::held::Hashed]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
structure statement.held.Hashed where
  mu : alloc.vec.Vec (Array Std.U8 64#usize)
  challenges : alloc.vec.Vec (Array Std.U8 48#usize)

/-- Trait declaration: [aggregate_flat_verify_203::statement::held::Texts]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
structure statement.held.Texts (Self : Type) where
  count : Self → Result (Option Std.Usize)
  of : Self → Std.Usize → Result (Slice Std.U8)

/-- [aggregate_flat_verify_203::Refused]
    Source: 'aggregate/flat-verify/src/lib.rs' -/
inductive Refused where
| KeyLength : Std.Usize → Refused
| Header : Refused
| Unsupported : Refused
| Length : Refused
| Address : Refused
| Proof : check.Check → Refused
def _root_.aggregate_flat_verify_203.Refused.read_discriminant (x : Refused) : Std.Isize :=
  match x with
  | Refused.KeyLength .. => 0#isize
  | Refused.Header .. => 1#isize
  | Refused.Unsupported .. => 2#isize
  | Refused.Length .. => 3#isize
  | Refused.Address .. => 4#isize
  | Refused.Proof .. => 5#isize
instance Refused.discriminant : Discriminant (Refused) Std.Isize := ⟨Refused.read_discriminant⟩

/-- Trait declaration: [aggregate_flat_verify_203::run::Runner]
    Source: 'aggregate/flat-verify/src/run.rs' -/
structure run.Runner (Self : Type) where

/-- [aggregate_flat_verify_203::pins::Digits]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
structure pins.Digits where
  log_ciphertexts : Std.Usize
  bits : Std.Usize
  dropped : Array Std.U32 2#usize
  errors : pins.Few (Std.Usize × Std.U64) 13#usize

/-- [aggregate_flat_verify_203::run::Checked]
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.run.Checked (R : Type) := R

/-- [aggregate_flat_verify_203::object::Object]
    Source: 'aggregate/flat-verify/src/object.rs' -/
structure object.Object where
  pin : pins.Pin
  indices : alloc.vec.Vec Std.Usize
  bitmap : Slice Std.U8
  w1 : Slice (Array Std.U8 768#usize)
  ct : Slice Std.U8
  long : Bool
  proof : alloc.vec.Vec Std.U64

/-- [aggregate_flat_verify_203::link::Point]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Point (T : Type) where
  slot : alloc.vec.Vec T
  coefficient : alloc.vec.Vec T

/-- [aggregate_flat_verify_203::primes::Carried]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Carried where
  from_ct : fp.Fp
  rest : fp.Fp

/-- [aggregate_flat_verify_203::primes::Bound]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Bound where
  ring : fq.F
  digest : primes.Carried
  xs : alloc.vec.Vec fq.F
  ys : alloc.vec.Vec fp.Fp

/-- [aggregate_flat_verify_203::primes::Round]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.Round where
  ring : Array fq.F 2#usize
  digest : Array fp.Fp 2#usize
  x : fq.F
  y : fp.Fp

/-- [aggregate_flat_verify_203::primes::Rounds]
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

/-- [aggregate_flat_verify_203::primes::held::Sides]
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
structure primes.held.Sides where
  ring_weights : alloc.vec.Vec fq.F
  digit_weights : alloc.vec.Vec fp.Fp
  ring_want : fq.F
  side : fp.Fp
  digest_claim : fp.Fp

/-- [aggregate_flat_verify_203::transcript::whole::Map]
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.transcript.whole.Map := Unit

/-- [aggregate_flat_verify_203::link::plain::Generators]
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
structure link.plain.Generators where
  eta : Array e.E 14#usize
  tables : alloc.vec.Vec (alloc.vec.Vec e.E)

/-- [aggregate_flat_verify_203::link::LeafClaim]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.LeafClaim where
  generators : link.plain.Generators
  point : alloc.vec.Vec e.E
  value : e.E
  map : Option transcript.whole.Map

/-- [aggregate_flat_verify_203::link::held::Link]
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
structure link.held.Link where
  ring_rows : fq.F
  digest_rows : fp.Fp
  bits : link.BitClaim
  leaves : link.LeafClaim

/-- [aggregate_flat_verify_203::link::Shape]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Shape where
  n : Std.Usize
  r : Std.Usize
  slots : Std.Usize

/-- [aggregate_flat_verify_203::planes::Part]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
structure planes.Part where
  plane : Std.Usize
  segment : Std.Usize
  weight : Std.U32

/-- [aggregate_flat_verify_203::link::Share]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Share (T : Type) where
  parts : alloc.vec.Vec planes.Part
  weights : alloc.vec.Vec T
  entry : alloc.vec.Vec T

/-- [aggregate_flat_verify_203::link::Side]
    Source: 'aggregate/flat-verify/src/link.rs' -/
structure link.Side where
  plane : alloc.vec.Vec e.E
  entry : alloc.vec.Vec e.E
  vectors : Std.Usize
  ring : link.Share fq.F
  digest : link.Share fp.Fp

/-- [aggregate_flat_verify_203::link::plain::Weights]
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
structure link.plain.Weights where
  planes : alloc.vec.Vec e.E
  entries : alloc.vec.Vec e.E
  count : Std.Usize

/-- [aggregate_flat_verify_203::primes::held::OverRing]
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
structure primes.held.OverRing where
  keys : Array fq.F 6#usize
  sum : fq.F
  clear : Array fq.F 2#usize
  set : fq.F

/-- [aggregate_flat_verify_203::primes::ErrorDigit]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
structure primes.ErrorDigit where
  slot : Std.Usize
  digit : Std.Usize
  ciphertext : Std.Usize
  half : Std.Usize
  residue : Std.Usize
  weight : Std.U64

/-- [aggregate_flat_verify_203::link::tree::Bits]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Bits where
  row : alloc.vec.Vec e.E
  word : alloc.vec.Vec e.E
  bit : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::link::tree::Leaves]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Leaves where
  weight : Array e.E 4#usize
  first : alloc.vec.Vec e.E
  second : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::link::tree::Level]
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
structure link.tree.Level where
  row : alloc.vec.Vec e.E
  position : alloc.vec.Vec e.E
  value : e.E

/-- [aggregate_flat_verify_203::oracle::plain::keyed::Start]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
structure oracle.plain.keyed.Start where
  list : Bool
  key : Array Std.U64 8#usize

/-- [aggregate_flat_verify_203::opening::Group]
    Source: 'aggregate/flat-verify/src/opening.rs' -/
structure opening.Group where
  rho : alloc.vec.Vec e.E
  column : alloc.vec.Vec e.E
  switch : Array e.E 2#usize
  claim : e.E

/-- [aggregate_flat_verify_203::opening::Commitment]
    Source: 'aggregate/flat-verify/src/opening.rs' -/
structure opening.Commitment where
  tree : Std.U8
  root : Array Std.U64 6#usize
  size : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize
  width : Std.Usize
  weights : alloc.vec.Vec e.E

/-- [aggregate_flat_verify_203::opening::Outside]
    Source: 'aggregate/flat-verify/src/opening.rs' -/
structure opening.Outside where
  gamma : e.E
  z : e.E
  size : Std.Usize

/-- [aggregate_flat_verify_203::opening::Set]
    Source: 'aggregate/flat-verify/src/opening.rs' -/
structure opening.Set where
  «to» : opening.Commitment
  queries : alloc.vec.Vec Std.U32
  distinct : alloc.vec.Vec Std.U32
  rows : alloc.vec.Vec Std.U64
  siblings : alloc.vec.Vec Std.U64
  gamma : e.E
  last_power : e.E

/-- [aggregate_flat_verify_203::opening::Opened]
    Source: 'aggregate/flat-verify/src/opening.rs' -/
structure opening.Opened where
  claim : e.E
  size : Std.Usize
  point : alloc.vec.Vec e.E
  sets : alloc.vec.Vec opening.Set
  outside : alloc.vec.Vec opening.Outside

/-- [aggregate_flat_verify_203::tree::Sent]
    Source: 'aggregate/flat-verify/src/tree.rs' -/
structure tree.Sent where
  rest : Slice Std.U64

/-- [aggregate_flat_verify_203::matrix::Matrix]
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
structure matrix.Matrix where
  a : alloc.vec.Vec Std.U64
  b : alloc.vec.Vec Std.U64

/-- [aggregate_flat_verify_203::pins::registered::Folds]
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
structure pins.registered.Folds where
  log_rows : Std.Usize
  log_inv_rate : Std.Usize
  queries : Std.Usize

/-- [aggregate_flat_verify_203::pins::registered::RegisteredPin]
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
structure pins.registered.RegisteredPin where
  base : pins.Pin
  queries : Std.Usize
  grind_queries : Std.U32
  folds : pins.registered.Folds
  top : Std.Usize

/-- [aggregate_flat_verify_203::registered::statement::Statement]
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
structure registered.statement.Statement where
  pin : pins.registered.RegisteredPin
  keys : Std.Usize
  «name» : Array Std.U64 8#usize
  root : Array Std.U64 6#usize
  bitmap : Slice Std.U8
  indices : Slice Std.Usize
  «public» : Array Std.U64 27#usize
  ct : Slice Std.U8

/-- [aggregate_flat_verify_203::registered::powers::Rounds]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
structure registered.powers.Rounds where
  ya : Array e.E 23#usize
  batch : e.E
  place : alloc.vec.Vec e.E
  base : alloc.vec.Vec e.E
  twisted : e.E
  value : e.E
  bits : link.tree.Bits
  leaves : ((alloc.vec.Vec e.E) × e.E)

/-- [aggregate_flat_verify_203::registered::link::Link]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
structure registered.link.Link where
  fold_rows : (fq.F × fp.Fp)
  bits : link.BitClaim
  entries : link.BitClaim
  records : link.BitClaim
  leaves : link.LeafClaim
  powers : registered.powers.Rounds

/-- [aggregate_flat_verify_203::registered::Opened]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
structure registered.Opened where
  «name» : Array Std.U64 8#usize
  root : Array Std.U64 6#usize
  queries : alloc.vec.Vec Std.U32
  distinct : alloc.vec.Vec Std.U32
  rows : alloc.vec.Vec Std.U64
  siblings : alloc.vec.Vec Std.U64

/-- [aggregate_flat_verify_203::registered::Leaf]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
structure registered.Leaf where
  ring : Array Std.U32 148#usize
  digest : Array Std.U64 128#usize

/-- [aggregate_flat_verify_203::registered::rounds::Weights]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Weights where
  entries : (fq.F × fp.Fp)
  records : (fq.F × fp.Fp)

/-- [aggregate_flat_verify_203::registered::rounds::Sides]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Sides where
  ring_weights : alloc.vec.Vec fq.F
  digit_weights : alloc.vec.Vec fp.Fp
  weights : registered.rounds.Weights
  records : (fq.F × fp.Fp)

/-- [aggregate_flat_verify_203::registered::rounds::Carried]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Carried (T : Type) where
  factor : T
  rest : T

/-- [aggregate_flat_verify_203::registered::rounds::Folds]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Folds where
  opened : registered.Opened
  positions : alloc.vec.Vec Std.U32
  ring : alloc.vec.Vec fq.F
  digest : alloc.vec.Vec fp.Fp
  ring_step : fq.F
  digest_step : fp.Fp
  ring_claim : registered.rounds.Carried fq.F
  digest_claim : registered.rounds.Carried fp.Fp

/-- [aggregate_flat_verify_203::registered::rounds::Places]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Places where
  keys : Array fq.F 7#usize
  matrices : fp.Fp
  batch : Array fq.F 7#usize
  ring : alloc.vec.Vec fq.F
  digest : alloc.vec.Vec fp.Fp
  ring_claim : fq.F
  digest_claim : fp.Fp

/-- [aggregate_flat_verify_203::registered::powers::Base]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
structure registered.powers.Base where
  block : Std.Usize
  field : Std.Usize
  first : Std.Usize
  degree : Std.Usize
  width : Std.Usize
  «at» : Std.Usize
  bits : Std.Usize

/-- [aggregate_flat_verify_203::registered::link::Tree]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
structure registered.link.Tree where
  n : Std.Usize
  r : Std.Usize
  top : Std.Usize
  slots : Std.Usize

/-- [aggregate_flat_verify_203::registered::powers::Points]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
structure registered.powers.Points where
  entry_bits : alloc.vec.Vec e.E
  entries : alloc.vec.Vec e.E
  record_bits : alloc.vec.Vec e.E
  records : alloc.vec.Vec e.E
  last : e.E

/-- [aggregate_flat_verify_203::registered::link::Block]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
structure registered.link.Block where
  ring : link.Point fq.F
  ring_weights : Slice fq.F
  digest : link.Point fp.Fp
  digit_weights : Slice fp.Fp
  digit_bits : Std.Usize

/-- [aggregate_flat_verify_203::registered::records::Field]
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
structure registered.records.Field where
  «at» : Std.Usize
  bits : Std.Usize

/-- [aggregate_flat_verify_203::registered::rounds::plain::Transform]
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.registered.rounds.plain.Transform := alloc.vec.Vec fq.F

/-- [aggregate_flat_verify_203::registered::rounds::Bound]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
structure registered.rounds.Bound where
  ring : alloc.vec.Vec fq.F
  digest : alloc.vec.Vec fp.Fp
  ring_claim : registered.rounds.Carried fq.F
  digest_claim : registered.rounds.Carried fp.Fp

/-- [aggregate_flat_verify_203::registered::header::Header]
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
structure registered.header.Header where
  keys : Std.Usize
  n : Std.Usize
  «name» : Array Std.U64 8#usize
  root : Array Std.U64 6#usize
  labels : alloc.vec.Vec Std.U16

/-- [aggregate_flat_verify_203::registered::columns::plain::Columns]
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
structure registered.columns.plain.Columns where
  values : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [aggregate_flat_verify_203::registered::derive::Listed]
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
structure registered.derive.Listed where
  tr : Array Std.U8 64#usize
  absent : Bool

/-- [aggregate_flat_verify_203::registered::derive::KeyTable]
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
structure registered.derive.KeyTable where
  indices : alloc.vec.Vec registered.derive.Listed
  columns : registered.columns.plain.Columns
  header : registered.header.Header
  id : Array Std.U8 64#usize

/-- [aggregate_flat_verify_203::statement::held::Messages]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
inductive statement.held.Messages where
| One : Slice Std.U8 → statement.held.Messages
| ByIndex : Slice (Slice Std.U8) → statement.held.Messages
def _root_.aggregate_flat_verify_203.statement.held.Messages.read_discriminant (x : statement.held.Messages) : Std.Isize :=
  match x with
  | statement.held.Messages.One .. => 0#isize
  | statement.held.Messages.ByIndex .. => 1#isize
instance statement.held.Messages.discriminant : Discriminant (statement.held.Messages) Std.Isize := ⟨statement.held.Messages.read_discriminant⟩

end aggregate_flat_verify_203
