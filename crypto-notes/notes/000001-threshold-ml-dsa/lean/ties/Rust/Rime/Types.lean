-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

/-- [rime::arith::Pair]
    Source: 'rime/src/arith.rs' -/
structure arith.Pair where
  one : alloc.vec.Vec (Array Std.I32 256#usize)
  two : alloc.vec.Vec (Array Std.I32 256#usize)

/-- [rime::wipe::Wiped]
    Source: 'rime/src/wipe.rs' -/
@[reducible]
def _root_.rime.wipe.Wiped (T : Type) := T

/-- [rime::params::Level]
    Source: 'rime/src/params.rs' -/
structure params.Level where
  k : Std.Usize
  l : Std.Usize
  eta : Std.I32
  tau : Std.Usize
  hash : Std.Usize
  spread : Std.I128
  cap : Std.I64
  filter : Std.I64

/-- [rime::arith::Turns]
    Source: 'rime/src/arith.rs' -/
structure arith.Turns where
  starts : Array Std.U16 256#usize
  count : Std.Usize

/-- [rime::params::Place]
    Source: 'rime/src/params.rs' -/
structure params.Place where
  v : Std.U64
  ln_m : Std.U64
  nom : Std.U64
  nb : Std.U32
  ceiling : Std.U64
  forcing : Std.U64

/-- [rime::params::Suite]
    Source: 'rime/src/params.rs' -/
@[discriminant isize]
inductive params.Suite where
| Masked65 : params.Suite
| Flags65 : params.Suite
| Masked87 : params.Suite
| Flags87 : params.Suite
| Gaussian65 : params.Suite
| Gaussian87 : params.Suite
| Estimates65 : params.Suite
| Estimates87 : params.Suite
| Open65 : params.Suite
| Stamped87 : params.Suite
| Seeded65 : params.Suite
| Seeded87 : params.Suite
| Plain87 : params.Suite
| Clear65 : params.Suite
| Clear87 : params.Suite
| Shaped65 : params.Suite
| Shaped87 : params.Suite
| ShapedFlags65 : params.Suite
| ShapedFlags87 : params.Suite

/-- [rime::params::Row]
    Source: 'rime/src/params.rs' -/
structure params.Row where
  suite : params.Suite
  bound : Bool
  wanted : Bool
  level : params.Level
  t : Std.U16
  n : Std.U16
  piece : Array Std.U64 2#usize
  attempts : Std.Usize
  hidden : Std.U64
  tilt : Std.I64
  off : Std.I64
  filter : Std.I64
  d : Std.U64
  places : alloc.vec.Vec params.Place
  estimate : Array Std.I64 7#usize
  wide : Array Std.U64 4#usize
  bases : alloc.vec.Vec Std.U8
  modes : Array Std.Usize 2#usize
  shape : Array Std.I64 5#usize

/-- [rime::steer::Table]
    Source: 'rime/src/steer.rs' -/
structure steer.Table where
  first : alloc.vec.Vec (Array Std.U16 768#usize)
  second : alloc.vec.Vec (Array Std.U16 768#usize)
  coarse : alloc.vec.Vec (Array Std.U8 768#usize)
  low : alloc.vec.Vec (Array Std.I16 768#usize)

/-- [rime::group::Group]
    Source: 'rime/src/group.rs' -/
structure group.Group where
  row : params.Row
  pid : Array Std.U8 64#usize
  gid : Array Std.U8 64#usize
  sid : Array Std.U8 64#usize
  ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  a : mldsa.ring.Matrix
  images : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))
  pk : alloc.vec.Vec Std.U8
  set : mldsa.params.Set
  «public» : Option mldsa.verify.PublicKey
  tr : Array Std.U8 64#usize
  steer : rime.steer.Table
  piece : gauss.Shape
  nonce : alloc.vec.Vec gauss.Shape
  trials : alloc.vec.Vec (Array Std.U64 64#usize)
  blur : alloc.vec.Vec gauss.Shape
  wide : alloc.vec.Vec gauss.Shape

/-- [rime::params::Form]
    Source: 'rime/src/params.rs' -/
@[discriminant isize]
inductive params.Form where
| Masked : params.Form
| Flags : params.Form
| Open : params.Form
| Stamped : params.Form
| Plain : params.Form
| Clear : params.Form

/-- [rime::frame::Framed]
    Source: 'rime/src/frame.rs' -/
structure frame.Framed where
  input : wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime::batch::Batch]
    Source: 'rime/src/batch.rs' -/
structure batch.Batch where
  gid : Array Std.U8 64#usize
  s : Std.U16
  signers : alloc.vec.Vec Std.U16
  handles : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime::batch::Listed]
    Source: 'rime/src/batch.rs' -/
structure batch.Listed where
  b : batch.Batch
  listed : alloc.vec.Vec Std.U8

/-- [rime::batch::Ready]
    Source: 'rime/src/batch.rs' -/
structure batch.Ready where
  l : batch.Listed
  sds : alloc.vec.Vec Std.U8
  dg : Array Std.U8 64#usize

/-- [rime::Abort]
    Source: 'rime/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Coordinator : Abort
| Party : Std.U16 → Abort
| Nobody : Abort
| Refused : Abort
| KeyCheck : Abort

/-- [rime::batch::Unsigned]
    Source: 'rime/src/batch.rs' -/
structure batch.Unsigned where
  ready : batch.Ready
  abort : Abort

/-- [rime::content::Content]
    Source: 'rime/src/content.rs' -/
structure content.Content where
  dg : Array Std.U8 64#usize
  key : alloc.vec.Vec Std.U8
  stamp : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  ssid : Array Std.U8 64#usize
  digits : alloc.vec.Vec (Array Std.I16 256#usize)
  passes : Bool

/-- [rime::batch::Signing]
    Source: 'rime/src/batch.rs' -/
structure batch.Signing where
  l : batch.Listed
  c : content.Content
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8

/-- [rime::steer::Pick]
    Source: 'rime/src/steer.rs' -/
structure steer.Pick where
  shift : Std.U32
  w1 : alloc.vec.Vec (Array Std.I32 256#usize)
  ctilde : alloc.vec.Vec Std.U8
  c : Array Std.I32 256#usize

/-- [rime::pack::Reader]
    Source: 'rime/src/pack.rs' -/
structure pack.Reader where
  «at» : Std.Usize
  refusal : Abort

/-- [rime::share::Share]
    Source: 'rime/src/share.rs' -/
structure share.Share where
  i : Std.U16
  key : wipe.Wiped (Array Std.U8 32#usize)
  pairs : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))
  session : wipe.Wiped (Array Std.U8 32#usize)
  held : alloc.vec.Vec Std.U16
  pieces : alloc.vec.Vec (wipe.Wiped arith.Pair)
  seeds : wipe.Wiped (alloc.vec.Vec Std.U8)
  estimates : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))

/-- [rime::describe::Description]
    Source: 'rime/src/describe.rs' -/
structure describe.Description where
  bytes : alloc.vec.Vec Std.U8
  row : params.Row
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  pid : Array Std.U8 64#usize

/-- [rime::halves::ClearGroup]
    Source: 'rime/src/halves.rs' -/
structure halves.ClearGroup where
  g : group.Group
  d : describe.Description
  nonce : gauss.Shape

/-- [rime::clear::ClearSigner]
    Source: 'rime/src/clear.rs' -/
structure clear.ClearSigner where
  c : halves.ClearGroup
  me : ((Array Std.U8 64#usize) × Std.U16)
  share : rime.share.Share
  seed : wipe.Wiped (Array Std.U8 32#usize)
  blur : gauss.Shape

/-- [rime::group::Certifications]
    Source: 'rime/src/group.rs' -/
structure group.Certifications where
  boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  sigs : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime::group::Checked]
    Source: 'rime/src/group.rs' -/
structure group.Checked where
  g : group.Group
  description : describe.Description
  boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime::group::Published]
    Source: 'rime/src/group.rs' -/
structure group.Published where
  rho : Array Std.U8 32#usize
  sid : Array Std.U8 64#usize
  ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  images : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [rime::session::Signer]
    Source: 'rime/src/session.rs' -/
structure session.Signer where
  g : group.Group
  share : rime.share.Share
  seed : wipe.Wiped (Array Std.U8 32#usize)
  mac : Array Std.U8 64#usize

/-- [rime::coordinator::Session]
    Source: 'rime/src/coordinator.rs' -/
structure coordinator.Session where
  gid : Array Std.U8 64#usize
  stage : Std.U8
  bound : Bool
  s : Std.U16
  members : alloc.vec.Vec Std.U16
  handles : alloc.vec.Vec (Array Std.U8 64#usize)
  cms : alloc.vec.Vec Std.U8
  sws : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))
  sum : alloc.vec.Vec Std.U8
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec (Option steer.Pick)
  wanted : alloc.vec.Vec Std.U8
  «local» : Std.Usize
  waiting : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  made : Std.U64
  passed : Std.U64

/-- [rime::coordinator::Commits]
    Source: 'rime/src/coordinator.rs' -/
structure coordinator.Commits where
  cms : alloc.vec.Vec Std.U8
  sws : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))
  next : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime::wanted::Picks]
    Source: 'rime/src/wanted.rs' -/
structure wanted.Picks where
  gid : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8
  all : alloc.vec.Vec (Option steer.Pick)

/-- [rime::describe::Options]
    Source: 'rime/src/describe.rs' -/
structure describe.Options where
  bound : Bool
  wanted : Bool
  attempts : Std.U16

/-- [rime::halves::Frame]
    Source: 'rime/src/halves.rs' -/
structure halves.Frame where
  mode : Std.U8
  s : Std.U16
  hds : alloc.vec.Vec Std.U8
  rl : Array Std.U8 64#usize

/-- [rime::judge::Record]
    Source: 'rime/src/judge.rs' -/
structure judge.Record where
  l : Std.U16
  hd : Array Std.U8 64#usize
  tk : Array Std.U8 64#usize
  cm : alloc.vec.Vec Std.U8
  list : alloc.vec.Vec Std.U8
  highs : alloc.vec.Vec (Array Std.I32 256#usize)
  sd : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8
  codes : alloc.vec.Vec Std.U8
  responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [rime::judge::OpenSession]
    Source: 'rime/src/judge.rs' -/
structure judge.OpenSession where
  gid : Array Std.U8 64#usize
  s : Std.U16
  step : Std.U8
  quiet : Std.U16
  records : alloc.vec.Vec judge.Record
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  ssid : Array Std.U8 64#usize
  live : alloc.vec.Vec Std.Usize
  sum : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec (Option steer.Pick)

/-- [rime::spread::Sums]
    Source: 'rime/src/spread.rs' -/
structure spread.Sums where
  one : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))
  two : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))
  count : wipe.Wiped Std.U64

/-- [rime::transcript::Listed]
    Source: 'rime/src/transcript.rs' -/
structure transcript.Listed where
  entry : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8

/-- [rime::transcript::Transcript]
    Source: 'rime/src/transcript.rs' -/
structure transcript.Transcript where
  d : describe.Description
  round : Std.U16
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  entries : alloc.vec.Vec (alloc.vec.Vec transcript.Listed)
  rho : Array Std.U8 32#usize
  sid : Array Std.U8 64#usize
  «public» : alloc.vec.Vec Std.U8

/-- [rime::keygen::KeyGen]
    Source: 'rime/src/keygen.rs' -/
structure keygen.KeyGen where
  run : transcript.Transcript
  seed : wipe.Wiped (Array Std.U8 32#usize)
  i : Std.U16
  root : wipe.Wiped (Array Std.U8 64#usize)
  role : wipe.Wiped (Array Std.U8 64#usize)
  dz : wipe.Wiped (Array Std.U8 64#usize)
  lower : wipe.Wiped (alloc.vec.Vec Std.U8)
  upper : wipe.Wiped (alloc.vec.Vec Std.U8)
  lower_links : wipe.Wiped (alloc.vec.Vec Std.U8)
  upper_links : wipe.Wiped (alloc.vec.Vec Std.U8)
  deals : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))
  mine : alloc.vec.Vec Std.U8

/-- [rime::keygen::Next]
    Source: 'rime/src/keygen.rs' -/
@[discriminant isize]
inductive keygen.Next where
| Round : keygen.KeyGen → alloc.vec.Vec Std.U8 → keygen.Next
| Certified : alloc.vec.Vec Std.U8 → keygen.Next

/-- [rime::keygen::Parcel]
    Source: 'rime/src/keygen.rs' -/
structure keygen.Parcel where
  mac : Array Std.U8 64#usize
  «private» : alloc.vec.Vec Std.U8
  key : wipe.Wiped (Array Std.U8 32#usize)
  ps : wipe.Wiped (Array Std.U8 64#usize)

/-- [rime::keygen::Received]
    Source: 'rime/src/keygen.rs' -/
structure keygen.Received where
  holds : Bool
  seeds : wipe.Wiped (alloc.vec.Vec Std.U8)
  key : wipe.Wiped (Array Std.U8 32#usize)
  ps : wipe.Wiped (Array Std.U8 64#usize)

/-- [rime::keygen::Relay]
    Source: 'rime/src/keygen.rs' -/
structure keygen.Relay where
  run : transcript.Transcript

/-- [rime::session::Owner]
    Source: 'rime/src/session.rs' -/
structure session.Owner where
  gid : Array Std.U8 64#usize
  i : Std.U16

/-- [rime::once::Token]
    Source: 'rime/src/once.rs' -/
structure once.Token where
  owner : session.Owner
  hd : Array Std.U8 64#usize
  tk : Array Std.U8 64#usize
  s : Std.U16
  cores : alloc.vec.Vec (wipe.Wiped arith.Pair)
  sums : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  columns : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [rime::once::Drawn]
    Source: 'rime/src/once.rs' -/
structure once.Drawn where
  x : once.Token
  sd : wipe.Wiped (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [rime::once::Bound]
    Source: 'rime/src/once.rs' -/
structure once.Bound where
  x : once.Token
  listed : alloc.vec.Vec Std.U8

/-- [rime::once::Asked]
    Source: 'rime/src/once.rs' -/
structure once.Asked where
  b : once.Bound
  c : content.Content
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8

/-- [rime::session::Offer]
    Source: 'rime/src/session.rs' -/
structure session.Offer where
  hd : Array Std.U8 64#usize
  owner : session.Owner

/-- [rime::open::OpenOffer]
    Source: 'rime/src/open.rs' -/
structure open.OpenOffer where
  owner : session.Owner
  hd : Array Std.U8 64#usize
  seeds : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))
  list : wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime::open::OpenCommitted]
    Source: 'rime/src/open.rs' -/
structure open.OpenCommitted where
  owner : session.Owner
  hd : Array Std.U8 64#usize
  s : Std.U16
  tk : Array Std.U8 64#usize
  seeds : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))
  nonces : alloc.vec.Vec (wipe.Wiped arith.Pair)
  highs : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  blur : wipe.Wiped arith.Pair
  sd : wipe.Wiped (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [rime::open::OpenRequest]
    Source: 'rime/src/open.rs' -/
structure open.OpenRequest where
  c : open.OpenCommitted
  aud : Array Std.U8 32#usize
  cms : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8
  signers : Std.U16
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8

/-- [rime::open::OpenRevealed]
    Source: 'rime/src/open.rs' -/
structure open.OpenRevealed where
  c : open.OpenCommitted
  mu : Array Std.U8 64#usize
  ssid : Array Std.U8 64#usize
  live : alloc.vec.Vec Std.Usize
  cms : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8

/-- [rime::open::Values]
    Source: 'rime/src/open.rs' -/
structure open.Values where
  «at» : Std.Usize
  share : wipe.Wiped arith.Pair
  image : alloc.vec.Vec (Array Std.I32 256#usize)
  table : Array Std.U128 80#usize
  coins : wipe.Wiped (alloc.vec.Vec Std.U64)

/-- [rime::open::Outcomes]
    Source: 'rime/src/open.rs' -/
structure open.Outcomes where
  codes : wipe.Wiped (alloc.vec.Vec Std.U8)
  responses : wipe.Wiped (alloc.vec.Vec Std.U8)
  sums : spread.Sums

/-- [rime::session::Committed]
    Source: 'rime/src/session.rs' -/
structure session.Committed where
  owner : session.Owner
  hd : Array Std.U8 64#usize
  s : Std.U16
  handles : alloc.vec.Vec Std.U8
  tk : Array Std.U8 64#usize
  nonces : alloc.vec.Vec (wipe.Wiped arith.Pair)
  sd : wipe.Wiped (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [rime::session::Pending]
    Source: 'rime/src/session.rs' -/
structure session.Pending where
  c : session.Committed
  signers : Std.U16
  cms : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8

/-- [rime::session::Revealed]
    Source: 'rime/src/session.rs' -/
structure session.Revealed where
  c : session.Committed
  s : Std.U16
  mu : Array Std.U8 64#usize
  ssid : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8

/-- [rime::session::Flagged]
    Source: 'rime/src/session.rs' -/
structure session.Flagged where
  owner : session.Owner
  hd : Array Std.U8 64#usize
  s : Std.U16
  lb : Array Std.U8 64#usize
  nonces : alloc.vec.Vec (wipe.Wiped arith.Pair)
  picks : alloc.vec.Vec (Option steer.Pick)
  bits : alloc.vec.Vec Std.U8

/-- [rime::session::CommitRequest]
    Source: 'rime/src/session.rs' -/
structure session.CommitRequest where
  hd : Array Std.U8 64#usize
  salt : Array Std.U8 32#usize
  bound : Bool
  s : Std.U16
  handles : alloc.vec.Vec Std.U8

/-- [rime::shaped::Constants]
    Source: 'rime/src/shaped.rs' -/
structure shaped.Constants where
  s : Std.U16
  share : wipe.Wiped arith.Pair
  gram : wipe.Wiped (Array Std.I128 256#usize)
  kappa : wipe.Wiped Std.I128

/-- [rime::shaped::ShapedSigner]
    Source: 'rime/src/shaped.rs' -/
structure shaped.ShapedSigner where
  x : session.Signer
  sets : alloc.vec.Vec shaped.Constants
  table : Array Std.U128 256#usize

end rime
