-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.AllLive.Funs
import Rust.Rime.Funs
import Rust.Nunatak.Funs
import Rust.RimeParts.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

/-- [rime::parts::Matrix]
    Source: 'rime/src/parts.rs' -/
@[reducible]
def _root_.ogive.rime.parts.Matrix := mldsa.ring.Matrix

/-- [rime::parts::Steering]
    Source: 'rime/src/parts.rs' -/
@[reducible]
def _root_.ogive.rime.parts.Steering := rime.steer.Table

/-- [rime::parts::Pick]
    Source: 'rime/src/parts.rs' -/
structure rime.parts.Pick where
  shift : Std.U32
  w1 : alloc.vec.Vec (Array Std.I32 256#usize)
  ctilde : alloc.vec.Vec Std.U8
  c : Array Std.I32 256#usize

/-- [ogive::wipe::Wiped]
    Source: 'ogive/src/wipe.rs' -/
@[reducible]
def _root_.ogive.wipe.Wiped (T : Type) := T

/-- [ogive::keeper::Drawn]
    Source: 'ogive/src/keeper.rs' -/
structure keeper.Drawn where
  y : rime.parts.Vector
  noise : wipe.Wiped (Array Std.I64 3#usize)
  coins : wipe.Wiped (Array Std.U64 64#usize)

/-- [ogive::block::Block]
    Source: 'ogive/src/block.rs' -/
structure block.Block where
  pool : Array Std.U8 16#usize
  first : Std.U16
  count : Std.Usize
  sd : wipe.Wiped (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize
  drawn : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)
  opened : Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16) × (Array
    Std.U8 64#usize))

/-- [ogive::Abort]
    Source: 'ogive/src/lib.rs' -/
inductive Abort where
| Malformed : Abort
| Coordinator : Abort
| Party : Std.U16 → Abort
| Nobody : Abort
| Refused : Abort
| KeyCheck : Abort
def _root_.ogive.Abort.read_discriminant (x : Abort) : Std.Isize :=
  match x with
  | Abort.Malformed .. => 0#isize
  | Abort.Coordinator .. => 1#isize
  | Abort.Party .. => 2#isize
  | Abort.Nobody .. => 3#isize
  | Abort.Refused .. => 4#isize
  | Abort.KeyCheck .. => 5#isize
instance Abort.discriminant : Discriminant (Abort) Std.Isize := ⟨Abort.read_discriminant⟩

/-- [ogive::pack::Reader]
    Source: 'ogive/src/pack.rs' -/
structure pack.Reader where
  «at» : Std.Usize
  refusal : Abort

/-- [ogive::params::Pieces]
    Source: 'ogive/src/params.rs' -/
inductive params.Pieces where
| Stock : params.Pieces
| Gaussian : params.Pieces
def _root_.ogive.params.Pieces.read_discriminant (x : params.Pieces) : Std.Isize :=
  match x with
  | params.Pieces.Stock .. => 0#isize
  | params.Pieces.Gaussian .. => 1#isize
instance params.Pieces.discriminant : Discriminant (params.Pieces) Std.Isize := ⟨params.Pieces.read_discriminant⟩

/-- [ogive::params::Row]
    Source: 'ogive/src/params.rs' -/
structure params.Row where
  number : Std.U8
  n : Std.U16
  pieces : params.Pieces
  piece : Array Std.U64 2#usize
  v : Std.U64
  hid : Std.U64
  grid : Std.U32
  g : Std.U32
  bits : Std.U32
  a : Std.U32
  bnd : Std.U64
  level : Std.U64
  ln_mz : Std.U64
  nom : Std.U64
  tilt : Std.I64
  off : Std.I64
  nb : Std.U32

/-- [ogive::params::Form]
    Source: 'ogive/src/params.rs' -/
inductive params.Form where
| Three : params.Form
| Pairs : params.Form
| Slots : params.Form
def _root_.ogive.params.Form.read_discriminant (x : params.Form) : Std.Isize :=
  match x with
  | params.Form.Three .. => 0#isize
  | params.Form.Pairs .. => 1#isize
  | params.Form.Slots .. => 2#isize
instance params.Form.discriminant : Discriminant (params.Form) Std.Isize := ⟨params.Form.read_discriminant⟩

/-- [ogive::score::Scale]
    Source: 'ogive/src/score.rs' -/
structure score.Scale where
  c0 : Std.I128
  k1 : Std.I128
  m0 : Std.U64
  k2 : Std.U128
  kap : Std.U128
  shift : Std.U32
  series : Array Std.U128 20#usize
  planes : gauss.Planes

/-- [ogive::round::Grid]
    Source: 'ogive/src/round.rs' -/
structure round.Grid where
  points : Std.U64
  step : Std.U64
  side : Std.U64
  kap : Std.U128
  inverse : Std.U128
  gam : Std.U128
  lam : Std.U128
  gam_lam : Std.U128
  c0 : Std.U128

/-- [ogive::nonce::Sampler]
    Source: 'ogive/src/nonce.rs' -/
inductive nonce.Sampler where
| Cells : gauss.Shape → nonce.Sampler
| Points : gauss.Planes → round.Grid → nonce.Sampler
def _root_.ogive.nonce.Sampler.read_discriminant (x : nonce.Sampler) : Std.Isize :=
  match x with
  | nonce.Sampler.Cells .. => 0#isize
  | nonce.Sampler.Points .. => 1#isize
instance nonce.Sampler.discriminant : Discriminant (nonce.Sampler) Std.Isize := ⟨nonce.Sampler.read_discriminant⟩

/-- [ogive::group::Steering]
    Source: 'ogive/src/group.rs' -/
inductive group.Steering where
| Tight : all_live.steer.Table → group.Steering
| Wide : rime.parts.Steering → group.Steering
def _root_.ogive.group.Steering.read_discriminant (x : group.Steering) : Std.Isize :=
  match x with
  | group.Steering.Tight .. => 0#isize
  | group.Steering.Wide .. => 1#isize
instance group.Steering.discriminant : Discriminant (group.Steering) Std.Isize := ⟨group.Steering.read_discriminant⟩

/-- [ogive::describe::Terms]
    Source: 'ogive/src/describe.rs' -/
structure describe.Terms where
  form : params.Form
  row : params.Row
  t : Std.U16
  n : Std.U16
  team : Std.U16
  blocks : alloc.vec.Vec Std.U16

/-- [ogive::group::Group]
    Source: 'ogive/src/group.rs' -/
structure group.Group where
  terms : describe.Terms
  did : Array Std.U8 64#usize
  gid : Array Std.U8 64#usize
  sid : Array Std.U8 64#usize
  ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))
  a : mldsa.ring.Matrix
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize
  «public» : mldsa.verify.PublicKey
  steering : group.Steering
  sampler : nonce.Sampler
  scale : score.Scale
  trials : Array Std.U64 64#usize

/-- [ogive::frame::Framed]
    Source: 'ogive/src/frame.rs' -/
structure frame.Framed where
  sponge : mldsa.keccak.Xof

/-- [ogive::link::Link]
    Source: 'ogive/src/link.rs' -/
structure link.Link where
  form : params.Form
  key : wipe.Wiped (Array Std.U8 32#usize)
  pid : Array Std.U8 64#usize
  set : Std.U16

/-- [ogive::round::Count]
    Source: 'ogive/src/round.rs' -/
structure round.Count where
  sum : Std.U128
  passed : Std.U64

/-- [ogive::round::Gap]
    Source: 'ogive/src/round.rs' -/
structure round.Gap where
  down : Std.U128
  into : Std.U128
  past : Std.U128

/-- [ogive::nonce::Nonce]
    Source: 'ogive/src/nonce.rs' -/
structure nonce.Nonce where
  y : rime.parts.Vector
  w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))

/-- [ogive::pool::Kit]
    Source: 'ogive/src/pool.rs' -/
structure pool.Kit where
  mask : Array Std.U8 2#usize
  bits : Array Std.U128 2#usize

/-- [ogive::pool::Pool]
    Source: 'ogive/src/pool.rs' -/
structure pool.Pool where
  gid : Array Std.U8 64#usize
  i : Std.U16
  pid : Array Std.U8 64#usize
  set : Std.U16
  places : alloc.vec.Vec Std.U16
  «at» : Std.Usize
  toss : Array Std.U8 64#usize
  links : alloc.vec.Vec ogive.link.Link
  shares : alloc.vec.Vec rime.parts.Vector
  attempts : Std.U16
  next : Std.U16
  common : wipe.Wiped (Array Std.U8 32#usize)
  kits : wipe.Wiped (alloc.vec.Vec pool.Kit)
  counter : Std.U16
  link : Option (wipe.Wiped (Array Std.U8 32#usize))
  taken : Array Std.U8 32#usize

/-- [ogive::pack::Bits]
    Source: 'ogive/src/pack.rs' -/
structure pack.Bits where
  bytes : wipe.Wiped (alloc.vec.Vec Std.U8)
  «at» : Std.Usize

/-- [ogive::signer::Signer]
    Source: 'ogive/src/signer.rs' -/
structure signer.Signer where
  g : group.Group
  i : Std.U16
  keys : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))
  held : alloc.vec.Vec Std.U16
  seeds : wipe.Wiped (alloc.vec.Vec Std.U8)
  pieces : alloc.vec.Vec rime.parts.Vector
  _fill : Array Std.U8 14#usize

/-- [ogive::switch::Rule]
    Source: 'ogive/src/switch.rs' -/
inductive switch.Rule where
| Identifier : switch.Rule
| Proof : switch.Rule
| OwnSeed : switch.Rule
| Halves : switch.Rule
| Across : switch.Rule
| Hide : switch.Rule
| Cancel : switch.Rule
| Rows : switch.Rule
| Spare : switch.Rule
| Veil : switch.Rule
| Counter : switch.Rule
| Pieces : switch.Rule
| Earlier : switch.Rule
| Told : switch.Rule
| Cover : switch.Rule
| Showing : switch.Rule
| Mark : switch.Rule
| Start : switch.Rule
| Both : switch.Rule
| Live : switch.Rule
| Lock : switch.Rule
| Fill : switch.Rule
| Number : switch.Rule
| Once : switch.Rule
| Owned : switch.Rule
| Picks : switch.Rule
| Flag : switch.Rule
| Chains : switch.Rule
def _root_.ogive.switch.Rule.read_discriminant (x : switch.Rule) : Std.Isize :=
  match x with
  | switch.Rule.Identifier .. => 0#isize
  | switch.Rule.Proof .. => 1#isize
  | switch.Rule.OwnSeed .. => 2#isize
  | switch.Rule.Halves .. => 3#isize
  | switch.Rule.Across .. => 4#isize
  | switch.Rule.Hide .. => 5#isize
  | switch.Rule.Cancel .. => 6#isize
  | switch.Rule.Rows .. => 7#isize
  | switch.Rule.Spare .. => 8#isize
  | switch.Rule.Veil .. => 9#isize
  | switch.Rule.Counter .. => 10#isize
  | switch.Rule.Pieces .. => 11#isize
  | switch.Rule.Earlier .. => 12#isize
  | switch.Rule.Told .. => 13#isize
  | switch.Rule.Cover .. => 14#isize
  | switch.Rule.Showing .. => 15#isize
  | switch.Rule.Mark .. => 16#isize
  | switch.Rule.Start .. => 17#isize
  | switch.Rule.Both .. => 18#isize
  | switch.Rule.Live .. => 19#isize
  | switch.Rule.Lock .. => 20#isize
  | switch.Rule.Fill .. => 21#isize
  | switch.Rule.Number .. => 22#isize
  | switch.Rule.Once .. => 23#isize
  | switch.Rule.Owned .. => 24#isize
  | switch.Rule.Picks .. => 25#isize
  | switch.Rule.Flag .. => 26#isize
  | switch.Rule.Chains .. => 27#isize
instance switch.Rule.discriminant : Discriminant (switch.Rule) Std.Isize := ⟨switch.Rule.read_discriminant⟩

/-- [ogive::group::Pick]
    Source: 'ogive/src/group.rs' -/
structure group.Pick where
  offset : Std.U32
  w1 : alloc.vec.Vec (Array Std.U32 256#usize)
  ctilde : Array Std.U8 48#usize
  c : Array Std.I32 256#usize

/-- [ogive::stage::Stage]
    Source: 'ogive/src/stage.rs' -/
structure stage.Stage where
  d : wipe.Wiped (Array Std.U8 64#usize)
  pb : Array Std.U8 64#usize
  places : alloc.vec.Vec Std.Usize
  picks : alloc.vec.Vec group.Pick
  kits : wipe.Wiped (alloc.vec.Vec pool.Kit)
  o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))
  «seal» : wipe.Wiped (Array Std.U8 32#usize)
  called : Std.Usize

/-- [ogive::list::Step]
    Source: 'ogive/src/list.rs' -/
inductive list.Step where
| Listed : list.Step
| Tested : list.Step
| Released : list.Step
def _root_.ogive.list.Step.read_discriminant (x : list.Step) : Std.Isize :=
  match x with
  | list.Step.Listed .. => 0#isize
  | list.Step.Tested .. => 1#isize
  | list.Step.Released .. => 2#isize
instance list.Step.discriminant : Discriminant (list.Step) Std.Isize := ⟨list.Step.read_discriminant⟩

/-- [ogive::keeper::Attempt]
    Source: 'ogive/src/keeper.rs' -/
structure keeper.Attempt where
  pool : Array Std.U8 16#usize
  set : Std.U16
  j : Std.U16
  ct : Array Std.U8 64#usize
  w : alloc.vec.Vec (Array Std.U32 256#usize)
  drawn : alloc.vec.Vec keeper.Drawn

/-- [ogive::chain::Place]
    Source: 'ogive/src/chain.rs' -/
structure chain.Place where
  k : Std.Usize
  pick : group.Pick
  «show» : wipe.Wiped (Array Std.U8 32#usize)
  marks : wipe.Wiped (Array Std.U8 2#usize)

/-- [ogive::chain::Chain]
    Source: 'ogive/src/chain.rs' -/
structure chain.Chain where
  ch : wipe.Wiped (Array Std.U8 64#usize)
  far : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))
  places : alloc.vec.Vec chain.Place

/-- [ogive::list::List]
    Source: 'ogive/src/list.rs' -/
structure list.List where
  «name» : Array Std.U8 16#usize
  pool : Array Std.U8 16#usize
  d1 : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  slots : Std.Usize
  attempts : alloc.vec.Vec keeper.Attempt
  step : list.Step
  coin : alloc.vec.Vec Std.U8
  opened : Array Std.U8 64#usize
  done : Std.Usize
  stage : ogive.stage.Stage
  chain : ogive.chain.Chain

/-- [ogive::keeper::Keeper]
    Source: 'ogive/src/keeper.rs' -/
structure keeper.Keeper where
  s : signer.Signer
  pools : alloc.vec.Vec pool.Pool
  blocks : alloc.vec.Vec block.Block
  free : alloc.vec.Vec keeper.Attempt
  lists : alloc.vec.Vec list.List
  named : alloc.vec.Vec (Array Std.U8 16#usize)

/-- [ogive::circuit::Op]
    Source: 'ogive/src/circuit.rs' -/
inductive circuit.Op where
| Fresh : Std.Usize → circuit.Op
| One : circuit.Op
| Only : Std.Usize → Std.Usize → circuit.Op
| Sum : alloc.vec.Vec Std.Usize → circuit.Op
| Dot : alloc.vec.Vec (Array Std.Usize 2#usize) → circuit.Op
def _root_.ogive.circuit.Op.read_discriminant (x : circuit.Op) : Std.Isize :=
  match x with
  | circuit.Op.Fresh .. => 0#isize
  | circuit.Op.One .. => 1#isize
  | circuit.Op.Only .. => 2#isize
  | circuit.Op.Sum .. => 3#isize
  | circuit.Op.Dot .. => 4#isize
instance circuit.Op.discriminant : Discriminant (circuit.Op) Std.Isize := ⟨circuit.Op.read_discriminant⟩

/-- [ogive::circuit::Program]
    Source: 'ogive/src/circuit.rs' -/
structure circuit.Program where
  ops : alloc.vec.Vec circuit.Op
  layer : alloc.vec.Vec Std.Usize
  fresh : Std.Usize
  layers : Std.Usize
  gates : alloc.vec.Vec Std.Usize
  masks : alloc.vec.Vec Std.Usize
  verdicts : alloc.vec.Vec Std.Usize
  none : alloc.vec.Vec (Array Std.Usize 2#usize)

/-- [ogive::seen::Seen]
    Source: 'ogive/src/seen.rs' -/
structure seen.Seen where
  gid : Array Std.U8 64#usize
  pid : Array Std.U8 64#usize
  set : Std.U16
  places : alloc.vec.Vec Std.U16
  attempts : Std.U16
  kits : Std.U16

/-- [ogive::coordinator::Known]
    Source: 'ogive/src/coordinator.rs' -/
structure coordinator.Known where
  seen : ogive.seen.Seen
  next : Std.U16
  counter : Std.U16
  taken : alloc.vec.Vec Std.U8

/-- [ogive::coordinator::Opened]
    Source: 'ogive/src/coordinator.rs' -/
structure coordinator.Opened where
  pool : Array Std.U8 16#usize
  j : Std.U16
  ct : Array Std.U8 64#usize
  w : alloc.vec.Vec (Array Std.U32 256#usize)

/-- [ogive::coordinator::Coordinator]
    Source: 'ogive/src/coordinator.rs' -/
structure coordinator.Coordinator where
  g : group.Group
  set : Std.U16
  places : alloc.vec.Vec Std.U16
  pools : alloc.vec.Vec coordinator.Known
  free : alloc.vec.Vec coordinator.Opened
  named : alloc.vec.Vec (Array Std.U8 16#usize)

/-- [ogive::coordinator::Stocking]
    Source: 'ogive/src/coordinator.rs' -/
structure coordinator.Stocking where
  pid : Array Std.U8 64#usize
  first : Std.U16
  count : Std.Usize
  links : Bool
  cms : alloc.vec.Vec Std.U8
  sums : alloc.vec.Vec Std.U8
  taken : alloc.vec.Vec Std.U8

/-- [ogive::describe::Description]
    Source: 'ogive/src/describe.rs' -/
structure describe.Description where
  bytes : alloc.vec.Vec Std.U8
  terms : describe.Terms
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  did : Array Std.U8 64#usize

/-- [ogive::transcript::Listed]
    Source: 'ogive/src/transcript.rs' -/
structure transcript.Listed where
  entry : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8

/-- [ogive::transcript::Transcript]
    Source: 'ogive/src/transcript.rs' -/
structure transcript.Transcript where
  d : describe.Description
  round : Std.U16
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  entries : alloc.vec.Vec (alloc.vec.Vec transcript.Listed)
  rho : Array Std.U8 32#usize
  sid : Array Std.U8 64#usize
  «public» : alloc.vec.Vec Std.U8

/-- [ogive::keygen::KeyGen]
    Source: 'ogive/src/keygen.rs' -/
structure keygen.KeyGen where
  run : transcript.Transcript
  seed : wipe.Wiped (Array Std.U8 32#usize)
  i : Std.U16
  root : wipe.Wiped (Array Std.U8 64#usize)
  role : wipe.Wiped (Array Std.U8 64#usize)
  dz : wipe.Wiped (Array Std.U8 64#usize)
  lower : wipe.Wiped (alloc.vec.Vec Std.U8)
  upper : wipe.Wiped (alloc.vec.Vec Std.U8)
  deals : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))
  mine : alloc.vec.Vec Std.U8

/-- [ogive::keygen::Keying]
    Source: 'ogive/src/keygen.rs' -/
inductive keygen.Keying where
| Round : keygen.KeyGen → alloc.vec.Vec Std.U8 → keygen.Keying
| Certified : alloc.vec.Vec Std.U8 → keygen.Keying
def _root_.ogive.keygen.Keying.read_discriminant (x : keygen.Keying) : Std.Isize :=
  match x with
  | keygen.Keying.Round .. => 0#isize
  | keygen.Keying.Certified .. => 1#isize
instance keygen.Keying.discriminant : Discriminant (keygen.Keying) Std.Isize := ⟨keygen.Keying.read_discriminant⟩

/-- [ogive::keygen::Parcel]
    Source: 'ogive/src/keygen.rs' -/
structure keygen.Parcel where
  mac : Array Std.U8 64#usize
  «private» : alloc.vec.Vec Std.U8
  key : wipe.Wiped (Array Std.U8 32#usize)

/-- [ogive::keygen::Received]
    Source: 'ogive/src/keygen.rs' -/
structure keygen.Received where
  holds : Bool
  seeds : wipe.Wiped (alloc.vec.Vec Std.U8)
  key : wipe.Wiped (Array Std.U8 32#usize)

/-- [ogive::keygen::Relay]
    Source: 'ogive/src/keygen.rs' -/
structure keygen.Relay where
  run : transcript.Transcript

/-- [ogive::list::Asked]
    Source: 'ogive/src/list.rs' -/
structure list.Asked where
  set : Std.U16
  approvers : Std.U16
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8
  pool : Array Std.U8 16#usize
  slots : Std.Usize
  attempts : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)

/-- [ogive::record::Checked]
    Source: 'ogive/src/record.rs' -/
structure record.Checked where
  g : group.Group
  description : describe.Description
  boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [ogive::making::Order]
    Source: 'ogive/src/making.rs' -/
structure making.Order where
  form : params.Form
  gid : Array Std.U8 64#usize
  set : Std.U16
  attempts : Std.U16
  kits : Std.U16

/-- [ogive::wires::Wires]
    Source: 'ogive/src/wires.rs' -/
structure wires.Wires where
  program : circuit.Program
  groups : Array Std.Usize 2#usize
  w : Std.Usize
  values : wipe.Wiped (alloc.vec.Vec Std.U8)
  fresh : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize
  blinds : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize

/-- [ogive::making::Run]
    Source: 'ogive/src/making.rs' -/
structure making.Run where
  pid : Array Std.U8 64#usize
  links : alloc.vec.Vec link.Link
  wires : ogive.wires.Wires
  seen : Array (Array Std.U8 64#usize) 2#usize
  last : Array (alloc.vec.Vec Std.U8) 2#usize
  chains : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize
  pairs : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize

/-- [ogive::making::Making]
    Source: 'ogive/src/making.rs' -/
structure making.Making where
  order : making.Order
  i : Std.U16
  places : alloc.vec.Vec Std.U16
  «at» : Std.Usize
  round : Std.Usize
  fresh : wipe.Wiped (Array Std.U8 96#usize)
  digests : alloc.vec.Vec Std.U8
  run : Option making.Run

/-- [ogive::making::Made]
    Source: 'ogive/src/making.rs' -/
inductive making.Made where
| Round : making.Making → alloc.vec.Vec Std.U8 → making.Made
| Kept : pool.Pool → making.Made
def _root_.ogive.making.Made.read_discriminant (x : making.Made) : Std.Isize :=
  match x with
  | making.Made.Round .. => 0#isize
  | making.Made.Kept .. => 1#isize
instance making.Made.discriminant : Discriminant (making.Made) Std.Isize := ⟨making.Made.read_discriminant⟩

/-- [ogive::relay::PoolRelay]
    Source: 'ogive/src/relay.rs' -/
structure relay.PoolRelay where
  order : making.Order
  places : alloc.vec.Vec Std.U16
  lens : alloc.vec.Vec (Array Std.Usize 3#usize)
  round : Std.Usize
  digests : alloc.vec.Vec Std.U8
  pid : Array Std.U8 64#usize

/-- [ogive::session::Plan]
    Source: 'ogive/src/session.rs' -/
structure session.Plan where
  places : Std.Usize
  first : Std.Usize
  later : Std.Usize
  slots : Std.Usize

/-- [ogive::session::Place]
    Source: 'ogive/src/session.rs' -/
structure session.Place where
  k : Std.Usize
  pick : group.Pick
  shift : alloc.vec.Vec (Array Std.I32 256#usize)

/-- [ogive::session::Awaits]
    Source: 'ogive/src/session.rs' -/
inductive session.Awaits where
| List : session.Awaits
| Test : session.Awaits
| Call : session.Awaits
def _root_.ogive.session.Awaits.read_discriminant (x : session.Awaits) : Std.Isize :=
  match x with
  | session.Awaits.List .. => 0#isize
  | session.Awaits.Test .. => 1#isize
  | session.Awaits.Call .. => 2#isize
instance session.Awaits.discriminant : Discriminant (session.Awaits) Std.Isize := ⟨session.Awaits.read_discriminant⟩

/-- [ogive::session::Session]
    Source: 'ogive/src/session.rs' -/
structure session.Session where
  gid : Array Std.U8 64#usize
  pool : Array Std.U8 16#usize
  plan : session.Plan
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  d1 : Array Std.U8 64#usize
  attempts : alloc.vec.Vec coordinator.Opened
  awaits : session.Awaits
  coin : alloc.vec.Vec Std.U8
  done : Std.Usize
  stage : alloc.vec.Vec session.Place
  called : Std.Usize
  digests : alloc.vec.Vec (Array Std.U8 64#usize)
  taken : alloc.vec.Vec Std.U8

/-- [ogive::session::Next]
    Source: 'ogive/src/session.rs' -/
inductive session.Next where
| Test : session.Session → alloc.vec.Vec (alloc.vec.Vec Std.U8) → session.Next
| Call : session.Session → alloc.vec.Vec (alloc.vec.Vec Std.U8) → session.Next
| Released :
  Option (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  session.Next
| Spent : Array Std.U8 16#usize → session.Next
def _root_.ogive.session.Next.read_discriminant (x : session.Next) : Std.Isize :=
  match x with
  | session.Next.Test .. => 0#isize
  | session.Next.Call .. => 1#isize
  | session.Next.Released .. => 2#isize
  | session.Next.Spent .. => 3#isize
instance session.Next.discriminant : Discriminant (session.Next) Std.Isize := ⟨session.Next.read_discriminant⟩

/-- [ogive::session::End]
    Source: 'ogive/src/session.rs' -/
inductive session.End where
| Miss : session.End
| Differ : session.End
| Full : session.End
| Pass : session.End
def _root_.ogive.session.End.read_discriminant (x : session.End) : Std.Isize :=
  match x with
  | session.End.Miss .. => 0#isize
  | session.End.Differ .. => 1#isize
  | session.End.Full .. => 2#isize
  | session.End.Pass .. => 3#isize
instance session.End.discriminant : Discriminant (session.End) Std.Isize := ⟨session.End.read_discriminant⟩

end ogive
