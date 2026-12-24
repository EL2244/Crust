-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.MldsaListed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

/-- [gyre::band::Band]
    Source: 'gyre/src/band.rs' -/
structure band.Band where
  z : alloc.vec.Vec Std.Usize
  r : alloc.vec.Vec Std.Usize

/-- [gyre::field::Shares]
    Source: 'gyre/src/field.rs' -/
@[reducible]
def _root_.gyre.field.Shares := alloc.vec.Vec Std.U32

/-- [gyre::check::Claims]
    Source: 'gyre/src/check.rs' -/
structure check.Claims where
  x : field.Shares
  y : field.Shares
  z : field.Shares

/-- [gyre::circuit::Round]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.Round where
  x : field.Shares
  y : field.Shares
  l : field.Shares
  plain : field.Shares

/-- [gyre::check::Check]
    Source: 'gyre/src/check.rs' -/
structure check.Check where
  claims : Option check.Claims
  inner : Array (Array Std.U32 16#usize) 16#usize
  x : alloc.vec.Vec (Array Std.U32 16#usize)
  y : alloc.vec.Vec (Array Std.U32 16#usize)
  z : Array Std.U32 16#usize

/-- [gyre::circuit::Form]
    Source: 'gyre/src/circuit.rs' -/
@[discriminant isize]
inductive circuit.Form where
| Short : circuit.Form
| Wide : circuit.Form

/-- [gyre::circuit::Layout]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.Layout where
  m2_bits : Std.Usize
  u_bits : Std.Usize
  bits : Std.Usize
  trits : Std.Usize
  trit_at : Std.Usize
  trit_mask_at : Std.Usize
  scale_at : Std.Usize
  slot_mask_at : Std.Usize
  group_at : Std.Usize

/-- [gyre::circuit::Ready]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.Ready where
  xi : field.Shares
  m : field.Shares
  m2 : field.Shares
  x : field.Shares
  e : field.Shares
  d : alloc.vec.Vec Std.U32

/-- [gyre::circuit::Attempt]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.Attempt where
  form : circuit.Form
  «at» : circuit.Layout
  taken : Std.Usize
  tape : field.Shares
  bits : field.Shares
  square : field.Shares
  scaled : field.Shares
  trits : field.Shares
  kept : alloc.vec.Vec Std.Usize
  groups : field.Shares
  ready : circuit.Ready

/-- [gyre::circuit::Keygen]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.Keygen where
  taken : Std.Usize
  tape : field.Shares
  bits : field.Shares
  square : field.Shares
  trits : field.Shares

/-- [gyre::circuit::FreshKey]
    Source: 'gyre/src/circuit.rs' -/
structure circuit.FreshKey where
  rho : field.Shares
  s1 : field.Shares
  s2 : field.Shares

/-- [gyre::work::Work]
    Source: 'gyre/src/work.rs' -/
structure work.Work where
  taken : Std.Usize
  attempts : alloc.vec.Vec circuit.Attempt
  live : alloc.vec.Vec Bool
  keygen : Option circuit.Keygen
  asked : alloc.vec.Vec circuit.Round
  claims : check.Claims

/-- [gyre::finish::Key]
    Source: 'gyre/src/finish.rs' -/
structure finish.Key where
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  encoded : alloc.vec.Vec Std.U8
  stock : mldsa.verify.PublicKey
  low : Array (Array Std.U32 256#usize) 6#usize

/-- [gyre::task::Sharing]
    Source: 'gyre/src/task.rs' -/
structure task.Sharing where
  key : finish.Key
  «name» : Array Std.U8 64#usize

/-- [gyre::task::Kind]
    Source: 'gyre/src/task.rs' -/
@[discriminant isize]
inductive task.Kind where
| Keygen : task.Kind
| Sign : task.Kind
| Reshare : task.Kind

/-- [gyre::task::Committee]
    Source: 'gyre/src/task.rs' -/
structure task.Committee where
  f : Std.Usize
  t : Std.Usize
  label : Array Std.U8 32#usize
  origin : Array Std.U8 64#usize
  parent : Array Std.U8 64#usize
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  links : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [gyre::task::Task]
    Source: 'gyre/src/task.rs' -/
structure task.Task where
  kind : task.Kind
  committee : task.Committee
  sharing : Option task.Sharing
  attempts : Std.Usize
  at_once : Std.Usize
  form : circuit.Form
  target : Option task.Committee

/-- [gyre::links::Request]
    Source: 'gyre/src/links.rs' -/
structure links.Request where
  active : alloc.vec.Vec Std.U32
  blocks : alloc.vec.Vec Std.U32

/-- [gyre::finish::Doubt]
    Source: 'gyre/src/finish.rs' -/
structure finish.Doubt where
  d : alloc.vec.Vec Std.U32
  w1 : alloc.vec.Vec Std.U32
  e : alloc.vec.Vec Std.I64
  psi : alloc.vec.Vec Std.U32
  band : gyre.band.Band

/-- [gyre::finish::Challenge]
    Source: 'gyre/src/finish.rs' -/
structure finish.Challenge where
  w1 : Array (Array Std.U32 256#usize) 6#usize
  hash : Array Std.U8 64#usize
  c : Array Std.U32 256#usize

/-- [gyre::deal::Shape]
    Source: 'gyre/src/deal.rs' -/
structure deal.Shape where
  session : Array Std.U8 64#usize
  listed : alloc.vec.Vec Std.U32
  spare : alloc.vec.Vec Std.U8
  objections : alloc.vec.Vec Std.U32
  f : Std.Usize
  len : Std.Usize

/-- [gyre::coordinator::Vouched]
    Source: 'gyre/src/coordinator.rs' -/
structure coordinator.Vouched where
  entry : Std.Usize
  senders : alloc.vec.Vec Std.U32
  statements : alloc.vec.Vec (Array Std.U8 64#usize)
  «at» : Std.Usize

/-- [gyre::coordinator::Side]
    Source: 'gyre/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Side where
| None : coordinator.Side
| Attest : coordinator.Side
| Again : coordinator.Side

/-- [gyre::coordinator::Entry]
    Source: 'gyre/src/coordinator.rs' -/
structure coordinator.Entry where
  common : alloc.vec.Vec Std.U8
  own : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  replies : alloc.vec.Vec (Option (Array Std.U8 64#usize))

/-- [gyre::coordinator::Stage]
    Source: 'gyre/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Stage where
| Dealing : coordinator.Stage
| Answers : coordinator.Stage
| Products : coordinator.Stage
| Folding : coordinator.Stage
| Last : coordinator.Stage
| EchoView : coordinator.Stage
| Ends : coordinator.Stage
| Idle : coordinator.Stage
| EchoUse : coordinator.Stage
| First : coordinator.Stage
| Second : coordinator.Stage
| Third : coordinator.Stage
| Settle : coordinator.Stage
| Storing : coordinator.Stage
| Giving : coordinator.Stage
| Votes : coordinator.Stage
| Seeds : coordinator.Stage
| Over : coordinator.Stage

/-- [gyre::coordinator::Book]
    Source: 'gyre/src/coordinator.rs' -/
structure coordinator.Book where
  record : Array Std.U8 64#usize
  f : Std.Usize
  lied : alloc.vec.Vec Bool
  silent : alloc.vec.Vec Bool
  gone : alloc.vec.Vec Bool
  objections : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [gyre::coordinator::Coordinator]
    Source: 'gyre/src/coordinator.rs' -/
structure coordinator.Coordinator where
  task : gyre.task.Task
  book : coordinator.Book
  stage : coordinator.Stage
  shape : deal.Shape
  newcomers : Std.Usize
  members : alloc.vec.Vec Std.U32
  headers : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  seals : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  objections : alloc.vec.Vec Std.U32
  log : alloc.vec.Vec coordinator.Entry
  seen : alloc.vec.Vec Std.Usize
  sent : alloc.vec.Vec Std.Usize
  away : alloc.vec.Vec Bool
  behind : alloc.vec.Vec Bool
  view : Array Std.U8 64#usize
  idle_view : Array Std.U8 64#usize
  side : coordinator.Side
  lacking : alloc.vec.Vec Std.U32
  held : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))
  vouched : coordinator.Vouched
  shadow : Option work.Work
  live : Std.Usize
  left : Std.Usize
  sums : alloc.vec.Vec Std.U32
  request : links.Request
  d : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  first : Std.Usize
  tried : Std.Usize
  mu : Array Std.U8 64#usize
  challenges : alloc.vec.Vec finish.Challenge
  psi : alloc.vec.Vec Std.U32
  doubts : alloc.vec.Vec finish.Doubt
  rho : Array Std.U8 32#usize
  made : Option finish.Key
  givers : alloc.vec.Vec Std.U32
  gifts : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [gyre::coordinator::Event]
    Source: 'gyre/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Event where
| Continue : coordinator.Event
| Ready : coordinator.Event
| Signature : alloc.vec.Vec Std.U8 → Std.Usize → coordinator.Event
| Declined : coordinator.Event
| Exhausted : Std.Usize → coordinator.Event
| Key :
  task.Sharing →
  alloc.vec.Vec Std.U32 →
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  coordinator.Event
| Gifts : coordinator.Event
| Failed : coordinator.Event

/-- [gyre::links::Topic]
    Source: 'gyre/src/links.rs' -/
structure links.Topic where
  kind : Std.U8
  session : Array Std.U8 64#usize
  view : Array Std.U8 64#usize

/-- [gyre::task::Identity]
    Source: 'gyre/src/task.rs' -/
structure task.Identity where
  «public» : alloc.vec.Vec Std.U8
  secret : alloc.vec.Vec Std.U8
  coins : Array Std.U8 32#usize

/-- [gyre::message::Abort]
    Source: 'gyre/src/message.rs' -/
@[discriminant isize]
inductive message.Abort where
| Malformed : message.Abort
| OutOfTurn : message.Abort
| TooFew : message.Abort
| NotApproved : message.Abort

/-- [gyre::task::Share]
    Source: 'gyre/src/task.rs' -/
structure task.Share where
  sharing : task.Sharing
  committee : Array Std.U8 64#usize
  party : Std.U32
  form : circuit.Form
  s1 : field.Shares
  link : zeroize.Zeroizing (Array Std.U8 64#usize)

/-- [gyre::member::Stage]
    Source: 'gyre/src/member.rs' -/
@[discriminant isize]
inductive member.Stage where
| Hello : member.Stage
| Dealt : member.Stage
| Objected : member.Stage
| Products : member.Stage
| Folding : member.Stage
| Last : member.Stage
| EchoedView : member.Stage
| ShownEnds : member.Stage
| Complained : member.Stage
| Voted : member.Stage
| Locked : member.Stage
| EchoedUse : member.Stage
| ShownFirst : member.Stage
| ShownSecond : member.Stage
| ShownThird : member.Stage
| Finished : member.Stage

/-- [gyre::links::Links]
    Source: 'gyre/src/links.rs' -/
structure links.Links where
  me : Std.U32
  members : alloc.vec.Vec Std.U32
  session : Array Std.U8 64#usize
  pad : alloc.vec.Vec (Array Std.U8 32#usize)
  sending : alloc.vec.Vec (Array Std.U8 32#usize)
  checking : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [gyre::deal::Dealing]
    Source: 'gyre/src/deal.rs' -/
structure deal.Dealing where
  header : alloc.vec.Vec Std.U8
  parcels : alloc.vec.Vec Std.U8
  own : field.Shares
  links : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [gyre::member::Member]
    Source: 'gyre/src/member.rs' -/
structure member.Member where
  task : gyre.task.Task
  task_name : Array Std.U8 64#usize
  stage : member.Stage
  seen : Std.U32
  batch_seed : Array Std.U8 64#usize
  hedge_seed : Array Std.U8 64#usize
  calls : Std.U64
  hedge : Array Std.U8 64#usize
  seed : Array Std.U8 32#usize
  spare_seed : Array Std.U8 64#usize
  link : Array Std.U8 64#usize
  hello : alloc.vec.Vec Std.U8
  shape : deal.Shape
  dealing : Option deal.Dealing
  received : alloc.vec.Vec (Array Std.U8 32#usize)
  missing : alloc.vec.Vec Std.U32
  waiting : alloc.vec.Vec Std.U8
  links : gyre.links.Links
  view : Array Std.U8 64#usize
  stated : Option (Array Std.U8 64#usize)
  earlier : Option (Array Std.U8 64#usize)
  folds : Std.Usize
  fresh : field.Shares
  work : Option gyre.work.Work
  check : Option gyre.check.Check
  «local» : field.Shares
  ready : alloc.vec.Vec circuit.Ready
  key : field.Shares
  key_hat : field.Shares
  approved : Option (Array Std.U8 64#usize)
  first : Std.Usize
  mu : Array Std.U8 64#usize
  challenges : alloc.vec.Vec finish.Challenge
  doubts : alloc.vec.Vec finish.Doubt
  rho : Array Std.U8 32#usize
  stored : Option gyre.task.Share
  certificate : alloc.vec.Vec Std.U8
  last : Bool
  failed : Bool

/-- [gyre::links::Block]
    Source: 'gyre/src/links.rs' -/
structure links.Block where
  start : Std.Usize
  «end» : Std.Usize
  group : alloc.vec.Vec Std.U32

/-- [gyre::task::Held]
    Source: 'gyre/src/task.rs' -/
@[discriminant isize]
inductive task.Held (S : Type) where
| Nothing : task.Held S
| Whole : S → task.Held S
| Damaged : task.Held S

end gyre
