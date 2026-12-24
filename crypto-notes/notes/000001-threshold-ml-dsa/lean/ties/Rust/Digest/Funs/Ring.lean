-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
import Rust.Digest.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

variable [X : Ext]

/-- [aggregate_digest::ring::P]
    Source: 'aggregate/digest/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.ring.P : Result Std.U64 := 8380417#u64 * 8257537#u64

/-- [aggregate_digest::ring::mul]:
    Source: 'aggregate/digest/src/ring.rs' -/
def _root_.aggregate_digest.ring.mul (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let x ← i * i1
  let i2 ← x >>> 45#i32
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i4 * 71555569669851#u128
  let i6 ← i5 >>> 47#i32
  let t ← lift (UScalar.cast .U64 i6)
  let i7 ← lift (UScalar.cast .U128 t)
  let i8 ← ring.P
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← i7 * i9
  let i11 ← x - i10
  let r ← lift (UScalar.cast .U64 i11)
  let i12 ← ring.P
  let r1 ← if r >= i12
           then do
                let i13 ← ring.P
                r - i13
           else ok r
  let i13 ← ring.P
  if r1 >= i13
  then let i14 ← ring.P
       r1 - i14
  else ok r1

/-- [aggregate_digest::ring::sub]:
    Source: 'aggregate/digest/src/ring.rs' -/
def _root_.aggregate_digest.ring.sub (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  if a >= b
  then a - b
  else let i ← ring.P
       let i1 ← a + i
       i1 - b

/-- [aggregate_digest::ring::add]:
    Source: 'aggregate/digest/src/ring.rs' -/
def _root_.aggregate_digest.ring.add (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let s ← a + b
  let i ← ring.P
  if s >= i
  then let i1 ← ring.P
       s - i1
  else ok s

/-- [aggregate_digest::ring::ZETAS]
    Source: 'aggregate/digest/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.ring.ZETAS : Array Std.U64 256#usize :=
  Array.make 256#usize [
    1#u64, 33218310093211#u64, 57679505971908#u64, 21081068431268#u64,
    8286947007705#u64, 16334460640565#u64, 27883211351301#u64,
    54912880321078#u64, 44409588968887#u64, 11064684868419#u64,
    25455133820606#u64, 50293071835729#u64, 44701005575778#u64,
    46423754747945#u64, 67743453354472#u64, 35669349765081#u64,
    37249014318324#u64, 54932464493984#u64, 45515689952110#u64,
    51906650281236#u64, 57898923140170#u64, 65846159475757#u64,
    20498701788598#u64, 57591858469379#u64, 44250333278443#u64,
    48560227455791#u64, 62308905674003#u64, 66340136670248#u64,
    11378828994968#u64, 66506575086469#u64, 22123725446866#u64,
    41526644602133#u64, 59129049776175#u64, 32638375231078#u64,
    24396879961352#u64, 58478395392048#u64, 41904621155533#u64,
    4678906238348#u64, 35993743872317#u64, 10762518170457#u64,
    47834238991351#u64, 57956291547726#u64, 24303051167545#u64,
    37073972412414#u64, 24880555059793#u64, 63359066016135#u64,
    54865068105078#u64, 4434742843693#u64, 67983530017882#u64,
    68242617334132#u64, 2083312185745#u64, 5034833633296#u64,
    27657391156870#u64, 63216961368256#u64, 13921840318007#u64,
    58032791495717#u64, 33707660077584#u64, 3918057650279#u64,
    20115959644057#u64, 10205265052484#u64, 16024156360953#u64,
    33244353474859#u64, 32682054127567#u64, 15341670902385#u64,
    2113946500425#u64, 62881203174575#u64, 17749309930094#u64,
    58274398339478#u64, 6183235073895#u64, 12454947381342#u64,
    3463262866729#u64, 21962625601176#u64, 69176565275913#u64,
    39064435929833#u64, 50591975976546#u64, 418153851324#u64,
    41684942826404#u64, 54615224887721#u64, 12930219703537#u64,
    8090953174491#u64, 16224723491742#u64, 3004530824655#u64,
    13534575733866#u64, 8179652768084#u64, 7611856771744#u64,
    11453775876515#u64, 41611245090459#u64, 65589456022372#u64,
    41484074014032#u64, 63582304094787#u64, 1604198170788#u64,
    39808812864075#u64, 41691537139605#u64, 31424267751149#u64,
    17476895480411#u64, 28935479674790#u64, 7350796388127#u64,
    18211754143987#u64, 65773113804221#u64, 46510147217310#u64,
    34277157694339#u64, 11448357774530#u64, 16120325809091#u64,
    62938664054256#u64, 922137866917#u64, 12178181413694#u64,
    51467621706035#u64, 21645947298804#u64, 21392317258607#u64,
    18648412757168#u64, 27074716692720#u64, 2561972274903#u64,
    28205560212915#u64, 66480043495590#u64, 42712247735911#u64,
    59620722460559#u64, 761457981789#u64, 45478840908021#u64,
    68462743334849#u64, 52456406851888#u64, 61078297995301#u64,
    56170565895518#u64, 52157420184965#u64, 49548375116585#u64,
    8551122275663#u64, 35220912950335#u64, 9990326390642#u64,
    51232734086886#u64, 45853124780990#u64, 68996566235187#u64,
    3221597243615#u64, 34420348941522#u64, 47335765674034#u64,
    13844279495433#u64, 25981597255527#u64, 40360761477960#u64,
    25519309553947#u64, 52177188664653#u64, 22620816082926#u64,
    15961857838748#u64, 51420977692705#u64, 49007528202474#u64,
    46925890294075#u64, 60494245907979#u64, 66630835086614#u64,
    41886590431508#u64, 68074907679146#u64, 10913378823271#u64,
    14552851933930#u64, 29060036151026#u64, 13717096110324#u64,
    64652592020026#u64, 59679026115263#u64, 33991319918946#u64,
    28054504518320#u64, 61683049909512#u64, 15622744679143#u64,
    40654316968409#u64, 65650041140802#u64, 44087653396138#u64,
    51583415125897#u64, 11965465435425#u64, 69027175646429#u64,
    40127211517316#u64, 27589910669909#u64, 5765077992141#u64,
    41318556295834#u64, 4757819343371#u64, 44510736570593#u64,
    35360719285081#u64, 32666514728397#u64, 53600213067234#u64,
    34855112866214#u64, 2952633062505#u64, 24594572512029#u64,
    10919607914830#u64, 8565937289348#u64, 17320595714933#u64,
    48217935900247#u64, 6139990451821#u64, 66442894527892#u64,
    12223584664851#u64, 65011150610575#u64, 40119090401864#u64,
    6086771832113#u64, 51896107469271#u64, 41229602478031#u64,
    15000834012510#u64, 64942794898511#u64, 48174012344173#u64,
    3258003615827#u64, 25646110282366#u64, 67712074892412#u64,
    32636731591754#u64, 14713738784591#u64, 59219066579564#u64,
    10103012300591#u64, 57126494069692#u64, 50309814306984#u64,
    28022963587460#u64, 66272461865270#u64, 39275739729999#u64,
    17166892836226#u64, 28943360995571#u64, 42075534998576#u64,
    61539110448183#u64, 68957933723433#u64, 12250366029819#u64,
    65564977124956#u64, 41012696146621#u64, 46651471091902#u64,
    15554777677610#u64, 64011994091158#u64, 11801148139946#u64,
    53773474396348#u64, 51537079923818#u64, 14389640892534#u64,
    29473141398813#u64, 60493451869780#u64, 28961172498084#u64,
    48427196667356#u64, 42582987528871#u64, 19531417784632#u64,
    57661967004664#u64, 16715005494098#u64, 53257089100186#u64,
    10457267331257#u64, 1106234825227#u64, 16639212371621#u64,
    1269222749947#u64, 28786280397858#u64, 68712278514275#u64,
    68641141030361#u64, 9199953635920#u64, 65194398627103#u64,
    24155696646248#u64, 27980101358060#u64, 1521778212215#u64,
    61534485786128#u64, 32698575449776#u64, 22349983324726#u64,
    19689315181493#u64, 8556877418725#u64, 29630235933797#u64,
    41488282135371#u64, 63188325702352#u64, 1083096399551#u64,
    20823953083488#u64, 30094755957772#u64, 4414614457238#u64,
    49073463645342#u64, 40449754960169#u64, 25822848975496#u64,
    26320140238349#u64, 19835576530110#u64, 41718762646691#u64
    ]

/-- [aggregate_digest::ring::ntt]: loop body 2:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.ntt_loop0_loop0_loop0.body
  (len : Std.Usize) (z : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (w : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ← j + len
    let i1 ← Array.index_usize w i
    let t ← ring.mul z i1
    let i2 ← Array.index_usize w j
    let i3 ← ring.sub i2 t
    let i4 ← j + len
    let w1 ← Array.update w i4 i3
    let i5 ← Array.index_usize w1 j
    let i6 ← ring.add i5 t
    let a ← Array.update w1 j i6
    ok (cont (iter1, a))

/-- [aggregate_digest::ring::ntt]: loop 2:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.ntt_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 256#usize)
  (len : Std.Usize) (z : Std.U64) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, w1) => ring.ntt_loop0_loop0_loop0.body len z iter1 w1)
    (iter, w)

/-- [aggregate_digest::ring::ntt]: loop body 1:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.ntt_loop0_loop0.body
  (len : Std.Usize) (w : Array Std.U64 256#usize) (m : Std.Usize)
  (start : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 256#usize) × Std.Usize × Std.Usize)
    ((Array Std.U64 256#usize) × Std.Usize))
  := do
  if start < 256#usize
  then
    let m1 ← m + 1#usize
    let z ← Array.index_usize ring.ZETAS m1
    let i ← start + len
    let w1 ← ring.ntt_loop0_loop0_loop0 { start, «end» := i } w len z
    let i1 ← 2#usize * len
    let start1 ← start + i1
    ok (cont (w1, m1, start1))
  else ok (done (w, m))

/-- [aggregate_digest::ring::ntt]: loop 1:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.ntt_loop0_loop0
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize)
  (start : Std.Usize) :
  Result ((Array Std.U64 256#usize) × Std.Usize)
  := do
  loop
    (fun (w1, m1, start1) => ring.ntt_loop0_loop0.body len w1 m1 start1)
    (w, m, start)

/-- [aggregate_digest::ring::ntt]: loop body 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.ntt_loop0.body
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 256#usize) × Std.Usize × Std.Usize)
    (Array Std.U64 256#usize))
  := do
  if len >= 1#usize
  then
    let (w1, m1) ← ring.ntt_loop0_loop0 w m len 0#usize
    let len1 ← len / 2#usize
    ok (cont (w1, m1, len1))
  else ok (done w)

/-- [aggregate_digest::ring::ntt]: loop 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.ntt_loop0
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (w1, m1, len1) => ring.ntt_loop0.body w1 m1 len1)
    (w, m, len)

/-- [aggregate_digest::ring::ntt]:
    Source: 'aggregate/digest/src/ring.rs' -/
@[reducible]
def _root_.aggregate_digest.ring.ntt
  (w : Array Std.U64 256#usize) : Result (Array Std.U64 256#usize) := do
  ring.ntt_loop0 w 0#usize 128#usize

/-- [aggregate_digest::ring::add_product]: loop body 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.add_product_loop.body
  (a : Array Std.U64 256#usize) (b : Array Std.U64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← Array.index_usize b j
    let i3 ← ring.mul i1 i2
    let i4 ← ring.add i i3
    let a1 ← Array.update sum j i4
    ok (cont (iter1, a1))

/-- [aggregate_digest::ring::add_product]: loop 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (a : Array Std.U64 256#usize) (b : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.add_product_loop.body a b iter1 sum1)
    (iter, sum)

/-- [aggregate_digest::ring::add_product]:
    Source: 'aggregate/digest/src/ring.rs' -/
@[reducible]
def _root_.aggregate_digest.ring.add_product
  (sum : Array Std.U64 256#usize) (a : Array Std.U64 256#usize)
  (b : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  ring.add_product_loop { start := 0#usize, «end» := 256#usize } sum a b

/-- [aggregate_digest::ring::intt]: loop body 2:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.intt_loop0_loop0_loop0.body
  (len : Std.Usize) (z : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (w : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let t ← Array.index_usize w j
    let i ← j + len
    let i1 ← Array.index_usize w i
    let i2 ← ring.add t i1
    let w1 ← Array.update w j i2
    let i3 ← j + len
    let i4 ← Array.index_usize w1 i3
    let i5 ← ring.sub t i4
    let i6 ← ring.mul z i5
    let i7 ← j + len
    let a ← Array.update w1 i7 i6
    ok (cont (iter1, a))

/-- [aggregate_digest::ring::intt]: loop 2:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.intt_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 256#usize)
  (len : Std.Usize) (z : Std.U64) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, w1) => ring.intt_loop0_loop0_loop0.body len z iter1 w1)
    (iter, w)

/-- [aggregate_digest::ring::intt]: loop body 1:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.intt_loop0_loop0.body
  (len : Std.Usize) (w : Array Std.U64 256#usize) (m : Std.Usize)
  (start : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 256#usize) × Std.Usize × Std.Usize)
    ((Array Std.U64 256#usize) × Std.Usize))
  := do
  if start < 256#usize
  then
    let m1 ← m - 1#usize
    let i ← Array.index_usize ring.ZETAS m1
    let i1 ← ring.P
    let z ← i1 - i
    let i2 ← start + len
    let w1 ← ring.intt_loop0_loop0_loop0 { start, «end» := i2 } w len z
    let i3 ← 2#usize * len
    let start1 ← start + i3
    ok (cont (w1, m1, start1))
  else ok (done (w, m))

/-- [aggregate_digest::ring::intt]: loop 1:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.intt_loop0_loop0
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize)
  (start : Std.Usize) :
  Result ((Array Std.U64 256#usize) × Std.Usize)
  := do
  loop
    (fun (w1, m1, start1) => ring.intt_loop0_loop0.body len w1 m1 start1)
    (w, m, start)

/-- [aggregate_digest::ring::intt]: loop body 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.intt_loop0.body
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 256#usize) × Std.Usize × Std.Usize)
    (Array Std.U64 256#usize))
  := do
  if len < 256#usize
  then
    let (w1, m1) ← ring.intt_loop0_loop0 w m len 0#usize
    let len1 ← len * 2#usize
    ok (cont (w1, m1, len1))
  else ok (done w)

/-- [aggregate_digest::ring::intt]: loop 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.intt_loop0
  (w : Array Std.U64 256#usize) (m : Std.Usize) (len : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (w1, m1, len1) => ring.intt_loop0.body w1 m1 len1)
    (w, m, len)

/-- [aggregate_digest::ring::intt]: loop body 3:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.intt_loop1.body
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ← Array.index_usize w j
    let i1 ← ring.mul 68931284689441#u64 i
    let a ← Array.update w j i1
    ok (cont (iter1, a))

/-- [aggregate_digest::ring::intt]: loop 3:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.intt_loop1
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, w1) => ring.intt_loop1.body iter1 w1)
    (iter, w)

/-- [aggregate_digest::ring::intt]:
    Source: 'aggregate/digest/src/ring.rs' -/
def _root_.aggregate_digest.ring.intt
  (w : Array Std.U64 256#usize) : Result (Array Std.U64 256#usize) := do
  let w1 ← ring.intt_loop0 w 256#usize 1#usize
  ring.intt_loop1 { start := 0#usize, «end» := 256#usize } w1

/-- [aggregate_digest::ring::add_to]: loop body 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.add_to_loop.body
  (a : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← ring.add i i1
    let a1 ← Array.update sum j i2
    ok (cont (iter1, a1))

/-- [aggregate_digest::ring::add_to]: loop 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.add_to_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (a : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.add_to_loop.body a iter1 sum1)
    (iter, sum)

/-- [aggregate_digest::ring::add_to]:
    Source: 'aggregate/digest/src/ring.rs' -/
@[reducible]
def _root_.aggregate_digest.ring.add_to
  (sum : Array Std.U64 256#usize) (a : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  ring.add_to_loop { start := 0#usize, «end» := 256#usize } sum a

/-- [aggregate_digest::ring::transform]:
    Source: 'aggregate/digest/src/ring.rs' -/
def _root_.aggregate_digest.ring.transform
  (a : Array Std.U64 256#usize) : Result (Array Std.U64 256#usize) := do
  ring.ntt a

/-- [aggregate_digest::ring::take_from]: loop body 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.ring.take_from_loop.body
  (a : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← ring.sub i i1
    let a1 ← Array.update sum j i2
    ok (cont (iter1, a1))

/-- [aggregate_digest::ring::take_from]: loop 0:
    Source: 'aggregate/digest/src/ring.rs' -/
@[rust_loop]
def _root_.aggregate_digest.ring.take_from_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (a : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.take_from_loop.body a iter1 sum1)
    (iter, sum)

/-- [aggregate_digest::ring::take_from]:
    Source: 'aggregate/digest/src/ring.rs' -/
@[reducible]
def _root_.aggregate_digest.ring.take_from
  (sum : Array Std.U64 256#usize) (a : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  ring.take_from_loop { start := 0#usize, «end» := 256#usize } sum a

end aggregate_digest
