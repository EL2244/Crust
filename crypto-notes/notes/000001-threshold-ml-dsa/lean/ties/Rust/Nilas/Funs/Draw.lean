-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::draw::THRESHOLDS]
    Source: 'nilas/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.nilas.draw.THRESHOLDS : Array Std.U128 143#usize :=
  Array.make 143#usize [
    164838330982350628912836092497894918362#u128,
    154264942732608867912775037772905429622#u128,
    143787914967094240918866378810429192427#u128,
    133469540451750090634679231360739589363#u128,
    123369252487455088505900816073546032990#u128,
    113542602174396175986521255657984789996#u128,
    104040350598561756266356030867229648475#u128,
    94907700392749137035340251600583364038#u128,
    86183685462328100713181995313852921752#u128,
    77900731388714946847849177114232746621#u128,
    70084392450166200532913228099466203127#u128,
    62753264653570940703448093863967750103#u128,
    55919067960948993901806786176045887149#u128,
    49586885296413854947190138331425415023#u128,
    43755541162405790197234271575383466046#u128,
    38418098949124553030177170536851493639#u128,
    33562453395052602068666515123362255725#u128,
    29171993189807988769365805058851790234#u128,
    25226308380121475436354448263719735907#u128,
    21701917964946242443639275196131231252#u128,
    18572994718154689007243255085168804492#u128,
    15812066692354460776332807853613750727#u128,
    13390677847196493859194493730969254972#u128,
    11279993612124404033388505852778485634#u128,
    9451340741031962456269090206141454192#u128,
    7876674362092134829166552390681377879#u128,
    6528968509403587833647496114978515500#u128,
    5382529511751484185462880804702489893#u128,
    4413234307602723317205982131649338713#u128,
    3598697987924679340972594089262858315#u128,
    2918376605665617704325912218942149619#u128,
    2353612528769646838389089924865345728#u128,
    1887630374078009666480812403199942101#u128,
    1505491884553910463924315507732046905#u128,
    1194018059029132821564451618855329120#u128,
    941686478483492281197531825385150774#u128,
    738511166182963966540938457526478444#u128,
    575911540762032597419037926850755689#u128,
    446576137233722780021952850146349442#u128,
    344325839583147248488401190027059852#u128,
    263980439765705242553210033680016690#u128,
    201231451418393122760364177681978061#u128,
    152523292150547468318787379959859144#u128,
    114944226022934910023463571588137343#u128,
    86127839156730477655812663574270180#u128,
    64165310277923039489608695820356610#u128,
    47528332291793186552253337040719931#u128,
    35002234002096060694218262375677022#u128,
    25628632958182175949405708382419574#u128,
    18656809324760135598345109851759073#u128,
    13502913974332420859721917596829738#u128,
    9716099080235000163564271072795465#u128,
    6950674402339995689928031791062465#u128,
    4943436410990146210728735448981840#u128,
    3495381004344878999118942966628138#u128,
    2457085992741959305671688313240034#u128,
    1717130442079798557048731426652969#u128,
    1192999530221520151732205690320380#u128,
    824002226704681289262161742285264#u128,
    565802434814741726050216074221952#u128,
    386230748883790363284858694809331#u128,
    262102934312099796068486495562032#u128,
    176822454520877765192985168723189#u128,
    118588076970835290958986028622402#u128,
    79064292953543426045250813822183#u128,
    52402652109130058181570490589860#u128,
    34526892443180843064534806390230#u128,
    22614707781601799929461493676627#u128,
    14724878536210226326157030284977#u128,
    9530984704804838983560686483144#u128, 6132637026691960079129990352115#u128,
    3922639304362702628989350243428#u128, 2494189050962282155400344223500#u128,
    1576516605348188830966222943184#u128, 990567980132401885938349453233#u128,
    618706953039121777584039856621#u128, 384148512153032082499638443435#u128,
    237096576757746684195900507871#u128, 145466151916429265302202701755#u128,
    88717188585910887504283211033#u128, 53785028521809267123778966513#u128,
    32413173107270829501597783694#u128, 19417215374785997122196523339#u128,
    11562623394650143830232069855#u128, 6844294110552084425274853083#u128,
    4027194915202189512580881409#u128, 2355468096360217015227657886#u128,
    1369466185223628647205389541#u128, 791450690562270074355653125#u128,
    454667442407572733908555593#u128, 259633248914964541919225335#u128,
    147374470200678052428236346#u128, 83153162538164795764554757#u128,
    46636821671752286232744765#u128, 25999913233302243955219100#u128,
    14408102032352157790904752#u128, 7936568025919720123319274#u128,
    4345592435195256058748272#u128, 2365128467379765911781380#u128,
    1279526268131456728472927#u128, 688068472369230276870643#u128,
    367791227998177370387115#u128, 195414877037549525714419#u128,
    103204762945654405511997#u128, 54178508743363054616482#u128,
    28270851490084796658449#u128, 14663398271343234431848#u128,
    7559858214414065824815#u128, 3874140291651575653596#u128,
    1973418157907997702300#u128, 999181545783059853029#u128,
    502864103884563166322#u128, 251557497346796433171#u128,
    125084575862940041385#u128, 61822932060694485733#u128,
    30372061506639557790#u128, 14831233766535390455#u128,
    7198767405098087693#u128, 3473092744391884821#u128,
    1665526451691853248#u128, 793895152355988708#u128, 376141095004551543#u128,
    177138924567857493#u128, 82918680156368541#u128, 38580290403226319#u128,
    17842385254816317#u128, 8201894828939067#u128, 3747562165142069#u128,
    1701986982952802#u128, 768308134461869#u128, 344734546523006#u128,
    153745042972859#u128, 68151815080230#u128, 30026048326382#u128,
    13147035419725#u128, 5719841200285#u128, 2471573653732#u128,
    1059595158709#u128, 449561710163#u128, 187605625144#u128, 75802842981#u128,
    28375804400#u128, 8379548734#u128
    ]

/-- [nilas::draw::BATCH]
    Source: 'nilas/src/draw.rs' -/
@[global_simps, irreducible] def _root_.nilas.draw.BATCH : Std.Usize := 64#usize

/-- [nilas::draw::load]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.load_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 8#usize * i
    let i5 ← i3 <<< i4
    let v1 ← lift (v ||| i5)
    ok (cont (iter1, v1))

/-- [nilas::draw::load]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.load_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (v : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, v1) => draw.load_loop.body bytes «at» iter1 v1)
    (iter, v)

/-- [nilas::draw::load]:
    Source: 'nilas/src/draw.rs' -/
@[reducible]
def _root_.nilas.draw.load (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  draw.load_loop { start := 0#usize, «end» := 16#usize } bytes «at» 0#u128

/-- [nilas::draw::batch]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.batch_loop0.body
  (bytes : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U128 64#usize)
  (sign : Array Std.U32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    64#usize) × (Array Std.U32 64#usize)) ((Array Std.U128 64#usize) × (Array
    Std.U32 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (u, sign))
  | some i =>
    let i1 ← 16#usize * i
    let i2 ← «from» + i1
    let v ← draw.load bytes i2
    let i3 ← lift (v &&& 1#u128)
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← Array.update sign i i4
    let i5 ← v >>> 1#i32
    let a1 ← Array.update u i i5
    ok (cont (iter1, a1, a))

/-- [nilas::draw::batch]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.batch_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (u : Array Std.U128 64#usize)
  (sign : Array Std.U32 64#usize) :
  Result ((Array Std.U128 64#usize) × (Array Std.U32 64#usize))
  := do
  loop
    (fun (iter1, u1, sign1) => draw.batch_loop0.body bytes «from» iter1 u1
      sign1)
    (iter, u, sign)

/-- [nilas::draw::batch]: loop body 2:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.batch_loop1_loop0.body
  (u : Array Std.U128 64#usize) (c : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize)) (Array Std.U32 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let i1 ← Array.index_usize size i
    let i2 ← Array.index_usize u i
    let i3 ← lift (core.num.U128.wrapping_sub i2 c)
    let i4 ← i3 >>> 127#i32
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let a ← Array.update size i i6
    ok (cont (iter1, a))

/-- [nilas::draw::batch]: loop 2:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.batch_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U128 64#usize)
  (size : Array Std.U32 64#usize) (c : Std.U128) :
  Result (Array Std.U32 64#usize)
  := do
  loop
    (fun (iter1, size1) => draw.batch_loop1_loop0.body u c iter1 size1)
    (iter, size)

/-- [nilas::draw::batch]: loop body 1:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.batch_loop1.body
  (u : Array Std.U128 64#usize) (iter : core.ops.range.Range Std.Usize)
  (size : Array Std.U32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize)) (Array Std.U32 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some k =>
    let c ← Array.index_usize draw.THRESHOLDS k
    let size1 ←
      draw.batch_loop1_loop0 { start := 0#usize, «end» := draw.BATCH } u size c
    ok (cont (iter1, size1))

/-- [nilas::draw::batch]: loop 1:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.U128 64#usize)
  (size : Array Std.U32 64#usize) :
  Result (Array Std.U32 64#usize)
  := do
  loop
    (fun (iter1, size1) => draw.batch_loop1.body u iter1 size1)
    (iter, size)

/-- [nilas::draw::batch]: loop body 3:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.batch_loop2.body
  (sign : Array Std.U32 64#usize) (size : Array Std.U32 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    64#usize)) (Array Std.I32 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize sign i
    let flip ← lift (core.num.U32.wrapping_sub 0#u32 i1)
    let i2 ← Array.index_usize size i
    let i3 ← lift (i2 ^^^ flip)
    let i4 ← Array.index_usize sign i
    let i5 ← lift (core.num.U32.wrapping_add i3 i4)
    let i6 ← lift (UScalar.hcast .I32 i5)
    let a ← Array.update out i i6
    ok (cont (iter1, a))

/-- [nilas::draw::batch]: loop 3:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.batch_loop2
  (iter : core.ops.range.Range Std.Usize) (sign : Array Std.U32 64#usize)
  (size : Array Std.U32 64#usize) (out : Array Std.I32 64#usize) :
  Result (Array Std.I32 64#usize)
  := do
  loop
    (fun (iter1, out1) => draw.batch_loop2.body sign size iter1 out1)
    (iter, out)

/-- [nilas::draw::batch]:
    Source: 'nilas/src/draw.rs' -/
def _root_.nilas.draw.batch
  (bytes : Slice Std.U8) («from» : Std.Usize) :
  Result (Array Std.I32 64#usize)
  := do
  let u := Array.repeat 64#usize 0#u128
  let sign := Array.repeat 64#usize 0#u32
  let (u1, sign1) ←
    draw.batch_loop0 { start := 0#usize, «end» := draw.BATCH } bytes «from» u
      sign
  let size := Array.repeat 64#usize 0#u32
  let size1 ← draw.batch_loop1 { start := 0#usize, «end» := 143#usize } u1 size
  let out := Array.repeat 64#usize 0#i32
  let out1 ←
    draw.batch_loop2 { start := 0#usize, «end» := draw.BATCH } sign1 size1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) u1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) sign1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) size1
  ok out1

/-- [nilas::draw::add_layer]: loop body 1:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.add_layer_loop0_loop0.body
  (weight : Std.I32) (part : Std.Usize) (draws : Array Std.I32 64#usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← draw.BATCH * part
    let i2 ← i1 + i
    let i3 ← Array.index_usize p i2
    let i4 ← Array.index_usize draws i
    let i5 ← lift (core.num.I32.wrapping_mul weight i4)
    let i6 ← lift (core.num.I32.wrapping_add i3 i5)
    let i7 ← draw.BATCH * part
    let i8 ← i7 + i
    let a ← Array.update p i8 i6
    ok (cont (iter1, a))

/-- [nilas::draw::add_layer]: loop 1:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.add_layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (p : Array Std.I32 256#usize) (part : Std.Usize)
  (draws : Array Std.I32 64#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => draw.add_layer_loop0_loop0.body weight part draws iter1
      p1)
    (iter, p)

/-- [nilas::draw::add_layer]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.add_layer_loop0.body
  (bytes : Slice Std.U8) («from» : Std.Usize) (weight : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some part =>
    let i ← 16#usize * draw.BATCH
    let i1 ← i * part
    let i2 ← «from» + i1
    let draws ← draw.batch bytes i2
    let p1 ←
      draw.add_layer_loop0_loop0 { start := 0#usize, «end» := draw.BATCH }
        weight p part draws
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes) draws
    ok (cont (iter1, p1))

/-- [nilas::draw::add_layer]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.add_layer_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (weight : Std.I32) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => draw.add_layer_loop0.body bytes «from» weight iter1 p1)
    (iter, p)

/-- [nilas::draw::add_layer]:
    Source: 'nilas/src/draw.rs' -/
def _root_.nilas.draw.add_layer
  (bytes : Slice Std.U8) («from» : Std.Usize) (weight : Std.I32)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let i ← 256#usize / draw.BATCH
  draw.add_layer_loop0 { start := 0#usize, «end» := i } bytes «from» weight p

/-- [nilas::draw::count]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.count_loop.body
  (weights : Array Std.I32 6#usize) (n : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if n < 6#usize
  then
    let i ← Array.index_usize weights n
    if i != 0#i32
    then let n1 ← n + 1#usize
         ok (cont n1)
    else ok (done n)
  else ok (done n)

/-- [nilas::draw::count]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.count_loop
  (weights : Array Std.I32 6#usize) (n : Std.Usize) : Result Std.Usize := do
  loop
    (fun n1 => draw.count_loop.body weights n1)
    n

/-- [nilas::draw::count]:
    Source: 'nilas/src/draw.rs' -/
@[reducible]
def _root_.nilas.draw.count (weights : Array Std.I32 6#usize) : Result Std.Usize := do
  draw.count_loop weights 0#usize

/-- [nilas::draw::length]:
    Source: 'nilas/src/draw.rs' -/
def _root_.nilas.draw.length
  (weights : Array Std.I32 6#usize) (n : Std.Usize) : Result Std.Usize := do
  let i ← draw.count weights
  let i1 ← 4096#usize * i
  i1 * n

/-- [nilas::draw::poly]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.poly_loop.body
  (bytes : Slice Std.U8) («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some n =>
    let i ← 4096#usize * n
    let i1 ← «from» + i
    let i2 ← Array.index_usize weights n
    let p1 ← draw.add_layer bytes i1 i2 p
    ok (cont (iter1, p1))

/-- [nilas::draw::poly]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.poly_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => draw.poly_loop.body bytes «from» weights iter1 p1)
    (iter, p)

/-- [nilas::draw::poly]:
    Source: 'nilas/src/draw.rs' -/
def _root_.nilas.draw.poly
  (bytes : Slice Std.U8) («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  :
  Result (Array Std.I32 256#usize)
  := do
  let p := Array.repeat 256#usize 0#i32
  let i ← draw.count weights
  draw.poly_loop { start := 0#usize, «end» := i } bytes «from» weights p

/-- [nilas::draw::vector]: loop body 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop_body]
def _root_.nilas.draw.vector_loop.body
  (bytes : Slice Std.U8) («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← draw.length weights i
    let i2 ← «from» + i1
    let a ← draw.poly bytes i2 weights
    let s ← Slice.update v i a
    ok (cont (iter1, s))

/-- [nilas::draw::vector]: loop 0:
    Source: 'nilas/src/draw.rs' -/
@[rust_loop]
def _root_.nilas.draw.vector_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v1) => draw.vector_loop.body bytes «from» weights iter1 v1)
    (iter, v)

/-- [nilas::draw::vector]:
    Source: 'nilas/src/draw.rs' -/
@[reducible]
def _root_.nilas.draw.vector
  (bytes : Slice Std.U8) («from» : Std.Usize) (weights : Array Std.I32 6#usize)
  (v : Slice (Array Std.I32 256#usize)) (n : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  draw.vector_loop { start := 0#usize, «end» := n } bytes «from» weights v

end nilas
