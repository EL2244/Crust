-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::shape::MOST]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.pingo.shape.MOST : Result Std.I128 := 1#i128 <<< 18#i32

/-- [pingo::shape::tested]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.tested_loop0.body
  (kappa : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← shape.MOST
    let i2 ← i1 - i
    let i3 ← Array.index_usize kappa t
    let i4 ← shape.MOST
    let i5 ← i4 + i3
    let i6 ← lift (i2 ||| i5)
    let outside1 ← lift (outside ||| i6)
    ok (cont (iter1, outside1))

/-- [pingo::shape::tested]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.tested_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I128 128#usize)
  (outside : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, outside1) => shape.tested_loop0.body kappa iter1 outside1)
    (iter, outside)

/-- [pingo::shape::tested]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.tested_loop1.body
  (kappa : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (full : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 256#usize))) (zeroize.Zeroizing (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done full)
  | some t =>
    let i ← Array.index_usize kappa t
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full
    let i1 ← lift (IScalar.cast .I64 i)
    let a1 ← Array.update a t i1
    let i2 ←
      if t = 0#usize
      then
        do
        let i3 ← Array.index_usize kappa 0#usize
        ok (IScalar.cast .I64 i3)
      else
        do
        let i3 ← Array.index_usize kappa t
        let i4 ← -. i3
        ok (IScalar.cast .I64 i4)
    let full1 := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full1
    let i3 ← 256#usize - t
    let i4 ← i3 % 256#usize
    let a3 ← Array.update a2 i4 i2
    let z := deref_mut_back1 a3
    ok (cont (iter1, z))

/-- [pingo::shape::tested]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.tested_loop1
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I128 128#usize)
  (full : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, full1) => shape.tested_loop1.body kappa iter1 full1)
    (iter, full)

/-- [pingo::shape::tested]: loop body 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.tested_loop2.body
  (square : zeroize.Zeroizing (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (spread : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spread)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) square
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) square
    let i3 ← Array.index_usize a1 i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let spread1 ← spread + i5
    ok (cont (iter1, spread1))

/-- [pingo::shape::tested]: loop 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.tested_loop2
  (iter : core.ops.range.Range Std.Usize)
  (square : zeroize.Zeroizing (Array Std.I64 256#usize)) (spread : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, spread1) => shape.tested_loop2.body square iter1 spread1)
    (iter, spread)

/-- [pingo::shape::tested]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.tested
  (d : params.Derived) (kappa : Array Std.I128 128#usize) :
  Result (core.result.Result Unit glaze.key.KeyCheck)
  := do
  let outside ←
    shape.tested_loop0 { start := 0#usize, «end» := params.KAPPA } kappa 0#i128
  let i ← wide.negative outside
  let b ← ct.open core.core.marker.CopyBool (i != 0#u64)
  if b
  then ok (core.result.Result.Err glaze.key.KeyCheck.Range)
  else
    let a := Array.repeat 256#usize 0#i64
    let full ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 := Array.repeat 256#usize 0#i64
    let square ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
    let full1 ←
      shape.tested_loop1 { start := 0#usize, «end» := params.KAPPA } kappa full
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full1
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full1
    let (a4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) square
    let a5 ← wide.add_small a2 a3 a4
    let square1 := deref_mut_back a5
    let spread ←
      shape.tested_loop2 { start := 1#usize, «end» := 256#usize } square1
        0#i128
    let i1 ← lift (IScalar.cast .I128 d.b)
    let i2 ← lift (IScalar.cast .I128 d.b)
    let i3 ← i1 * i2
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) square1
    let i4 ← Array.index_usize a6 0#usize
    let i5 ← lift (IScalar.cast .I128 i4)
    let i6 ← 49#i128 * i5
    let room ← i3 - i6
    let i7 ← lift (core.num.I128.wrapping_mul room room)
    let i8 ← lift (core.num.I128.wrapping_mul i7 10000#i128)
    let i9 ← 4476#i128 * 4476#i128
    let i10 ← lift (core.num.I128.wrapping_mul spread i9)
    let left ← lift (core.num.I128.wrapping_sub i8 i10)
    let i11 ← lift (room ||| left)
    let i12 ← wide.negative i11
    let b1 ← ct.open core.core.marker.CopyBool (i12 != 0#u64)
    if b1
    then ok (core.result.Result.Err glaze.key.KeyCheck.Pad)
    else ok (core.result.Result.Ok ())

/-- [pingo::shape::COS]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.pingo.shape.COS : Array Std.I128 129#usize :=
  Array.make 129#usize [
    1329227995784915872903807060280344576#i128,
    1329127907361475680826626763934244751#i128,
    1328827657164103520532853731409434135#i128,
    1328327290409374709247012893938237882#i128,
    1327626882450682015557247551709075781#i128,
    1326726538766887715635931900032568494#i128,
    1325626394946438864562626945484958598#i128,
    1324326616666948174931089950807060932#i128,
    1322827399670243577784911761655670506#i128,
    1321128969732890223326130180628377579#i128,
    1319231582632189360675084068439570037#i128,
    1317135524107659217125150388870216292#i128,
    1314841109818003677730263972812955052#i128,
    1312348685293575245583792484885500286#i128,
    1309658625884339441692093619853024279#i128,
    1306771336703348480812731591333479495#i128,
    1303687252565732735913851516381637234#i128,
    1300406837923219178915757083991193010#i128,
    1296930586794186658996655721435732778#i128,
    1293259022689268551880381507085963788#i128,
    1289392698532513984073458135789504658#i128,
    1285332196578119504881140027015945524#i128,
    1281078128322743746106340978289549308#i128,
    1276631134413418274521167675387242711#i128,
    1271991884551068505397945340445046553#i128,
    1267161077389659206495279775125297303#i128,
    1262139440430979780815283506358082903#i128,
    1256927729915085173081372650716019905#i128,
    1251526730706408899133128923695229043#i128,
    1245937256175565349197090727142824402#i128,
    1240160148076859165171835436315075760#i128,
    1234196276421520138564577833013345270#i128,
    1228046539346682719437376742195207522#i128,
    1221711862980129867566971331600364389#i128,
    1215193201300821614896751187513685480#i128,
    1208491535995229343166338634010057102#i128,
    1201607876309497412248128222553524393#i128,
    1194543258897454403105763640736395313#i128,
    1187298747664496864322303907947083089#i128,
    1179875433607369072731611005493893173#i128,
    1172274434649862936731671497047772248#i128,
    1164496895474462785270069901379574131#i128,
    1156543987349960396177133470555751342#i128,
    1148416907955066224389399642832817099#i128,
    1140116881198043393563626822666803780#i128,
    1131645157032391613538773098432408466#i128,
    1123003011268608780970005289849206133#i128,
    1114191745382058611145287594180806162#i128,
    1105212686316973235412479860799096894#i128,
    1096067186286620280704837867159879905#i128,
    1086756622569664525267695806274120688#i128,
    1077282397302754797771937848907013113#i128,
    1067645937269367355464326947265411493#i128,
    1057848693684937540765246343947236434#i128,
    1047892141978312074696022284711323954#i128,
    1037777781569554899616556137319004157#i128,
    1027507135644140032896055286342772530#i128,
    1017081750923565437242516030924154318#i128,
    1006503197432422452398338369063006732#i128,
    995773068261955866688873342630171502#i128,
    984892979330150235407433324538531181#i128,
    973864569138378576154744589853976614#i128,
    962689498524650088944207602303863797#i128,
    951369450413494061058690946927050569#i128,
    939906129562517623222788173740722879#i128,
    928301262305675524560224172193901039#i128,
    916556596293290588963974507254289597#i128,
    904673900228864004842088460320064037#i128,
    892654963602715083641492216325194153#i128,
    880501596422490600022388544219288219#i128,
    868215628940584297985358154534827113#i128,
    855798911378507612570910138041203062#i128,
    843253313648253115886949368180611619#i128,
    830580725070692649104283336415383947#i128,
    817783054091052548625676820649752750#i128,
    804862227991508814812828957996689056#i128,
    791820192600945505381704386202077094#i128,
    778658912001920062784580584185719156#i128,
    765380368234879705522641438477545921#i128,
    751986560999673427312607740534830883#i128,
    738479507354404555302404965860898120#i128,
    724861241411669219032893708217440268#i128,
    711133814032226475514914409224984776#i128,
    697299292516146222574039946043702738#i128,
    683359760291481412451239099146340363#i128,
    669317316600511450478929042677906108#i128,
    655174076183604029422488762890930268#i128,
    640932168960743008732134009639903224#i128,
    626593739710770299435105923947890056#i128,
    612160947748390059660467505324313225#i128,
    597635966598983842776589943403593065#i128,
    583020983671285669783895418276388674#i128,
    568318199927966319892958315014788888#i128,
    553529829554176448082117582994312758#i128,
    538658099624098445821901831801755313#i128,
    523705249765557261029523415251125990#i128,
    508673531822740685630297997568868078#i128,
    493565209517079903810070568171615807#i128,
    478382558106341371100701712874878706#i128,
    463127864041981363807665248228640216#i128,
    447803424624814799924264402992396284#i128,
    432411547659050186541487249223237542#i128,
    416954551104742794817861983107383782#i128,
    401434762728718401782783903392194870#i128,
    385854519754020168573795117120173564#i128,
    370216168507931447118518717955380165#i128,
    354522064068627521731887270575315490#i128,
    338774569910509498576664017547265656#i128,
    322976057548273754398939572098161814#i128,
    307128906179770546370409070365336678#i128,
    291235502327705567217118260097561249#i128,
    275298239480238404062550878834039083#i128,
    259319517730532025535172787767079734#i128,
    243301743415307579661833279024756140#i128,
    227247328752458934864960869543324796#i128,
    211158691477781537980720926574066565#i128,
    195038254480870296595901314985591280#i128,
    178888445440241318143173287306866900#i128,
    162711696457732455078692146933062385#i128,
    146510443692237714075153454833233806#i128,
    130287126992830687481049581775058926#i128,
    114044189531332257307870765582306090#i128,
    97784077434377905697507998205323143#i128,
    81509239415040041179538556968763591#i128,
    65222126404060817041060257472886725#i128,
    48925191180750976790195633177583562#i128,
    32620888003610311989478491112336646#i128,
    16311672240725359659488398689095291#i128, 0#i128
    ]

/-- [pingo::shape::cos]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.cos (k : Std.Usize) (t : Std.Usize) : Result Std.I128 := do
  let i ← 2#usize * k
  let i1 ← i + 1#usize
  let i2 ← i1 * t
  let j ← i2 % 512#usize
  let j1 ← if j > 256#usize
           then 512#usize - j
           else ok j
  if j1 > 128#usize
  then let i3 ← 256#usize - j1
       let i4 ← Array.index_usize shape.COS i3
       -. i4
  else Array.index_usize shape.COS j1

/-- [pingo::shape::roots]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.roots_loop0_loop0.body
  (a : Array Std.I128 128#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : wide.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide) wide.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← shape.cos k t
    let w ← wide.Wide.product i i1
    let sum1 ← wide.Wide.plus sum w
    ok (cont (iter1, sum1))

/-- [pingo::shape::roots]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.roots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (k : Std.Usize) (sum : wide.Wide) :
  Result wide.Wide
  := do
  loop
    (fun (iter1, sum1) => shape.roots_loop0_loop0.body a k iter1 sum1)
    (iter, sum)

/-- [pingo::shape::roots]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.roots_loop0.body
  (a : Array Std.I128 128#usize) (drop : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 128#usize))) (zeroize.Zeroizing (Array Std.I128
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let sum ←
      shape.roots_loop0_loop0 { start := 0#usize, «end» := params.KAPPA } a k
        wide.Wide.ZERO
    let w ← wide.Wide.up sum 1#u32
    let i ← Array.index_usize a 0#usize
    let w1 ← wide.Wide.of i
    let w2 ← wide.Wide.up w1 120#u32
    let w3 ← wide.Wide.minus w w2
    let i1 ← wide.Wide.down w3 drop
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let a2 ← Array.update a1 k i1
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::shape::roots]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.roots_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (drop : Std.U32) (out : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  loop
    (fun (iter1, out1) => shape.roots_loop0.body a drop iter1 out1)
    (iter, out)

/-- [pingo::shape::roots]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.roots
  (a : Array Std.I128 128#usize) (drop : Std.U32) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  let a1 := Array.repeat 128#usize 0#i128
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a1
  shape.roots_loop0 { start := 0#usize, «end» := params.KAPPA } a drop out

/-- [pingo::shape::raise]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.raise_loop.body
  (goal : Array Std.I128 128#usize)
  (values : zeroize.Zeroizing (Array Std.I128 128#usize))
  (iter : core.ops.range.Range Std.Usize) (lack : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lack)
  | some k =>
    let i ← Array.index_usize goal k
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) values
    let i1 ← Array.index_usize a k
    let i2 ← i - i1
    let lack1 ← wide.larger lack i2
    ok (cont (iter1, lack1))

/-- [pingo::shape::raise]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.raise_loop
  (iter : core.ops.range.Range Std.Usize) (goal : Array Std.I128 128#usize)
  (values : zeroize.Zeroizing (Array Std.I128 128#usize)) (lack : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, lack1) => shape.raise_loop.body goal values iter1 lack1)
    (iter, lack)

/-- [pingo::shape::raise]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.raise
  (goal : Array Std.I128 128#usize) (kappa : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  let values ← shape.roots kappa 88#u32
  let i ← Array.index_usize goal 0#usize
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))
      values
  let i1 ← Array.index_usize a 0#usize
  let lack ← i - i1
  let lack1 ←
    shape.raise_loop { start := 1#usize, «end» := params.KAPPA } goal values
      lack
  let i2 ← 1#i128 <<< 32#i32
  let i3 ← lack1 + i2
  let i4 ← i3 >>> 32#i32
  let i5 ← Array.index_usize kappa 0#usize
  let i6 ← i5 + i4
  Array.update kappa 0#usize i6

/-- [pingo::shape::cover]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.cover (row : params.Row) : Result Std.I128 := do
  let v ← shape.variances row
  let i ← 32#i64 * 1183#i64
  let i1 ← i * 1183#i64
  let i2 ← 1200#i64 * 1200#i64
  let i3 ← Array.index_usize (Array.make 2#usize [ i1, i2 ]) 1#usize
  let i4 ← lift (IScalar.cast .I128 i3)
  let i5 ← Array.index_usize v 0#usize
  let i6 ← lift (IScalar.cast .I128 i5)
  let i7 ← i4 * i6
  let i8 ← Array.index_usize (Array.make 2#usize [ i1, i2 ]) 0#usize
  let i9 ← lift (IScalar.cast .I128 i8)
  let i10 ← Array.index_usize v 1#usize
  let i11 ← lift (IScalar.cast .I128 i10)
  let i12 ← i9 * i11
  let part ← lift (core.convert.num.FromUsizeBool.from (i7 >= i12))
  let i13 ← 1#i128 <<< 117#i32
  let i14 ← 1#i128 <<< 117#i32
  let i15 ← glaze.fixed.mul_shift params.LN2_WIDE params.LN2_WIDE 126#u32
  let square ← glaze.fixed.mul_div i13 i14 i15
  let i16 ← Array.index_usize v part
  let i17 ← lift (IScalar.cast .I128 i16)
  let i18 ← Array.index_usize v part
  let i19 ← Array.index_usize (Array.make 2#usize [ i1, i2 ]) part
  let i20 ← i18 - i19
  let i21 ← lift (IScalar.cast .I128 i20)
  let i22 ← glaze.fixed.mul_div square i17 i21
  let i23 ← i22 >>> 64#i32
  i23 + 1#i128

/-- [pingo::shape::add_load]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.add_load_loop.body
  (squares1 : Array Std.I128 128#usize) («by» : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize squares1 t
    let i1 ← lift (UScalar.hcast .I128 «by»)
    let i2 ← i + i1
    let w ← wide.Wide.of i2
    let w1 ← wide.Wide.up w 120#u32
    let i3 ← wide.Wide.over w1 «by»
    let i4 ← 1#i128 <<< 120#i32
    let i5 ← i3 - i4
    let i6 ← Array.index_usize out t
    let i7 ← i6 + i5
    let a ← Array.update out t i7
    ok (cont (iter1, a))

/-- [pingo::shape::add_load]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.add_load_loop
  (iter : core.ops.range.Range Std.Usize) (squares1 : Array Std.I128 128#usize)
  («by» : Std.U128) (out : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, out1) => shape.add_load_loop.body squares1 «by» iter1 out1)
    (iter, out)

/-- [pingo::shape::add_load]:
    Source: 'glaze/shared/src/shape.rs' -/
@[reducible]
def _root_.pingo.shape.add_load
  (squares1 : Array Std.I128 128#usize) («by» : Std.U128)
  (out : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  shape.add_load_loop { start := 0#usize, «end» := params.KAPPA } squares1 «by»
    out

/-- [pingo::shape::gamma]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.gamma
  (d : params.Derived) (first : Array Std.I128 128#usize)
  (second : Array Std.I128 128#usize) (scale : Std.I64) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  let v ← shape.variances d.row
  let a := Array.repeat 128#usize 0#i128
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← lift (IScalar.hcast .U128 scale)
  let i1 ← lift (IScalar.hcast .U128 scale)
  let i2 ← i * i1
  let i3 ← Array.index_usize v 0#usize
  let i4 ← lift (IScalar.hcast .U128 i3)
  let i5 ← i2 * i4
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out
  let a2 ← shape.add_load first i5 a1
  let i6 ← lift (IScalar.hcast .U128 scale)
  let i7 ← lift (IScalar.hcast .U128 scale)
  let i8 ← i6 * i7
  let i9 ← Array.index_usize v 1#usize
  let i10 ← lift (IScalar.hcast .U128 i9)
  let i11 ← i8 * i10
  let out1 := deref_mut_back a2
  let (a3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out1
  let a4 ← shape.add_load second i11 a3
  let out2 := deref_mut_back1 a4
  let a5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))
      out2
  shape.roots a5 120#u32

/-- [pingo::shape::back]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.back_loop0_loop0.body
  (v : Array Std.I128 128#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : wide.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide) wide.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize v k
    let i1 ← shape.cos k t
    let w ← wide.Wide.product i i1
    let sum1 ← wide.Wide.plus sum w
    ok (cont (iter1, sum1))

/-- [pingo::shape::back]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.back_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I128 128#usize)
  (t : Std.Usize) (sum : wide.Wide) :
  Result wide.Wide
  := do
  loop
    (fun (iter1, sum1) => shape.back_loop0_loop0.body v t iter1 sum1)
    (iter, sum)

/-- [pingo::shape::back]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.back_loop0.body
  (v : Array Std.I128 128#usize) (add : wide.Wide) (drop : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 128#usize))) (zeroize.Zeroizing (Array Std.I128
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let sum ←
      shape.back_loop0_loop0 { start := 0#usize, «end» := params.KAPPA } v t
        add
    let i ← wide.Wide.down sum drop
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let a1 ← Array.update a t i
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [pingo::shape::back]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.back_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I128 128#usize)
  (add : wide.Wide) (drop : Std.U32)
  (out : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  loop
    (fun (iter1, out1) => shape.back_loop0.body v add drop iter1 out1)
    (iter, out)

/-- [pingo::shape::back]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.back
  (v : Array Std.I128 128#usize) (add : wide.Wide) (drop : Std.U32) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  let a := Array.repeat 128#usize 0#i128
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a
  shape.back_loop0 { start := 0#usize, «end» := params.KAPPA } v add drop out

/-- [pingo::shape::LEAST]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible] def _root_.pingo.shape.LEAST : Std.I128 := 25380159564675#i128

/-- [pingo::shape::after_squares]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.after_squares_loop.body
  (g : zeroize.Zeroizing (Array Std.I128 128#usize)) (big : Std.I128)
  (iter : core.ops.range.Range Std.Usize)
  (goal : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 128#usize))) (zeroize.Zeroizing (Array Std.I128
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done goal)
  | some k =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) g
    let i ← Array.index_usize a k
    let i1 ← i + 512#i128
    let i2 ← wide.larger i1 0#i128
    let w ← wide.Wide.product i2 big
    let square ← wide.Wide.down w 56#u32
    let w1 ← wide.Wide.of square
    let i3 ← wide.Wide.root w1
    let i4 ← i3 + 1#i128
    let i5 ← wide.larger i4 shape.LEAST
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) goal
    let a2 ← Array.update a1 k i5
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::shape::after_squares]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.after_squares_loop
  (iter : core.ops.range.Range Std.Usize)
  (g : zeroize.Zeroizing (Array Std.I128 128#usize)) (big : Std.I128)
  (goal : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (zeroize.Zeroizing (Array Std.I128 128#usize))
  := do
  loop
    (fun (iter1, goal1) => shape.after_squares_loop.body g big iter1 goal1)
    (iter, goal)

/-- [pingo::shape::after_squares]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.after_squares
  (d : params.Derived) (first : Array Std.I128 128#usize)
  (second : Array Std.I128 128#usize) (scale : Std.I64) :
  Result (core.result.Result ((zeroize.Zeroizing (Array Std.I128 128#usize)) ×
    (zeroize.Zeroizing (Array Std.I128 128#usize))) glaze.key.KeyCheck)
  := do
  let g ← shape.gamma d first second scale
  let big ← shape.cover d.row
  let a := Array.repeat 128#usize 0#i128
  let goal ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a
  let goal1 ←
    shape.after_squares_loop { start := 0#usize, «end» := params.KAPPA } g big
      goal
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))
      goal1
  let w ← wide.Wide.of 1#i128
  let w1 ← wide.Wide.up w 158#u32
  let kappa ← shape.back a1 w1 159#u32
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))
      goal1
  let (a3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) kappa
  let a4 ← shape.raise a2 a3
  let kappa1 := deref_mut_back a4
  let a5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))
      kappa1
  let r ← shape.tested d a5
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok (g, kappa1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (Array Std.I128 128#usize)) × (zeroize.Zeroizing
      (Array Std.I128 128#usize))) (core.convert.FromSame glaze.key.KeyCheck)
      residual

/-- [pingo::shape::add_square]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.add_square_loop0.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I32 384#usize))) (zeroize.Zeroizing (Array Std.I32 384#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← core.num.I32.wrapping_neg i1
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 384#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) long
    let i3 ← 256#usize + i
    let a1 ← Array.update a i3 i2
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [pingo::shape::add_square]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.add_square_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize)) :
  Result (zeroize.Zeroizing (Array Std.I32 384#usize))
  := do
  loop
    (fun (iter1, long1) => shape.add_square_loop0.body x iter1 long1)
    (iter, long)

/-- [pingo::shape::add_square]: loop body 3:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.add_square_loop1_loop0_loop0.body
  (a : Slice Std.I32) (b : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.I64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [pingo::shape::add_square]: loop 3:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.add_square_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I32)
  (b : Slice Std.I32) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => shape.add_square_loop1_loop0_loop0.body a b iter1
      sum1)
    (iter, sum)

/-- [pingo::shape::add_square]: loop body 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.add_square_loop1_loop0.body
  (x : Array Std.I32 256#usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize)) (t : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array Std.I128 128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let i ← «from» + 64#usize
    let a ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) x
        { start := «from», «end» := i }
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 384#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) long
    let i1 ← t + «from»
    let i2 ← t + «from»
    let i3 ← i2 + 64#usize
    let b ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) a1
        { start := i1, «end» := i3 }
    let sum ←
      shape.add_square_loop1_loop0_loop0
        { start := 0#usize, «end» := 64#usize } a b 0#i64
    let i4 ← Array.index_usize out t
    let i5 ← lift (IScalar.cast .I128 sum)
    let i6 ← lift (core.num.I128.wrapping_add i4 i5)
    let a2 ← Array.update out t i6
    ok (cont (iter1, a2))

/-- [pingo::shape::add_square]: loop 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.add_square_loop1_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (x : Array Std.I32 256#usize) (out : Array Std.I128 128#usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize)) (t : Std.Usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, out1) => shape.add_square_loop1_loop0.body x long t iter1
      out1)
    (iter, out)

/-- [pingo::shape::add_square]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.add_square_loop1.body
  (x : Array Std.I32 256#usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let iter2 ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := 256#usize } 64#usize
    let out1 ← shape.add_square_loop1_loop0 iter2 x out long t
    ok (cont (iter1, out1))

/-- [pingo::shape::add_square]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.add_square_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (out : Array Std.I128 128#usize)
  (long : zeroize.Zeroizing (Array Std.I32 384#usize)) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, out1) => shape.add_square_loop1.body x long iter1 out1)
    (iter, out)

/-- [pingo::shape::add_square]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.add_square
  (x : Array Std.I32 256#usize) (out : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  let a := Array.repeat 384#usize 0#i32
  let long ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 384#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 384#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes)) long
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.I32)) a1
      { «end» := 256#usize }
  let s1 ← lift (Array.to_slice x)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s s1
  let a2 := index_mut_back s2
  let long1 := deref_mut_back a2
  let long2 ←
    shape.add_square_loop0 { start := 0#usize, «end» := params.KAPPA } x long1
  shape.add_square_loop1 { start := 0#usize, «end» := params.KAPPA } x out
    long2

/-- [pingo::shape::RANGE]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.pingo.shape.RANGE : Array Std.I64 2#usize :=
  Array.make 2#usize [ 128#i64, 32#i64 ]

/-- [pingo::shape::range]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.range (j : Std.Usize) (scale : Std.I64) : Result Std.I64 := do
  let i ← params.L
  let i1 ← lift (core.convert.num.FromUsizeBool.from (j >= i))
  let i2 ← Array.index_usize shape.RANGE i1
  i2 * scale

/-- [pingo::shape::design]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.design_loop0_loop0.body
  (rest : Slice (Array Std.I64 256#usize)) (j : Std.Usize) (most : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let a ← Slice.index_usize rest j
    let i1 ← Array.index_usize a i
    let i2 ← lift (core.num.I64.wrapping_sub most i1)
    let a1 ← Slice.index_usize rest j
    let i3 ← Array.index_usize a1 i
    let i4 ← lift (core.num.I64.wrapping_add most i3)
    let i5 ← lift (i2 ||| i4)
    let outside1 ← lift (outside ||| i5)
    ok (cont (iter1, outside1))

/-- [pingo::shape::design]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.design_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) (outside : Std.I64) (j : Std.Usize)
  (most : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, outside1) => shape.design_loop0_loop0.body rest j most iter1
      outside1)
    (iter, outside)

/-- [pingo::shape::design]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.design_loop0.body
  (rest : Slice (Array Std.I64 256#usize)) (scale : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some j =>
    let most ← shape.range j scale
    let outside1 ←
      shape.design_loop0_loop0 { start := 0#usize, «end» := 256#usize } rest
        outside j most
    ok (cont (iter1, outside1))

/-- [pingo::shape::design]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.design_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) (scale : Std.I64)
  (outside : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, outside1) => shape.design_loop0.body rest scale iter1
      outside1)
    (iter, outside)

/-- [pingo::shape::design]: loop body 3:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.design_loop1_loop0.body
  (rest : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I32 256#usize))) (zeroize.Zeroizing (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let a ← Slice.index_usize rest j
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) x
    let i2 ← lift (IScalar.cast .I32 i1)
    let a2 ← Array.update a1 i i2
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::shape::design]: loop 3:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.design_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize))
  (x : zeroize.Zeroizing (Array Std.I32 256#usize)) (j : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, x1) => shape.design_loop1_loop0.body rest j iter1 x1)
    (iter, x)

/-- [pingo::shape::design]: loop body 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.design_loop1.body
  (rest : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (squares1 : zeroize.Zeroizing (Array (Array Std.I128 128#usize) 2#usize))
  (x : zeroize.Zeroizing (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I128 128#usize) 2#usize)) × (zeroize.Zeroizing (Array
    Std.I32 256#usize))) (zeroize.Zeroizing (Array (Array Std.I128 128#usize)
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares1)
  | some j =>
    let x1 ←
      shape.design_loop1_loop0 { start := 0#usize, «end» := 256#usize } rest x
        j
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) x1
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        squares1
    let i ← params.L
    let i1 ← lift (core.convert.num.FromUsizeBool.from (j >= i))
    let (a2, index_mut_back) ← Array.index_mut_usize a1 i1
    let a3 ← shape.add_square a a2
    let a4 := index_mut_back a3
    let z := deref_mut_back a4
    ok (cont (iter1, z, x1))

/-- [pingo::shape::design]: loop 2:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.design_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize))
  (squares1 : zeroize.Zeroizing (Array (Array Std.I128 128#usize) 2#usize))
  (x : zeroize.Zeroizing (Array Std.I32 256#usize)) :
  Result (zeroize.Zeroizing (Array (Array Std.I128 128#usize) 2#usize))
  := do
  loop
    (fun (iter1, squares2, x1) => shape.design_loop1.body rest iter1 squares2
      x1)
    (iter, squares1, x)

/-- [pingo::shape::design]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.design
  (d : params.Derived) (rest : Slice (Array Std.I64 256#usize))
  (scale : Std.I64) :
  Result (core.result.Result ((zeroize.Zeroizing (Array Std.I128 128#usize)) ×
    (zeroize.Zeroizing (Array Std.I128 128#usize))) glaze.key.KeyCheck)
  := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  let outside ←
    shape.design_loop0 { start := 0#usize, «end» := i2 } rest scale 0#i64
  let i3 ← core.hint.black_box outside
  let b ← ct.open core.core.marker.CopyBool (i3 < 0#i64)
  if b
  then ok (core.result.Result.Err glaze.key.KeyCheck.Range)
  else
    let a := Array.repeat 128#usize 0#i128
    let a1 := Array.repeat 2#usize a
    let squares1 ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes))) a1
    let a2 := Array.repeat 256#usize 0#i32
    let x ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a2
    let i4 ← params.L
    let i5 ← params.K
    let i6 ← i4 + i5
    let squares2 ←
      shape.design_loop1 { start := 0#usize, «end» := i6 } rest squares1 x
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        squares2
    let a4 ← Array.index_usize a3 0#usize
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        squares2
    let a6 ← Array.index_usize a5 1#usize
    shape.after_squares d a4 a6 scale

/-- [pingo::shape::whole]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.whole_loop.body
  (a : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize a t
    let out1 ← Array.update out t i
    let i1 ← Array.index_usize a t
    let i2 ← 256#usize - t
    let i3 ← -. i1
    let a1 ← Array.update out1 i2 i3
    ok (cont (iter1, a1))

/-- [pingo::shape::whole]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.whole_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => shape.whole_loop.body a iter1 out1)
    (iter, out)

/-- [pingo::shape::whole]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.whole
  (a : Array Std.I128 128#usize) : Result (Array Std.I128 256#usize) := do
  let out := Array.repeat 256#usize 0#i128
  let i ← Array.index_usize a 0#usize
  let a1 ← Array.update out 0#usize i
  shape.whole_loop { start := 1#usize, «end» := params.KAPPA } a a1

/-- [pingo::shape::{impl core::ops::drop::Drop for pingo::shape::Shape}::drop]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.Shape.Insts.CoreOpsDropDrop.drop
  (self : shape.Shape) : Result shape.Shape := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.rest
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.inverse
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.phi
  ok { self with rest := v, kappa := a, inverse := a1, phi := a2 }

/-- [pingo::shape::UNIT]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.pingo.shape.UNIT : Std.I128 := 479417659432418521236688814732512927#i128

/-- [pingo::shape::shape]: loop body 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.shape_loop0.body
  (g : zeroize.Zeroizing (Array Std.I128 128#usize))
  (values : zeroize.Zeroizing (Array Std.I128 128#usize))
  (iter : core.ops.range.Range Std.Usize)
  (inverse : zeroize.Zeroizing (Array Std.I128 128#usize))
  (phi : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 128#usize)) × (zeroize.Zeroizing (Array Std.I128
    128#usize))) ((zeroize.Zeroizing (Array Std.I128 128#usize)) ×
    (zeroize.Zeroizing (Array Std.I128 128#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inverse, phi))
  | some k =>
    let w ← wide.Wide.of shape.UNIT
    let w1 ← wide.Wide.up w 96#u32
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) values
    let i ← Array.index_usize a k
    let i1 ← lift (IScalar.hcast .U128 i)
    let i2 ← wide.Wide.over w1 i1
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) inverse
    let a2 ← Array.update a1 k i2
    let inverse1 := deref_mut_back a2
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) inverse1
    let i3 ← Array.index_usize a3 k
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) inverse1
    let i4 ← Array.index_usize a4 k
    let w2 ← wide.Wide.product i3 i4
    let square ← wide.Wide.down w2 96#u32
    let i5 ← 1#i128 <<< 96#i32
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) g
    let i6 ← Array.index_usize a5 k
    let w3 ← wide.Wide.product i6 square
    let i7 ← wide.Wide.down w3 120#u32
    let i8 ← i5 - i7
    let w4 ← wide.Wide.of i8
    let w5 ← wide.Wide.up w4 96#u32
    let root ← wide.Wide.root w5
    let w6 ← wide.Wide.of square
    let w7 ← wide.Wide.up w6 96#u32
    let i9 ← 1#i128 <<< 96#i32
    let i10 ← i9 + root
    let i11 ← lift (IScalar.hcast .U128 i10)
    let i12 ← wide.Wide.over w7 i11
    let (a6, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) phi
    let a7 ← Array.update a6 k i12
    let z := deref_mut_back1 a7
    ok (cont (iter1, inverse1, z))

/-- [pingo::shape::shape]: loop 0:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.shape_loop0
  (iter : core.ops.range.Range Std.Usize)
  (g : zeroize.Zeroizing (Array Std.I128 128#usize))
  (values : zeroize.Zeroizing (Array Std.I128 128#usize))
  (inverse : zeroize.Zeroizing (Array Std.I128 128#usize))
  (phi : zeroize.Zeroizing (Array Std.I128 128#usize)) :
  Result ((zeroize.Zeroizing (Array Std.I128 128#usize)) × (zeroize.Zeroizing
    (Array Std.I128 128#usize)))
  := do
  loop
    (fun (iter1, inverse1, phi1) => shape.shape_loop0.body g values iter1
      inverse1 phi1)
    (iter, inverse, phi)

/-- [pingo::shape::shape]: loop body 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop_body]
def _root_.pingo.shape.shape_loop1.body
  (full : zeroize.Zeroizing (Array Std.I128 256#usize))
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) full
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (IScalar.cast .I64 i1)
    let a2 ← Array.update a i i2
    ok (cont (iter1, a2))

/-- [pingo::shape::shape]: loop 1:
    Source: 'glaze/shared/src/shape.rs' -/
@[rust_loop]
def _root_.pingo.shape.shape_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (full : zeroize.Zeroizing (Array Std.I128 256#usize)) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, a1) => shape.shape_loop1.body full iter1 a1)
    (iter, a)

/-- [pingo::shape::shape]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.shape
  (d : params.Derived) (rest : Slice (Array Std.I64 256#usize))
  (scale : Std.I64) :
  Result (core.result.Result shape.Shape glaze.key.KeyCheck)
  := do
  let r ← shape.design d rest scale
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (g, kappa) := val
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) kappa
    let values ← shape.roots a 24#u32
    let a1 := Array.repeat 128#usize 0#i128
    let inverse ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
        (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 := Array.repeat 128#usize 0#i128
    let phi ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
        (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a2
    let (inverse1, phi1) ←
      shape.shape_loop0 { start := 0#usize, «end» := params.KAPPA } g values
        inverse phi
    let v ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI64) rest
    let a3 := Array.repeat 256#usize 0#i64
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) inverse1
    let z ← shape.back a4 wide.Wide.ZERO 127#u32
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let a6 ← shape.whole a5
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) phi1
    let z1 ← shape.back a7 wide.Wide.ZERO 127#u32
    let a8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z1
    let a9 ← shape.whole a8
    let a10 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) kappa
    let a11 ← shape.whole a10
    let full ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a11
    let a12 ←
      shape.shape_loop1 { start := 0#usize, «end» := glaze.ring.N } a3 full
    ok (core.result.Result.Ok
      { rest := v, scale, kappa := a12, inverse := a6, phi := a9 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      shape.Shape (core.convert.FromSame glaze.key.KeyCheck) residual

/-- [pingo::shape::check_squares]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.check_squares
  (d : params.Derived) (squares1 : Array (Array Std.I128 128#usize) 2#usize)
  (scale : Std.I64) :
  Result (core.result.Result Unit glaze.key.KeyCheck)
  := do
  let a ← Array.index_usize squares1 0#usize
  let a1 ← Array.index_usize squares1 1#usize
  let r ← shape.after_squares d a a1 scale
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame glaze.key.KeyCheck) residual

end pingo
