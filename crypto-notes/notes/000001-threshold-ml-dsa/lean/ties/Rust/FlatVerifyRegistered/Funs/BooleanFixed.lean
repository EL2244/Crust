-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::fixed::LOG_WORDS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.LOG_WORDS : Std.Usize := 13#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::LOG_ROW_SLOTS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.LOG_ROW_SLOTS : Std.Usize := 8#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::LOG_INDEX]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.LOG_INDEX : Std.Usize := 13#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::BLOCK_AT]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.BLOCK_AT : Std.Usize := 7168#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::MU_AT]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.MU_AT : Result Std.Usize := do
  let i ← 16#usize * 63#usize
  boolean.fixed.BLOCK_AT + i

/-- [aggregate_flat_verify_registered::boolean::fixed::MU_LOG_WORDS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.MU_LOG_WORDS : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::COMPUTED_MU_AT]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.COMPUTED_MU_AT : Std.Usize := 6496#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::MU_UNIT]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.boolean.fixed.MU_UNIT : Std.Usize := 2#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::MESSAGE_WORDS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.MESSAGE_WORDS : Std.Usize := 27#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::public_lane]:
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.fixed.public_lane (i : Std.Usize) : Result Std.Usize := do
  if i < 9#usize
  then 8#usize + i
  else let i1 ← i - 9#usize
       32#usize + i1

/-- [aggregate_flat_verify_registered::boolean::fixed::PUBLIC_LONG]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.PUBLIC_LONG : Std.Usize := 2#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::UNITS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.boolean.fixed.UNITS : Std.Usize := 10#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::ROUNDS]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.boolean.fixed.ROUNDS : Std.Usize := 24#usize

/-- [aggregate_flat_verify_registered::boolean::fixed::RC]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::RHO]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.RHO : Array Std.Usize 25#usize :=
  Array.make 25#usize [
    0#usize, 1#usize, 62#usize, 28#usize, 27#usize, 36#usize, 44#usize,
    6#usize, 55#usize, 20#usize, 3#usize, 10#usize, 43#usize, 25#usize,
    39#usize, 41#usize, 45#usize, 15#usize, 21#usize, 8#usize, 18#usize,
    2#usize, 61#usize, 56#usize, 14#usize
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::lane_after_pi]:
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.fixed.lane_after_pi (i : Std.Usize) : Result Std.Usize := do
  let i1 ← i / 5#usize
  let i2 ← i % 5#usize
  let i3 ← 2#usize * i2
  let i4 ← i / 5#usize
  let i5 ← 3#usize * i4
  let i6 ← i3 + i5
  let i7 ← i6 % 5#usize
  let i8 ← 5#usize * i7
  i1 + i8

/-- [aggregate_flat_verify_registered::boolean::fixed::R0]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.R0 : Std.U64 := 11390254567257268196#u64

/-- [aggregate_flat_verify_registered::boolean::fixed::ALPHA]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.ALPHA : Std.U64 := 233317187178767958#u64

/-- [aggregate_flat_verify_registered::boolean::fixed::ZK_LOW]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.ZK_LOW : Array Std.U64 5#usize :=
  Array.make 5#usize [
    1#u64, 4649888325312328428#u64, 16820830284098177968#u64,
    1407836604986784320#u64, 11846934360606805784#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::ZK_HIGH]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.ZK_HIGH : Array Std.U64 16#usize :=
  Array.make 16#usize [
    1#u64, 5847396588373319944#u64, 13425015913296524956#u64,
    5077413140227349505#u64, 4649888325312328428#u64, 12799889479207199051#u64,
    2252049032634660513#u64, 17189152832787161484#u64,
    16820830284098177968#u64, 12036809553409445863#u64,
    18406903188315819403#u64, 17504213517858530134#u64,
    1407836604986784320#u64, 6335650657515003508#u64, 17335325476318639547#u64,
    4773741998576303917#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::TWIST]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.TWIST : Result e.E := e.E.times_y 1#u64

/-- [aggregate_flat_verify_registered::boolean::fixed::DELTA]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.DELTA : Array Std.U64 5#usize :=
  Array.make 5#usize [
    909273441170553857#u64, 233317187178767958#u64, 1846737356058583256#u64,
    5847396588373319944#u64, 1#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::WB0]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.WB0 : Array Std.U64 25#usize :=
  Array.make 25#usize [
    909273441170553856#u64, 16741555821419917762#u64, 5847396588373319945#u64,
    1126616643693337175#u64, 16963121286284040084#u64, 6830161092698175411#u64,
    6790170763083508194#u64, 17376557939705090983#u64,
    17192243974380518231#u64, 12601833735761221610#u64,
    18058046770425959973#u64, 5913941418731268054#u64, 5648866907771733079#u64,
    1846231569664260143#u64, 6375164607009276524#u64, 812078751929581416#u64,
    12996676130581003549#u64, 4928454607172117556#u64, 859761677108925434#u64,
    12069561342926171087#u64, 18377308140729795166#u64,
    5233749556243698214#u64, 17349309896291328144#u64, 168865864003299302#u64,
    1266771044389501062#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::WO]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.WO : Array Std.U64 25#usize :=
  Array.make 25#usize [
    1#u64, 233317187178767958#u64, 5847396588373319944#u64,
    909273441170553857#u64, 13425015913296524956#u64, 4649888325312328428#u64,
    17354970081364360712#u64, 12799889479207199051#u64,
    2183722008478336351#u64, 2252049032634660513#u64, 16820830284098177968#u64,
    750878540242363834#u64, 12036809553409445863#u64, 1437925747857497493#u64,
    18406903188315819403#u64, 1407836604986784320#u64, 1378886592305993426#u64,
    6335650657515003508#u64, 1787004072413414696#u64, 17335325476318639547#u64,
    11846934360606805784#u64, 6428460690533886624#u64, 6101785299020132232#u64,
    6584707319778413894#u64, 4988190596416771854#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::STEP]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.STEP : Array Std.U64 6#usize :=
  Array.make 6#usize [
    5313623929546259084#u64, 17410004451884903872#u64, 6840247247740520325#u64,
    18174738647891815068#u64, 6695336625821358735#u64, 909273441170553856#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::WHAT]
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.boolean.fixed.WHAT : Array Std.U64 126#usize :=
  Array.make 126#usize [
    0#u64, 233317187178767958#u64, 5847396588373319944#u64,
    5916261553440163678#u64, 909273441170553857#u64, 1126616643693337175#u64,
    6753221685647269129#u64, 6810757554037128031#u64, 13425015913296524956#u64,
    13363258058013790410#u64, 16963121286284040084#u64,
    16741555821419917762#u64, 13173415632012282525#u64,
    13109335328444067019#u64, 16714968798032636821#u64,
    16486437098630516163#u64, 13413663147086793287#u64,
    13337989939188722705#u64, 16933754119322725199#u64,
    16734302103207496985#u64, 13166419680609547846#u64,
    13079698300183580688#u64, 16689958445912364878#u64,
    16474814470949679384#u64, 29795976497216731#u64, 240155289994828429#u64,
    5859178164118920659#u64, 5941114056868903813#u64, 934417933708345562#u64,
    1138091936817112716#u64, 6760351777467556306#u64, 6840247247740520324#u64,
    5077413140227349505#u64, 4992927275758287447#u64, 1680045447218232585#u64,
    1471640032698489695#u64, 5397840376063860736#u64, 5319898533665736278#u64,
    2003779738599850248#u64, 1797556034875041630#u64, 18174738647891815069#u64,
    18376177690117868747#u64, 12474835414352726933#u64,
    12547991768974339523#u64, 17341048660226299548#u64,
    17553676061639045322#u64, 11637837820279650196#u64,
    11726545947089916354#u64, 18181172200248022598#u64,
    18405252315020079120#u64, 12499283362976839502#u64,
    12559051997470757144#u64, 17351837927878388295#u64,
    17578380677594729489#u64, 11666641484232641359#u64,
    11733236166605761817#u64, 5052831051185709274#u64, 4982014381818922636#u64,
    1673477754444464594#u64, 1442712742353364868#u64, 5368607902574976219#u64,
    5313623929546259085#u64, 1992561661411900883#u64, 1773267034315692933#u64,
    0#u64, 5916261553440163678#u64, 16714968798032636821#u64,
    13109335328444067019#u64, 5368607902574976219#u64, 1773267034315692933#u64,
    12499283362976839502#u64, 18405252315020079120#u64,
    13252504458173575616#u64, 16568903688902243998#u64,
    5772811086190238293#u64, 146346721563401483#u64, 18260824244493577499#u64,
    12642081823077919301#u64, 1917413492442809998#u64, 5226090780027929040#u64,
    18320160670512052118#u64, 12404181768937795784#u64,
    1858076378458151939#u64, 5463990146134235997#u64, 13024244515842943821#u64,
    16619868018654047251#u64, 6001071716487184600#u64, 95383079845545862#u64,
    5319898533665736278#u64, 2003779738599850248#u64, 12547991768974339523#u64,
    18174738647891815069#u64, 240155289994828429#u64, 5859178164118920659#u64,
    16474814470949679384#u64, 13166419680609547846#u64, 0#u64,
    16741555821419917762#u64, 12559051997470757145#u64,
    5052831051185709275#u64, 18376177690117868747#u64, 1680045447218232585#u64,
    5859178164118920658#u64, 13337989939188722704#u64, 1858076378458151938#u64,
    17410004451884903872#u64, 13223555727402814747#u64,
    6905836334795341017#u64, 16630802353119154377#u64, 1052029157740814603#u64,
    5226090780027929040#u64, 11588669701489242130#u64, 0#u64,
    6753221685647269128#u64, 1076454566459121104#u64, 6001071716487184600#u64,
    6840247247740520325#u64, 240155289994828429#u64, 5772811086190238293#u64,
    983304583905675101#u64, 0#u64, 18376177690117868746#u64,
    16878297920709136402#u64, 1530817843572645080#u64, 0#u64,
    1615592980006602324#u64
    ]

/-- [aggregate_flat_verify_registered::boolean::fixed::what]:
    Source: 'aggregate/flat-verify/src/boolean/fixed.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.fixed.what (k : Std.Usize) (h : Std.Usize) : Result Std.U64 := do
  let i ← 128#usize >>> k
  let i1 ← 128#usize - i
  let i2 ← i1 + h
  Array.index_usize boolean.fixed.WHAT i2

end aggregate_flat_verify_registered
