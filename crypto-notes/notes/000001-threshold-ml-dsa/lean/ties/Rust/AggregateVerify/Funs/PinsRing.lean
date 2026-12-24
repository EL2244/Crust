-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.PinsPin
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::pins::ring::RING]
    Source: 'aggregate/verify/src/pins/ring.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.pins.ring.RING : Array pins.SystemPin 12#usize :=
  Array.make 12#usize [
    {
      «class» := 17#u8,
      pin :=
        {
          version := 119#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 4785074621384823#u64,
          key :=
            (Array.make 7#usize [
              12525708949314750158#u64, 17406654568468826617#u64,
              17265515975602152026#u64, 15762853099330619106#u64,
              11066246139637808153#u64, 10364019799418823923#u64,
              3155757981663368727#u64
              ]),
          nv := 44#u32,
          max_words := 7333#u32,
          files := 12#usize,
          value :=
            (Array.make 4#usize [
              17284852629723970953#u64, 8923771718967513508#u64,
              9170910969831616522#u64, 15531687403437515899#u64
              ])
        }
    },
    {
      «class» := 19#u8,
      pin :=
        {
          version := 119#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 5348024574806135#u64,
          key :=
            (Array.make 7#usize [
              288227318906584320#u64, 3584831298569564648#u64,
              16255536584515558928#u64, 4551833625296482850#u64,
              15359878023137691780#u64, 6662622163810588701#u64,
              3546963359859086781#u64
              ]),
          nv := 44#u32,
          max_words := 8267#u32,
          files := 13#usize,
          value :=
            (Array.make 4#usize [
              16524356893365369032#u64, 5998993399045896917#u64,
              17849093113825958365#u64, 6662127194182604559#u64
              ])
        }
    },
    {
      «class» := 21#u8,
      pin :=
        {
          version := 119#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 5910974528227447#u64,
          key :=
            (Array.make 7#usize [
              12114250423393746840#u64, 1423463718347898431#u64,
              15887021812515178463#u64, 12798722901741083660#u64,
              18174023513226069138#u64, 11189032784972233528#u64,
              13597388880953836012#u64
              ]),
          nv := 49#u32,
          max_words := 9034#u32,
          files := 14#usize,
          value :=
            (Array.make 4#usize [
              17586218037481689594#u64, 11705600271977973877#u64,
              17442120122795841481#u64, 3971560120661417841#u64
              ])
        }
    },
    {
      «class» := 23#u8,
      pin :=
        {
          version := 119#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 6473924481648759#u64,
          key :=
            (Array.make 7#usize [
              10376596359372303248#u64, 6813839909988769180#u64,
              2207798142971677019#u64, 18248348785740536973#u64,
              12637692193232870155#u64, 2737430236500825376#u64,
              881237453838862338#u64
              ]),
          nv := 49#u32,
          max_words := 9768#u32,
          files := 15#usize,
          value :=
            (Array.make 4#usize [
              12853839640810651786#u64, 13581830250949009187#u64,
              11211367311298173236#u64, 16786141122370456304#u64
              ])
        }
    },
    {
      «class» := 113#u8,
      pin :=
        {
          version := 119#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 31806672385739383#u64,
          key :=
            (Array.make 7#usize [
              10957878830292298499#u64, 3623914671994741964#u64,
              6249873757221140343#u64, 4244772149177796207#u64,
              4610796591523264978#u64, 13545169180102941830#u64,
              8003246952157666152#u64
              ]),
          nv := 45#u32,
          max_words := 7463#u32,
          files := 16#usize,
          value :=
            (Array.make 4#usize [
              7522470196833409186#u64, 17295475217795601853#u64,
              4107371189584034419#u64, 16702955483980068047#u64
              ])
        }
    },
    {
      «class» := 115#u8,
      pin :=
        {
          version := 119#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 32369622339160695#u64,
          key :=
            (Array.make 7#usize [
              9065646590493628151#u64, 2915638545101709019#u64,
              10756912850080080859#u64, 2794983879031740710#u64,
              13818303646657998263#u64, 17250869022209651586#u64,
              11687109233869702455#u64
              ]),
          nv := 45#u32,
          max_words := 8451#u32,
          files := 17#usize,
          value :=
            (Array.make 4#usize [
              178522458019677987#u64, 11466157529488137493#u64,
              16490022841492837725#u64, 2514777674563745371#u64
              ])
        }
    },
    {
      «class» := 117#u8,
      pin :=
        {
          version := 119#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 32932572292582007#u64,
          key :=
            (Array.make 7#usize [
              13342514919343759282#u64, 9388109255452326297#u64,
              8577002497397365395#u64, 17699961127538940409#u64,
              8048530394870888951#u64, 16049820878833943507#u64,
              17726806792848513909#u64
              ]),
          nv := 49#u32,
          max_words := 9316#u32,
          files := 18#usize,
          value :=
            (Array.make 4#usize [
              3513679824856103735#u64, 8063591223841917885#u64,
              12719450614745263670#u64, 10458689365466045757#u64
              ])
        }
    },
    {
      «class» := 119#u8,
      pin :=
        {
          version := 119#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 33495522246003319#u64,
          key :=
            (Array.make 7#usize [
              7754017467165101546#u64, 11644766055327508892#u64,
              4864804102991728991#u64, 9391749580346484834#u64,
              3245854903721226391#u64, 2684245775584901672#u64,
              15559004871077640918#u64
              ]),
          nv := 49#u32,
          max_words := 10092#u32,
          files := 19#usize,
          value :=
            (Array.make 4#usize [
              16664987296930407795#u64, 10504267163878030891#u64,
              13872133711344909944#u64, 13691430971109343464#u64
              ])
        }
    },
    {
      «class» := 25#u8,
      pin :=
        {
          version := 119#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 7036874435333751#u64,
          key :=
            (Array.make 7#usize [
              13929144314358532713#u64, 15349108220545625576#u64,
              14582933285144851010#u64, 959949073366954748#u64,
              605874817319825500#u64, 4874649866703644006#u64,
              11182336438844073602#u64
              ]),
          nv := 46#u32,
          max_words := 7727#u32,
          files := 20#usize,
          value :=
            (Array.make 4#usize [
              7409453373130397682#u64, 6858825036539530013#u64,
              10868634731487512395#u64, 5491564178907151721#u64
              ])
        }
    },
    {
      «class» := 27#u8,
      pin :=
        {
          version := 119#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 7599824388755063#u64,
          key :=
            (Array.make 7#usize [
              6433627795659488986#u64, 7542830607600507317#u64,
              2982351170602048170#u64, 11030872453848468490#u64,
              10424267774259906116#u64, 16168126723148562579#u64,
              1725175991304394139#u64
              ]),
          nv := 46#u32,
          max_words := 8315#u32,
          files := 21#usize,
          value :=
            (Array.make 4#usize [
              14056627235713963195#u64, 5673668940856667225#u64,
              16084870509536104313#u64, 9105914673997449120#u64
              ])
        }
    },
    {
      «class» := 121#u8,
      pin :=
        {
          version := 119#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 34058472199556727#u64,
          key :=
            (Array.make 7#usize [
              2688827697312795282#u64, 13470850502124795976#u64,
              5061142271353537119#u64, 17878098275274863664#u64,
              10037380568408723759#u64, 198146230903443054#u64,
              13103077308049108750#u64
              ]),
          nv := 49#u32,
          max_words := 9414#u32,
          files := 22#usize,
          value :=
            (Array.make 4#usize [
              5143418311475984977#u64, 1621624136185779795#u64,
              15129320752614103508#u64, 4869033222981462890#u64
              ])
        }
    },
    {
      «class» := 123#u8,
      pin :=
        {
          version := 119#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 34621422152978039#u64,
          key :=
            (Array.make 7#usize [
              11493135235325579850#u64, 11206524630877948156#u64,
              13921840551349218148#u64, 1962107469479368907#u64,
              15095917997621845671#u64, 16995192701632037533#u64,
              16995001156625176131#u64
              ]),
          nv := 49#u32,
          max_words := 10250#u32,
          files := 23#usize,
          value :=
            (Array.make 4#usize [
              13963754759033183308#u64, 2539800005411953549#u64,
              8683841660899538500#u64, 10238543872452044547#u64
              ])
        }
    }
    ]

end aggregate_verify
