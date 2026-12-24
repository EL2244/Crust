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

/-- [aggregate_verify::pins::two_layer::TWO_LAYER]
    Source: 'aggregate/verify/src/pins/two_layer.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.pins.two_layer.TWO_LAYER : Array pins.SystemPin 12#usize :=
  Array.make 12#usize [
    {
      «class» := 16#u8,
      pin :=
        {
          version := 125#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 4503599644674173#u64,
          key :=
            (Array.make 7#usize [
              16218241070798361193#u64, 16319242497972816014#u64,
              663275291142856237#u64, 9477414910908135548#u64,
              11440342132028710269#u64, 16471488964300259422#u64,
              18441334063187323966#u64
              ]),
          nv := 45#u32,
          max_words := 7379#u32,
          files := 0#usize,
          value :=
            (Array.make 4#usize [
              11800708716963334682#u64, 9274674251897826199#u64,
              7977320243760335687#u64, 4843062792495582546#u64
              ])
        }
    },
    {
      «class» := 18#u8,
      pin :=
        {
          version := 125#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 5066549598095485#u64,
          key :=
            (Array.make 7#usize [
              9196719271392706108#u64, 5685629484654533779#u64,
              14557316189352463392#u64, 811115715801262668#u64,
              8611651015281373604#u64, 478831201233702905#u64,
              7569584089811792437#u64
              ]),
          nv := 45#u32,
          max_words := 8331#u32,
          files := 1#usize,
          value :=
            (Array.make 4#usize [
              18065139226737744603#u64, 4118472078947699519#u64,
              3383121873083728066#u64, 2463851845543965954#u64
              ])
        }
    },
    {
      «class» := 20#u8,
      pin :=
        {
          version := 125#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 5629499551516797#u64,
          key :=
            (Array.make 7#usize [
              659334730541110958#u64, 3741333672005283943#u64,
              3465092129778805797#u64, 5105068194767160157#u64,
              9433302505375029585#u64, 11367759800070858999#u64,
              5969585743381372711#u64
              ]),
          nv := 49#u32,
          max_words := 9118#u32,
          files := 2#usize,
          value :=
            (Array.make 4#usize [
              6653642141407464836#u64, 15426747847047006850#u64,
              9726166835181476514#u64, 8902089713418683429#u64
              ])
        }
    },
    {
      «class» := 22#u8,
      pin :=
        {
          version := 125#u8,
          lc := 8#u8,
          ln := 8#u8,
          system := pins.pin.Which.Outer,
          label := 6192449504938109#u64,
          key :=
            (Array.make 7#usize [
              17538366796093805976#u64, 11765237972379255673#u64,
              10596618731128581029#u64, 11009015114787114829#u64,
              17137727184389588773#u64, 13983843496441226534#u64,
              11589628842890161164#u64
              ]),
          nv := 49#u32,
          max_words := 9860#u32,
          files := 3#usize,
          value :=
            (Array.make 4#usize [
              2796613210062179188#u64, 12824049387256559998#u64,
              736349980003458369#u64, 15880634410503702194#u64
              ])
        }
    },
    {
      «class» := 24#u8,
      pin :=
        {
          version := 125#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 6755399458491005#u64,
          key :=
            (Array.make 7#usize [
              4296898379839378355#u64, 5215642093544562236#u64,
              5539484924154315637#u64, 17342535725863520567#u64,
              11737581595492242368#u64, 17639326601768860195#u64,
              9626283711344813650#u64
              ]),
          nv := 45#u32,
          max_words := 7505#u32,
          files := 4#usize,
          value :=
            (Array.make 4#usize [
              16540891536523685104#u64, 2567412838894641014#u64,
              8628605285846398150#u64, 305006201450788739#u64
              ])
        }
    },
    {
      «class» := 26#u8,
      pin :=
        {
          version := 125#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 7318349411912317#u64,
          key :=
            (Array.make 7#usize [
              8699978097010379258#u64, 13622342904571580973#u64,
              3105010558206574084#u64, 4331106457918797974#u64,
              18009200635694312549#u64, 16575944732519338747#u64,
              12415512861219614932#u64
              ]),
          nv := 45#u32,
          max_words := 8511#u32,
          files := 5#usize,
          value :=
            (Array.make 4#usize [
              8649805700494360674#u64, 9191958864085924732#u64,
              8478267768458364171#u64, 7979725055018547712#u64
              ])
        }
    },
    {
      «class» := 28#u8,
      pin :=
        {
          version := 125#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 7881299365333629#u64,
          key :=
            (Array.make 7#usize [
              3729962498586975920#u64, 5774456128614575618#u64,
              5958551623203916844#u64, 893709262218836702#u64,
              6600266867172371892#u64, 1645336987529511681#u64,
              7335924856216361034#u64
              ]),
          nv := 49#u32,
          max_words := 9368#u32,
          files := 6#usize,
          value :=
            (Array.make 4#usize [
              15758298514342352241#u64, 7012209784363013639#u64,
              10599038426817150823#u64, 10577152871377514512#u64
              ])
        }
    },
    {
      «class» := 30#u8,
      pin :=
        {
          version := 125#u8,
          lc := 10#u8,
          ln := 10#u8,
          system := pins.pin.Which.Outer,
          label := 8444249318754941#u64,
          key :=
            (Array.make 7#usize [
              15224868630978238451#u64, 3852382272762043872#u64,
              14722356788525228680#u64, 10996063669115940008#u64,
              5045691987700699310#u64, 10709538501282183155#u64,
              17330315291311164862#u64
              ]),
          nv := 49#u32,
          max_words := 10152#u32,
          files := 7#usize,
          value :=
            (Array.make 4#usize [
              18146421639657857473#u64, 287123469915366761#u64,
              2374394907498662797#u64, 8097307432917226682#u64
              ])
        }
    },
    {
      «class» := 48#u8,
      pin :=
        {
          version := 125#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 13510798899678845#u64,
          key :=
            (Array.make 7#usize [
              17678838775821802925#u64, 11578819412748590409#u64,
              3295510694397194906#u64, 14257066245705672906#u64,
              6265993932159416258#u64, 12905141037421253803#u64,
              6933128458650348244#u64
              ]),
          nv := 46#u32,
          max_words := 7771#u32,
          files := 8#usize,
          value :=
            (Array.make 4#usize [
              15504417977480747528#u64, 6199937344078686636#u64,
              10831059459636198014#u64, 1473200458615001427#u64
              ])
        }
    },
    {
      «class» := 50#u8,
      pin :=
        {
          version := 125#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 14073748853100157#u64,
          key :=
            (Array.make 7#usize [
              7096741732019624165#u64, 5596071355216803217#u64,
              15477412414485386504#u64, 4454026410657622387#u64,
              1602119426330138792#u64, 13334773998346302448#u64,
              12431284000354159213#u64
              ]),
          nv := 46#u32,
          max_words := 8369#u32,
          files := 9#usize,
          value :=
            (Array.make 4#usize [
              1971192762875318481#u64, 12740210037999827451#u64,
              16596911440222049712#u64, 6953935813085992441#u64
              ])
        }
    },
    {
      «class» := 52#u8,
      pin :=
        {
          version := 125#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 14636698806521469#u64,
          key :=
            (Array.make 7#usize [
              16340694210083003931#u64, 17488297450393855219#u64,
              11885412370048772950#u64, 10723567070954916393#u64,
              4998282961371619922#u64, 8672072252026278071#u64,
              9724828522131348493#u64
              ]),
          nv := 49#u32,
          max_words := 9492#u32,
          files := 10#usize,
          value :=
            (Array.make 4#usize [
              18032640536928012199#u64, 6259023970791610008#u64,
              10142325886615754435#u64, 1707832959332813591#u64
              ])
        }
    },
    {
      «class» := 54#u8,
      pin :=
        {
          version := 125#u8,
          lc := 14#u8,
          ln := 12#u8,
          system := pins.pin.Which.Outer,
          label := 15199648759942781#u64,
          key :=
            (Array.make 7#usize [
              18284575164858199419#u64, 16190520414401563812#u64,
              7653506344540429264#u64, 15937619350084664345#u64,
              17059093851929989529#u64, 11620386404073590288#u64,
              16845023977174911279#u64
              ]),
          nv := 49#u32,
          max_words := 10340#u32,
          files := 11#usize,
          value :=
            (Array.make 4#usize [
              16014502932458983147#u64, 18413489820030133029#u64,
              5018246360375668274#u64, 14532138051242128448#u64
              ])
        }
    }
    ]

end aggregate_verify
