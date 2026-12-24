-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::tables::weights]:
    Source: 'glaze/keygen/src/tables.rs' -/
def _root_.glaze_keygen.tables.weights
  (t : Std.Usize) (n : Std.Usize) (size : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.I32))
  := do
  match t.val with
  | 5 =>
    match n.val with
    | 7 =>
      match size.val with
      | 5 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 3#usize [ 207922318#i32, 250002440#i32, 62496381#i32 ]
            : Array Std.I32 3#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 6 =>
    match n.val with
    | 9 =>
      match size.val with
      | 6 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 6#usize [
               75005745#i32, 158985089#i32, 50352327#i32, 75292054#i32,
               5444654#i32, 9994898#i32
               ] : Array Std.I32 6#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 7 =>
    match n.val with
    | 10 =>
      match size.val with
      | 7 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 6#usize [
               145659411#i32, 128936683#i32, 32236800#i32, 84212100#i32,
               5242346#i32, 6849321#i32
               ] : Array Std.I32 6#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 8 =>
    match n.val with
    | 12 =>
      match size.val with
      | 8 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 10#usize [
               70047954#i32, 93450661#i32, 27729439#i32, 27192111#i32,
               2170083#i32, 3338856#i32, 60564134#i32, 2243477#i32, 698263#i32,
               2801661#i32
               ] : Array Std.I32 10#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 9 =>
    match n.val with
    | 13 =>
      match size.val with
      | 9 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 10#usize [
               111796789#i32, 79135119#i32, 19784244#i32, 31360952#i32,
               2234835#i32, 2721671#i32, 58175130#i32, 1959837#i32, 504157#i32,
               1573592#i32
               ] : Array Std.I32 10#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 11 =>
    match n.val with
    | 15 =>
      match size.val with
      | 11 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 10#usize [
               150507807#i32, 66738862#i32, 12740103#i32, 34534023#i32,
               2039428#i32, 1723617#i32, 56417775#i32, 1590306#i32, 314647#i32,
               645856#i32
               ] : Array Std.I32 10#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 13 =>
    match n.val with
    | 19 =>
      match size.val with
      | 13 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 21#usize [
               76083968#i32, 38850446#i32, 9712326#i32, 7959045#i32,
               641200#i32, 729532#i32, 8623048#i32, 391903#i32, 108921#i32,
               293912#i32, 10297636#i32, 279666#i32, 39809#i32, 23357#i32,
               114135#i32, 26565019#i32, 400905#i32, 33714#i32, 8913#i32,
               9651#i32, 73036#i32
               ] : Array Std.I32 21#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 14 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 21#usize [
               70649398#i32, 36075414#i32, 11099883#i32, 7390542#i32,
               1118103#i32, 664804#i32, 8007116#i32, 951849#i32, 141567#i32,
               233278#i32, 9562090#i32, 975259#i32, 71230#i32, 25214#i32,
               80046#i32, 24667518#i32, 2241135#i32, 83762#i32, 13591#i32,
               8750#i32, 45182#i32
               ] : Array Std.I32 21#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 16 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 18#usize [
               61818224#i32, 31565987#i32, 12626209#i32, 6466724#i32,
               1710125#i32, 735966#i32, 7006227#i32, 1655983#i32, 364979#i32,
               194569#i32, 1855148#i32, 337290#i32, 59618#i32, 49494#i32,
               745587#i32, 88632#i32, 13182#i32, 21722#i32
               ] : Array Std.I32 18#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 19 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 6#usize [
               52057451#i32, 13290812#i32, 955664#i32, 294141#i32, 77884#i32,
               31302#i32
               ] : Array Std.I32 6#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 14 =>
    match n.val with
    | 20 =>
      match size.val with
      | 14 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 21#usize [
               89474167#i32, 35645963#i32, 8073775#i32, 8704174#i32,
               654664#i32, 654758#i32, 8338078#i32, 355638#i32, 89838#i32,
               210693#i32, 10387729#i32, 263921#i32, 34986#i32, 17982#i32,
               76626#i32, 26453733#i32, 371953#i32, 29268#i32, 7037#i32,
               6477#i32, 43009#i32
               ] : Array Std.I32 21#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | 17 =>
    match n.val with
    | 25 =>
      match size.val with
      | 17 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 36#usize [
               57561244#i32, 23108990#i32, 5777482#i32, 3018547#i32,
               257603#i32, 283487#i32, 2495066#i32, 128397#i32, 36941#i32,
               93096#i32, 1648337#i32, 56102#i32, 8913#i32, 5209#i32,
               23026#i32, 2218324#i32, 50210#i32, 5220#i32, 1501#i32, 1544#i32,
               10235#i32, 4362687#i32, 63219#i32, 4417#i32, 792#i32, 368#i32,
               603#i32, 5475#i32, 15332025#i32, 128861#i32, 5843#i32, 697#i32,
               189#i32, 136#i32, 325#i32, 3847#i32
               ] : Array Std.I32 36#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 18 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 36#usize [
               54363397#i32, 21825157#i32, 6419372#i32, 2850850#i32,
               396678#i32, 264861#i32, 2356452#i32, 252745#i32, 45051#i32,
               78565#i32, 1556763#i32, 141443#i32, 13661#i32, 5537#i32,
               17787#i32, 2095083#i32, 167872#i32, 9929#i32, 2037#i32,
               1449#i32, 7252#i32, 4120316#i32, 298566#i32, 10705#i32,
               1352#i32, 442#i32, 504#i32, 3547#i32, 14480246#i32, 966322#i32,
               19187#i32, 1516#i32, 291#i32, 143#i32, 244#i32, 2264#i32
               ] : Array Std.I32 36#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 19 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 35#usize [
               51502165#i32, 20676464#i32, 6892341#i32, 2700805#i32,
               504967#i32, 264797#i32, 2232428#i32, 350164#i32, 64542#i32,
               69138#i32, 1474828#i32, 208489#i32, 26393#i32, 6528#i32,
               14272#i32, 1984816#i32, 260469#i32, 26032#i32, 3176#i32,
               1496#i32, 5343#i32, 3903457#i32, 483997#i32, 40443#i32,
               2758#i32, 610#i32, 461#i32, 2400#i32, 1626722#i32, 117876#i32,
               4227#i32, 534#i32, 174#i32, 199#i32, 1400#i32
               ] : Array Std.I32 35#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 21 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 30#usize [
               46597197#i32, 18707277#i32, 7483063#i32, 2443586#i32,
               655546#i32, 292350#i32, 2019816#i32, 487115#i32, 117682#i32,
               65452#i32, 1334368#i32, 303206#i32, 61993#i32, 13616#i32,
               10899#i32, 391674#i32, 73069#i32, 12100#i32, 2567#i32, 3357#i32,
               131024#i32, 18522#i32, 2345#i32, 580#i32, 1268#i32, 54603#i32,
               4961#i32, 479#i32, 194#i32, 624#i32
               ] : Array Std.I32 30#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | 25 =>
        let y ←
          lift (Std.Array.to_slice
            (Array.make 8#usize [
               39141646#i32, 7857163#i32, 373288#i32, 95698#i32, 16692#i32,
               4900#i32, 1639#i32, 683#i32
               ] : Array Std.I32 8#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)
      | _ => ok none
    | _ => ok none
  | _ => ok none

/-- [glaze_keygen::tables::variances]:
    Source: 'glaze/keygen/src/tables.rs' -/
def _root_.glaze_keygen.tables.variances
  (t : Std.Usize) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U64))
  := do
  match t.val with
  | 5 =>
    match n.val with
    | 7 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 3#usize [ 11530#u64, 6393#u64, 3703#u64 ] : Array Std.U64
          3#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 6 =>
    match n.val with
    | 9 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 4#usize [ 38700#u64, 11950#u64, 21370#u64, 4836#u64 ] :
          Array Std.U64 4#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 7 =>
    match n.val with
    | 10 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 4#usize [ 20090#u64, 15130#u64, 19520#u64, 5026#u64 ] :
          Array Std.U64 4#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 8 =>
    match n.val with
    | 12 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 5#usize [
             48300#u64, 23830#u64, 69040#u64, 27440#u64, 6701#u64
             ] : Array Std.U64 5#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 9 =>
    match n.val with
    | 13 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 5#usize [
             30420#u64, 28650#u64, 60750#u64, 28860#u64, 6746#u64
             ] : Array Std.U64 5#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 11 =>
    match n.val with
    | 15 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 5#usize [
             22730#u64, 34700#u64, 56030#u64, 30060#u64, 6828#u64
             ] : Array Std.U64 5#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 13 =>
    match n.val with
    | 19 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 7#usize [
             56250#u64, 73440#u64, 300400#u64, 244000#u64, 184300#u64,
             65510#u64, 10170#u64
             ] : Array Std.U64 7#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 14 =>
    match n.val with
    | 20 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 7#usize [
             47940#u64, 80720#u64, 276500#u64, 253500#u64, 183300#u64,
             65950#u64, 10210#u64
             ] : Array Std.U64 7#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | 17 =>
    match n.val with
    | 25 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 9#usize [
             87200#u64, 144800#u64, 927600#u64, 986800#u64, 1347000#u64,
             917800#u64, 433200#u64, 115500#u64, 13630#u64
             ] : Array Std.U64 9#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some ret)
    | _ => ok none
  | _ => ok none

end glaze_keygen
