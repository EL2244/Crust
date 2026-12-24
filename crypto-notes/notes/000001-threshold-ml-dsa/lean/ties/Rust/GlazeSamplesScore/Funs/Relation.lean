-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesScore.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::takes]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.takes (n : relation.Numbers) : Result Bool := do
  let scaled : Bool ←
    if 0#i64 < n.m0
    then
      do
      let i ← 1#i64 <<< 7#i32
      if n.m0 < i
      then
        if 0#i64 <= n.m1
        then let i1 ← 1#i64 <<< 11#i32
             ok (n.m1 < i1)
        else ok false
      else ok false
    else ok false
  let keyed : Bool ←
    if 0#i64 < n.b
    then
      if n.b <= 45200#i64
      then if n.tau = 49#i64
           then ok true
           else ok (n.tau = 60#i64)
      else ok false
    else ok false
  if scaled
  then
    if keyed
    then
      let i ← 1#i64 <<< 40#i32
      let i1 ← -. i
      if i1 < n.constant
      then
        let i2 ← 1#i64 <<< 40#i32
        if n.constant < i2
        then
          let i3 ← 1#i64 <<< 28#i32
          if i3 <= n.slack
          then let i4 ← 1#i64 <<< 32#i32
               ok (n.slack < i4)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

end glaze_lasting_samples
