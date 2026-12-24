import Sylvanite.Spec.Math.Numbers.Rows
import Sylvanite.Spec.Math.Protocol.Theorems
/-! The table of bounds in params/bounds.md. Written by tools/gen/table.py; do not edit. -/
open ENNReal
namespace Sylvanite.Numbers
open Suites Nizk Privacy Math.Projection
set_option maxRecDepth 8000

def shown_P192T : Shown where
  prj := 202
  clDeg := 2234
  clSum := 2159
  clQry := 2021
  epsCl := 2020
  pkDeg := 2183
  pkBatch := 2169
  pkQry := 2021
  epsPk := 2020
  rank := 2134
  smooth := 1003
  d0 := 1005
  d1 := 1001
  smp := 1007
  entCl := 3006
  entPk := 6695
  leanAtt := 97
  leanSes := 97
  pmax := none
  ratio := 937
  loss := 300
  order := 112

def inputs_P192T : Inputs := ⟨56, 235⟩

def shown_V192 : Shown where
  prj := 202
  clDeg := 2034
  clSum := 2389
  clQry := 2023
  epsCl := 2020
  pkDeg := 2233
  pkBatch := 2399
  pkQry := 2040
  epsPk := 2020
  rank := 2364
  smooth := 1002
  d0 := 1015
  d1 := 1001
  smp := 987
  entCl := 5423
  entPk := 21023
  leanAtt := 96
  leanSes := 96
  pmax := some 390
  ratio := 982
  loss := 49
  order := 674

def inputs_V192 : Inputs := ⟨85, 433⟩

def shown_V192T : Shown where
  prj := 202
  clDeg := 2032
  clSum := 2389
  clQry := 2023
  epsCl := 2020
  pkDeg := 2233
  pkBatch := 2399
  pkQry := 2040
  epsPk := 2020
  rank := 2361
  smooth := 1003
  d0 := 1012
  d1 := 1001
  smp := 979
  entCl := 6095
  entPk := 39551
  leanAtt := 95
  leanSes := 95
  pmax := some 390
  ratio := 971
  loss := 69
  order := 477

def inputs_V192T : Inputs := ⟨103, 433⟩

def shown_B192 : Shown where
  prj := 202
  clDeg := 2062
  clSum := 2389
  clQry := 2022
  epsCl := 2020
  pkDeg := 2233
  pkBatch := 2399
  pkQry := 2040
  epsPk := 2020
  rank := 2359
  smooth := 1003
  d0 := 1015
  d1 := 1001
  smp := 961
  entCl := 12959
  entPk := 36671
  leanAtt := 94
  leanSes := 94
  pmax := some 422
  ratio := 985
  loss := 49
  order := 673

def inputs_B192 : Inputs := ⟨147, 433⟩

end Sylvanite.Numbers
