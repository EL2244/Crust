import Sylvanite.Spec.Bridge
/-! Facts that Lean derives from definitions, made once. Comparator needs one home for each. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem made4 : type_of% @_root_.Sylvanite.Bridge.readList.congr_simp := @_root_.Sylvanite.Bridge.readList.congr_simp
private theorem made5 : type_of% @_root_.Sylvanite.Bridge.readList.eq_2 := @_root_.Sylvanite.Bridge.readList.eq_2
