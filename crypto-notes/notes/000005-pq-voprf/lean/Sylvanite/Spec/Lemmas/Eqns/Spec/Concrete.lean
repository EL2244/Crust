import Sylvanite.Spec.Concrete
/-! Facts that Lean derives from definitions, made once. Comparator needs one home for each. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem made4 : type_of% @_root_.Sylvanite.Consts.elt.eq_1 := @_root_.Sylvanite.Consts.elt.eq_1
private theorem made5 : type_of% @_root_.Sylvanite.Consts.frac.eq_1 := @_root_.Sylvanite.Consts.frac.eq_1
private theorem made6 : type_of% @_root_.Sylvanite.Consts.gaussV.eq_1 := @_root_.Sylvanite.Consts.gaussV.eq_1
