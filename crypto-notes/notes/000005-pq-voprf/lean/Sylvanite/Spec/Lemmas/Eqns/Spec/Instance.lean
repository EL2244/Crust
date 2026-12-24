import Sylvanite.Spec.Instance
/-! Facts that Lean derives from definitions, made once. Comparator needs one home for each. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem made4 : type_of% @_root_.Sylvanite.readCoins.eq_1 := @_root_.Sylvanite.readCoins.eq_1
