import MoulinProg.SJudgeA4
/-! The tests on a reply in a run before its outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem judge_run {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (p : Plan) (y : Got) (pub sec res to th nm fl inp ix pl : Vec)
    (hp : Pub eng W U P pub sec) (hl : Live U P pub sec) (hk : Keyed U P rid pub sec) {J : Join} (h : Running eng U o P rid J pub sec)
    (ha : Awaits U P 2 p pl nm fl (hdOf pub)) (hy : Located p y inp ix) (ht : th.toList = bytesOf P.th) (hr : res.size = 4 ∧ to.size = 4) :
    j_judge.Does O [2] [pub, sec, hdOf pub, ktOf pub, res, to, ksOf sec, th, nm, fl, inp, ix, pl] fun v out =>
      Outcome W U o P rid 2 (reply o U P y.1 y.2.1 y.2.2) v pub sec (out 0) (out 1) (out 2) (out 3) (out 4) (out 5) :=
  judge_core O T W U P rid p y pub sec _ _ res to _ th nm fl inp ix pl rfl rfl rfl hp hl hk h ha hy ht hr
end Threshold.JPf
