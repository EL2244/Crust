import Model.TK.Rid
namespace E2E.TK
set_option linter.unusedSectionVars false
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G
variable {K : Kem1} [Tb K] {U : Setup} {s t : RWorld K}
theorem same_draw {b : ISt K} (j : J U s b) (w : W U s) {rid i h h' P Q} (a : Holds s rid i h P) (c : Holds s rid i h' Q) :
    Q.p = P.p ∧ Q.nonce = P.nonce := by
  have mP := List.mem_of_getElem? a.1; have mQ := List.mem_of_getElem? c.1
  obtain ⟨ns, t1, n1⟩ := j.2 P mP rid a.2.2.1
  obtain ⟨ns', t2, n2⟩ := j.2 Q mQ rid c.2.2.1
  have e := j.1.pinj _ _ _ t2 t1
  injection e with e1 _ e3
  have ei : Q.i = P.i := c.2.2.2.trans a.2.2.2.symm
  refine ⟨by rw [(w.proc Q mQ).2.1, (w.proc P mP).2.1, e1, ei], ?_⟩
  rw [e1] at e3
  rw [← n1, ← n2, ei]
  exact List.map_inj_left.1 e3 _ (w.proc P mP).2.2

theorem own_eq {b : ISt K} (h : Inv b) {P Q : RProc K} {per seed per' seed'} (a : Own b P per seed) (c : Own b Q per' seed')
    (n : P.nonce = Q.nonce) : drawOf P per seed = drawOf Q per' seed' := by
  obtain ⟨e, x⟩ := a; obtain ⟨e', y⟩ := c
  have z := h.inj _ _ _ _ _ _ _ x (n ▸ y)
  injection z with z1 z2
  injection z1 with z1
  injection z2 with y1 y2 y3 y4
  unfold drawOf; rw [y2, z1, y1, y3, y4]

end E2E.TK
