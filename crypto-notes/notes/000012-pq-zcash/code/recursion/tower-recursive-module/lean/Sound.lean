import Module
/-! What `rec8` gives for null, sgx and sgt. -/
namespace Module
open CompiledCircuits CompiledCircuits.Cfg LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.BackendDecider List Tools FrameRows
variable {c : CompiledCircuits.Cfg} {b : Nat → ByteArray} {d : AdFrames} {a : Nat → Tools.Adv} {I : Inst} {sg : W4 → W4 → Bool}
variable (c b d a) in
/-- an assignment of null, sgx or sgt, as the theorems on these circuits read it -/
def gl (i : Nat) (w : Asg) : Gl := ⟨(⟨b i, capSlot b i, fr c eight i, (d.f i).1, (d.f i).2, fun _ => [], false⟩, w), i - 1, os c i, [], ((a i).get "glue").1, ((a i).get "glue").2⟩
attribute [local irreducible] Rel.checkD Rel.checkCL FrameRows.check WideChildrenModel.check tau ka dk
/-- the test gives the checks in `Gl.Good` -/
theorem good8 {i w} (m : i ∈ [1, 2, 3]) (t : one8 c b d a i = true) (e : I.cv = c.cv) (s : (gl c b d a i w).x.Sat Leaf.RealLg)
    (g : ∀ j ∈ os c i, sg ((gl c b d a i w).v.w j) ((gl c b d a i w).v.w (j + 2))) : (gl c b d a i w).Good Leaf.RealLg I c.d 1 sg 139 (encW (of4 ka)) := by
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp only [one8, glueOk, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, append_assoc] at t <;>
    exact ⟨s, t.1.2, rfl, rfl, e ▸ t.2.1.1.1, rfl, ⟨_, t.2.1.1.2⟩, g⟩
/-- and those that `sgt_app` adds -/
theorem sgt8 (t : one8 c b d a 3 = true) : let p := (a 3).get "file"
    ((sR c.P box).moved d.j true).checkD c.cv (b 3) (capSlot b 3) [] p.1 p.2 = true ∧ pc p = (pc (d.f 3)).take 4 ++ ((pc ((a 3).get "glue")).drop 4).take 8 := by
  simp only [one8, glueOk, Nat.reduceLT, ite_true, Bool.and_eq_true, decide_eq_true_eq, decide_false, Bool.false_or] at t
  exact t.2.2
/-- sgt over assignments of null and sgx: the conclusion of `sgt_app`. That sg holds of the rows' pairs is still assumed; `row_met` gives it up to a collision. -/
theorem sgt_sound {k key Hs w} {l : List (Nat × Asg)} (hd : c.d < 64) (t : rec8 c k b d a key = true) (e : I.cv = c.cv) (m : ∀ x ∈ l, x.1 ∈ [1, 2])
    (s : ∀ x ∈ (3, w) :: l, (gl c b d a x.1 x.2).x.Sat Leaf.RealLg ∧ ∀ j ∈ os c x.1, sg ((gl c b d a x.1 x.2).v.w j) ((gl c b d a x.1 x.2).v.w (j + 2)))
    (n : LinksG (((3, w) :: l).map fun x => gl c b d a x.1 x.2)) :
    let y := gl c b d a 3 w; let L := l.map fun x => gl c b d a x.1 x.2; let i := Tr.sin.ofVars (.blank c.P box) (wit ((a 3).get "file").2 decW w)
    Lost 139 (encW (of4 ka)) (y.x.σ 0) ((y :: L).map (·.x)) ∨ LedgerRules.Safe.OrBad I.o.H (zero I.o) [] (y :: L) (fun z => Gw.calls I.o c.d 1 (z.step I c.d 1))
      (decW (Leaf.d4 (y.x.σ 0) 300) = (Step.s i.1 i.2).root I.o ∧ ∃ t ≤ 2 ^ c.d, ∀ r, t ≤ r → r < 2 ^ 64 → Signed I.o c.P Hs sg c.d 1 ((y :: L).flatMap fun z => Gw.calls I.o c.d 1 (z.step I c.d 1)) r i.1 i.2) := by
  have o : ∀ i ∈ [1, 2, 3], one8 c b d a i = true := fun i u => by
    simp only [rec8, par, Bool.and_eq_true, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id] at t
    exact t.2 i (by revert i; decide)
  have z := sgt8 (o 3 (by decide))
  refine sgt_app real_graph hd (good8 (by decide) (o 3 (by decide)) e (s _ (.head _)).1 (s _ (.head _)).2) rfl (forall_mem_map.2 fun x u => ?_) n (e ▸ z.1) z.2
  have h : x.1 ∈ [1, 2, 3] ∧ x.1 - 1 < 2 := by have := m x u; revert this; generalize x.1 = j; simp only [mem_cons, not_mem_nil, or_false]; omega
  exact ⟨good8 h.1 (o _ h.1) e (s _ (.tail _ u)).1 (s _ (.tail _ u)).2, h.2⟩
#print axioms sgt_sound
end Module
