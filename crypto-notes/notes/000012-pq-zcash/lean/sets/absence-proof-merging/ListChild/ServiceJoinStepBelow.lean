import ServiceChild.ServiceJoin
import LedgerRules.CachedValLeaf
import ListChild.ServiceJoinDumpCheck
import ListChild.FixedChildStepBelow
import ListChild.OmTestEquivalence
import ListChild.ChildRowsPassChecks
/-! The step below hv. Rows of the circuit => the service child's relation => ChainsJ, the runs that HvJ.keeps asks for (KidJ). One cipher and one log for both children (slices 0x332 and 0x333); each child is given all Q calls. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.AgreeCount CompiledCircuits.IndexedVerifierText LedgerRules.ChainCircuits.CachedHistory
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
abbrev oj := (c.instQ h c.chid QuadByteHash.p12).o
/-- ports j < 4 in use have chains from the word of port j at lo up to the word of port j + 4 at hr, by the calls of t -/
def ChainsJ (o : LedgerRules.Ops W4) (q : List W4) (t : ChildRowRelation.Tab) : Prop := ∀ hr (ports : Rows W4), ports.length = 8 → q = wordsQuad (LedgerRules.ChainCircuits.val o) hr ports → ∀ E, t.calls o ⊆ E →
  ∀ j < 4, ∀ r r', ports[j]? = some r → ports[j + 4]? = some r' → r.b (LedgerRules.ChainCircuits.val o) 0 = true → Jn.Srv o 13 E (r.n (LedgerRules.ChainCircuits.val o) 0) (r.w (LedgerRules.ChainCircuits.val o) 0) hr (r'.w (LedgerRules.ChainCircuits.val o) 0)
theorem dj_x (I : Inst) {k} (e : I.cv 1045 = encW k) (n : encW k ≠ Leaf.Z) (a g) : I.o.H 1045 [g, a] = decW (cmpC realC 64 10 (encW k) (encW g) (encW a)) := by
  have := I.real.H 1045 [encW g, encW a] rfl (by simp [std, e, n, mid, DomainTagNumber.ka]); rw [e] at this; simp only [List.map, I.real.de] at this; rw [this]; generalize realC = f; rfl
theorem dj_ok (e : c.cv Jn.tj = encW ChildRowRelation.KA0) (a g) : CachedHistory.hc (oj h) (Jn.dj a g) = ChildRowRelation.dgB ChildRowRelation.KA0 g a := by
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  rw [ChildRowRelation.dgB, ← r.de (ByteBridge.cmp ..), ByteBridge.cmp_eq]; refine (dj_x (c.instQ h c.chid QuadByteHash.p12) e (by decide) a g).trans ?_; generalize realC = f; rfl
theorem chainsJ_of (kc : c.cv Jn.tj = encW ChildRowRelation.KA0) {σ : Asg} {q f} {t : ChildRowRelation.Tab} (k : t.pk = c.chid ∧ t.Kp = QuadByteHash.p12) (e : ∀ i < 55, t.X i = ⟨σ (193 + i)⟩) (a : (HiddenChildVerifier.stm c.serj).Met f (limbsW q) σ)
    (u : (∀ j < 8, t.X (11 + 6 * j) = 0 ∨ t.X (11 + 6 * j) = 1) → t.Holds) : ChainsJ (oj h) q t := by
  have a := a.2
  rintro hr ports l rfl E s
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  replace a : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := a
  have n2 : ∀ x y, (LedgerRules.ChainCircuits.val (oj h)).n2 x y = ⟨x, y, 0, 0⟩ := n2_quad c.nt c.chid c.chid QuadByteHash.p12
  simp only [limbsW, wordsQuad, n2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at a
  have d : ∀ b : Bool, (LedgerRules.ChainCircuits.val (oj h)).bits [b] = 0 ∨ (LedgerRules.ChainCircuits.val (oj h)).bits [b] = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by rw [e _ (by omega)]; interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, a] <;> exact d _
  have y := fun a => @ChildRowRelation.child_srv (oj h) t (k.1 ▸ k.2 ▸ (opsQuad_wired .. : WiredQuad (oj h) c.chid QuadByteHash.p12 finB)) (dj_ok h kc) u E s a
  have y := And.intro (y 0) <| And.intro (y 1) <| And.intro (y 2) (y 3)
  simp (disch := omega) only [ChildRowRelation.w4, ChildRowRelation.Tab.be, e, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, a, forall_const] at y
  have z : ∀ {b : Bool}, b = true → ((LedgerRules.ChainCircuits.val (oj h)).bits [b] == 1) = true := by rintro _ rfl; rfl
  intro j l r r' p q; interval_cases j <;> cases p <;> cases q
  exacts [(y.1 <| z ·), (y.2.1 <| z ·), (y.2.2.1 <| z ·), (y.2.2.2 <| z ·)]
variable (c) in
/-- the table as a function of its decoded words (calls read no port word) -/
def tabJ (T : ℕ → ℕ → UInt64) : ChildRowRelation.Tab := ⟨4096, T, fun _ => 0, c.chid, QuadByteHash.p12⟩
end CompiledCircuits.Cfg
