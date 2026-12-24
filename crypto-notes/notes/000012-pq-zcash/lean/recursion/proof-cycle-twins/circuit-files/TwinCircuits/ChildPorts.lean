import TwinCircuits.LedgerViewTable
import LedgerRules.RegistryEndService
/-! The ledger model's inn_of and chains_of read only the ports of the child's statement. This file restates them under that hypothesis alone. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
variable {c : Cfg} (h : c.ts = 1)
section
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
theorem inn_bare {Kp σ T q f} (n : c.ts = 1 ∧ c.dQuad = 13 ∧ c.m = 8 ∧ c.K = 16384) (o : c.ok = true) (t : (DerivationTables.bare c.H).Met f (limbsW q) σ)
    (u : (∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tab Kp σ T).Holds) : c.cut.inn (c.instQ h c.chid Kp).o q (c.tab Kp σ T).rows := by
  have t := t.2; unfold cut cutP
  simp only [cutQuad, n, BEq.rfl]
  refine ⟨ChildWeights.rows_shape, ?_⟩
  rintro hr ports l rfl
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  have b : ∀ {b : Bool} {z}, z = ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec → b = true → ((⟨z⟩ : UInt64) == 1) = true := by rintro _ _ rfl rfl; rfl
  replace t : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := t
  simp only [limbsW, wordsQuad, instQ, n2_quad, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at t
  have d : ∀ b : Bool, ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 0 ∨ ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, t] <;> exact d _
  have := ChildWeights.child_inner (o := opsQuadK c.nt c.chid c.chid Kp) (ports := [_, _, _, _, _, _, _, _]) (c.ok_P o) (opsQuad_wired ..) u (by
    simp only [List.zipIdx, List.forall_mem_cons, tab, ChildWeights.w4, ChildWeights.Tab.be, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, true_and, t, Nat.zero_add]
    exact ⟨⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, nofun⟩)
  rwa [show ChildWeights.w4 (c.tab Kp σ T).X 0 = hr by simp only [tab, ChildWeights.w4, Nat.reduceAdd, t]] at this
end
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.AgreeCount CompiledCircuits.IndexedVerifierText LedgerRules.ChainCircuits.CachedHistory
theorem chains_bare {σ : Asg} {q f} {t : ChildRows.Tab} (k : t.pk = c.chid ∧ t.Kp = QuadByteHash.p12) (e : ∀ i < 55, t.X i = ⟨σ (193 + i)⟩) (a : (DerivationTables.bare (ServiceTables.stm c.serv)).Met f (limbsW q) σ)
    (u : (∀ j < 8, t.X (11 + 6 * j) = 0 ∨ t.X (11 + 6 * j) = 1) → t.Holds) : Chains (ox h) q t := by
  have a := a.2
  rintro hr ports l rfl E s
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  replace a : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := a
  have n2 : ∀ x y, (LedgerRules.ChainCircuits.val (ox h)).n2 x y = ⟨x, y, 0, 0⟩ := n2_quad c.nt c.chid c.chid QuadByteHash.p12
  simp only [limbsW, wordsQuad, n2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at a
  have d : ∀ b : Bool, (LedgerRules.ChainCircuits.val (ox h)).bits [b] = 0 ∨ (LedgerRules.ChainCircuits.val (ox h)).bits [b] = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by rw [e _ (by omega)]; interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, a] <;> exact d _
  have y := fun a => @ChildRows.child_srv (ox h) t (k.1 ▸ k.2 ▸ wired h) (dg_ok h) u E s a
  have y := And.intro (y 0) <| And.intro (y 1) <| And.intro (y 2) <| And.intro (y 3) <| And.intro (y 4) <| And.intro (y 5) <| And.intro (y 6) (y 7)
  simp (disch := omega) only [ChildRows.w4, ChildRows.Tab.be, e, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, a, forall_const] at y
  have z : ∀ {b : Bool}, b = true → ((LedgerRules.ChainCircuits.val (ox h)).bits [b] == 1) = true := by rintro _ rfl; rfl
  simp only [List.forall_mem_cons]
  exact ⟨(y.1 <| z ·), (y.2.1 <| z ·), (y.2.2.1 <| z ·), (y.2.2.2.1 <| z ·), (y.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.2.1 <| z ·), (y.2.2.2.2.2.2.2 <| z ·), nofun⟩
end CompiledCircuits.Cfg
