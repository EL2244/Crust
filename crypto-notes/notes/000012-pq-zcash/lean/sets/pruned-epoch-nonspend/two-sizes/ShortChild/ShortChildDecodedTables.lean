import LedgerRules.ChildSchedule
import ShortChild.ShortChildClosedTest
import ShortChild.ChildSoundnessStep
import ShortChild.OmTestEquivalence
/-! The child decoding for the short child. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
variable (c : Cfg)
def tabShort (Kp : List UInt64 → W4) (σ : Asg) (T : ℕ → ℕ → UInt64) : ChildWeights.Tab := ⟨4096, T, fun i => ⟨σ (193 + i)⟩, c.chid, Kp⟩
variable {c} {c0 ex : ByteArray} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
theorem inn_ofShort {Kp σ T q f} (n : c.ts = 1 ∧ c.dQuad = 13 ∧ c.m = 8 ∧ c.K = 4096) (o : c.ok = true) (t : c.HShort.Met f (limbsW q) σ)
    (u : (∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tabShort Kp σ T).Holds) : c.cut.inn (c.instQ h c.chid Kp).o q (c.tabShort Kp σ T).rows := by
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
    simp only [List.zipIdx, List.forall_mem_cons, tabShort, ChildWeights.w4, ChildWeights.Tab.be, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, true_and, t, Nat.zero_add]
    exact ⟨⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, nofun⟩)
  rwa [show ChildWeights.w4 (c.tabShort Kp σ T).X 0 = hr by simp only [tabShort, ChildWeights.w4, Nat.reduceAdd, t]] at this
theorem partsPShort {I} (F : c.Fit I) (k : c.checkPShort c0 ex p L gh x = true) : [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 4096] ∧ c.cut.R.checkL I.cv [c.HShort] ex 8192 p L [gh] = true ∧ c.cut.R.fullL I.cv ex 8192 p [(c.HShort, gh.1)] x = true := by
  simp only [checkPShort, Bool.and_eq_true, decide_eq_true_eq] at k; rw [F.cv]; exact ⟨k.1.1.2, k.1.2, k.2⟩
attribute [local irreducible] ShortChildVerifier.text ShortChildVerifier.checkAsk ShortChildVerifier.okAll ShortOmPolys.omOk ShortPolyTest.omOk checkPShort
theorem okPShort (k : c.checkPShort c0 ex p L gh x = true) : c.ok = true := by unfold checkPShort at k; simp only [Bool.and_eq_true] at k; exact k.1.1.1.1
end CompiledCircuits.Cfg
