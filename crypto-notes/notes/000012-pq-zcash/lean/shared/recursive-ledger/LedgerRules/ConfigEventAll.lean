import LedgerRules.ChildStepExtractor
import LedgerRules.ChildSchedule
import LedgerRules.PayChildStep
/-! One event for all configurations and files under one chain id: stepKid, kid_end and stepQ, the last two with the decode of each witness's own run. -/
theorem CompiledCircuits.MaskedVerifierText.DecU.near {l s n jm mi U w f} (a : 0 < s.a) (z : DecU l s n jm mi U w f) : ∃ u ∈ U[0]?, (L0 s n jm mi w.1).Cand TowerProofs.HiddenFolds.ptE s.R ((L0 s n jm mi w.1).orc [u] 0) f := by
  have c := TowerProofs.HiddenFolds.Dec.cand z
  obtain _ | ⟨u, U⟩ := U; swap; exact ⟨u, rfl, c⟩
  obtain ⟨i, n⟩ := Finset.card_pos.1 (a.trans_le c.2); simp [TowerProofs.HiddenFolds.Lv.ag, TowerProofs.HiddenFolds.Lv.orc] at n
attribute [local irreducible] CompiledCircuits.HiddenChild.text CompiledCircuits.MaskedVerifierText.go CompiledCircuits.HiddenChild.ChildOpening.recOf CompiledCircuits.MaskedVerifierText.DecU CompiledCircuits.MaskedVerifierText.L0 TowerProofs.HiddenFolds.Lv.Cand in
theorem CompiledCircuits.HiddenChild.DownK.toC {pk T cap m pv D} (d : DownK pk T cap m pv D) : DownC pk T cap m pv D := ⟨d.1, fun w x =>
  have ⟨a, b, f, ⟨tr, o, u, v, z⟩, y⟩ := d.2 w x; ⟨a, tr, o, _, f, u, v, b, MaskedVerifierText.DecU.near (by decide) z, y⟩⟩
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
variable {c : Cfg} {b c0 ex : ByteArray} {cap j : ℕ} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
variable (b cap L gh D m) in
open RowChecker Leaf in
/-- for any relation R over the child: its checks hold, and the decoded rows meet the child's relation on R's ports -/
def DownQK (R : Rel Ck) : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → let o := (c.instQ h c.chid QuadByteHash.p12).o; ∃ T, c.DecK D (w ∘ m.c) T ∧
  (∀ z ∈ R.cks (val o) (wit L decW w), z.2.ok = true) ∧ c.cut.inn o (R.port (val o) (wit L decW w)) (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL HiddenChild.Got checkP
theorem q_know {R : Rel Ck} (hN : R.Natural) (k : c.checkQ R b cap j p L gh m g = true) (d : AllK c.chid D) : DownQK b cap L gh m D h R := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.cons.injEq, and_true] at k
  obtain ⟨⟨⟨⟨⟨⟨o, n⟩, k⟩, k3⟩, sv⟩, -⟩, -⟩ := k
  replace d := d k3; intro w z1 z2 z3
  obtain ⟨-, ab, f, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  generalize List.map _ (HiddenChild.pc _) = x at ab H
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, _, ⟨b1, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  exact ⟨_, ⟨f, ca, rfl⟩, b1, inn_of h n o b3 H⟩
variable {h} {v e : Bool → ByteArray} {a : Bool → AdF}
variable (F : c.Fit (c.instQ h c.chid QuadByteHash.p12)) (ks : c.check .s (e false) (a false).ex p' L' gs x' = true)
variable (v L gh D m) in
/-- each chain whose V items have assignments that pass on logged calls, and whose S items fill their file, is witnessed with the decodes of their own runs -/
def EndCK : Prop := ∀ Ln ch s W,
  (Led (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs Ln ch s true fun y => ∃ w ∈ W, if w.1 then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (a true).ex y w.2 else (leafOf (v false) (e false) (a false)).Cell y w.2) →
    ∃ X ⊆ W, ∃ tb : Asg → ℕ → ℕ → UInt64, (∀ w, (true, w) ∈ X → c.DecK D (w ∘ m.c) (tb w)) ∧ End F ch (parts F ks).1 true (.inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)) (sigs gs ·.2) [] X
/-- The floor under the step, with no hand-off -/
theorem floorCK (k : c.checkC (e true) (a true).ex p L gh x m g = true) (d : AllK c.chid D) : EndCK L gh m D v F ks := fun _ _ _ W z => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => kid_know h k d (decW (Leaf.d4 w 169)) w z
  refine ⟨W.filter fun w => w.1 → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (a true).ex (Leaf.d4 w.2 169) w.2, List.filter_sublist.subset, T, fun w m => (t w (of_decide_eq_true (List.mem_filter.1 m).2 rfl)).1,
    floor _ _ (gives (parts F ks).1) ?_ (z.mono fun y ⟨w, m, u⟩ => ⟨w, List.mem_filter.2 ⟨m, decide_eq_true fun b => have u := (if_pos b).mp u; u.2 ▸ u⟩, u⟩)⟩
  rintro ⟨_ | _, w⟩ - y u
  · exact unit2_ok (v := v) (c := e) (c.ok_P (parts F ks).1) c.au_nat (parts F ks).2.2.1 u nofun
  · obtain ⟨_, _, b, i, f⟩ := (t w (u.2 ▸ u)).2
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i.trans (congrArg decW u.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
theorem ends_all {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true) (o : CompiledPolyTest.omOk (HiddenChild.SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; ¬ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk →
      (∀ c0 ex p L gh x m g, c.checkC c0 ex p L gh x m g = true → DownC ex L gh D h) ∧
      (∀ v (e : Bool → ByteArray) (a : Bool → AdF) p L gh x m g p' L' gs x' F (ks : c.check .s (e false) (a false).ex p' L' gs x' = true), c.checkC (e true) (a true).ex p L gh x m g = true → EndCK (h := h) L gh m D v F ks) ∧
      ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkQ R b cap j p L gh m g = true → DownQK b cap L gh m D h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun d c h e => by
    subst e; exact ⟨fun _ _ _ _ _ _ _ _ k => kid_of h k fun z => (d z).toC, fun _ _ _ _ _ _ _ _ _ _ _ _ _ F ks k => floorCK F ks k d, fun _ _ _ _ _ _ _ _ _ n k => q_know h n k d⟩).trans (HiddenChild.child_know k ((CompiledPolyTest.omOk_eq _).symm.trans o) q A hQ)
/-- kid_end with the decode, no premise but the tests -/
theorem kid_endK (k : c.checkC (e true) (a true).ex p L gh x m g = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ EndCK L gh m (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) v F ks) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have u := Bool.and_eq_true_iff.1 k; (Ideal.Pr_mono _ fun _ => mt (floorCK F ks k)).trans (HiddenChild.child_know (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((CompiledPolyTest.omOk_eq _).symm.trans u.2) q A hQ)
#print axioms ends_all
#print axioms kid_endK
end CompiledCircuits.Cfg
