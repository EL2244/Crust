import LedgerRules.MergingImage
import LedgerRules.MergingStampWire
import LedgerRules.ByteEndStatements
import LedgerRules.HiddenChildStep
/-! The merging profile, from block bytes to events on words: one test on one fixed image, the node checkU, eight steps. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (a : Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (pin : Rows.D) (p p' : Prog) (L L' : Lay) (gh g : Prog × Lay) (gs : List (Prog × Lay)) (x x' : Adv) (hm : HiddenVerifierText.Map)
/-- The test: four ranks, net, branch, ids; tower, tags; V with its child (both readings); S. c and the pin are its parameters, all else is advice -/
def imageU : Bool := let J := MergeTowerImage.opn m
  ((hw (sec m 2) 1 :: [8, 9, 23, 87, 56, 120].map (hw m) = [4, c.net, c.branch, 8, 10, 1, 1] && c.tagsM J) && J.ok a (adM m f) aL pin) &&
  (c.checkC (sec m 6) (sec m 7) p L gh x hm g && c.check .s (sec m 17) (sec m 18) p' L' gs x')
/-- the wrap check on a stamp -/
def wrapU (l : List W4) (ev : LedgerRules.Bytes) : OP Rows.In Rows.Out Bool := (MergeTowerImage.opn m).wrap (l.map qw) ⟨ev.toArray⟩
def capU : ℕ := 2 ^ (hw m 11 + 2)
theorem chC_tg {o : LedgerRules.Ops W4} : ∀ l, Tg (chC o l) | [] => Tg_nil | _ :: l => Tg_pair (chC_tg l)
theorem callsU_tg {o : LedgerRules.Ops W4} {α} (A : List α) (r : α → Runs W4) (G) : Tg (A.flatMap (fun q => (r q).calls o) ++ kc G) := by
  unfold Runs.calls kc; tg; exact chC_tg _
variable {c m a f aL pin p p' L L' gh g gs x x' hm}
attribute [local irreducible] Im.ok Im.wrap Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn ByteImages.hash unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree in
/-- End. TU.ladder (on z.ok) bounds the failure of DownW, Down, DownB and the leaf step, stepKid (on checkC, with MCA among its premises) that of DownC, one ideal primitive each;
    each hand-off (the next log holds the calls in hand and is good) is the heuristic. B = calls of the stamp checks and of the decoded nodes. -/
theorem imageU_end (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) : ByteImages.hash m = pin ∧ c.checkC (eM m true) (aM m f true).ex p L gh x hm g = true ∧
    ∃ (h : c.ts = 1) (k : c.ok = true) (t : TU) (z : (MergeTowerImage.opn m).Sound (adM m f) t), let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Ln ch s A,
      AccU I.o c.P c.Hs M Ln (capU m) (fun l ev => (wrapU m l ev).run Rows.E) ch s A → ∀ D, t.DownW D →
      let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs; let w := fun q : Pack W4 × LedgerRules.Bytes => wrapU m ((r q).stm I.o) (q.2.drop (headM q.1 q.2))
      (∀ q ∈ A, (w q).run Rows.E = true → (w q).Runs (BlakeCipher.prim t.π (· ∈ D)) true) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ y ∈ V, t.DecW D y ∧ ∃ q ∈ A, y.2.2 ∈ ((r q).stm I.o).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid)) := by
  classical
  obtain ⟨o, k2⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨kc, ks⟩ := Bool.and_eq_true_iff.1 k2
  obtain ⟨e, t, z⟩ := Im.ok_all o
  have kv : c.checkP (eM m true) (aM m f true).ex p L gh x = true := by simp only [checkC, Bool.and_eq_true] at kc; exact kc.1.1.1.1
  replace ks : c.check .s (eM m false) (aM m f false).ex p' L' gs x' = true := ks
  have h : c.ts = 1 := by unfold checkP at kv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at kv; exact kv.1.1.2.1
  have k := okP kv; have F := fitInst h k c.chid QuadByteHash.p12; have hP := c.ok_P k
  refine ⟨m_opn m ▸ e, kc, h, k, t, z, ?_⟩
  intro I M two Ln ch s A acc D d r w top
  obtain ⟨n1, n2, n3⟩ := acc.node
  obtain ⟨V, x1, x2⟩ := z.fin d (A.map fun q => (((r q).stm I.o).map qw, ⟨(q.2.drop (headM q.1 q.2)).toArray⟩))
  rw [List.length_map] at x1
  refine ⟨V, ⟨x1.1, fun m u => (x1.2 m u).imp_right fun ⟨_, v, w⟩ => (List.mem_map.1 v).imp fun _ v => ⟨v.1, by rw [← v.2] at w; exact w⟩⟩, x2.mono fun _ X y => y.mono fun W0 y => ?_⟩
  intro W E dc hand
  obtain ⟨tb, t1, kid⟩ := kids (v := vM m) (e := eM m) (a := aM m f) dc hand
  have ey : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = Y at ey
  refine ⟨tb, Y, fun w u => ((ey w).1 u).1, fun w u => ((ey _).1 u).2.elim (t1 w ((ey _).1 u).1), ?_⟩
  intro B F' un
  have : End F ch k true un (sigs gs ·.2) B Y := by
    refine floorM (Ln := Ln) (s := s) (n := t.R) (E := fun w y => (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) hP _ (gives k)
      (fun w u y v => unit2_ok (v := vM m) (c := eM m) (a := aM m f) hP c.au_nat (parts F ks).2.2.1 v fun b => by
        obtain ⟨_, w⟩ := w; cases b; exact reads_p (v := vM m) (e := eM m) (a := aM m f) kv k kid w ((ey _).1 u).1 y v) ⟨n1, fun i v => ?_⟩
    obtain ⟨l, v1, v⟩ := List.mem_flatMap.1 v; obtain ⟨_, v2, v⟩ := List.mem_flatMap.1 v; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 (n2 l v1 _ v2)
    exact ⟨r q, (n3 q mq).1 (by simp only [Pack.stmt, two] at v ⊢; exact v), fun _ j => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mq, j⟩), fun n j =>
      LedgerRules.Chain.Tr.mono (fun _ _ _ => id) (fun _ _ => id) (fun _ => LedgerRules.Chain.Base.mono (fun _ _ _ => id) (fun _ _ => id) fun _ =>
        .imp (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩) (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩)) _ _ <|
      tree' (l := fun b => leafOf (vM m b) (eM m b) (aM m f b)) hP (fitM F (Bool.and_eq_true_iff.1 u).2 z.par.2.2.2) (fun b => (z.par.2.2.1 _ (by cases b <;> decide)).trans (lfM b)) _
        (y _ (List.mem_map_of_mem mq) (top q mq (n3 q mq).2) _ (List.mem_map_of_mem j))⟩
  have := this.kp n1
  exact ⟨callsU_tg A r _, this, fun n => EndB.words F n this⟩
#print axioms imageU_end
end CompiledCircuits.Cfg
