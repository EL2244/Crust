import LedgerRules.NamedTower
import TowerProofs.LogBoundSum
/-! The lower half of the ranked merges' end theorem, for any block check Wc. It assumes, for each run, a table in V that meets the last merge's constraints and claims with true hash calls, or a proof that passes that merge's verifier on the log D, or the inputs in U of one verifier copy in the wrap. TU.Steps bounds the probability that KnowN, or extraction further down, fails, and RareHistory does so for the history proof. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
variable {σ τ ρ : Type} {c : Cfg} {m : ByteArray} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {pin : Rows.D} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {hm : HiddenVerifierText.Map}
variable (c) in
/-- the step of the history proof -/
def RareHistory (ex : ByteArray) (L : Lay) (gh : Prog × Lay) (h : c.ts = 1) : Prop := ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC ex L gh · h) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))
attribute [local irreducible] Im.tow RareHistory Im.ok Im.wrap Im.node Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn ByteImages.hash unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree RareC TU.Steps in
theorem short_ranked (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) : ByteImages.hash m = pin ∧
    ∃ (h : c.ts = 1) (k : c.ok = true) (j : _), let t := (MergeTowerImage.opn m).tow a (adM m f) j; ∃ z : (MergeTowerImage.opn m).Sound (adM m f) t, (TU.Steps z.ok.1 ∧ c.RareHistory (aM m f true).ex L gh h) ∧ let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Ln cap Wc ch s A,
      AccU I.o c.P c.Hs M Ln cap Wc ch s A → let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs
      let own := fun e : W4 → Prop => ∀ q ∈ A, Wc ((r q).stm I.o) (q.2.drop (headM q.1 q.2)) = true → ∀ n ∈ (r q).stm I.o, e n
      let fin := fun V0 X : List t.Mu => TU.Floor z.ok.1 V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid))
      ∀ D, t.KnowN D → ∀ V U : List t.Mu, (∀ y ∈ V, t.Mid Nt.RealB y ∧ t.node y.1 ∧ t.lvl y.1 = t.R) →
        (own fun n => (∃ y ∈ V, y.2.2 = qw n) ∨ (∃ π, ((MergeTowerImage.opn m).node (MergeTowerImage.opn m).r (qw n) π).Runs (BlakeCipher.prim t.π (· ∈ D)) true) ∨ t.Ev t.R (BlakeCipher.prim t.π (· ∈ D)) U (qw n)) →
        ∃ V' : List t.Mu, (V'.length ≤ (A.flatMap fun q => (r q).stm I.o).length + 2 * U.length ∧ ∀ y ∈ V', t.DecN D y) ∧ t.After t.R (V ++ V') fin := by
  classical
  obtain ⟨o, k2⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨kc, ks⟩ := Bool.and_eq_true_iff.1 k2
  obtain ⟨e, j, z⟩ := Im.ok_named o
  replace kc : c.checkC (eM m true) (aM m f true).ex p L gh x hm g = true := kc
  have kv : c.checkP (eM m true) (aM m f true).ex p L gh x = true := by simp only [checkC, Bool.and_eq_true] at kc; exact kc.1.1.1.1
  replace ks : c.check .s (eM m false) (aM m f false).ex p' L' gs x' = true := ks
  have h : c.ts = 1 := by unfold checkP at kv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at kv; exact kv.1.1.2.1
  have k := okP kv; have F := fitInst h k c.chid QuadByteHash.p12; have hP := c.ok_P k
  refine ⟨m_opn m ▸ e, h, k, j, ?_⟩
  generalize (MergeTowerImage.opn m).tow a (adM m f) j = t at z ⊢
  refine ⟨z, ⟨TU.steps _, by have := rareC h kc; unfold RareC at this; unfold RareHistory; exact this mca⟩, ?_⟩
  intro I M two Ln cap Wc ch s A acc r own fin
  obtain ⟨n1, n2, n3⟩ := acc.node
  suffices core : ∀ V0 X, (TU.Floor z.ok.1 V0 fun W => own fun n => t.Tree (t.Cs X) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R (qw n)) → fin V0 X by
    intro D d V U v top
    obtain ⟨V1, x1, x2, x3⟩ := TShort.pool (A := fun n => ∃ π, ((MergeTowerImage.opn m).node (MergeTowerImage.opn m).r (qw n) π).Runs (BlakeCipher.prim t.π (· ∈ D)) true) (P := fun y : t.Mu => t.DecN D y ∧ t.Mid Nt.RealB y ∧ t.node y.1 ∧ t.lvl y.1 = t.R)
      (R := fun n l => ∃ y ∈ l, y.2.2 = qw n) (fun _ => 1) (fun n ⟨_, w⟩ => have ⟨b, b1, b2, b3⟩ := z.node _ _ _ _ w; have ⟨W, w⟩ := d.2 _ _ b1 b3
        ⟨[(b, W, qw n)], le_rfl, List.forall_mem_singleton.2 ⟨w.1, w.2, b1, Nat.succ.inj (b2.trans z.par.1.symm)⟩, fun _ s => ⟨_, s (.head _), rfl⟩⟩) (A.flatMap fun q => (r q).stm I.o)
    obtain ⟨V2, y1, y2⟩ := TU.down z.ok.1 t.R d U
    have g := List.forall_mem_append.2 ⟨x2, y1.2⟩
    refine ⟨V1 ++ V2, ⟨by have := y1.1; simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_append] at x1 ⊢; omega, fun y u => (g y u).1⟩,
      (TU.glue z.ok.1 _ _ (List.forall_mem_append.2 ⟨v, fun y u => (g y u).2⟩)).mono fun V0 X y => core _ _ ((TU.floor z.ok.1 V0).mono fun W i q mq w n j => ?_)⟩
    obtain ⟨b, b1, b2⟩ : ∃ y ∈ V ++ (V1 ++ V2), y.2.2 = qw n := by
      obtain ⟨b, b1, b2⟩ | u | u := top q mq w n j
      exacts [⟨b, List.mem_append_left _ b1, b2⟩, x3 _ (fun _ s => List.mem_append_right _ (List.mem_append_left _ s)) n (List.mem_flatMap.2 ⟨q, mq, j⟩) u,
        (y2 _ u).imp fun _ s => ⟨List.mem_append_right _ (List.mem_append_right _ s.1), s.2⟩]
    exact i _ _ _ (b2 ▸ y b b1)
  refine fun _ X y => y.mono fun W0 y => ?_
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
    refine ⟨r q, (n3 q mq).1 (by simp only [Pack.stmt, two] at v ⊢; exact v), fun _ j => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mq, j⟩), fun n j => ?_⟩
    exact LedgerRules.Chain.Tr.mono (fun _ _ _ => id) (fun _ _ => id) (fun _ => LedgerRules.Chain.Base.mono (fun _ _ _ => id) (fun _ _ => id) fun _ =>
        .imp (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩) (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩)) _ _ <|
      tree' (l := fun b => leafOf (vM m b) (eM m b) (aM m f b)) hP (fitM F (Bool.and_eq_true_iff.1 u).2 z.par.2.2.2) (fun b => (z.par.2.2.1 _ (by cases b <;> decide)).trans (lfM b)) _ (y q mq (n3 q mq).2 n j)
  have := this.kp n1
  exact ⟨callsU_tg A r _, this, fun n => EndB.words F n this⟩
/-- The words that the loader hashes for a line "rank, lg runs, 4, levels, mask, table" of a format file (fm_load in code/shared/proof-node/batch/formats.c). -/
def loaded (rank g mask table : ℕ) (j : ℕ) : ℕ := [rank, g, 4, 1, mask % 16, 1, 0, 0, 0, table, 0, g, 0, 0, 0, mask / 16 % 2 * 2 ^ 16 + mask / 32 * 2 ^ 17].getD j 0
/-- The check admits the records of the seven formats that ranked/make.py writes, and merges without salted columns (mask 21). It refuses a salted wrap, an unmasked merge and another table number. -/
theorem built_records : ([(33, 0, 53, 11), (34, 0, 53, 12), (35, 0, 53, 13), (36, 0, 53, 14), (37, 0, 16, 15), (37, 1, 16, 15), (37, 2, 16, 15), (33, 0, 21, 11)].all
      fun (r, g, k, t) => Im.recOk (r - 32) (r = 37) (loaded r g k t)) ∧
    [(37, 0, 48, 15), (34, 0, 16, 12), (33, 0, 53, 15)].all fun (r, g, k, t) => !Im.recOk (r - 32) (r = 37) (loaded r g k t) := by decide
#print axioms short_ranked
#print axioms built_records
end CompiledCircuits.Cfg
