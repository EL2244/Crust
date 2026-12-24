import RecursiveVerifier.ClosedBlockTest
import RecursiveVerifier.AssignmentView
import RecursiveVerifier.CappedByteLadder
import RecursiveVerifier.LogLadderGame
import RecursiveVerifier.JoinStep
import RecursiveVerifier.CensusFromRows
/-! THE END: one closed test, raw blocks and seal bytes, a ladder of 21 logs. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.CappedTexts List RecursiveVerifier.NodeText RecursiveVerifier.Tag CompiledCircuits.MaskedVerifierText
open Leaf (d4 BK RealLg Gate)
variable (c : Cfg) (k : ByteArray) (b : ℕ → ByteArray) (d : AdC) (e : ℕ → RecursiveVerifier.CounterCensus.Adv) (key : W4)
def rgC : RecursiveVerifier.NodeText.Rg := ⟨cD (encW key), kd "agg", k, b, ids7, c.ndC, fun i => if i < 5 then 0 else if i < 7 then 1 else 2, fun i => if i < 6 then 0 else 1, 13, 3, capPair b, fun i => (d.f i).1, fun i => (d.f i).2, ![1, 2, 3], by decide, foSeal, foSeal_ok⟩
def wsC (x : LedgerRules.Bytes) : List TowerField.K := (LedgerRules.BackendDecider.words ⟨x.toArray⟩).toList.map (·.toBitVec)
section
variable (o : LedgerRules.Ops W4) (P : Par) (p : Pack W4) (x : LedgerRules.Bytes)
/-- id 8, rank 20, key, the root that the node computes, the accumulator -/
def hdC : List TowerField.K := 8 :: 20 :: ((encW key).l ++ ((encW (o.H DomainTagNumber.it [(chn o P p).1, anc o p])).l ++ (wsC x).take 135))
/-- the node's test of a seal x for the pack p -/
def sealC : Bool := p.all (·.2.2 == anc o p) && natOk realC (c.ndC 8) spS k b (hdC key o P p x) ((wsC x).drop 135).toArray
def nmC (t : ℕ) (g : DD) : Nm := ⟨t, ((hdC key o P p x).getD · 0), g, (natCalls realC (c.ndC 8) spS k b (hdC key o P p x) ((wsC x).drop 135).toArray).map fun u => io realC u.2⟩
end
def KidC (R : RecursiveVerifier.NodeText.Rg) (x : Ob) (m : Nm) : Prop := ∃ j < (R.nd x.id).kids.length, m = R.kidN x j
/-- the hand-off: D holds the calls of X_r that are shown with n -/
def HeldC (D : Lg) (n : Nm) : Prop := ∀ z y, Sl n.rk z.ct → (z, y) ∈ n.cl → prim (xo n.rk) (· ∈ D) (z, y)
theorem log_exists {α β ι} (o : α → α × ι) (inj : Function.Injective o) (e : α → β ≃ β) (f : α → β) (l : List (α × β)) (h : ∀ g ∈ l, g.2 = f g.1) :
    ∃ D : Finset (α × (ι → β)), (∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c') ∧ ∀ g ∈ l, ∃ c, ((o g.1).1, c) ∈ D ∧ e g.1 (c (o g.1).2) = g.2 := by
  classical
  let cell : α → ι → β := fun k i => if x : ∃ z, o z = (k, i) then (e x.choose).symm (f x.choose) else f k
  refine ⟨(l.map fun g => ((o g.1).1, cell (o g.1).1)).toFinset, fun z c c' p q => ?_, fun g m => ⟨cell _, mem_toFinset.2 (mem_map.2 ⟨_, m, rfl⟩), ?_⟩⟩
  · obtain ⟨_, -, u⟩ := mem_map.1 (mem_toFinset.1 p); obtain ⟨_, -, v⟩ := mem_map.1 (mem_toFinset.1 q)
    obtain ⟨u1, u2⟩ := Prod.mk.inj u; obtain ⟨v1, v2⟩ := Prod.mk.inj v; rw [← u2, ← v2, u1, v1]
  · have x : ∃ z, o z = ((o g.1).1, (o g.1).2) := ⟨_, rfl⟩
    simp only [cell, dif_pos x, show x.choose = g.1 from inj x.choose_spec, Equiv.apply_symm_apply, h g m]
/-- the hand-off can be met: if the calls shown with n have one answer each, a log with one cell for each call holds them -/
theorem held_exists (n : Nm) (f : _ → _) (h : ∀ g ∈ n.cl, g.2 = f g.1) : ∃ D, Fn D ∧ HeldC D n :=
  (log_exists _ (own_inj (xo n.rk)) (fun z => TowerProofs.BlakeCipher.outp z.cv) f n.cl h).imp fun _ d => ⟨d.1, fun z y _ m => d.2 (z, y) m⟩
/-- x is the table that D names for n, unread blocks switched off; it meets the rows and, but for a bad event, calls no X_r with r >= its rank -/
def NamedC (R : RecursiveVerifier.NodeText.Rg) (D : Lg) (x : Ob) (n : Nm) : Prop := (∃ (h : n.rk < 256) (w : _), R.Named ⟨x.t, x.id, w⟩ n h D ∧ x.w = (e x.id).sw w) ∧ R.Opens x n ∧
  (R.BadEvent x n ∨ ∀ j < R.cap x.id, (RowChecker.blk x.w j 167).getLsbD 56 → ∀ r l, n.rk ≤ r → ¬ Sl r (ctD (RowChecker.blk x.w j 166) l))
def LogsC (D : Lg) (w : Asg) : Prop := ∀ j < capPair b 1, Gate RealLg (RowChecker.blk w j) → Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w j)
open Classical in
/-- a row of an opened object holds a signature that passes the verifier -/
noncomputable def sgC (l : List Ob) (a m : W4) : Bool := decide (∃ x ∈ l, ∃ j ∈ rowsWfWide x.id, ∃ σ ∈ sigs [d.g j] x.w, c.Ver σ (a, m))
theorem ports_rows {N f n p L w} (k : RecursiveVerifier.NodeText.check N f n p L = true) (one : w 168 = 1#64) (bk : ∀ i < n, BK RealLg (RowChecker.blk w i)) (s : (glueC f).Sat w) : vk (L.env w realC fun _ _ => []) (ports N) = (p.port.map (·.2)).map w :=
  (check_sat real_graph (fun _ _ => []) one bk k (tableC_holds s)).2.2
variable {c k b d e key} (t : c.capOk k b d e key = true)
include t
attribute [local irreducible] RecursiveVerifier.ProductDecider.kOk LedgerRules.BackendDecider.blkEq RecursiveVerifier.ProductDecider.cOk RecursiveVerifier.NodeText.check kd tau7 natOk natCalls glueC RecursiveVerifier.NodeText.run checkR
theorem rg_ok : (c.rgC k b d key).Ok := by
  obtain ⟨-, ⟨k1, k2, k3, -⟩, a⟩ := capOk_parts t
  refine ⟨k1, k2, show 12 ≤ 13 by decide, fun i p q => ?_, fun i m => ?_⟩
  · by_cases z : i = 7
    · exact ⟨0, 0, Nat.zero_le _, by rw [z]; show RecursiveVerifier.ProductDecider.cOk (b 7) _ _ = _; rw [k3]; exact RecursiveVerifier.ProductDecider.cOk_empty⟩
    · exact ⟨_, _, by show nb7 i ≤ 13; unfold nb7; split <;> omega, (a i (by change i < 8 at q; interval_cases i <;> simp_all [ids7])).1.1⟩
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := a i m
  have z := (RecursiveVerifier.ProductDecider.hG a1).1; have y := okTop (fitSp 0) (sh := fun _ : Unit => _) (y := ()) (dm := 0) rfl (kd "agg") (kd "fp") (kd "fc") (kd "td") (d4 c.tau7 0) (d4 c.tau7 4)
  have u : capPair b i + zb7 i ≤ 2 ^ nb7 i := by
    have : zb7 i ≤ 2 ^ nb7 i := by unfold zb7 nb7; split_ifs <;> norm_num
    unfold capPair; omega
  simp only [forall_mem_cons] at y
  change i ∈ ids7 at m; simp only [ids7, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨⟨rfl, rfl, rfl, rfl⟩, a3, a1, u, ?_, by dsimp only [rgC, ndC, nd7]; simp [ids7]⟩
  exacts [y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2.1, y.2.1, y.2.2.1]
/-- END. Each step, FOLD with header binding, and the history child are rare on their ideal logs, each alone at every Q ≤ 2^131. If THE node accepts raw blocks and each stamp's seal passes sealC, then for every good log of each rank from 20 down that holds the shown calls (that there is such a log is assumed, once per rank), the named tables open ALL children (All, no choice); at the end a bad event on shown calls (a preimage of the simulation trapdoor's constant, a bad fold, two strings under one digest), a break, or no event. -/
theorem cap_end : c.keyTop k b = LedgerRules.BackendDecider.ws4 key ∧ ∃ (n : c.ts = 1) (h : ∀ _ : ℕ, c.next c = true), let R := c.rgC k b d key; let Dn := fun D => DownR (b 1) (capPair b 1) (d.a 1).2 d.gh D n
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → let β := fun ε : ℝ => TowerProofs.BlakeCipher.ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256); (∀ r (hr : r < 256), (bun (xo r)).ideal.Rare (¬ R.Step hr ·) ∅ Q (β (1 / 2 ^ 132))) ∧
      (bun xoF).ideal.Rare (¬ R.Last ·) ∅ Q (β (1 / 2 ^ 152)) ∧ TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ Dn ·) ∅ Q (β (1 / 2 ^ 160))) ∧
    (∀ D x (m : Nm), R.Last D → (∀ z y, SlF z.ct → (z, y) ∈ m.cl ++ R.own x 99 → prim xoF (· ∈ D) (z, y)) → R.BadEvent x m → R.Tp x) ∧
    ∀ Lb L Chk xs ch s (bl : LedgerRules.Bytes → LedgerRules.Bytes) B (hon : Hon W4), let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; let F := fam (cs := fun _ => c) h QuadByteHash.p12; let J := c.P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls c.d F J)
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vw := fun x : Ob => c.vw7 d o c.P c.Hs x.id x.w
    let U := fun l : List Ob => Q.map Sum.inl ++ l.map .inr; let f := Sum.elim (fun q : ℕ × Pack W4 × LedgerRules.Bytes => LedgerRules.RecursiveRows.CappedTexts.nat o (F.at' q.1) (anc o q.2.1) q.2.1) fun x => (vw x).calls
    Tg B → hon.Ok c.d F → AcceptedN o c.P (c.dial.h c.P) F.sch L Lb Chk xs ch s → (∀ q ∈ Q, c.sealC k b key o (F.at' q.1) q.2.1 (bl q.2.2)) → LaneRun o c.P Lb (xs.map (·.2.1)) ch s.2 ∧
    ∃ g : _ → DD, let N := Q.map fun q => c.nmC k b key o (F.at' q.1) q.2.1 (bl q.2.2) q.1 (g q); let Kn := fun r D => ∀ hr : r < 256, R.Step hr D
      let G := (fun l =>
        (∃ x ∈ l, ∃ m, (m ∈ N ∨ ∃ y ∈ l, KidC R y m) ∧ R.BadEvent x m) ∨ OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in c.nt c.chid) o.H (zero o) [] (U l) f
        (∀ D, Dn D → (∀ x ∈ l, x.id = 1 → LogsC b D x.w) → ∃ tb, (∀ x ∈ l, x.id = 1 → c.DecC D (CompiledCircuits.ev x.w (d.gh.2.var 247)) (tb x.w)) ∧
          ∃ X, (∀ u ∈ X, ∃ q ∈ Q, From o c.d ((U l).flatMap f) (stepsAt Ob.t vw (tb, c.sgC d l) l q.1) q.1 u) ∧ ((NC o.H (zero o) (C ++ X.flatMap (cl1 c.d F)) → Fresh ch) →
          OrBreak QuadByteHash.p12 (fun y => lanesQuad c.chid y.1 y.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in c.nt c.chid) o.H (zero o) C X (cl1 c.d F)
            (hon.Safe o c.P (c.dial.h c.P) c.d (fun p => c.sgC d l p.1 p.2) J ch)))))
      (∀ m ∈ N, R.Acc m) ∧ RecursiveVerifier.All Nm.rk Kn HeldC (NamedC e R) G R.Acc (fun x => (range (R.nd x.id).kids.length).map (R.kidN x)) R.BadEvent 21 N [] := by
  obtain ⟨⟨h, g8, hd⟩, ⟨-, -, -, rk⟩, a⟩ := capOk_parts t
  obtain ⟨-, n, e1, e2, -, -, -, r56, -⟩ := next_el (cs := fun _ => c) (fun _ => h) 0
  have ok := rg_ok t
  have a1 := (a 1 (by decide)).2.2.1; simp only [app7, ite_true, Bool.and_eq_true] at a1
  refine ⟨rk, n, fun _ => h, fun _ l => ⟨fun r hr => RecursiveVerifier.NodeText.Rg.step_rare ok hr l, RecursiveVerifier.NodeText.Rg.last_rare _ l, TowerProofs.Ideal.rare _ (fun _ => id) fun A u => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepR n a1.1 TowerProofs.HiddenFolds.mca_hcChild l A u)⟩,
    fun _ _ _ => RecursiveVerifier.NodeText.Rg.bad_log, fun Lb L Chk xs ch s bl B hon => ?_⟩
  generalize hR : c.rgC k b d key = R at ok
  intro o F J C Q vw U f hB ho ac sl; replace ac := AcceptedN.split (F := F) ac
  have : ∀ q, ∃ g, q ∈ Q → R.Acc (c.nmC k b key o (F.at' q.1) q.2.1 (bl q.2.2) q.1 g) := fun q => (Classical.em (q ∈ Q)).elim (fun m => by
    subst hR; exact (RecursiveVerifier.NodeText.Rg.nat ok (m := hdC key o (F.at' q.1) q.2.1 (bl q.2.2)) q.1 (show 8 ∈ ids7 by decide) rfl (show 20 < 256 by decide) (Bool.and_eq_true_iff.1 (sl q m)).2).imp fun _ z _ => z) fun m => ⟨default, fun z => (m z).elim⟩
  choose g hg using this
  have re := (c.instQ n c.chid QuadByteHash.p12).real
  have rd : ∀ {x m}, R.Acc m → R.Opens x m → RecursiveVerifier.CounterCensus.cenN (c.ndC x.id) (d.f x.id).2 (b x.id) (capPair b x.id) (e x.id) = true ∧ (Local o c.P c.Hs c.d 1 c.r (·.2) (vw x) ∧ RecursiveSoundness.T2 (vw x).calls) ∧
      decW (d4 (R.ρ x).v 300) :: ((range (R.nd x.id).kids.length).map fun j => d4 (R.kidN x j).m 6).map decW = (vw x).root :: (vw x).kids ∧ ∀ j ∈ rowsWfWide x.id, ∃ σ ∈ sigs [d.g j] x.w, c.Ver σ (pair7 d x.w j) := fun {x m} p q => by
    subst hR
    have z := a x.id (q.2.1 ▸ p.2.1)
    exact And.intro z.2.2.2 (app_rd (o := o) re g8 (q.2.2.1 0 (by omega)) q.2.2.2.1 q.2.2.2.2 (opsQuad_num _ _ _ _) ⟨hd, r56⟩ z.2.2.1 ((ports_rows z.2.1 (q.2.2.1 0 (by omega)) q.2.2.2.1 q.2.2.2.2).symm.trans (RecursiveVerifier.NodeText.Rg.ports_eq (R := c.rgC k b d key))))
  refine ⟨ac.2, g, forall_mem_map.2 hg, RecursiveVerifier.Lad.all (Kid := KidC R) (Opens := R.Opens) (Ok := fun x => ∃ m, R.Acc m ∧ R.Opens x m) (fun D m s p u => ?_) (fun _ x m p q => ⟨q.2.1, ⟨m, p, q.2.1⟩, (RecursiveVerifier.NodeText.Rg.link ok p q.2.1).imp_right fun z =>
    forall_mem_map.2 fun j i => have v := z.2.2.2.2 j _ (getElem?_eq_getElem (mem_range.1 i)); ⟨v.1, v.2.2.2.1⟩⟩) (fun _ _ ⟨j, i, q⟩ => mem_map.2 ⟨j, mem_range.2 i, q.symm⟩) (forall_mem_map.2 hg) nofun
    ((bytes_L (dials fun _ => h) hB ho Nm.t Nm.rk (fun m => decW (d4 m.m 6)) R.Acc R.Opens (KidC R) R.BadEvent Ob.t vw (·.2) _ ac.1 (fun q m => ⟨by simpa using (Bool.and_eq_true_iff.1 (sl q m)).1, hg q m, rfl, show 20 < 21 by decide, re.de _⟩) fun x m p q => ?_).imp fun l _ z y => ?_)⟩
  · obtain ⟨hr, -⟩ := p.2.2.2.2.2
    obtain ⟨x, x1, x2⟩ := RecursiveVerifier.NodeText.Rg.opens ok p (s hr) u
    have cs := RecursiveVerifier.CounterCensus.census (x2.2.2.1 0 (by omega)) (rd p x2).1 (by subst hR; exact x2.2.2.2.2) (by subst hR; exact x2.2.2.2.1)
    have op : R.Opens ⟨x.t, x.id, (e x.id).sw x.w⟩ m := by subst hR; exact ⟨x2.1, x2.2.1, fun j l => (cs.1.2.2.2 _ (by omega)).trans (x2.2.2.1 j l), cs.1.2.1, cs.1.2.2.1⟩
    refine ⟨_, op, ⟨⟨hr, x.w, x1, rfl⟩, op, (RecursiveVerifier.NodeText.Rg.link ok p op).imp_right fun z j l i r v w => ?_⟩, m, p, op⟩
    subst hR
    have n1 : ∀ N : Nd, 1 < N.n := fun N => by unfold Nd.n; omega
    have e0 : (CompiledCircuits.ev ((e x.id).sw x.w) ((d.f x.id).2.var 1)).toNat = m.rk := congrArg BitVec.toNat (z.1 1 (n1 _))
    refine (cs.2 (e0 ▸ hr) (forall_mem_map.2 fun j u => ?_) j l i).2 r v (e0 ▸ w)
    have y := z.2.2.2.2 j _ (getElem?_eq_getElem (mem_range.1 u))
    exact e0 ▸ (congrArg BitVec.toNat (y.2.2.2.2.2 1 (n1 _))).symm.trans_lt y.2.2.2.1
  · refine (RecursiveVerifier.NodeText.Rg.link ok p q).imp_right fun z => ?_
    have y := cons.inj (rd p q).2.2.1
    refine ⟨q.1, y.1.symm.trans (congrArg _ z.2.2.1.symm), fun u i => ?_⟩
    rw [← y.2, map_map] at i; obtain ⟨j, i', rfl⟩ := mem_map.1 i
    have v := z.2.2.2.2 j _ (getElem?_eq_getElem (mem_range.1 i'))
    exact ⟨_, ⟨j, mem_range.1 i', rfl⟩, v.1, v.2.1, v.2.2.2.1, rfl⟩
  refine (z fun x m => ?_).imp_right fun z => z.imp fun z D dn lg => ?_
  · obtain ⟨_, p, q⟩ := y x m
    show Local o (upP _ c.dial.par) (upH _ (Dial.h _ (upP _ c.dial.par))) c.d 1 c.r _ _ ∧ _
    have := (rd p q).2.1; generalize vw x = z at this ⊢; rw [e1]; rw [e2] at this; exact this
  choose! tb u using dn
  have u := fun x m (i : x.id = 1) => let ⟨_, _, q⟩ := y x m; u x.w (q.2.2.1 0 (by omega)) (fun j v => by subst hR; have := q.2.2.2.1 j (i ▸ v); exact ⟨lg x m i j v this.1, this.2⟩) (by subst hR; exact i ▸ q.2.2.2.2)
  exact ⟨tb, fun x m i => (u x m i).1, z (tb, c.sgC d l) fun x m => fine7 _ _ _ _ _ _ _ (fun i => (u x m i).2) fun j i => let ⟨_, p, q⟩ := y x m; @decide_eq_true _ (_) ⟨x, m, j, i, (rd p q).2.2.2 j i⟩⟩
#print axioms cap_end
end CompiledCircuits.Cfg
