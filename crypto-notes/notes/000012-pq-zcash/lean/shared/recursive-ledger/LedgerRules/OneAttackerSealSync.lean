import LedgerRules.OneAttackerGraded
import LedgerRules.BoundPassDown
import TowerBytes.OneAttackerQuantum
import CompactSync.SealSyncEnd
/-! One end for the seal images, for the syncing node. One attacker calls G, Keccak-f and BLAKE3's cipher and puts out a chain that the node accepts; three logs are derived from the play. Each of the three steps assumes IH, a knowledge assumption: the play's real log is bad no more often than the log of some ideal program, whose budget is at least the total number of calls. The classical bounds add. -/
set_option maxRecDepth 20000
open Classical
theorem CompiledCircuits.AccTop.covA {I P Hs Ln L Ck ch s A} (h : CompiledCircuits.AccTop I P Hs Ln L Ck ch s A) : CompiledCircuits.CovA I P Hs Ln Ck ch s A :=
  ⟨h.node.1, h.node.2.mono fun _ m => have ⟨q, v, e⟩ := List.mem_map.1 m; .inl ⟨q, v, e ▸ List.Subset.refl _, e ▸ rfl⟩⟩
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
open TowerProofs (OP P3 pr)
open TowerProofs.SliceQuantum.Lf (κ0)
variable {τ ρ : Type} {adv : ByteArray → (ℕ → AdF) × Crt} (c : Cfg) (I : Inst) (Ln : Lane W4) (i : (famX τ ρ adv).ι) (En : Lg → Chn → List (Bool × Asg) → Prop)
noncomputable abbrev wY (S : TowerProofs.FamilyFormats.St → Prop) := TowerProofs.FamilyFormats.wS ((famX τ ρ adv).t i).κ2 ((famX τ ρ adv).t i).hK S
/-- few assignments; on a good log they are decoded, one for each table that meets its rows on the log -/
def FitY (D : ((famX τ ρ adv).t i).LgK) (L : TLanes.Lv) (W : List (ℕ × Asg)) : Prop := W.length ≤ L.length ∧ (LeafDown i D → (∀ w ∈ W, TL.DecK (hkX i) D w.1 w.2) ∧ ∀ z ∈ L, z.1.1 < 2 →
  (((famX τ ρ adv).t i).lf z.1.1).Row (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) z.1.2 z.2 → ∃ w, (z.1.1, w) ∈ W ∧ (opn i.1).CelX z.1.1 z.1.2 w ∧ (z.1.1 = 0 → Leaf.d4 w 176 = anc z.2))
def FindsY (Z : ((famX τ ρ adv).t i).LgK → TLanes.Lv → List (ℕ × Asg)) : Prop := ∀ D L, FitY i D L (Z D L)
attribute [local irreducible] opn Im.tSeal Im.CelX in
theorem findsY : ∃ Z, FindsY i Z := by
  suffices h : ∀ D L, ∃ W, FitY i D L W by choose Z z using h; exact ⟨Z, z⟩
  refine fun D L => (Classical.em (LeafDown i D)).elim (fun d => ?_) fun n => ⟨[], Nat.zero_le _, fun d => absurd d n⟩
  obtain ⟨W, a, b, e⟩ := pick (Q := fun (z : Ty × _) (w : ℕ × _) => w.1 = z.1.1 ∧ TL.DecK (hkX i) D w.1 w.2 ∧ (opn i.1).CelX w.1 z.1.2 w.2 ∧ (w.1 = 0 → Leaf.d4 w.2 176 = anc z.2))
    (L.filter fun z => z.1.1 < 2 ∧ (((famX τ ρ adv).t i).lf z.1.1).Row (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) z.1.2 z.2) fun z m => have u := of_decide_eq_true (List.mem_filter.1 m).2; have ⟨w, v⟩ := d _ u.1 _ _ u.2; ⟨(_, w), rfl, v⟩
  refine ⟨W, a.trans (List.length_filter_le ..), fun _ => ⟨fun w m => have ⟨_, v⟩ := b w m; v.2.1, fun z m l r => ?_⟩⟩
  obtain ⟨⟨_, w⟩, u, rfl, -, v⟩ := e z (List.mem_filter.2 ⟨m, decide_eq_true ⟨l, r⟩⟩); exact ⟨w, u, v⟩
/-- the calls in the lane tables L -/
noncomputable def vY (L : TLanes.Lv) := OP.seq ((L.flatMap fun y => (List.range (((famX τ ρ adv).t i).lf y.1.1).KP.ncall).map fun c => OP.ask (Sum.inl (TowerProofs.KeccakPrograms.gate y.2 c).1) fun _ => .ret true).map (liftK ((famX τ ρ adv).t i).κ2))
/-- what the test gives beyond okX: margins, the child's text, the floor -/
def FloY : Prop := let J := opn i.1; marginsX J = true ∧ (HiddenChild.okAll (HiddenChild.chid c.chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP c.chid) = true) ∧ ∀ (W : List (Bool × Asg)) ch st D,
  NodeTop I c.P c.Hs Ln (HasQ I (fun y A => ∃ w, (true, w) ∈ W ∧ J.CelX 0 y w ∧ Leaf.d4 w 176 = A) fun y => ∃ w, (false, w) ∈ W ∧ J.CelX 1 y w) ch st →
    (∀ w, (true, w) ∈ W → ∀ b < (parse (sec i.1 7)).NB, Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → AllK c.chid D → En D ch W
abbrev OutY := c.OutChain × (Ask → List ByteArray)
abbrev AttY := P3 TowerProofs.Rows.In (TowerProofs.Rows.In × TowerProofs.GSeal.Cell) (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell ((famX τ ρ adv).t i).κ2) Qd (TowerProofs.Rows.In × TowerProofs.ChildLayoutSteps.Cell) c.OutY
/-- the points of the three worlds, advice, two extractors -/
structure Pt3 (G K J U W : Type) where
  g : G
  k : K
  j : J
  ptr : TowerProofs.ReferenceVerifier.Tm → ℕ
  pa : Array TowerProofs.Q → ℕ
  X : U → Ob → ℕ → ℕ → TowerField.K
  Z : W → TLanes.Lv → List (ℕ × Asg)
abbrev Set3 (S : TowerProofs.FamilyFormats.St → Prop) := Pt3 TowerProofs.GSeal.ideal.Ω (wY i S).Ω wC.Ω TShort.LgShort ((famX τ ρ adv).t i).LgK
namespace Set3
variable {c i} {S : TowerProofs.FamilyFormats.St → Prop} (s : Set3 i S) (A : c.AttY i)
/-- the points carry the real functions; the extractors return decoded objects -/
def Ok : Prop := (TowerProofs.GSeal.gv s.g = TowerProofs.GSeal.ImagePinning.gB ∧ ⇑(s.k none) = TowerProofs.KeccakPerm.f ∧ TowerProofs.BlakeCipher.fwd (fun k => s.j (.inl k)) = TowerProofs.Rows.E) ∧ FTwoLanes.OneAttacker.Finds i s.X ∧ FindsY i s.Z
def seals (_s : Set3 i S) (x : c.OutY) : List Ob := x.1.2.2.flatMap (obsQ (opn i.1) x.2)
def ll (x : c.OutY) (u : TShort.LgShort) : TLanes.Lv := (s.seals x).flatMap fun e => tabs (e, s.X u e)
def rG (x : c.OutY) := FTwoLanes.OneAttacker.vG i s.ptr s.pa ([], s.seals x)
noncomputable def out : c.OutY := (A.p1 ((wY i S).ans s.k) (wC.ans s.j)).run (TowerProofs.GSeal.ideal.ans s.g)
/-! the play and the checks of what it gave, seen from each oracle -/
noncomputable def aG := (A.p1 ((wY i S).ans s.k) (wC.ans s.j)).bind s.rG
noncomputable def aK := (A.p2 (TowerProofs.GSeal.ideal.ans s.g) (wC.ans s.j) ∅).bind fun z => vY i (s.ll z.1 (TowerProofs.GSeal.ideal.log s.g (s.rG z.1) z.2))
noncomputable def aC := (A.p3 (TowerProofs.GSeal.ideal.ans s.g) ((wY i S).ans s.k) ∅ ∅).bind fun z => let L := s.ll z.1.1 (TowerProofs.GSeal.ideal.log s.g (s.rG z.1.1) z.1.2); vC (parse (sec i.1 7)).NB (s.Z ((wY i S).log s.k (vY i L) z.2) L)
noncomputable def DG := TowerProofs.GSeal.ideal.log s.g (s.aG A) ∅
noncomputable def DK := (wY i S).log s.k (s.aK A) ∅
noncomputable def DC := wC.log s.j (s.aC A) ∅
/-- the node accepts the chain under the real function, and the assignments decoded from DK, with DC, do not give the end -/
def Wins : Prop := let J := opn i.1; let x := s.out A; let W := s.Z (s.DK A) (s.ll x (s.DG A))
  CovA I c.P c.Hs Ln (stampQ J x.2 (J.preX s.ptr s.pa)) x.1.1 x.1.2.1 x.1.2.2 ∧ ¬ ((∀ w ∈ W, TL.DecK (hkX i) (s.DK A) w.1 w.2) ∧ En (s.DC A) x.1.1 (W.map fun w => (w.1 == 0, w.2)))
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX rG vY vC ll in
theorem logs : let L := s.ll (s.out A) (s.DG A); (∃ o, TowerProofs.GSeal.ideal.log s.g (s.rG (s.out A)) o = s.DG A) ∧ (∃ o, (wY i S).log s.k (vY i L) o = s.DK A) ∧ ∃ o, wC.log s.j (vC (parse (sec i.1 7)).NB (s.Z (s.DK A) L)) o = s.DC A :=
  P3.logs TowerProofs.GSeal.ideal (wY i S) wC s.g s.k s.j A s.rG (fun x u => vY i (s.ll x u)) fun x u v => vC (parse (sec i.1 7)).NB (s.Z v (s.ll x u))
variable {I Ln En s}
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.chkSeal Im.preX chkX Fam.Dec vC LeafDown DG DK DC out AllK in
theorem wins (F : c.FloY I Ln i En) (o : s.Ok) (w : Wins I Ln En s A) : ¬ Down1 τ ρ adv (s.DG A) i ∨ ¬ LeafDown i (s.DK A) ∨ ¬ AllK c.chid (s.DC A) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨u0, a⟩, ⟨w0, b⟩, _, d⟩ := s.logs A; obtain ⟨x, y⟩ := w.1; obtain ⟨_, _, ok⟩ := i.2
  obtain ⟨k, l⟩ := (o.2.2 _ (s.ll (s.out A) (s.DG A))).2 z.2.1
  have ck : ∀ p ∈ _, ∀ c, seen p (s.k none) c → TowerProofs.FamilyFormats.prim _ (· ∈ (wY i S).log s.k (vY i (s.ll (s.out A) (s.DG A))) w0) c := fun p m c n =>
    have ⟨v, t⟩ := (wY i S).log_seq s.k _ w0 _ (List.mem_map_of_mem m); ((liftS_ok _ _ S p s.k).2 v c n).imp fun _ y => ⟨t y.1, y.2⟩
  rw [b] at ck
  suffices cl : let W := (s.Z (s.DK A) (s.ll (s.out A) (s.DG A))).map fun w => (w.1 == 0, w.2); ∀ q ∈ (s.out A).1.2.2, CompiledCircuits.One (opn i.1) (s.out A).2 q ∧ ∀ e ∈ obsQ (opn i.1) (s.out A).2 q, Im.claimX (fun y a => ∃ w, (true, w) ∈ W ∧ (opn i.1).CelX 0 y w ∧ Leaf.d4 w 176 = a) (fun y => ∃ w, (false, w) ∈ W ∧ (opn i.1).CelX 1 y w) e by
    refine w.2 ⟨k, F.2.2 _ _ _ _ (y.mono ?_) (fun w m => d ▸ vC_ok o.1.2.2 _ w (mem0 m)) z.2.2⟩
    rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
    · exact s2 ▸ hasQ (I := I) (List.length_map encW ▸ (cl y v).1.1) (cl y v).2 c (s1 w)
    · cases List.mem_singleton.1 mb
      exact (hasOne (M := 8192) p (cl _ v).1 (cl _ v).2 _ (s2 c w)).imp_right (.imp fun _ z => ⟨.inl (List.prefix_iff_eq_take.1 s1 ▸ z.1), z.2⟩)
  intro W q v
  obtain ⟨n, u⟩ := TowerProofs.GSeal.ImagePinning.gd_ok ((show OP.run _ _ = true from x q v) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
  refine ⟨n, fun e t j h y m => ?_⟩
  have t' : e ∈ s.seals (s.out A) := List.mem_flatMap.2 ⟨q, v, t⟩
  obtain ⟨_, _, _, g⟩ := z.1 s.ptr s.pa e (by
    have y := OP.runs_of_calls (B := TowerProofs.GSeal.prim (· ∈ s.DG A)) TowerProofs.GSeal.ImagePinning.gB (chkX i.1 s.ptr s.pa e) fun c n => a ▸
      have ⟨v, r⟩ := TowerProofs.GSeal.ideal.log_seq s.g _ u0 _ (List.mem_map_of_mem t'); ((TowerProofs.GSeal.up_ok s.g _).2 v c (o.1.1 ▸ n)).imp fun _ y => ⟨r y.1, y.2⟩
    rwa [show (chkX i.1 s.ptr s.pa e).run TowerProofs.GSeal.ImagePinning.gB = true from (chkX_eq (okX_all ok).1.2).trans (Im.run_of (chksSeal_run _ u e t))] at y)
  obtain ⟨f, -, g, -, r⟩ := o.2.1 _ _ _ ⟨_, _, g⟩
  simp only [Prod.mk.injEq] at g; have n : e.2.2.1.length - e.2.1 = 2 * f.n := by have := f.len.1; rw [tSeal_k.2, g.2.1, g.2.2.1] at this; omega
  have mm : ((j % 2, y), s.X (s.DG A) e j) ∈ s.ll (s.out A) (s.DG A) := List.mem_flatMap.2 ⟨e, t', List.mem_map.2 ⟨(y, j), List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_take_of_lt h).trans m), rfl⟩⟩
  rw [g.2.2.1] at r; rw [n] at h ⊢; obtain ⟨p, r⟩ := r j h y m
  obtain ⟨w, w1, w2⟩ := l _ mm (Nat.mod_lt j two_pos) ⟨p.1, fun c v _ => ck _ (List.mem_flatMap.2 ⟨_, mm, List.mem_map_of_mem (List.mem_range.2 v)⟩) _ ⟨_, .head _, Prod.ext rfl ((congrFun o.1.2.1 _).trans (p.2 c v).symm)⟩⟩
  dsimp only at w1 w2; split
  · next d => rw [d] at w1 w2; exact ⟨_, r d, w, List.mem_map.2 ⟨_, w1, rfl⟩, w2.1, w2.2 rfl⟩
  · rw [show j % 2 = 1 by omega] at w1 w2; exact ⟨w, List.mem_map.2 ⟨_, w1, rfl⟩, w2.1⟩
end Set3
/-- S = the world of the permutation step, v = its weight. At most N seals, lists of l words, d calls a check under G. n = all calls of the attacker and of the three validators; each level is charged n or more, never a part of n -/
def OneV (S : TowerProofs.FamilyFormats.St → Prop) (v : ℝ) : Prop := (∀ ptr pa, ∃ s : Set3 i S, s.Ok ∧ s.ptr = ptr ∧ s.pa = pa) ∧
  ∀ s : Set3 i S, s.Ok → ∀ (Ω : Type) [Fintype Ω] (A : Ω → c.AttY i) (q N l d w : ℕ),
    (∀ o, P3.Dp (fun x => (s.seals x).length ≤ N ∧ ∀ e ∈ s.seals x, e.2.2.1.length ≤ l ∧ (chkX i.1 s.ptr s.pa e).Dp Any d) (A o) q) → (∀ j, (((famX τ ρ adv).t i).lf j).KP.ncall ≤ w) →
    let n := q + N * (d + l * (w + (parse (sec i.1 7)).NB)); ∀ nG nK nC : ℕ, n ≤ nG → nG ≤ nK → nK ≤ nC → (∀ o, (s.aG (A o)).Dp Any n ∧ (s.aK (A o)).Dp Any n ∧ (s.aC (A o)).Dp Any n) ∧
    (IH TowerProofs.GSeal.ideal (¬ Down1 τ ρ adv · i) (fun o => s.DG (A o)) nG → IH (wY i S) (¬ LeafDown i ·) (fun o => s.DK (A o)) nK → IH wC (¬ AllK c.chid ·) (fun o => s.DC (A o)) nC →
      (pr fun o => s.Wins I Ln En (A o)) ≤ cG 4 nG + (cW v nK + cC 160 nC))
/-- The end: weight 3/4 at the permutation step, 1/2 if the caps are not consecutive -/
def OneY : Prop := c.OneV I Ln i En (TowerProofs.FamilyFormats.IsStep κ0) (3 / 4) ∧ (gapX (opn i.1) = true → c.OneV I Ln i En (EndsX (opn i.1)) (1 / 2))
variable {c I Ln i En}
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Set3.Wins Down1 LeafDown chkX Im.mX mK vC Set3.DG Set3.DK Set3.DC Set3.seals HiddenChild.okAll OmPolyForm.omOk HiddenChild.checkAsk FTwoLanes.OneAttacker.Finds parse cW in
theorem oneV (F : c.FloY I Ln i En) {S v} (k : ∀ Q : ℕ, (TowerProofs.FamilyFormats.wS κ0 Lf.h0 S).Rare (¬ LeafDown i ·) ∅ Q (cW v Q)) : c.OneV I Ln i En S v := by
  refine ⟨fun ptr pa => ?_, fun s o Ω _ A q N l d w a e => ?_⟩
  · obtain ⟨g, a⟩ := @TowerProofs.IOP.Bal.surj _ _ (_) (_) ⟨fun _ => default⟩ _ TowerProofs.GSeal.gv_unif TowerProofs.GSeal.ImagePinning.gB; obtain ⟨y, b⟩ := TowerProofs.KeccakPerm.f_perm; obtain ⟨Z, z⟩ := findsY i; obtain ⟨C, r, -⟩ := TowerProofs.ByteImages.realC
    exact ⟨⟨g, fun _ => y, Sum.elim C fun _ => 1, ptr, pa, _, Z⟩, ⟨⟨a, b, r⟩, FTwoLanes.OneAttacker.finds i, z⟩, rfl, rfl⟩
  intro n nG nK nC _ _ _
  refine ⟨fun y => ?_, fun x y z => ?_⟩
  · have : n = q + (N * d + N * l * w + N * l * (parse (sec i.1 7)).NB) := by dsimp only [n]; ring
    have t := (a y).to (f := TowerProofs.GSeal.ideal.ans s.g) (g := (wY i S).ans s.k) (h := wC.ans s.j)
    have u : ∀ (x : c.OutY) D, ((s.seals x).length ≤ N ∧ ∀ e ∈ s.seals x, e.2.2.1.length ≤ l ∧ (chkX i.1 s.ptr s.pa e).Dp Any d) → (s.ll x D).length ≤ N * l := fun x D u => fm_len u.1 fun e m => by
      rw [tabs, List.length_map, List.length_zipIdx]; exact (List.length_take_le' ..).trans (u.2 e m).1
    have r : ∀ L : TLanes.Lv, L.length ≤ N * l → (vY i L).Dp Any (N * l * w) := fun L u => by
      refine OP.Dp.le (OP.Dp.seq (P := Any) (n := 1) ?_) ?_
      exact List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => .ask fun _ => .ret trivial)
      rw [mul_one, List.length_map]; exact fm_len u fun y _ => by simpa using e _
    exact ⟨(t.1.bind (m := N * d) fun _ x => (OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (x.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using x.1))).le (by omega), ((t.2.1 _).bind fun _ x => r _ (u _ _ x)).le (by omega),
      ((t.2.2 _ _).bind fun _ x => (dC _ _).le (Nat.mul_le_mul_right _ ((o.2.2 _ _).1.trans (u _ _ x)))).le (by omega)⟩
  have hd := capC (R := (¬ AllK c.chid ·)) (b := 160) (fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) F.2.1.1 F.2.1.2 l A b)) nC
  exact (TowerProofs.pr_or fun y => Set3.wins (A y) F o).trans (add_le_add (x.le (((FinGSeal 4).1 nG).imp fun _ => mt fun z => z i (of_decide_eq_true F.1).1)) ((TowerProofs.pr_or fun _ => id).trans (add_le_add (y.le (k nK)) (z.le hd))))
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.mX mK capX gapX EndsX LeafDown OneV in
theorem oneY (F : c.FloY I Ln i En) : c.OneY I Ln i En := by
  obtain ⟨_, _, o⟩ := i.2
  have m := (menu2 (hkX i) tSeal_k.1 (okX_all o).2.1.2.2 (fun j l => (of_decide_eq_true F.1).2.trans (mK_seal j l)) (fun _ => capX_eq) fun D z => leafDown (i := i) (D := D) z).1
  exact ⟨oneV F fun Q => (m Q).1, fun a => oneV F fun Q => (m Q).2 a⟩
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.disjSeal Im.CelX marginsX cellsX checkCWide EndX OneY RelE sec HiddenChild.okAll OmPolyForm.omOk AllK in
theorem relY_oneA (Ln) {d y f ct pin} {aL : ℕ → AdL τ ρ} (o : c.relY d y f ct aL pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB y = pin ∧
    ∃ i : (famX τ ρ fun _ => (f, ct)).ι, i.1 = y ∧ c.OneY (c.instQ n c.chid QuadByteHash.p12) Ln i (EndX d (c.dcK d.μ) n h) := by
  obtain ⟨-, k, n, h, p, i, rfl, -⟩ := relY_end Ln o; obtain ⟨-, a, -, -, b⟩ := relY_down Ln i o n h; obtain ⟨v, -, -, k, -⟩ := partX k
  exact ⟨n, h, p, i, rfl, oneY ⟨(Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).1, a, fun W ch st D p r z => b D z ch st W (p.mono fun _ => .mono
    (fun _ _ ⟨w, e, x, a⟩ => have ⟨_, t⟩ := celX_tab 0 two_pos (file_q (kidWide v).1).2.1 x; ⟨w, e, ⟨⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩, a⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two (exactG k) e.2⟩)⟩⟩
#print axioms relY_oneA
end CompiledCircuits.Cfg
