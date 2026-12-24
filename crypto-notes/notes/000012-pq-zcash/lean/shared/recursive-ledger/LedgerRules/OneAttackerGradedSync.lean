import LedgerRules.ReleaseForm
import TowerProofs.RealCipherCalls
import CompactSync.BoundedSyncEnd
/-! One end, for the syncing node. One attacker calls G, BLAKE3's cipher and Keccak-f and puts out a chain that the node accepts. Four logs are derived from the play; each call of BLAKE3 is counted once and logged twice (batch's world, child's world).
Four heuristics, each at all calls or more; the classical bounds add. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.P3
variable {A B C D E F C' D' β γ : Type} (t : C → C') (f : A → B) (g : C → D) (h : E → F)
/-- port b answers twice; the second answer is code -/
def fix (j : C → D') : P3 A B C (D × D') E F β → P3 A B C D E F β
  | ret x => ret x | a q k => a q fun y => fix j (k y) | b q k => b q fun y => fix j (k (y, j q)) | c q k => c q fun y => fix j (k y)
/-- seen from the second answer of port b -/
noncomputable def p4 : P3 A B C (D × D') E F β → Finset B → Finset D → Finset F → OP C' D' (((β × Finset B) × Finset D) × Finset F)
  | ret x, u, v, w => .ret (((x, u), v), w) | a q k, u, v, w => p4 (k (f q)) (insert (f q) u) v w
  | b q k, u, v, w => .ask (t q) fun y => p4 (k (g q, y)) u (insert (g q) v) w | c q k, u, v, w => p4 (k (h q)) u v (insert (h q) w)
theorem run4 (I : Ideal E F) (ω) (j : C' → D') (p : P3 A B C (D × D') E F β) : ∀ u v w, (p.p4 t f g (I.ans ω) u v w).run j = (((p.fix (j ∘ t)).p3 f g u v).run (I.ans ω), I.log ω ((p.fix (j ∘ t)).p3 f g u v) w) := by
  induction p with
  | ret => exact fun _ _ _ => rfl
  | a _ _ i | b _ _ i | c _ _ i => exact fun _ _ _ => i _ _ _ _
theorem Dp.four {P : β → Prop} {p : P3 A B C (D × D') E F β} {n} (j) (d : Dp P p n) : Dp P (p.fix j) n ∧ ∀ u v w, (p.p4 t f g h u v w).Dp (P ·.1.1.1) n := by
  induction d with
  | ret a => exact ⟨.ret a, fun _ _ _ => .ret a⟩
  | a _ i => exact ⟨.a fun y => (i y).1, fun _ _ _ => ((i _).2 _ _ _).le (by omega)⟩
  | b _ i => exact ⟨.b fun _ => (i _).1, fun _ _ _ => .ask fun _ => (i _).2 _ _ _⟩
  | c _ i => exact ⟨.c fun y => (i y).1, fun _ _ _ => ((i _).2 _ _ _).le (by omega)⟩
theorem logs4 (I : Ideal A B) (J : Ideal C D) (K : Ideal E F) (L : Ideal C' D') (g h k j) (p : P3 A B C (D × D') E F β) (r : β → OP A B γ) (s : β → Finset B → OP C D γ) (a : β → Finset B → Finset D → OP E F γ) (b : β → Finset B → Finset D → Finset F → OP C' D' γ) :
    let q := p.fix (L.ans j ∘ t); ∃ o, L.log j (b ((q.p1 (J.ans h) (K.ans k)).run (I.ans g)) (I.log g ((q.p1 (J.ans h) (K.ans k)).bind r) ∅) (J.log h ((q.p2 (I.ans g) (K.ans k) ∅).bind fun z => s z.1 (I.log g (r z.1) z.2)) ∅)
      (K.log k ((q.p3 (I.ans g) (J.ans h) ∅ ∅).bind fun z => let u := I.log g (r z.1.1) z.1.2; a z.1.1 u (J.log h (s z.1.1 u) z.2)) ∅)) o =
      L.log j ((p.p4 t (I.ans g) (J.ans h) (K.ans k) ∅ ∅ ∅).bind fun z => let u := I.log g (r z.1.1.1) z.1.1.2; let v := J.log h (s z.1.1.1 u) z.1.2; b z.1.1.1 u v (K.log k (a z.1.1.1 u v) z.2)) ∅ := by
  simp only [Ideal.log_bind, run2, run3, run4]; exact ⟨_, rfl⟩
end TowerProofs.P3
theorem TowerProofs.OP.Dp.seqDp {A B β : Type} {P : β → Prop} {n m} {r : List (TowerProofs.OP A B β)} (h : Dp (fun _ => True) (.seq r) m) : ∀ {l : List (TowerProofs.OP A B β)}, (∀ p ∈ l, Dp P p n) → Dp (fun _ => True) (.seq (l ++ r)) (l.length * n + m)
  | [], _ => h.le (Nat.le_add_left ..)
  | _ :: _, k => ((k _ (.head _)).bind fun _ _ => seqDp h fun p m => k p (.tail _ m)).le (by rw [List.length_cons, Nat.succ_mul]; omega)
namespace TowerProofs.ByteImages.FTwoLanes.EndTheorem.LeafPlacing
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (famA τ ρ adv).ι} {ptr : ReferenceVerifier.Tm → ℕ} {pa : Array Q → ℕ} {S : FamilyFormats.St → Prop}
  (X : TShort.LgShort → Ob → TLanes.Lv × List (List Dg × ByteArray)) (Y : ((famA τ ρ adv).t i).toBt.Lg → List (List Dg × ByteArray) → TLanes.Lv)
/-- all lane tables that X and Y decode for the objects of x -/
def LL (x : Blk) (u : TShort.LgShort) (v : ((famA τ ρ adv).t i).toBt.Lg) : TLanes.Lv := x.2.flatMap fun e => (X u e).1 ++ Y v (X u e).2
variable (i ptr pa) in
/-- at most N leaves and N objects, lists of l words, c calls a check under G -/
def Bd (N l c : ℕ) (x : Blk) : Prop := x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ l ∧ (chkAt i.1 ptr pa e).Dp Any c
variable (i) in
/-- Z returns few assignments, and on a good log those of DownKU -/
def FindsK (Z : ((famA τ ρ adv).t i).LgK → List (ℕ × ByteArray) → TLanes.Lv → List (ℕ × (ℕ → TowerField.K))) : Prop := ∀ D lf L, (Z D lf L).length ≤ lf.length + L.length ∧ (DownKU i D → (∀ w ∈ Z D lf L, DecK (hkA i) D w.1 w.2) ∧
  ∀ y, (opn i.1).Bare (FamilyFormats.zc (FamilyFormats.prim _ (· ∈ D))) lf y ∨ ((famA τ ρ adv).t i).EvBase (FamilyFormats.zc (FamilyFormats.prim _ (· ∈ D))) L y → ∃ w, (y.1, w) ∈ Z D lf L ∧ Cel (opn i.1) y.1 y.2 w)
theorem findsK : ∃ Z, FindsK i Z := ⟨fun D lf L => if k : DownKU i D then (k lf L).choose else [], fun D lf L => by
  dsimp only; split; exacts [⟨(‹DownKU i D› lf L).choose_spec.1, fun k => (k lf L).choose_spec.2⟩, ⟨Nat.zero_le _, fun k => absurd k ‹_›⟩]⟩
variable {X Y}
theorem ll_one {N l c x} (s : Small i X Y) (u : Bd i ptr pa N l c x) (D v) : ∀ e ∈ x.2, ((X D e).1 ++ Y v (X D e).2).length ≤ l + l * (opn i.1).nb := fun e m => by
  have := s.1 D e; have l := (u.2.2 e m).1; rw [List.length_append]; exact Nat.add_le_add (this.1.trans l) ((s.2 _ _).trans (Nat.mul_le_mul_right _ (this.2.trans l)))
attribute [local irreducible] opn gs tLanes pinF chkAt in
theorem dval {N l c w x} (s : Small i X Y) (b : ∀ j, ((opn i.1).kp j).hop.size ≤ w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) (u : Bd i ptr pa N l c x) : (vG i ptr pa x).Dp Any (N * c) ∧
    (∀ D, (vH i X x D).Dp Any (N * l * (opn i.1).R.op.size)) ∧ ∀ D v, (vK i X Y x D v).Dp Any (N * w + N * ((l + l * (opn i.1).nb) * w)) := by
  refine ⟨(OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (u.2.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using u.2.1)),
    fun _ => (OP.Dp.seq (P := Any) (List.forall_mem_flatMap.2 fun e _ => List.forall_mem_map.2 fun v _ => ?_)).le (Nat.mul_le_mul_right _ (fm_len u.2.1 fun e m => by simpa using (s.1 _ e).2.trans (u.2.2 e m).1)), fun D v => ?_⟩
  swap; rw [vK, List.map_append]
  refine OP.Dp.le (OP.Dp.seqDp (P := Any) (n := w) (OP.Dp.seq (P := Any) (n := 1) ?_) ?_) ?_
  exact List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => .ask fun _ => .ret trivial)
  refine List.forall_mem_map.2 (List.forall_mem_map.2 fun y _ => dK ?_)
  swap; rw [mul_one, List.length_map, List.length_map, List.length_map]; exact Nat.add_le_add (Nat.mul_le_mul_right _ u.1) (fm_len u.2.1 fun e m => fm_len (ll_one s u D v e m) fun y _ => by simpa using (b _).2)
  swap
  · rw [cli, GSeal.ImagePinning.gd]; split; swap; exact .ret trivial
    refine dH ?_; rw [nodeCheck]; split; exacts [run_dp _ _ _ _, .ret trivial]
  · rw [leaf, KeccakPrograms.ByteWires.check]; split; exacts [.ret trivial, (ph1_dp _ _ _).le (b _).1]
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt GotA Im.cli Im.leaf in
theorem core_found {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i S).Ω} (f : Finds i X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f) {x u0 v0 w0 u v w}
    (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ev : (wH i).log h (vH i X x u) v0 = v) (ew : (wK i S).log k (vK i X Y x u v) w0 = w) (r : ∀ e ∈ x.2, ((opn i.1).chk ((opn i.1).pre ptr pa) e).run gB = true) (z : DownI i u ∧ (opn i.1).DownC _ v) :
    let B := FamilyFormats.zc (FamilyFormats.prim ((famA τ ρ adv).t i).κ2 (· ∈ w)); (∀ b ∈ x.1, ((opn i.1).leaf b).run KeccakPerm.kL = true → ((opn i.1).leaf b).Runs (KeccakPrograms.ByteWires.onL B) true) ∧ ∀ o ∈ x.2, (opn i.1).claim (((famA τ ρ adv).t i).EvBase B (LL X Y x u v)) o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ch : ∀ e ∈ x.2, ∀ a ∈ (X u e).2, ∀ c ∈ ((opn i.1).cli a.1 a.2).calls Rows.E, prim _ (· ∈ v) c := fun e m a l c n => by
    subst ev; obtain ⟨v, s⟩ : ∃ v, (wH i).log h (BlakeCipher.up _ (fw ((opn i.1).cli a.1 a.2))) v ⊆ (wH i).log h (vH i X x u) v0 := (wH i).log_seq h _ v0 _ (List.mem_flatMap.2 ⟨e, m, List.mem_map_of_mem l⟩)
    rw [← eh, ← fw_calls] at n; obtain ⟨d, o, rfl⟩ := List.mem_map.1 n
    exact ((BlakeCipher.up_ok _ _ h _).2 v d o).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i S).log k (vK i X Y x u v) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i S).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftS_ok _ _ S p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ev ew
  refine ⟨fun b m e => e ▸ OP.runs_of_calls _ _ fun c n _ => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n), fun o s => ?_⟩
  have a := And.right <| f.1 _ _ (z.1 ptr pa o ((chkAt_eq i.2.el.1).trans (r o s) ▸ OP.runs_of_calls _ _ (cg o s)))
  have b := And.right <| f.2 _ _ ((z.2 (X u o).2).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  refine a.mono fun y q => ?_
  obtain ⟨l, ln, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := b y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (ch o s a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, List.mem_flatMap.2 ⟨o, s, p⟩, r.1, fun j n _ => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, s, List.mem_flatMap.2 ⟨_, p, List.mem_map_of_mem (List.mem_range.2 n)⟩⟩)) _ ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (r.2 j n).symm)⟩⟩
end TowerProofs.ByteImages.FTwoLanes.EndTheorem.LeafPlacing
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages CompiledCircuits.MaskedVerifierText
open TowerProofs (OP P3 pr)
open TowerProofs.ByteImages.FTwoLanes hiding vG vH vK wH wK Finds Small points small
open TowerProofs.ByteImages.FTwoLanes.EndTheorem (vG vH vK wH Finds Small points small)
open TowerProofs.ByteImages.FTwoLanes.EndTheorem.LeafPlacing (wK LL Bd FindsK core_found dval ll_one findsK)
noncomputable abbrev wC := TowerProofs.ChildLayoutSteps.bun.ideal
abbrev Qd := TowerProofs.Rows.In ⊕ {k // TowerProofs.ChildLayoutSteps.bun.Real k} × TowerProofs.Rows.Out
/-- a call of the cipher as a query of the child's world -/
noncomputable def tC : TowerProofs.BlakeCipher.Qc → Qd | .inl z => .inl (TowerProofs.ChildLayoutSteps.own z).1 | .inr q => .inr (⟨.inl q.1, rfl⟩, q.2)
/-- the blocks of the V assignments that call the child's slice -/
noncomputable def onC (NB : ℕ) (W : List (ℕ × Asg)) : List Asg := (W.filter (·.1 = 0)).flatMap fun w => ((List.range NB).map (RowChecker.blk w.2)).filter fun z => Slice (z 166) (z 167 &&& 0xff000000ff)
def inC (z : Asg) : TowerProofs.Rows.In := TowerProofs.BlakeCipher.mkIn (z 166) 0x1b00000040 (Leaf.d4 z 176) (Leaf.d4 z 168) (Leaf.d4 z 172)
noncomputable def vC (NB : ℕ) (W : List (ℕ × Asg)) : OP Qd (TowerProofs.Rows.In × TowerProofs.ChildLayoutSteps.Cell) Unit := OP.seq ((onC NB W).map fun z => .ask (tC (.inl (inC z))) fun _ => .ret ())
theorem dC (NB W) : (vC NB W).Dp Any (W.length * NB) := (OP.Dp.seq (P := Any) (n := 1) (List.forall_mem_map.2 fun _ _ => .ask fun _ => .ret trivial)).le (by
  rw [mul_one, List.length_map]; exact fm_len (List.length_filter_le ..) fun _ _ => (List.length_filter_le ..).trans (by simp))
theorem vC_ok {j : wC.Ω} (e : TowerProofs.BlakeCipher.fwd (fun k => j (.inl k)) = TowerProofs.Rows.E) {NB W} (D w) (m : (0, w) ∈ W) (b) (l : b < NB) (x : Leaf.Gate Leaf.RealLg (RowChecker.blk w b)) : Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ wC.log j (vC NB W) D))) (RowChecker.blk w b) := fun o =>
  (x o).imp fun hi y => ⟨by
    unfold Hy; split; swap; exact y.1
    next s =>
    have n : RowChecker.blk w b ∈ onC NB W := List.mem_flatMap.2 ⟨(0, w), List.mem_filter.2 ⟨m, rfl⟩, List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range.2 l), decide_eq_true s⟩⟩
    obtain ⟨v, u⟩ := wC.log_seq j _ D _ (List.mem_map_of_mem (f := fun z => OP.ask (tC (.inl (inC z))) fun _ => .ret ()) n)
    have r := y.1; rw [s.1] at r
    exact ⟨_, u (wC.calls_log j (.ask (tC (.inl (inC _))) fun _ => .ret ()) v (_, _) (.head _)), (Equiv.eq_symm_apply _).1 (((TowerProofs.ChildLayoutSteps.cell_own j (inC _)).trans (congrFun e (inC _))).trans (TowerProofs.BlakeCipher.real_E r (Equiv.apply_symm_apply ..)).symm)⟩, y.2⟩
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (c : Cfg) (I : Inst) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (En : Lg → List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop)
/-- what the test of an image gives beyond the tower: two distinct circuit ids, the tag of the lift, the child's text, and the floor: cells met in clear, their calls on the child's slice in a good log D, give the end En -/
def Flo : Prop := let J := opn i.1; cids J = true ∧ (I.cv DomainTagNumber.it ≠ Leaf.Z ∧ J.h = pq (I.cv DomainTagNumber.it)) ∧ (HiddenChild.okAll (HiddenChild.chid c.chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP c.chid) = true) ∧
  ∀ (W : List (ℕ × Asg)) ch st D, Play I c.P c.Hs Ln (fun y => ∃ w, (y.1, w) ∈ W ∧ Cel J y.1 y.2 w) ch st →
    (∀ w, (0, w) ∈ W → ∀ b < (parse (sec i.1 7)).NB, Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → AllK c.chid D → En D ch (W.map fun w => (w.1 == 0, w.2))
/-- a chain, its state, the stamps that the node was asked -/
abbrev OutChain := List (Blk W4 × List (Mt W4)) × St W4 (c.Hs.S W4) × List Ask
abbrev Att := P3 TowerProofs.Rows.In (TowerProofs.Rows.In × TowerProofs.GSeal.Cell) TowerProofs.BlakeCipher.Qc ((TowerProofs.Rows.In × TowerProofs.BlakeCipher.Cell ((famA τ ρ adv).t i).π) × TowerProofs.Rows.In × TowerProofs.ChildLayoutSteps.Cell) (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell ((famA τ ρ adv).t i).κ2) (c.OutChain × CutTop)
/-- the points of the four worlds, advice, three extractors -/
structure Pts (G H K J U V W : Type) where
  g : G
  h : H
  k : K
  j : J
  ptr : TowerProofs.ReferenceVerifier.Tm → ℕ
  pa : Array TowerProofs.Q → ℕ
  X : U → Ob → TLanes.Lv × Bs
  Y : V → Bs → TLanes.Lv
  Z : W → List (ℕ × ByteArray) → TLanes.Lv → List (ℕ × Asg)
abbrev Set4 (S : TowerProofs.FamilyFormats.St → Prop) := Pts TowerProofs.GSeal.ideal.Ω (wH i).Ω (wK i S).Ω wC.Ω TShort.LgShort ((famA τ ρ adv).t i).toBt.Lg ((famA τ ρ adv).t i).LgK
namespace Set4
variable {c i} {S : TowerProofs.FamilyFormats.St → Prop} (s : Set4 i S) (A : c.Att i)
/-- the points carry the real functions; the extractors return decoded objects, and few -/
def Ok : Prop := (TowerProofs.GSeal.gv s.g = TowerProofs.GSeal.ImagePinning.gB ∧ TowerProofs.BlakeCipher.fwd (TowerProofs.BlakeCipher.cph _ _ s.h) = TowerProofs.Rows.E ∧ ⇑(s.k none) = TowerProofs.KeccakPerm.f ∧ TowerProofs.BlakeCipher.fwd (fun k => s.j (.inl k)) = TowerProofs.Rows.E) ∧ Finds i s.X s.Y ∧ Small i s.X s.Y ∧ FindsK i s.Z
def blk (_s : Set4 i S) (x : c.OutChain × CutTop) : TowerProofs.ByteImages.FTwoLanes.Blk := (x.1.2.2.flatMap (lfs x.2), x.1.2.2.flatMap (obs (opn i.1) x.2))
noncomputable def wit (x : c.OutChain × CutTop) (u v w) := s.Z w (s.blk x).1 (LL s.X s.Y (s.blk x) u v)
noncomputable def A3 := A.fix (wC.ans s.j ∘ tC)
noncomputable def out : c.OutChain × CutTop := ((s.A3 A).p1 ((wH i).ans s.h) ((wK i S).ans s.k)).run (TowerProofs.GSeal.ideal.ans s.g)
/-! the play and the checks of what it gave, seen from each oracle -/
noncomputable def aG := ((s.A3 A).p1 ((wH i).ans s.h) ((wK i S).ans s.k)).bind fun x => vG i s.ptr s.pa (s.blk x)
noncomputable def aH := ((s.A3 A).p2 (TowerProofs.GSeal.ideal.ans s.g) ((wK i S).ans s.k) ∅).bind fun z => vH i s.X (s.blk z.1) (TowerProofs.GSeal.ideal.log s.g (vG i s.ptr s.pa (s.blk z.1)) z.2)
noncomputable def aK := ((s.A3 A).p3 (TowerProofs.GSeal.ideal.ans s.g) ((wH i).ans s.h) ∅ ∅).bind fun z => let x := s.blk z.1.1; let u := TowerProofs.GSeal.ideal.log s.g (vG i s.ptr s.pa x) z.1.2; vK i s.X s.Y x u ((wH i).log s.h (vH i s.X x u) z.2)
noncomputable def aC := (A.p4 tC (TowerProofs.GSeal.ideal.ans s.g) ((wH i).ans s.h) ((wK i S).ans s.k) ∅ ∅ ∅).bind fun z => let x := s.blk z.1.1.1; let u := TowerProofs.GSeal.ideal.log s.g (vG i s.ptr s.pa x) z.1.1.2
  let v := (wH i).log s.h (vH i s.X x u) z.1.2; vC (parse (sec i.1 7)).NB (s.wit z.1.1.1 u v ((wK i S).log s.k (vK i s.X s.Y x u v) z.2))
noncomputable def DG := TowerProofs.GSeal.ideal.log s.g (s.aG A) ∅
noncomputable def DH := (wH i).log s.h (s.aH A) ∅
noncomputable def DK := (wK i S).log s.k (s.aK A) ∅
noncomputable def DC := wC.log s.j (s.aC A) ∅
/-- the node accepts the chain under the real functions, and the assignments decoded from DK, with DC, do not give the end -/
def Wins : Prop := let J := opn i.1; let x := s.out A; let W := s.wit x (s.DG A) (s.DH A) (s.DK A)
  (Tops J x.2 ∧ CovA I c.P c.Hs Ln (stamp J x.2 (J.pre s.ptr s.pa)) x.1.1 x.1.2.1 x.1.2.2) ∧ ¬ ((∀ w ∈ W, TL.DecK (hkA i) (s.DK A) w.1 w.2) ∧ En (s.DC A) x.1.1 (W.map fun w => (w.1 == 0, w.2)))
attribute [local irreducible] opn Im.gs Im.tLanes pinF vG FTwoLanes.EndTheorem.vH vK vC blk wit in
theorem logs : let x := s.blk (s.out A); (∃ o, TowerProofs.GSeal.ideal.log s.g (vG i s.ptr s.pa x) o = s.DG A) ∧ (∃ o, (wH i).log s.h (vH i s.X x (s.DG A)) o = s.DH A) ∧ (∃ o, (wK i S).log s.k (vK i s.X s.Y x (s.DG A) (s.DH A)) o = s.DK A) ∧
    ∃ o, wC.log s.j (vC (parse (sec i.1 7)).NB (s.wit (s.out A) (s.DG A) (s.DH A) (s.DK A))) o = s.DC A :=
  have ⟨a, b, e⟩ := P3.logs TowerProofs.GSeal.ideal (wH i) (wK i S) s.g s.h s.k (s.A3 A) (fun x => vG i s.ptr s.pa (s.blk x)) (fun x => vH i s.X (s.blk x)) fun x => vK i s.X s.Y (s.blk x)
  ⟨a, b, e, P3.logs4 tC TowerProofs.GSeal.ideal (wH i) (wK i S) wC s.g s.h s.k s.j A (fun x => vG i s.ptr s.pa (s.blk x)) (fun x => vH i s.X (s.blk x)) (fun x => vK i s.X s.Y (s.blk x)) fun x u v w => vC (parse (sec i.1 7)).NB (s.wit x u v w)⟩
variable {I Ln En s}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Cel Im.pre Im.chk Im.leaf vG FTwoLanes.EndTheorem.vH vK vC DownI DownKU Im.DownU Im.DownC Im.claim DG DH DK DC out LL AllK in
theorem wins (F : c.Flo I Ln i En) (o : s.Ok) (w : Wins I Ln En s A) : ¬ DownI i (s.DG A) ∨ (¬ (opn i.1).DownU _ (s.DH A) ∨ ¬ DownKU i (s.DK A)) ∨ ¬ AllK c.chid (s.DC A) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, e⟩, _, d⟩ := s.logs A; obtain ⟨tp, x, y⟩ := w.1; have t := fun q m => Bool.and_eq_true_iff.1 (x q m)
  obtain ⟨p, r⟩ := core_found o.2.1 o.1.1 o.1.2.1 o.1.2.2.1 a b e (fun e m => have ⟨q, m, v⟩ := List.mem_flatMap.1 m; List.all_eq_true.1 (t q m).2 e v) ⟨z.1, z.2.1.1.wide.1⟩
  obtain ⟨k, l⟩ := (o.2.2.2 _ (s.blk (s.out A)).1 (LL s.X s.Y (s.blk (s.out A)) (s.DG A) (s.DH A))).2 z.2.1.2
  have cl : ∀ q ∈ (s.out A).1.2.2, ∀ e ∈ obs (opn i.1) (s.out A).2 q, (opn i.1).claim (fun y => ∃ w, (y.1, w) ∈ s.wit (s.out A) (s.DG A) (s.DH A) (s.DK A) ∧ Cel (opn i.1) y.1 y.2 w) e := fun q v e m => (r e (List.mem_flatMap.2 ⟨q, v, m⟩)).mono fun y z => l y (.inr z)
  refine w.2 ⟨k, F.2.2.2 _ _ _ _ (y.mono ?_) (d ▸ vC_ok o.1.2.2.2 _) z.2.2⟩
  rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
  · obtain ⟨z, z1, -⟩ := tp y
    exact s2 ▸ hasTop (cut := (s.out A).2) F.2.1.1 F.2.1.2 (by simp [z1]) (by simp [lfs, z1]) (cl y v) c (s1 w)
  · cases List.mem_singleton.1 mb; obtain ⟨z, z1, z2⟩ := tp (stmU b, ev)
    exact (hasU F.2.1.1 F.2.1.2 z2 p (cl _ v _ (by simp [obs, z1])) _ (s2 c w)).imp_right fun z => .inr (by rwa [← List.prefix_iff_eq_take.1 s1] at z)
end Set4
/-- S = the world of the step, b = the bound. n = all calls of the attacker and of the four validators; each level is charged n or more, never a part of n -/
def OneB (S : TowerProofs.FamilyFormats.St → Prop) (b : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop := let J := opn i.1; (∀ ptr pa, ∃ s : Set4 i S, s.Ok ∧ s.ptr = ptr ∧ s.pa = pa) ∧
  ∀ s : Set4 i S, s.Ok → ∀ (Ω : Type) [Fintype Ω] (A : Ω → c.Att i) (q N l d w : ℕ),
    (∀ o, P3.Dp (fun x => Bd i s.ptr s.pa N l d (s.blk x)) (A o) q) → (∀ j, (J.kp j).hop.size ≤ w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) →
    let n := q + N * (d + l * J.R.op.size + (1 + (l + l * J.nb)) * (w + (parse (sec i.1 7)).NB)); ∀ nG nH nK nC : ℕ, n ≤ nG → nG ≤ nH → nH ≤ nK → nK ≤ nC →
    (∀ o, (s.aG (A o)).Dp Any n ∧ (s.aH (A o)).Dp Any n ∧ (s.aK (A o)).Dp Any n ∧ (s.aC (A o)).Dp Any n) ∧
    (IH TowerProofs.GSeal.ideal (¬ DownI i ·) (fun o => s.DG (A o)) nG → IH (wH i) (¬ J.DownU _ ·) (fun o => s.DH (A o)) nH → IH (wK i S) (¬ DownKU i ·) (fun o => s.DK (A o)) nK → IH wC (¬ AllK c.chid ·) (fun o => s.DC (A o)) nC →
      (pr fun o => s.Wins I Ln En (A o)) ≤ b nG nH nK nC)
/-- The end at the margins of the image (shownU_all: weight 3/4 at the permutation step; shown_cap: 1/2) -/
def One : Prop := let J := opn i.1; ∀ S (C : Type) [Fintype C] [Nonempty C] (col : TowerProofs.FamilyFormats.St → C), Shown i S col → c.OneB I Ln i En S fun nG nH nK nC =>
  cG (mG J) nG + (cH (mH J) nH + TowerProofs.BlakeCipher.ρ ^ 2 * (nK * (1 / 2 ^ (128 + mK J)) + (1 - 1 / (2 * Fintype.card C)) * nK ^ 2 / 2 ^ 256) + cC eC nC)
/-- The end in closed numbers -/
def OneR : Prop := c.OneB I Ln i En (Ends (opn i.1)) fun nG nH nK nC => cG 4 nG + (cH 8 nH + cW (1 / 2) nK + cC 160 nC)
variable {c I Ln i En}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Set4.Wins DownI DownKU Im.DownU chkAt mG mH mK cids vG FTwoLanes.EndTheorem.vH vK vC Set4.DG Set4.DH Set4.DK Set4.DC Set4.blk HiddenChild.okAll OmPolyForm.omOk HiddenChild.checkAsk Finds FTwoLanes.EndTheorem.Small parse in
theorem one_of (F : c.Flo I Ln i En) : c.One I Ln i En := fun S C _ _ col p => by
  refine ⟨fun ptr pa => ?_, fun s o Ω _ A q N l d w a e => ?_⟩
  · obtain ⟨g, h, k, a⟩ := points i; obtain ⟨X, Y, b⟩ := small i; obtain ⟨Z, z⟩ := findsK (i := i); obtain ⟨C, r, -⟩ := TowerProofs.ByteImages.realC
    exact ⟨⟨g, h, k, Sum.elim C fun _ => 1, ptr, pa, X, Y, Z⟩, ⟨⟨a.1, a.2.1, a.2.2, r⟩, b.1, b.2, z⟩, rfl, rfl⟩
  intro n nG nH nK nC _ _ _ _
  refine ⟨fun y => ?_, fun x y z u => ?_⟩
  · have : n = q + (N * d + N * l * (opn i.1).R.op.size + (N * w + N * ((l + l * (opn i.1).nb) * w)) + (N + N * (l + l * (opn i.1).nb)) * (parse (sec i.1 7)).NB) := by dsimp only [n]; ring
    obtain ⟨t, u⟩ := (a y).four tC (TowerProofs.GSeal.ideal.ans s.g) ((wH i).ans s.h) ((wK i S).ans s.k) (wC.ans s.j ∘ tC)
    have t := t.to (f := TowerProofs.GSeal.ideal.ans s.g) (g := (wH i).ans s.h) (h := (wK i S).ans s.k); have v := fun x => dval (x := x) (N := N) (l := l) (c := d) (ptr := s.ptr) (pa := s.pa) o.2.2.1 e
    exact ⟨(t.1.bind fun _ x => (v _ x).1).le (by omega), ((t.2.1 _).bind fun _ x => (v _ x).2.1 _).le (by omega), ((t.2.2 _ _).bind fun _ x => (v _ x).2.2 _ _).le (by omega),
      ((u _ _ _).bind fun _ x => (dC _ _).le (Nat.mul_le_mul_right _ ((o.2.2.2 _ _ _).1.trans (Nat.add_le_add x.1 (fm_len x.2.1 (ll_one o.2.2.1 x _ _)))))).le (by omega)⟩
  have hb := ((FinGradedN i F.1).1 ∅ nH (fun _ m => (Finset.notMem_empty _ m).elim) fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim).1
  have hc := (FinGradedP i F.1).1 p ∅ nK s.k ((TowerProofs.Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  have hd := capC (R := (¬ AllK c.chid ·)) (b := eC) (fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) F.2.2.1.1 F.2.2.1.2 l A b)) nC
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (TowerProofs.pr_or fun y v => Set4.wins (A y) F o v).trans (add_le_add (x.le ((FinGraded.2.1 _ nG).imp fun _ => mt fun z => z i le_rfl)) ((TowerProofs.pr_or fun _ => id).trans (add_le_add ((TowerProofs.pr_or fun _ => id).trans (add_le_add (y.le hb) (z.le hc))) (u.le hd))))
attribute [local irreducible] opn mG mH mK gapped Set4.Wins IH Set4.aG Set4.aH Set4.aK Set4.aC Set4.Ok in
theorem One.rel (o : c.One I Ln i En) (s : (margins (opn i.1) && gapped (opn i.1)) = true) : c.OneR I Ln i En := by
  obtain ⟨s, a⟩ := Bool.and_eq_true_iff.1 s; obtain ⟨g, h, k⟩ := of_decide_eq_true s; have := zero_le_one.trans TowerProofs.BlakeCipher.rho1
  refine (o _ _ _ (shown_cap i a)).imp_right fun o s x Ω _ A q N l d w y z nG nH nK nC a b e f => (o s x Ω A q N l d w y z nG nH nK nC a b e f).imp_right fun t x y z u => (t x y z u).trans ?_
  rw [Fintype.card_unit, show (1 - 1 / (2 * (1 : ℕ)) : ℝ) = 1 / 2 by norm_num]; dsimp only [cG, cH, cW, eC]; gcongr; exacts [one_le_two, one_le_two, one_le_two, by omega]
/-- four steps at one number of calls: below 1 at 2^127.35 -/
theorem bits4 : let Q := 1.279 * 2 ^ 127; cG 4 Q + (cH 8 Q + cW (1 / 2) Q + cC 160 Q) < 1 := by simp only [cG, cH, cW, cC, TowerProofs.BlakeCipher.ρ]; set_option exponentiation.threshold 300 in norm_num
/-- from the last link -/
theorem flo_of {Φ : List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop} (e : ∀ b, exact (aB i.1 b).ex = true) (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB i.1 b) (cB i.1 b) (aB i.1 b)).Cell y w) ch st → Φ ch W) {W : List (ℕ × Asg)} {ch st}
    (y : Play I c.P c.Hs Ln (fun y => ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w) ch st) : Φ ch (W.map fun w => (w.1 == 0, w.2)) :=
  k ch st _ (NodeTop.mono (fun _ => HasTop.mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← cel_leaf i.1 b (e b)]; exact v⟩) y)
theorem mem0 {W : List (ℕ × Asg)} {w} (m : (true, w) ∈ W.map fun w => (w.1 == 0, w.2)) : (0, w) ∈ W := by
  obtain ⟨⟨_, _⟩, u, e⟩ := List.mem_map.1 m; obtain ⟨a, rfl⟩ := Prod.mk.inj e; cases eq_of_beq a; exact u
variable (Ln) {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin}
attribute [local irreducible] opn Im.gs Im.tLanes pinF okBase okGraded cids setB tie check checkP baseTop sec EndTop leafOf HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk StepCK EndK One StepsX Cel in
theorem imageGraded_oneA (o : c.imageGraded m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧
    ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.One (c.instQ n c.chid QuadByteHash.p12) Ln i (EndK d μ n h) := by
  obtain ⟨n, h, ⟨y, i, rfl, -⟩, -⟩ := imageGraded_know Ln o
  obtain ⟨w, p⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 p; have x := (partsCheck p).2; have F := fitInst n h c.chid QuadByteHash.p12
  have k := u; unfold checkC at k; simp only [Bool.and_eq_true] at k
  exact ⟨n, h, y, i, rfl, one_of ⟨(Bool.and_eq_true_iff.1 w).1, tagLift_it F v, ⟨k.1.2, (CompiledPolyTest.omOk_eq _).symm.trans k.2⟩, fun _ _ _ D z r t => flo_of (Φ := LastK i.1 d μ Ln n h)
    ((Bool.forall_bool (p := fun b => exact (aB i.1 b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (parts F (laneS v)).2.2.1).1, x⟩) (lastK Ln x) z D (fun w m => r w (mem0 m)) (stepCK Ln v u t)⟩⟩
attribute [local irreducible] margins gapped imageGraded One OneR okGraded in
theorem relGraded_oneA (o : c.relGraded m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.OneR (c.instQ n c.chid QuadByteHash.p12) Ln i (EndK d μ n h) :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, h, p, i, e, x⟩ := imageGraded_oneA Ln o; ⟨n, h, p.1, i, e, x.rel (e ▸ s)⟩
#print axioms imageGraded_oneA
#print axioms relGraded_oneA
end CompiledCircuits.Cfg
