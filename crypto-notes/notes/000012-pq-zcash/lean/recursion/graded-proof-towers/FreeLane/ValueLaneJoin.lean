import ValueLanes.LaneEndTheorem
/-! The join for lane V: one attacker, ONE number n of calls at every level, the bounds add. -/
set_option linter.deprecated false
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ Ω : Type} [Fintype Ω] {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (fam1 adv).ι) (rf : Rf ((tH i).vk 0)) (ptr : ReferenceVerifier.Tm → ℕ) (pa : Array Q → ℕ)
def GotH (D : (tH i).toBt.Lg) (V : List (List Dg × ByteArray)) (L : TLanes.Lv) : Prop := let t := (fam1 adv).t i
  L.length ≤ V.length * (opn i.1).nb ∧ ∀ y ∈ L, ∃ v ∈ V, ∃ f J, rf.Dec D f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)
noncomputable abbrev wH := ideal (tH i).π (hJ i)
noncomputable abbrev wK := (lV i).I
/-- lanes meet the rows of the item's program on logged calls of Keccak-f; for V, a witness of the cell is decoded from the log -/
def Ev (D : (lV i).Lg) (y : SliceQuantum.Ty) : Prop := (∃ ln, (((fam1 adv).t i).lf y.1).Row (FamilyFormats.prim (lV i).κ (· ∈ D)) y.2 ln) ∧ (y.1 = 0 → ∃ w, Lf.Dec i.2.2.lf D w ∧ Cel (opn i.1) 0 y.2 w)
variable (X : TShort.LgShort → Ob → TLanes.Lv × List (List Dg × ByteArray)) (Y : (tH i).toBt.Lg → List (List Dg × ByteArray) → TLanes.Lv)
/-- X, Y return DECODED evidence whenever the log decodes to some -/
def Finds : Prop := let I := opn i.1; let t := (fam1 adv).t i; let c := fun L V => I.claim fun y => t.EvBase RealK L y ∨ I.EvC RealB V y; let d := fun D V L => ∀ y, I.EvC (prim (tH i).π (· ∈ D)) V y → t.EvBase RealK L y
  (∀ D e, (∃ L V, Got i D e L V ∧ c L V e) → Got i D e (X D e).1 (X D e).2 ∧ c (X D e).1 (X D e).2 e) ∧ ∀ D V, (∃ L, GotH i rf D V L ∧ d D V L) → GotH i rf D V (Y D V) ∧ d D V (Y D V)
/-! the validators of the three games -/
def vG (x : Blk) := OP.seq (x.2.map fun e => GSeal.up (chkAt i.1 ptr pa e))
noncomputable def vH (x : Blk) (u : TShort.LgShort) := OP.seq (x.2.flatMap fun e => (X u e).2.map fun v => BlakeCipher.up (tH i).π (fw ((opn i.1).cli v.1 v.2)))
noncomputable def vK (x : Blk) (u : TShort.LgShort) (v : (tH i).toBt.Lg) := OP.seq ((x.1.map (fun b => lk ((opn i.1).leaf b)) ++ x.2.flatMap fun e => ((X u e).1 ++ Y v (X u e).2).flatMap fun y : SliceQuantum.Ty × (ℕ → TowerField.K) =>
  (List.range (((fam1 adv).t i).lf y.1.1).KP.ncall).map fun c => OP.ask (Sum.inl (KeccakPrograms.gate y.2 c).1) fun _ => .ret true).map (liftK (lV i).κ))
variable (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i).Ω) (A : P3 Rows.In (Rows.In × GSeal.Cell) Qc (Rows.In × BlakeCipher.Cell (tH i).π) (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell (lV i).κ) Blk)
noncomputable def out : Blk := (A.p1 ((wH i).ans h) ((wK i).ans k)).run (GSeal.ideal.ans g)
noncomputable def aG := (A.p1 ((wH i).ans h) ((wK i).ans k)).bind (vG i ptr pa)
noncomputable def aH := (A.p2 (GSeal.ideal.ans g) ((wK i).ans k) ∅).bind fun z => vH i X z.1 (GSeal.ideal.log g (vG i ptr pa z.1) z.2)
noncomputable def aK := (A.p3 (GSeal.ideal.ans g) ((wH i).ans h) ∅ ∅).bind fun z => let u := GSeal.ideal.log g (vG i ptr pa z.1.1) z.1.2; vK i X Y z.1.1 u ((wH i).log h (vH i X z.1.1 u) z.2)
/-- the block passes under the real hashes, and a listed word has no such evidence -/
def Wins : Prop := let x := out i g h k A; let e := fun y : SliceQuantum.Ty => Ev i ((wK i).log k (aK i ptr pa X Y g h A) ∅) y
  ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true ∧ ¬ ((∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o)
section
variable {i rf ptr pa X Y g h k} (f : Finds i rf X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f)
include f eg eh ek
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt Got t1 Im.cli Im.leaf in
theorem core {x u0 v0 w0 u v w} (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ev : (wH i).log h (vH i X x u) v0 = v) (ew : (wK i).log k (vK i X Y x u v) w0 = w) (r : ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true)
    (z : DownG adv u ∧ DownH rf v ∧ DownK i w) : let e := Ev i w; (∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ch : ∀ e ∈ x.2, ∀ a ∈ (X u e).2, ∀ c ∈ ((opn i.1).cli a.1 a.2).calls Rows.E, prim _ (· ∈ v) c := fun e m a l c n => by
    subst ev; obtain ⟨v, s⟩ : ∃ v, (wH i).log h (BlakeCipher.up _ (fw ((opn i.1).cli a.1 a.2))) v ⊆ (wH i).log h (vH i X x u) v0 := (wH i).log_seq h _ v0 _ (List.mem_flatMap.2 ⟨e, m, List.mem_map_of_mem l⟩)
    rw [← eh, ← fw_calls] at n; obtain ⟨d, o, rfl⟩ := List.mem_map.1 n
    exact ((BlakeCipher.up_ok _ _ h _).2 v d o).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i).log k (vK i X Y x u v) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftK_ok _ _ p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ev ew
  have E : ∀ y : SliceQuantum.Ty, (∃ ln, (((fam1 adv).t i).lf y.1).Row (FamilyFormats.prim (lV i).κ (· ∈ w)) y.2 ln) → Ev i w y := fun y ⟨l, q⟩ => ⟨⟨l, q⟩, fun e => z.2.2 _ _ (e ▸ q :)⟩
  refine ⟨fun b m => E _ ?_, fun o s => ?_⟩
  · obtain ⟨q, -⟩ := gd_ok (r ▸ run_runs gB _); have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 q b m)
    have := (show ((opn i.1).leaf b).run KeccakPerm.kL = true by unfold Im.leaf; exact y.2) ▸ OP.runs_of_calls (B := KeccakPrograms.ByteWires.onL (FamilyFormats.prim (lV i).κ (· ∈ w))) _ _ fun c n => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n)
    unfold Im.leaf at this; exact row_of (kp_eq _ _ (of_decide_eq_true y.1)).2 this
  have a := And.right <| f.1 _ _ (z.1 i ptr pa o ((chkAt_eq i.2.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 o s)) ▸ OP.runs_of_calls _ _ (cg o s)))
  have b := And.right <| f.2 _ _ ((z.2.1 (X u o).2).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  refine a.mono fun y q => E y ?_
  obtain ⟨l, ln, p, r⟩ : ((fam1 adv).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := b y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (ch o s a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨_, r.1, fun j n => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, s, List.mem_flatMap.2 ⟨_, p, List.mem_map_of_mem (List.mem_range.2 n)⟩⟩)) _ ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (r.2 j n).symm)⟩⟩
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre vG vH vK DownG DownK DownH Im.claim Im.block in
theorem wins (w : Wins i ptr pa X Y g h k A) : ¬ DownG adv (GSeal.ideal.log g (aG i ptr pa h k A) ∅) ∨ ¬ DownH rf ((wH i).log h (aH i ptr pa X g k A) ∅) ∨ ¬ DownK i ((wK i).log k (aK i ptr pa X Y g h A) ∅) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ := P3.logs GSeal.ideal (wH i) (wK i) g h k A (vG i ptr pa) (vH i X) (vK i X Y)
  exact w.2 (core f eg eh ek a b c w.1 z)
end
theorem points : ∃ (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i).Ω), GSeal.gv g = gB ∧ fwd (cph _ _ h) = Rows.E ∧ ⇑(k none) = KeccakPerm.f :=
  have ⟨g, a⟩ := @IOP.Bal.surj _ _ (_) (_) ⟨fun _ => default⟩ _ GSeal.gv_unif gB; have ⟨_, b, c⟩ := realC; have ⟨o, c⟩ := c _ (hJ i); have ⟨z, d⟩ := KeccakPerm.f_perm; ⟨g, o, fun _ => z, a, c ▸ b, d⟩
def Small : Prop := (∀ u e, (X u e).1.length ≤ e.2.2.1.length ∧ (X u e).2.length ≤ e.2.2.1.length) ∧ ∀ v V, (Y v V).length ≤ V.length * (opn i.1).nb
attribute [local irreducible] opn gs tLanes pinF Im.claim Fam2.Dec in
theorem small : ∃ X Y, Finds i rf X Y ∧ Small i X Y := by
  have s : ∀ {α : Type} {p q r : α → Prop} (z : α), r z → (∀ x, p x → r x) → ∃ y, ((∃ x, p x ∧ q x) → p y ∧ q y) ∧ r y := fun z a b => (Classical.em _).elim (fun ⟨x, u, v⟩ => ⟨x, fun _ => ⟨u, v⟩, b x u⟩) fun n => ⟨z, (n ·|>.elim), a⟩
  choose X a using fun D (e : Ob) => s (p := fun p : TLanes.Lv × _ => Got i D e p.1 p.2) (q := fun p => (opn i.1).claim (fun y => ((fam1 adv).t i).EvBase RealK p.1 y ∨ (opn i.1).EvC RealB p.2 y) e)
    (r := fun p => p.1.length ≤ e.2.2.1.length ∧ p.2.length ≤ e.2.2.1.length) ([], []) ⟨Nat.zero_le _, Nat.zero_le _⟩ fun _ ⟨x, _, _, u, _, v, w, _⟩ => have l : x.L.length = e.2.2.1.length := congrArg (·.2.2.1.length) u; ⟨v.1.trans_eq l, w.trans_eq l⟩
  choose Y b using fun D V => s (p := GotH i rf D V) (q := fun L => ∀ y, (opn i.1).EvC (prim _ (· ∈ D)) V y → ((fam1 adv).t i).EvBase RealK L y) (r := fun L => L.length ≤ V.length * (opn i.1).nb) [] (Nat.zero_le _) fun _ x => x.1
  exact ⟨X, Y, ⟨fun D e ⟨l, v, g⟩ => (a D e).1 ⟨(l, v), g⟩, fun D V => (b D V).1⟩, fun D e => (a D e).2, fun D V => (b D V).2⟩
variable {i rf X Y}
attribute [local irreducible] opn gs tLanes pinF chkAt in
/-- q calls of A; blocks of at most N objects and lists of N words, c calls a check under G; w bounds the op lists and calls of the leaf programs -/
theorem calls {ptr pa g h k A q N c w} (s : Small i X Y) (a : P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) A q)
    (b : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((fam1 adv).t i).lf j).KP.ncall ≤ w) : (aG i ptr pa h k A).Dp Any (N * c + q) ∧ (aH i ptr pa X g k A).Dp Any (N * N * (opn i.1).R.op.size + q) ∧
    (aK i ptr pa X Y g h A).Dp Any ((N + N * ((N + N * (opn i.1).nb) * w)) * w + q) := by
  refine ⟨(a.to (f := GSeal.ideal.ans g)).1.bind fun x u => (OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (u.2.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using u.2.1)),
    ((a.to (g := (wH i).ans h)).2.1 _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_flatMap.2 fun e _ => List.forall_mem_map.2 fun v _ => ?_)).le (Nat.mul_le_mul_right _ (fm_len u.2.1 fun e m => by simpa using (s.1 _ e).2.trans (u.2.2 e m).1)),
    ((a.to (h := (wK i).ans k)).2.2 _ _).bind fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y _ => dK ?_,
      List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => (OP.Dp.ask fun _ => .ret trivial).le (b 0).1⟩))).le (Nat.mul_le_mul_right _ ?_)⟩
  · rw [cli, GSeal.ImagePinning.gd]; split; swap; exact .ret trivial
    refine dH ?_; rw [nodeCheck]; split; exacts [run_dp _ _ _ _, .ret trivial]
  · rw [leaf, KeccakPrograms.ByteWires.check]; split; exacts [.ret trivial, (ph1_dp _ _ _).le (b _).1.le]
  · rw [List.length_map, List.length_append, List.length_map]
    exact Nat.add_le_add u.1 (fm_len u.2.1 fun e m => fm_len (by have := s.1 (GSeal.ideal.log g (vG i ptr pa x.1.1) x.1.2) e; have l := (u.2.2 e m).1; rw [List.length_append]; exact Nat.add_le_add (this.1.trans l) ((s.2 _ _).trans (Nat.mul_le_mul_right _ (this.2.trans l)))) fun y _ => by simpa using (b _).2)
attribute [local irreducible] opn gs tLanes pinF Wins DownG DownK DownH t1 okA aG aH aK chkAt in
theorem OneY {ptr pa r} (oa : okA (opn i.1) (adv i.1).1 (adv i.1).2 r = true) (er : r ((tH i).vk 0) = rf.ref) {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i).Ω} (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f) (f : Finds i rf X Y) (s : Small i X Y) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((fam1 adv).t i).lf j).KP.ncall ≤ w) :
    let n := q + (N * c + N * N * (opn i.1).R.op.size + (N + N * ((N + N * (opn i.1).nb) * w)) * w); n ≤ 2 ^ 130 →
    (∀ o, (aG i ptr pa h k (A o)).Dp Any n ∧ (aH i ptr pa X g k (A o)).Dp Any n ∧ (aK i ptr pa X Y g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownG adv ·) (fun o => GSeal.ideal.log g (aG i ptr pa h k (A o)) ∅) n → IH (wH i) (¬ DownH rf ·) (fun o => (wH i).log h (aH i ptr pa X g k (A o)) ∅) n →
      IH (wK i) (¬ DownK i ·) (fun o => (wK i).log k (aK i ptr pa X Y g h (A o)) ∅) n → (pr fun o => Wins i ptr pa X Y g h k (A o)) ≤
      n * (1 / 2 ^ 132) + n ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * n ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132) + 3 / 4 * n ^ 2 / 2 ^ 256))) := by
  intro n l
  refine ⟨fun o => ?_, fun a b c => ?_⟩
  · have := calls (ptr := ptr) (pa := pa) (g := g) (h := h) (k := k) s (d o) e
    exact ⟨this.1.le (by omega), this.2.1.le (by omega), this.2.2.le (by omega)⟩
  have F := OneFin (τ := Unit) (ρ := Unit) (adv := adv)
  have hb := ((F.2.2.2 i).2.2 rf).1 _ oa er ∅ n (fun _ m => (Finset.notMem_empty _ m).elim) (fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim) (by simpa using l)
  have hc := (F.2.2.2 i).1 ∅ n k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) (fun _ m => (Finset.notMem_empty _ m).elim) (by simpa using l)
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c => wins (A c) f eg eh ek).trans (add_le_add (a.le (F.2.1 n)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
#print axioms OneY
#print axioms small
#print axioms points
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
