import DigestLedgerStamps.ExactPoolEquality
/-! Upgrades: every branch has its own registered circuits, kind, depth and constants; net (which fixes the hash keys) and a (the public words of the Hankel matrix that commitments apply to their masks) stay. The rule that h lies in the branch of t enters only as "h and t have one depth". Padded block roots are an instance of the layout rule (padded_root). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C C' : CEnv} {l : List Qy}
def Same (C C' : CEnv) : Prop := C.net = C'.net ∧ C.a = C'.a
namespace Same
variable (h : Same C C')
include h
theorem symm : Same C' C := ⟨h.1.symm, h.2.symm⟩
theorem eH : Cell.H C.G = Cell.H C'.G := by funext s m; unfold Cell.H Cell.kd; simp only [CEnv.G, CEnv.par, h.1]
theorem eIn : Cell.comIn C.G = Cell.comIn C'.G := by
  have : ∀ s q, Cell.hank C.G q s = Cell.hank C'.G q s := by intro s; induction s with
    | nil => exact fun _ => rfl
    | cons x s ih => intro q; simp only [Cell.hank, ih]; simp only [CEnv.G, CEnv.par, h.2]
  funext m s; simp only [Cell.comIn, this]
theorem eCom : Cell.Com C.G = Cell.Com C'.G := by funext d m s; show Cell.H _ d (Cell.comIn _ m s) = Cell.H _ d (Cell.comIn _ m s); rw [h.eH, h.eIn]
theorem eQ : comQ C.G = comQ C'.G := by funext d m s; simp only [comQ, h.eH, h.eIn]
theorem eEv : ev C.G = ev C'.G := by funext q; simp only [ev, h.eH]
theorem eCm : Cell.cmOf C.G = Cell.cmOf C'.G := by funext a b c d e; simp only [Cell.cmOf, h.eH, h.eCom]
theorem inj (J : Inj C.G l) : Inj C'.G l := ⟨by rw [← h.eH]; exact J.inj, by rw [← h.eEv]; exact J.td⟩
theorem eVC : VC C l = VC C' l := by unfold VC; rw [h.eQ, h.eCom, h.eH]
theorem eVL : VL C l = VL C' l := by unfold VL; rw [h.eVC, h.eH]
theorem eRC : RC C l = RC C' l := by unfold RC; rw [h.eQ, h.eCom, h.eH]
theorem eTL : TL C l = TL C' l := by unfold TL; rw [h.eRC, h.eH]
theorem eMade : Made C l = Made C' l := by unfold Made Out; rw [h.eQ, h.eCm, h.eEv]
theorem ePol (g i) (A : CAct) : A.pol (C.par g i) = A.pol (C'.par g i) := by simp only [Cell.Act.pol, H_par, h.eH]; rfl
theorem eOw (g i) (A : CAct) : A.ow (C.par g i) = A.ow (C'.par g i) := by simp only [Cell.Act.ow, H_par, Com_par, h.eH, h.eCom, h.ePol]
theorem ePk (g i) (A : CAct) : A.pk (C.par g i) = A.pk (C'.par g i) := by simp only [Cell.Act.pk, H_par, Com_par, h.eH, h.eCom, h.eOw]
theorem eLam (g i) (A : CAct) : A.lam (C.par g i) = A.lam (C'.par g i) := by simp only [Cell.Act.lam, Cell.cmOf, H_par, Com_par, h.eH, h.eCom, h.ePk]
theorem eNf : nfO C = nfO C' := by funext o; simp only [nfO, Cell.Act.nf, Cell.Act.k, Com_par, h.eCom, h.eLam]
theorem eLamO : lamO C = lamO C' := by funext o; exact h.eLam ..
theorem eOpens : Opens C l = Opens C' l := by
  funext g A
  simp only [Opens, openQ, Cell.Act.polIn, Cell.Act.lamIn, Cell.Act.owIn, Cell.Act.pkIn, Cell.Act.cmIn, Cell.Act.k, Cell.cmOf, H_par, Com_par, comIn_par, comQ_par,
    h.eH, h.eCom, h.eIn, h.eQ, h.ePol, h.eOw, h.ePk, h.eLam]; rfl
theorem eTree : ∀ k f o, tree C k f o = tree C' k f o
  | 0, _, _ => rfl
  | k+1, f, o => by simp only [tree, h.eH, eTree k]
theorem eTreeQ : ∀ k f o, treeQ C k f o = treeQ C' k f o
  | 0, _, _ => rfl
  | k+1, f, o => by simp only [treeQ, h.eTree, eTreeQ k]
end Same
def Rt (C : CEnv) (l : List Qy) (L : List Dg) (d : Nat) (r : Dg) : Prop := emptyQ ∈ l ∧ ∃ f, r = tree C d f 0 ∧ (∀ y ∈ treeQ C d f 0, y ∈ l) ∧ ∀ i, f i ∈ L ∨ f i = ev C.G emptyQ
structure UI (C : CEnv) (l : List Qy) (dep : Nat → Nat) (s : CLed) (ops : List Op) : Prop where
  filed : ops.map (nfO C) = s.filed
  src : ∀ o ∈ ops, Opens C l o.1 o.2 ∧ (o.2.val = 0 ∨ lamO C o ∈ s.leaves)
  pool : s.pool + ((ops.map (·.2.val)).sum : Nat) = ((s.leaves.map (VL C l)).sum : Nat)
  roots : ∀ i k, s.ctx[i]? = some k → Rt C l s.leaves (dep i) k.1
def TI (C : CEnv) (l : List Qy) (s : CLed) : Prop := (s.leaves.map (TL C l)).Nodup ∧
    (∀ x, .inl x ∈ s.leaves.map (TL C l) → x ∈ s.filed) ∧ (∀ t j, .inr (t, j) ∈ s.leaves.map (TL C l) → t < s.ctx.length) ∧ ∀ y ∈ s.leaves, Made C l y
theorem UI.tr (h : Same C C') {dep s ops} (I : UI C l dep s ops) : UI C' l dep s ops :=
  ⟨h.eNf ▸ I.filed, by rw [← h.eOpens, ← h.eLamO]; exact I.src, h.eVL ▸ I.pool, by have := I.roots; simp only [Rt, h.eTree, h.eTreeQ, h.eEv] at this ⊢; exact this⟩
theorem TI.tr (h : Same C C') {s} (I : TI C l s) : TI C' l s := by unfold TI at *; rw [← h.eTL, ← h.eMade]; exact I
theorem roots_snoc {p : Nat → Dg × Nat → Prop} {X : List (Dg × Nat)} {x} (a : ∀ i k, X[i]? = some k → p i k) (b : p X.length x) : ∀ i k, (X ++ [x])[i]? = some k → p i k := by
  intro i k e
  by_cases z : i < X.length
  · exact a i k (by rwa [List.getElem?_append_left z] at e)
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : i = X.length := by simp at this; omega
    simp at e; exact e ▸ b
section
variable (J : Inj C.G l)
include J
theorem ui_step (ok : C.ok) {dep s e} (I : UI C l dep s s.acts) (c : CCore C s e) (q : ∀ y ∈ evQ C s e, y ∈ l) (d1 : dep s.ctx.length = C.depth)
    (d2 : ∀ t, e = .tx t → dep t.h = C.depth) : UI C l dep (capply C s e) (capply C s e).acts := by
    have up : ∀ N i k, s.ctx[i]? = some k → Rt C l (s.leaves ++ N) (dep i) k.1 :=
      fun N i k m => (I.roots i k m).imp_right fun ⟨f, a, b, c⟩ => ⟨f, a, b, fun i => (c i).imp_left (List.mem_append_left _)⟩
    have us : ∀ N, ∀ o ∈ s.acts, Opens C l o.1 o.2 ∧ (o.2.val = 0 ∨ lamO C o ∈ s.leaves ++ N) :=
      fun N o m => (I.src o m).imp_right fun z => z.imp_right (List.mem_append_left _)
    have p := I.pool
    cases e with
    | openOnly => exact ⟨I.filed, I.src, I.pool, I.roots⟩
    | close m x lay b cl =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      obtain ⟨-, -, c2, -, -, -, -, c7, -⟩ := c
      show UI C l dep _ s.acts
      refine ⟨I.filed, us _, ?_, roots_snoc (up _) ?_⟩
      · simp only [capply, CLed.mints, List.map_append, List.sum_append, mint_sum J _ _ c2 q.2.1]; omega
      · rw [d1]; refine ⟨q.1, _, rfl, q.2.2, fun i => ?_⟩
        simp only [List.getD]; cases z : lay[i]? with
        | none => exact .inr rfl
        | some y => exact c7 y (List.mem_of_getElem? z)
    | tx t =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      obtain ⟨c1, -, -, c4, c5, c6⟩ := c
      obtain ⟨em, f, f1, f2, f3⟩ := I.roots t.h (s.c t.h) (by simp [CLed.c, List.getD, show t.h < s.ctx.length by omega])
      rw [d2 t rfl] at f1 f2
      obtain ⟨i1, i2, i3, i4⟩ := cells_loc J ok f1 f2 c5.1 0 _ (by omega) c6 q.1
      rw [show (capply C s (.tx t)).acts = s.acts ++ opsOf t.cells by simp [CLed.acts, capply]]
      refine ⟨by rw [List.map_append, I.filed, i2]; rfl, List.forall_mem_append.2 ⟨us _, fun o m => ⟨(i1 o m).1, (i1 o m).2.imp_right fun e => ?_⟩⟩, ?_, up _⟩
      · obtain ⟨i, e⟩ := e
        refine List.mem_append_left _ (e ▸ (f3 i).resolve_right fun z => ?_)
        have w := (i1 o m).1; simp only [Opens, openQ, List.forall_mem_append, List.forall_mem_cons] at w
        have z := e.trans z
        rw [lamO, Cell.Act.lam, H_par] at z
        cases J.inj w.1.1.1.2.1 em z
      · obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil c1
        obtain ⟨R, -, bal⟩ := i4 c (by rw [ec]; rfl)
        have st := ((if_pos rfl).mp R.start).2.1
        have fee := R.act0.A1.2.2.2.2 rfl
        have e1 : (t.stmt C (s.c t.h) 0 c).pub.toInt = t.pub := by
          show (BitVec.ofInt 64 t.pub).toInt = _; rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
        have e2 : (t.stmt C (s.c t.h) 0 c).phi.toNat = t.phi C (s.c t.h).2 := nn (by omega)
        rw [e1] at st; rw [e2] at fee; rw [← i3] at bal
        have v0 : VC C l c.cm0 = c.u.a0.v'.toNat := by rw [ec] at i3; exact (List.cons.inj i3).1
        have oq := q.2
        simp only [capply, List.map_append, List.sum_append]
        generalize t.phi C (s.c t.h).2 = phi at *
        obtain ⟨N, eN⟩ : ∃ N, t.cms = c.cm0 :: N := ⟨_, by rw [CTx.cms, ec]; rfl⟩
        rw [show (t.cells.flatMap fun c => [c.cm0, c.cm1]) = t.cms from rfl] at bal
        rw [eN] at oq bal ⊢
        simp only [outQ, List.forall_mem_cons, List.forall_mem_map] at oq
        have tl : N.map (fun y => VL C l (ev C.G (leafQ y 0 0 0 0))) = N.map (VC C l) := List.map_congr_left fun y m => VL_leaf J (oq.2 y m)
        simp only [outQ, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, tl, VL_leaf J oq.1] at bal ⊢
        rw [nn (k := phi) (by omega), if_pos (by decide)]; omega
theorem ti_step (ok : C.ok) {s e} (I : TI C l s) (c : CCore C s e) (f : CFresh s e) (q : ∀ y ∈ evQ C s e, y ∈ l) : TI C l (capply C s e) := by
    obtain ⟨i1, i2, i3, i4⟩ := I
    cases e with
    | openOnly => exact ⟨i1, i2, i3, i4⟩
    | close m x lay b cl =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      have e := mint_tag J c.1 0 m (by have := c.2.1; omega) q.2.1
      simp only [TI, capply, CLed.mints, List.map_append, e, List.length_append, List.length_singleton]
      refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 ((List.nodup_range' 1).imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_,
        List.forall_mem_append.2 ⟨i4, List.forall_mem_map.2 (mint_made _ _ q.2.1)⟩⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 n; subst z; exact Nat.lt_irrefl _ (i3 _ _ p)
      · rcases List.mem_append.1 p with p | p
        · exact i2 x p
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
      · rcases List.mem_append.1 p with p | p
        · have := i3 t j p; omega
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z; omega
    | tx t =>
      simp only [evQ, List.forall_mem_append] at q
      obtain ⟨r1, r2, r3⟩ := cells_rho J ok 0 _ c.2.2.2.2.2 q.1
      have e := out_tag J _ q.2
      rw [show t.cms.map (RC C l) = t.nfs from r1] at e
      simp only [TI, capply, List.map_append, e]
      refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 (f.1.imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_,
        List.forall_mem_append.2 ⟨i4, List.forall_mem_map.2 ?_⟩⟩
      · obtain ⟨i, m, rfl⟩ := List.mem_map.1 n; subst z; exact (f.2 i m).2 (i2 _ p)
      · rcases List.mem_append.1 p with p | p
        · exact List.mem_append_left _ (i2 x p)
        · obtain ⟨i, m, z⟩ := List.mem_map.1 p; cases z; exact List.mem_append_right _ m
      · rcases List.mem_append.1 p with p | p
        · exact i3 t j p
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
      · obtain ⟨c0, cs, ec⟩ := List.exists_cons_of_ne_nil c.1
        have r3 := r3 c0 (by rw [ec]; rfl) rfl
        obtain ⟨N, eN⟩ : ∃ N, t.cms = c0.cm0 :: N := ⟨_, by rw [CTx.cms, ec]; rfl⟩
        rw [show (t.cells.flatMap fun c => [c.cm0, c.cm1]) = t.cms from rfl] at r2
        have oq := q.2
        rw [eN] at oq r2 ⊢
        simp only [outQ, List.forall_mem_cons, List.forall_mem_map] at oq r2 ⊢
        exact ⟨.inl ⟨_, _, r3, oq.1, rfl⟩, fun y m => .inl ⟨_, 0, r2.2 y m, oq.2 y m, rfl⟩⟩
theorem exact_of {dep s ops} (I : UI C l dep s ops) (T : TI C l s) (fn : s.filed.Nodup) : Exact C s l := by
  obtain ⟨t1, -, -, t4⟩ := T
  have nb : s.leaves.Nodup := (List.pairwise_map.1 t1).imp fun ne e => ne (congrArg _ e)
  have nf : (ops.map (nfO C)).Nodup := I.filed ▸ fn
  have nl : (ops.map (lamO C)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at nf ⊢
    exact nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).1 e)
  have iff : ∀ o : Op, Opens C l o.1 o.2 → (lamO C o ∈ ops.map (lamO C) ↔ nfO C o ∈ s.filed) := fun o h => by
    rw [← I.filed]; simp only [List.mem_map]
    exact ⟨fun ⟨a, m, e⟩ => ⟨a, m, (nullifier_names_leaf J (I.src _ m).1 h).1 e⟩, fun ⟨a, m, e⟩ => ⟨a, m, (nullifier_names_leaf J (I.src _ m).1 h).2 e⟩⟩
  refine ⟨nb, t4, VL C l, fun y => decide (y ∉ ops.map (lamO C)), ?_, fun v a b c m amt p q => ?_, fun c mu t j q => VL_leaf J q, fun o h => VL_open J h, fun y => ?_, fun o h => ?_⟩
  · have a := sum_split (VL C l) (fun y => decide (y ∉ ops.map (lamO C))) s.leaves
    have b := sum_le (VL C l) (s.leaves.filter fun y => !decide (y ∉ ops.map (lamO C))) (ops.map (lamO C)) (nb.filter _) fun x m => .inr (by simpa only [decide_not, Bool.not_not, decide_eq_true_eq] using (List.mem_filter.1 m).2)
    have c := sum_le (VL C l) (ops.map (lamO C)) (s.leaves.filter fun y => !decide (y ∉ ops.map (lamO C))) nl (List.forall_mem_map.2 fun o m =>
      (I.src o m).2.imp (fun z => (VL_open J (I.src o m).1).trans z) fun z => List.mem_filter.2 ⟨z, by simp only [decide_not, Bool.not_not, decide_eq_true_eq]; exact List.mem_map_of_mem m⟩)
    have d : (ops.map (lamO C)).map (VL C l) = ops.map (·.2.val) := by rw [List.map_map]; exact List.map_congr_left fun o m => VL_open J (I.src o m).1
    rw [d] at b c
    have p := I.pool; omega
  · rw [VL_leaf J q, if_pos (by decide)]; exact congrArg (· - _) (VC_cm (g := 0) (i := 0) J p)
  · simp only [decide_eq_false_iff_not, Decidable.not_not]
    refine ⟨fun m => ?_, fun ⟨o, h, e, m⟩ => e ▸ (iff o h).2 m⟩
    obtain ⟨o, a, rfl⟩ := List.mem_map.1 m
    exact ⟨o, (I.src o a).1, rfl, (iff o (I.src o a).1).1 m⟩
  · rw [decide_eq_true_eq, iff o h]
end
/-- Cs t: the environment of height t -/
inductive UReach (Cs : Nat → CEnv) : CLed → List Qy → Prop
  | init : UReach Cs {} []
  | step {s l} (e) : UReach Cs s l → CCore (Cs s.ctx.length) s e → CFresh s e → (∀ t, e = .tx t → (Cs t.h).depth = (Cs s.ctx.length).depth) →
      UReach Cs (capply (Cs s.ctx.length) s e) (l ++ evQ (Cs s.ctx.length) s e)
theorem UReach.of {s} (r : CReach C s l) : UReach (fun _ => C) s l := by
  induction r with
  | init => exact .init
  | step e _ c f ih => exact .step e ih c f fun _ _ => rfl
theorem u_nodup {Cs s} (r : UReach Cs s l) : s.filed.Nodup := by
  induction r with
  | init => exact .nil
  | step e _ _ f _ ih =>
    cases e with
    | tx t => exact List.nodup_append.2 ⟨ih, f.1, fun a m b n e => (f.2 b n).2 (e ▸ m)⟩
    | _ => exact ih
theorem u_inv {Cs : Nat → CEnv} (J : Inj C.G l) (h : ∀ t, Same C (Cs t)) (ok : ∀ t, (Cs t).ok) {s l'} (r : UReach Cs s l') (q : ∀ y ∈ l', y ∈ l) :
    UI C l (fun t => (Cs t).depth) s s.acts ∧ TI C l s := by
  induction r with
  | init => exact ⟨⟨rfl, nofun, rfl, by simp⟩, by simp [TI]⟩
  | @step s _ e _ c f d ih =>
    rw [List.forall_mem_append] at q
    obtain ⟨I, T⟩ := ih q.1
    have h := h s.ctx.length
    exact ⟨(ui_step (h.inj J) (ok _) (I.tr h) c q.2 rfl d).tr h.symm, (ti_step (h.inj J) (ok _) (T.tr h) c f q.2).tr h.symm⟩
theorem u_short {Cs s} (r : UReach Cs s l) : ∀ q ∈ l, q.2.length ≤ 40 := by
  induction r with
  | init => simp
  | step e _ _ _ _ ih =>
    refine List.forall_mem_append.2 ⟨ih, ?_⟩; cases e with
    | openOnly => simp [evQ]
    | close => exact List.forall_mem_cons.2 ⟨by simp [emptyQ], List.forall_mem_append.2 ⟨short_mint _ _, short_tree _ _⟩⟩
    | tx t => refine List.forall_mem_append.2 ⟨short_cells _ _, ?_⟩; cases t.cms <;> simp [outQ, leafQ, D.l]
/-- The exact pool equality and distinct leaves across upgrades, depth changes included (unpruned nullifier set) -/
theorem upgrades {Cs : Nat → CEnv} (h : ∀ t, Same C (Cs t)) (ok : ∀ t, (Cs t).ok) {s} (r : UReach Cs s l) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ Exact C s (l ++ x) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := List.forall_mem_append.2 ⟨u_short r, wx⟩
  have J : Inj C.G (l ++ x) := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  obtain ⟨I, T⟩ := u_inv J h ok r fun _ m => List.mem_append_left _ m
  exact exact_of J I T (u_nodup r)
/-- The conclusion of spent_once_cr across upgrades (unpruned nullifier set) -/
theorem spent_once_u {Cs : Nat → CEnv} (h : ∀ t, Same C (Cs t)) (ok : ∀ t, (Cs t).ok) {s} (r : UReach Cs s l) :
    CR C.G l ∨ (∃ u, tdQ u ∈ l ∧ ev C.G (tdQ u) = Z) ∨ ((s.acts.map (lamO C)).Nodup ∧ ∀ o ∈ s.acts, o.2.val = 0 ∨ lamO C o ∈ s.leaves) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := u_short r
  have J : Inj C.G l := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  have I := (u_inv J h ok r fun _ m => m).1
  have nf : (s.acts.map (nfO C)).Nodup := I.filed ▸ u_nodup r
  rw [List.Nodup, List.pairwise_map] at nf ⊢
  exact ⟨nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).1 e), fun o m => (I.src o m).2⟩
end Link
#print axioms Link.upgrades
#print axioms Link.spent_once_u
