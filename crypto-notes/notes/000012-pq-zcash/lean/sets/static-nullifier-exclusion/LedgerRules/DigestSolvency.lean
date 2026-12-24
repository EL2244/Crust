import LedgerRules.DigestConsensusModel
import CellSpec.CellSoundness
/-! Solvency and nullifier_names_leaf on digests of the standard mode. The only exceptions are a collision under one public key and a preimage of zero (the simulation trapdoor). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C : CEnv} {l : List Qy}
structure Inj (G : Cell.Par) (l : List Qy) : Prop where
  inj : ∀ {d a b}, (d, a) ∈ l → (d, b) ∈ l → Cell.H G d a = Cell.H G d b → a = b
  td : ∀ {u}, tdQ u ∈ l → ev G (tdQ u) ≠ Z
abbrev Op := (Nat × Nat) × CAct
def Opens (C : CEnv) (l : List Qy) (g : Nat × Nat) (A : CAct) : Prop := ∀ y ∈ openQ (C.par g.1 g.2) A, y ∈ l
open Classical in
noncomputable def VC (C : CEnv) (l : List Qy) (y : Dg) : Nat :=
  if c : ∃ m, ∃ s, (∀ q ∈ comQ C.G "cm" m s, q ∈ l) ∧ y = Cell.Com C.G "cm" (Cell.H C.G "cm" m) s then (c.choose.getD 1 0).toNat else 0
open Classical in
noncomputable def VL (C : CEnv) (l : List Qy) (y : Dg) : Nat :=
  if c : ∃ m, ("leaf", m) ∈ l ∧ y = Cell.H C.G "leaf" m then (if (c.choose.getD 4 0).toNat = 0 then VC C l (ofL c.choose) - (c.choose.getD 5 0).toNat else (c.choose.getD 5 0).toNat) else 0
theorem sum_le (V : Dg → Nat) : ∀ S L : List Dg, S.Nodup → (∀ x ∈ S, V x = 0 ∨ x ∈ L) → (S.map V).sum ≤ (L.map V).sum
  | [], _, _, _ => by simp
  | x :: S, L, n, h => by
    rw [List.nodup_cons] at n; rw [List.forall_mem_cons] at h
    rcases h.1 with z | m
    · simpa [z] using sum_le V S L n.2 h.2
    · have := sum_le V S (L.erase x) n.2 fun y hy => (h.2 y hy).imp_right fun q => (List.mem_erase_of_ne fun e : y = x => n.1 (e ▸ hy)).2 q
      rw [((List.perm_cons_erase m).map V).sum_nat]; simp only [List.map_cons, List.sum_cons]; omega
abbrev lamO (C : CEnv) (o : Op) : Dg := o.2.lam (C.par o.1.1 o.1.2)
abbrev nfO (C : CEnv) (o : Op) : Dg := o.2.nf (C.par o.1.1 o.1.2)
def opsOf (cs : List CC) : List Op := cs.flatMap fun c => [((c.alg.1, c.id), c.u.a0), ((c.alg.2, c.id), c.u.a1)]
/-- the actions of all accepted transactions, each with its algorithm and circuit -/
def CLed.acts (s : CLed) : List Op := s.acc.flatMap fun a => opsOf a.2.2.cells
section
variable (J : Inj C.G l)
include J
theorem inj2 {g i g' i' d a b} (p : (d, a) ∈ l) (q : (d, b) ∈ l) (e : Cell.H (C.par g i) d a = Cell.H (C.par g' i') d b) : a = b := J.inj p q (by rwa [H_par, H_par] at e)
theorem com1 {g i g' i' d m m' s s'} (p : (d, Cell.comIn (C.par g i) m s) ∈ l) (q : (d, Cell.comIn (C.par g' i') m' s') ∈ l)
    (e : Cell.Com (C.par g i) d m s = Cell.Com (C.par g' i') d m' s') : m = m' := by
  rw [comIn_par] at p q; rw [Com_par, Com_par] at e
  exact ((Cell.com_bind e).resolve_right fun c => c.1 (J.inj p q c.2)).1
theorem com2 {g i g' i' d m m' s s'} (p : ∀ y ∈ comQ (C.par g i) d m s, y ∈ l) (q : ∀ y ∈ comQ (C.par g' i') d m' s', y ∈ l)
    (e : Cell.Com (C.par g i) d (Cell.H (C.par g i) d m) s = Cell.Com (C.par g' i') d (Cell.H (C.par g' i') d m') s') : m = m' := by
  simp only [comQ, List.forall_mem_cons] at p q; exact inj2 J p.1 q.1 (com1 J p.2.1 q.2.1 e)
theorem VC_cm {g i v a b s c} (m : ∀ y ∈ comQ (C.par g i) "cm" (cmM v a b c) s, y ∈ l) : VC C l (Cell.cmOf (C.par g i) v a b s c) = v.toNat := by
  have k : ∃ m, ∃ t, (∀ q ∈ comQ C.G "cm" m t, q ∈ l) ∧ Cell.cmOf (C.par g i) v a b s c = Cell.Com C.G "cm" (Cell.H C.G "cm" m) t :=
    ⟨cmM v a b c, s, comQ_par C g i ▸ m, by rw [Cell.cmOf, Com_par, H_par]; rfl⟩
  obtain ⟨t, p, e⟩ := k.choose_spec
  rw [VC, dif_pos k, ← com2 J m p e]; rfl
theorem VL_leaf {c a b u v} (m : leafQ c a b u v ∈ l) : VL C l (ev C.G (leafQ c a b u v)) = if a.toNat = 0 then VC C l c - b.toNat else b.toNat := by
  have k : ∃ m, ("leaf", m) ∈ l ∧ ev C.G (leafQ c a b u v) = Cell.H C.G "leaf" m := ⟨_, m, rfl⟩
  rw [VL, dif_pos k, ← J.inj m k.choose_spec.1 k.choose_spec.2]; rfl
theorem VL_open {o : Op} (h : Opens C l o.1 o.2) : VL C l (lamO C o) = o.2.val := by
  simp only [Opens, openQ, List.forall_mem_append, List.forall_mem_cons] at h
  have := VL_leaf J h.1.1.1.2.1
  rw [VC_cm J h.2] at this
  rw [lamO, Cell.Act.lam, H_par]; refine this.trans ?_
  unfold Cell.Act.val; cases o.2.mode <;> rfl
/-- nullifier_names_leaf on digests -/
theorem nullifier_names_leaf {o o' : Op} (h : Opens C l o.1 o.2) (h' : Opens C l o'.1 o'.2) : lamO C o = lamO C o' ↔ nfO C o = nfO C o' := by
  simp only [Opens, openQ, List.forall_mem_append, List.forall_mem_cons] at h h'
  refine ⟨fun e => ?_, fun e => com1 J h.1.1.1.2.2.1 h'.1.1.1.2.2.1 e⟩
  have a := Cell.l_inj (inj2 J h.1.1.1.2.1 h'.1.1.1.2.1 e)
  have b := com2 J h.2 h'.2 a.1
  simp only [Cell.Act.cmIn, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, true_and] at b
  have b := Cell.l_inj (Cell.l_inj b.2).2
  have c := Cell.l_inj (com2 J h.1.2 h'.1.2 (Cell.l_inj1 b.2))
  have d := Cell.l_inj (com2 J h.1.1.2 h'.1.1.2 c.1)
  simp only [nfO, Cell.Act.nf, Cell.Act.k, Com_par, show o.2.lam _ = o'.2.lam _ from e, d.1, b.1, Cell.l_inj1 c.2]
theorem path_in {g i leaf f p} : ∀ k o, (∀ j < k, ("nt", Cell.nodeIn (C.par g i) leaf p j) ∈ l) → (∀ y ∈ treeQ C k f o, y ∈ l) →
    Cell.Member (C.par g i) k leaf p (tree C k f o) → ∃ i, leaf = f i
  | 0, o, _, _, m => ⟨o, m⟩
  | k+1, o, a, b, m => by
    simp only [treeQ, List.forall_mem_cons, List.forall_mem_append] at b
    have e := inj2 J (a k (by omega)) b.1 m
    have a' := fun j (h : j < k) => a j (by omega)
    unfold Cell.nodeIn at e; split at e
    · exact path_in k _ a' b.2.2 (Cell.l_inj1 (Cell.l_inj e).2)
    · exact path_in k _ a' b.2.1 (Cell.l_inj e).1
theorem acc_rel' (ok : C.ok) {g id y x' x u} (a : C.Acc g id y x' u) (e : (⟨y 1, y 2, y 3, y 4⟩ : Dg) = Cell.Hstmt (C.par g.1 id) x.l)
    (q1 : stmtQ x' ∈ l) (q2 : stmtQ x ∈ l) (q3 : tdQ u ∈ l) : Cell.PerCellCircuits.Rel2 (C.par g.1 id) (C.par g.2 id) (C.Vf g.1 id) (C.Vf g.2 id) x u := by
  rcases (ok.sound _ _ _ _ _ a).native x e with r | ⟨a, b⟩ | r
  · exact r
  · exact absurd (inj2 J q1 q2 b) a
  · rw [H_par] at r; exact absurd r (J.td q3)
theorem step_loc {g id V x a nf cm A s s' f} (S : Cell.Step (C.par g id) V x a nf cm A s s') (q : ∀ y ∈ actQ (C.par g id) nf A, y ∈ l)
    (r : x.root = tree C C.depth f 0) (tq : ∀ y ∈ treeQ C C.depth f 0, y ∈ l) :
    (Opens C l (g, id) A ∧ (A.val = 0 ∨ ∃ i, lamO C ((g, id), A) = f i)) ∧ nfO C ((g, id), A) = nf ∧ VC C l cm = A.v'.toNat := by
  simp only [actQ, List.forall_mem_append] at q
  refine ⟨⟨q.1.1, or_iff_not_imp_left.2 fun z => ?_⟩, S.S1.2.2.1, by rw [S.O.1, VC_cm J q.1.2]⟩
  have m := S.S2.resolve_left z
  have q3 := q.2
  rw [if_neg z] at q3; rw [r] at m
  exact path_in J _ _ (fun j h => q3 _ (List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩)) tq m
theorem cells_loc (ok : C.ok) {t : CTx} {k : Dg × Nat} {f} (r : k.1 = tree C C.depth f 0) (tq : ∀ y ∈ treeQ C C.depth f 0, y ∈ l) (hm : t.cells.length ≤ 2048) :
    ∀ i cs, i + cs.length = t.cells.length → t.Cells C k i cs → (∀ y ∈ t.cellsQ C k i cs, y ∈ l) →
    (∀ o ∈ opsOf cs, Opens C l o.1 o.2 ∧ (o.2.val = 0 ∨ ∃ i, lamO C o = f i)) ∧ (opsOf cs).map (nfO C) = (cs.flatMap fun c => [c.nf0, c.nf1]) ∧
    (cs.flatMap fun c => [c.cm0, c.cm1]).map (VC C l) = (opsOf cs).map (·.2.v'.toNat) ∧
    ∀ c ∈ cs.head?, Cell.PerCellCircuits.Rel2 (C.par c.alg.1 c.id) (C.par c.alg.2 c.id) (C.Vf c.alg.1 c.id) (C.Vf c.alg.2 c.id) (t.stmt C k i c) c.u ∧ (i ≠ 0 → ∀ y ∈ comQ (C.par c.alg.1 c.id) "lk" (Cell.lkW c.u.s0) c.u.saltIn, y ∈ l) ∧
      c.u.s0.u + ((opsOf cs).map (·.2.val)).sum = 2 ^ 62 + ((opsOf cs).map (·.2.v'.toNat)).sum
  | _, [], _, _, _ => by simp [opsOf]
  | i, c :: cs, n, ⟨⟨a1, a2, a3⟩, b, c'⟩, q => by
    simp only [CTx.cellsQ, cellQ, List.forall_mem_append, List.forall_mem_cons, List.length_cons] at q n
    obtain ⟨⟨⟨q1, q2, q3, -⟩, ⟨⟨q4, q6⟩, q7⟩, q8⟩, q5⟩ := q
    have R := acc_rel' J ok a2 a3 q1 q2 q3
    obtain ⟨x1, x2, x3⟩ := step_loc J R.act0 q4 r tq
    obtain ⟨y1, y2, y3⟩ := step_loc J R.act1 q6 r tq
    obtain ⟨i1, i2, i3, i4⟩ := cells_loc ok r tq hm (i + 1) cs (by omega) c' q5
    have ei : ∀ j c, j ≤ 2048 → (t.stmt C k j c).i.toNat = j := fun j c h => nn (by omega)
    have em : (t.stmt C k i c).m.toNat = t.cells.length := nn (by omega)
    have nz : ∀ j c, j ≤ 2048 → j ≠ 0 → (t.stmt C k j c).i ≠ 0 := fun j c h z e => z ((ei j c h).symm.trans (congrArg BitVec.toNat e))
    have oc : opsOf (c :: cs) = ((c.alg.1, c.id), c.u.a0) :: ((c.alg.2, c.id), c.u.a1) :: opsOf cs := rfl
    simp only [oc, List.forall_mem_cons, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, i2, i3, List.sum_cons]
    refine ⟨⟨x1, y1, i1⟩, congr (congrArg _ x2) (congrArg (· :: _) y2), congr (congrArg _ x3) (congrArg (· :: _) y3), ?_⟩
    rintro _ ⟨⟩
    refine ⟨R, fun z => ?_, ?_⟩
    · rw [if_neg (nz i c (by omega) z)] at q7; exact q7
    · have b0 := R.act0.B; have b1 := R.act1.B; have fin := R.fin
      rw [ei i c (by omega), em] at fin q8
      cases cs with
      | nil => rw [if_pos (by simpa using n)] at fin; have := fin.1; simp only [opsOf, List.flatMap_nil, List.map_nil, List.sum_nil]; omega
      | cons c2 cs =>
        simp only [List.length_cons] at n
        rw [if_neg (by omega)] at fin q8
        obtain ⟨R2, lq, s⟩ := i4 c2 rfl
        have st := R2.start
        rw [if_neg (nz _ _ (by omega) (by omega))] at st
        have e : Cell.link _ c.u.saltOut c.u.s2 = Cell.link _ c2.u.saltIn c2.u.s0 := fin.symm.trans ((b c2 rfl).trans st.1)
        have e := congrArg BitVec.toNat (List.cons.inj (com2 J q8 (lq (by omega)) e)).1
        have := st.2.1
        rw [nn (by omega), nn (by omega)] at e; omega
theorem mint_sum {t} : ∀ j (m : List (Nat × Dg)), (∀ x ∈ m, 0 < x.1 ∧ x.1 < 2 ^ 51) → (∀ y ∈ mintQ t j m, y ∈ l) →
    (((mintQ t j m).map (ev C.G)).map (VL C l)).sum = (m.map (·.1)).sum
  | _, [], _, _ => rfl
  | j, (mu, c) :: m, b, q => by
    simp only [mintQ, List.forall_mem_cons] at q b
    simp only [mintQ, List.map_cons, List.sum_cons, mint_sum _ m b.2 q.2, VL_leaf J q.1]
    rw [nn (k := mu) (by omega)]; rfl
omit J in
structure DI (C : CEnv) (l : List Qy) (s : CLed) (ops : List Op) : Prop where
  filed : ops.map (nfO C) = s.filed
  src : ∀ o ∈ ops, Opens C l o.1 o.2 ∧ (o.2.val = 0 ∨ lamO C o ∈ s.leaves)
  pool : s.pool + ((ops.map (·.2.val)).sum : Nat) = ((s.leaves.map (VL C l)).sum : Nat)
  roots : ∀ k ∈ s.ctx, emptyQ ∈ l ∧ ∃ f, k.1 = tree C C.depth f 0 ∧ (∀ y ∈ treeQ C C.depth f 0, y ∈ l) ∧ ∀ i, f i ∈ s.leaves ∨ f i = ev C.G emptyQ
theorem di_reach (ok : C.ok) {s l'} (r : CReach C s l') (q : ∀ y ∈ l', y ∈ l) : DI C l s s.acts := by
  induction r with
  | init => exact ⟨rfl, nofun, rfl, by simp⟩
  | @step s _ e _ c _ ih =>
    rw [List.forall_mem_append] at q
    have I := ih q.1
    have q := q.2
    have up : ∀ N, ∀ k ∈ s.ctx, emptyQ ∈ l ∧ ∃ f, k.1 = tree C C.depth f 0 ∧ (∀ y ∈ treeQ C C.depth f 0, y ∈ l) ∧ ∀ i, f i ∈ s.leaves ++ N ∨ f i = ev C.G emptyQ :=
      fun N k m => (I.roots k m).imp_right fun ⟨f, a, b, c⟩ => ⟨f, a, b, fun i => (c i).imp_left (List.mem_append_left _)⟩
    have us : ∀ N, ∀ o ∈ s.acts, Opens C l o.1 o.2 ∧ (o.2.val = 0 ∨ lamO C o ∈ s.leaves ++ N) :=
      fun N o m => (I.src o m).imp_right fun z => z.imp_right (List.mem_append_left _)
    have p := I.pool
    cases e with
    | openOnly => exact ⟨I.filed, I.src, I.pool, I.roots⟩
    | close m x lay b cl =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      obtain ⟨-, -, c2, -, -, -, -, c7, -⟩ := c
      show DI C l _ s.acts
      refine ⟨I.filed, us _, ?_, List.forall_mem_append.2 ⟨up _, List.forall_mem_singleton.2 ⟨q.1, _, rfl, q.2.2, fun i => ?_⟩⟩⟩
      · simp only [capply, CLed.mints, List.map_append, List.sum_append, mint_sum J _ _ c2 q.2.1]; omega
      · simp only [List.getD]; cases z : lay[i]? with
        | none => exact .inr rfl
        | some y => exact c7 y (List.mem_of_getElem? z)
    | tx t =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      obtain ⟨c1, -, -, c4, c5, c6⟩ := c
      obtain ⟨em, f, f1, f2, f3⟩ := I.roots (s.c t.h) (by simp [CLed.c, List.getD, show t.h < s.ctx.length by omega])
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
theorem solvent (ok : C.ok) {s l'} (r : CReach C s l') (q : ∀ y ∈ l', y ∈ l) (os : List Op) (n : (os.map (lamO C)).Nodup)
    (h : ∀ o ∈ os, Opens C l o.1 o.2 ∧ lamO C o ∈ s.leaves ∧ nfO C o ∉ s.filed) : ((os.map (·.2.val)).sum : Nat) ≤ s.pool := by
  have I := di_reach J ok r q
  generalize s.acts = ops at I
  have nf : (ops.map (nfO C)).Nodup := I.filed ▸ filed_nodup r
  have := sum_le (VL C l) ((os ++ ops).map (lamO C)) s.leaves ?_ ?_
  · rw [List.map_map, List.map_congr_left (f := VL C l ∘ lamO C) (g := (·.2.val)) fun o m => VL_open J ((List.mem_append.1 m).elim (fun m => (h o m).1) fun m => (I.src o m).1)] at this
    have p := I.pool
    simp only [List.map_append, List.sum_append] at this; omega
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨n, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map] at nf ⊢
      exact nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).1 e)
    · simp only [List.forall_mem_map]
      intro o m o' m' e; apply (h o m).2.2; rw [← I.filed, (nullifier_names_leaf J (h o m).1 (I.src _ m').1).1 e]; exact List.mem_map_of_mem m'
  · rw [List.forall_mem_map, List.forall_mem_append]
    exact ⟨fun o m => .inr (h o m).2.1, fun o m => (I.src o m).2.imp_left fun z => (VL_open J (I.src o m).1).trans z⟩
end
theorem books {s} (r : CReach C s l) : s.pool + s.ext + s.burnt + s.bburn + s.fees = (((List.range s.ctx.length).map C.subsidy).sum : Nat) := by
  induction r with
  | init => rfl
  | step e _ c _ ih =>
    cases e with
    | close => have := c.2.2.2.2.2.1; simp only [capply, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
    | _ => simp only [capply]; omega
/-- every input of the chain is at most 40 words, so one BLAKE3 chunk -/
theorem short_open {P A} : ∀ q ∈ openQ P A, q.2.length ≤ 40 := by
  simp only [openQ, comQ, List.forall_mem_append, List.forall_mem_cons]
  simp [Cell.comIn, Cell.Mask.l, D.l, Cell.Act.polIn, Cell.Act.lamIn, Cell.Act.owIn, Cell.Act.pkIn, Cell.Act.cmIn]
theorem short_com {P d m s} (h : List.length m ≤ 40) : ∀ q ∈ comQ P d m s, q.2.length ≤ 40 := by simp [comQ, h, Cell.comIn, Cell.Mask.l, D.l]
theorem short_act {P nf A} : ∀ q ∈ actQ P nf A, q.2.length ≤ 40 := by
  simp only [actQ, List.forall_mem_append]; refine ⟨⟨short_open, short_com (by simp [cmM, D.l])⟩, ?_⟩; split
  · simp
  · simp only [List.forall_mem_map, Cell.nodeIn]; intro j _; split <;> simp [D.l]
theorem short_cells {t : CTx} {k} : ∀ i cs, ∀ q ∈ t.cellsQ C k i cs, q.2.length ≤ 40
  | _, [] => by simp [CTx.cellsQ]
  | i, c :: cs => by
    have lk : ∀ s, (Cell.lkW s).length ≤ 40 := fun s => by simp [Cell.lkW, Cell.Scope.l, D.l]
    simp only [CTx.cellsQ, cellQ, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨⟨Nat.le_refl 40, Nat.le_refl 40, by simp [tdQ, D.l], by simp⟩, ⟨⟨short_act, short_act⟩, ?_⟩, ?_⟩, short_cells _ cs⟩ <;> split <;> first | exact short_com (lk _) | simp
theorem short_mint {t} : ∀ j m, ∀ q ∈ mintQ t j m, q.2.length ≤ 40
  | _, [] => by simp [mintQ]
  | j, (_, _) :: m => List.forall_mem_cons.2 ⟨by simp [leafQ, D.l], short_mint _ m⟩
theorem short_tree {f} : ∀ k o, ∀ q ∈ treeQ C k f o, q.2.length ≤ 40
  | 0, _ => by simp [treeQ]
  | k+1, o => List.forall_mem_cons.2 ⟨by simp [D.l], List.forall_mem_append.2 ⟨short_tree k _, short_tree k _⟩⟩
theorem short_reach {s} (r : CReach C s l) : ∀ q ∈ l, q.2.length ≤ 40 := by
  induction r with
  | init => simp
  | step e _ _ _ ih =>
    refine List.forall_mem_append.2 ⟨ih, ?_⟩; cases e with
    | openOnly => simp [evQ]
    | close => exact List.forall_mem_cons.2 ⟨by simp [emptyQ], List.forall_mem_append.2 ⟨short_mint _ _, short_tree _ _⟩⟩
    | tx t => refine List.forall_mem_append.2 ⟨short_cells _ _, ?_⟩; cases t.cms <;> simp [outQ, leafQ, D.l]
/-- two evaluated inputs of at most 320 B under one key, different, one digest -/
def CR (G : Cell.Par) (l : List Qy) : Prop := ∃ d a b, (d, a) ∈ l ∧ (d, b) ∈ l ∧ a.length ≤ 40 ∧ b.length ≤ 40 ∧ Cell.Col G d a b
/-- Solvency, unless there is a collision or a trapdoor preimage of zero: notes that anyone can open and that are unspent are worth at most the pool (os = [] gives pool >= 0); and nullifier_names_leaf. x: further hash inputs (other openings) -/
theorem supply_cr (ok : C.ok) {s} (r : CReach C s l) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨
    ((∀ os : List Op, (os.map (lamO C)).Nodup → (∀ o ∈ os, Opens C (l ++ x) o.1 o.2 ∧ lamO C o ∈ s.leaves ∧ nfO C o ∉ s.filed) →
      ((os.map (·.2.val)).sum : Nat) ≤ s.pool) ∧
     ∀ o o' : Op, Opens C (l ++ x) o.1 o.2 → Opens C (l ++ x) o'.1 o'.2 → (lamO C o = lamO C o' ↔ nfO C o = nfO C o')) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := List.forall_mem_append.2 ⟨short_reach r, wx⟩
  have J : Inj C.G (l ++ x) := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  exact ⟨solvent J ok r fun _ m => List.mem_append_left _ m, fun _ _ => nullifier_names_leaf J⟩
/-- Theorem 1(d): no two accepted actions open the same leaf, and an action with value opens a leaf of the note tree, unless there is a collision or a trapdoor preimage of zero. -/
theorem spent_once_cr (ok : C.ok) {s} (r : CReach C s l) : CR C.G l ∨ (∃ u, tdQ u ∈ l ∧ ev C.G (tdQ u) = Z) ∨
    ((s.acts.map (lamO C)).Nodup ∧ ∀ o ∈ s.acts, o.2.val = 0 ∨ lamO C o ∈ s.leaves) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := short_reach r
  have J : Inj C.G l := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  have I := di_reach J ok r fun _ m => m
  have nf : (s.acts.map (nfO C)).Nodup := I.filed ▸ filed_nodup r
  rw [List.Nodup, List.pairwise_map] at nf ⊢
  exact ⟨nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).1 e), fun o m => (I.src o m).2⟩
theorem burns {s} (r : CReach C s l) : (∀ k ∈ s.ctx, C.bmin ≤ k.2) ∧ 0 ≤ s.burnt ∧ 0 ≤ s.bburn ∧ 0 ≤ s.fees := by
  induction r with
  | init => simp
  | @step s _ e _ c _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    cases e with
    | openOnly a b => have : b ≤ a := c; simp only [capply]; exact ⟨i1, i2, i3, by omega⟩
    | close =>
      have := c.2.2.2.2.1.2
      simp only [capply]; exact ⟨List.forall_mem_append.2 ⟨i1, List.forall_mem_singleton.2 c.2.2.2.1⟩, by omega, by omega, by omega⟩
    | tx t =>
      have h := c.2.2.2.1
      have := Nat.mul_le_mul_left t.cells.length (i1 (s.c t.h) (by simp [CLed.c, List.getD, show t.h < s.ctx.length by omega]))
      simp only [capply, CTx.phi, CTx.share]; exact ⟨i1, i2, by omega, by omega⟩
theorem cap {s} (r : CReach C s l) : s.pool + s.ext ≤ (((List.range s.ctx.length).map C.subsidy).sum : Nat) := by
  have := books r; have := burns r; omega
/-- Acc of checked circuits: an assignment that meets all block and glue rows of a dump that Cell.check accepts. Such a circuit has one algorithm for both actions. -/
theorem circ_ok (alg : ∀ r ∈ C.reg, r.1 < 2 ^ 64) (Γ : Nat → Nat → Cell.Gd) (v : ∀ g id, C.Vf g id = (Γ g id).Sat Cell.Full)
    (a : ∀ g id y x u, C.Acc g id y x u → g.2 = g.1 ∧ ∃ o zb cap gl cols find ex st w, Cell.check (C.par g.1 id) o zb cap (tableK gl) cols find (Γ g.1 id) = .ok (ex, st) ∧ w o = 1#64 ∧
      (∀ b, zb ≤ b → b < cap → Cell.Full (RowChecker.blk w b)) ∧ gl.Sat w ∧ y = (fun j => w (o + j)) ∧ (x, u) = ex w) : C.ok :=
  ⟨alg, fun g id y x u h => by
    obtain ⟨eg, o, zb, cap, gl, cols, find, ex, st, w, c, h1, hb, hg, rfl, e⟩ := a g id y x u h
    have := Cell.cell_sound _ c w h1 hb hg; rw [← e] at this; rw [eg, v]; exact Cell.PerCellCircuits.accept2_self.2 this⟩
end Link
#print axioms Link.supply_cr
#print axioms Link.cap
#print axioms Link.circ_ok
