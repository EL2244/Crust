import LedgerRules.MergingImage
import TowerBytes.TowerImageLiveness
/-! The merging profile, liveness below the cap: lift, merge and cut of the model's packs have a client of the image's programs. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage List
open TowerProofs.SlotProgramsModel hiding Par Prog nat chain dg
open TowerProofs.SlotProgramsModel.ChainGlue
theorem qw_wq (y) : qw (wq y) = y := Prod.ext (q2_eta _) (q2_eta _)
variable {I : Inst} {P : Par} {u : UK}
theorem hF_dg (l h a b) : SlotProgramsModel.dg (hF Rows.E l h a b).1 (hF Rows.E l h a b).2 = (realC 0 l (SlotProgramsModel.dg h.1 h.2) (SlotProgramsModel.dg a.1 a.2) (SlotProgramsModel.dg b.1 b.2)).1 := (call_eq (o := Rows.E _) rfl rfl).2
attribute [local irreducible] hF
theorem hF_eq {t h} (c : SlotProgramsModel.dg h.1 h.2 = I.cv t) (s : std I.cv t) (a b) : hF Rows.E LF2 h (qw a) (qw b) = qw (I.o.H t [a, b]) := by
  rw [← qw_wq (hF ..), wq, hF_dg, c]; conv => rhs; rw [← wq_qw a, ← wq_qw b]
  exact congrArg qw (I.real.H t [_, _] rfl s).symm
theorem clm_step (F u x l a) : SlotProgramsModel.ChainGlue.clm F u ((false, x) :: l) a = SlotProgramsModel.ChainGlue.clm F u l (hF F LF2 u.hS a x) ∧
    SlotProgramsModel.ChainGlue.clm F u ((true, x) :: l) a = SlotProgramsModel.ChainGlue.clm F u l (hF F LF2 u.hS x a) := ⟨rfl, rfl⟩
section
variable (f : FitU I P u)
include f
theorem ch_eq : ∀ l, ch Rows.E u (l.map qw) = qw (chv I.o l)
  | [] => (qw_wq (0, 0)).symm.trans (congrArg qw (show zero I.o = wq (0, 0) from I.real.num ⟨0, 0, 0, 0⟩).symm)
  | x :: l => (congrArg (hI Rows.E u · (qw x)) (ch_eq l)).trans (hF_eq f.1.1 f.2.1.1 _ _)
theorem clm_eq : ∀ (l : List (Bool × W4)) a, SlotProgramsModel.ChainGlue.clm Rows.E u (l.map (Prod.map id qw)) (qw a) = qw ((val I.o).climb DomainTagNumber.sp a l)
  | [], _ => rfl
  | (b, x) :: l, a => by
    cases b <;> [refine (clm_step ..).1.trans ?_; refine (clm_step ..).2.trans ?_] <;>
      exact (congrArg (SlotProgramsModel.ChainGlue.clm Rows.E u _) (hF_eq f.1.2.1 f.2.1.2.1 _ _)).trans (clm_eq l _)
theorem anc_eq (hP : P.Ok) (e : UInt64) (rt hr sp) : anc Rows.E u (SlotProgramsModel.q2 e.toBitVec 0) (qw rt) (qw hr) (qw sp) = qw (ancOf (val I.o) P e rt hr sp) := by
  have : (val I.o).n e = wq (SlotProgramsModel.q2 e.toBitVec 0, 0) := by refine Eq.trans ?_ (I.real.num _); simp only [nat, SlotProgramsModel.dg, d2, BlakeCipher.cvD, lo_q2, hi_q2]; rfl
  rw [anc, ← qw_wq (hF ..), wq, hF_dg, hF_dg, f.1.2.2, ancOf_eq hP, this]; conv => rhs; rw [← wq_qw rt, ← wq_qw hr, ← wq_qw sp]
  exact congrArg qw (I.real.H DomainTagNumber.an [_, _, _, _] rfl f.2.1.2.2).symm
end
variable (I P)
def cel (p : Pack W4) : List (Body W4 × ℕ) := p.flatMap fun y => (range y.1.As.length).map (y.1, ·)
def wrd (c : Body W4 × ℕ) : W4 := I.o.H DomainTagNumber.it [(c.1.vpub I.o P (zero I.o) c.2).D (val I.o), itemS (val I.o) (c.1.spub I.o P c.2)]
/-- the last pushed first -/
def turn {α} (x : ℕ) (l : List α) : List α := if x % 2 = 0 then l else l.reverse
/-- statement of a node of rank x; stmtM at even ranks -/
def stmtR (x : ℕ) (p : Pack W4) : List Q := let N := qw (I.o.H DomainTagNumber.it [chv I.o (turn x (wordsM I.o P p)), ancM I.o p]); [N.1, N.2]
/-- The check of a stamp of rank x: the chosen order, then the image's check -/
def poolU (J : Im) (x : ℕ) (p : Pack W4) (π : ByteArray) : Bool := rises I.o (p.ids I.o P) && (J.stamp x [(qw (ancM I.o p), (turn x (wordsM I.o P p)).map qw)] π).run Rows.E
/-- b is the anchor after n0 <= n blocks, at most one index below that of n -/
def Under {X} (A : Arch W4 X) (n : ℕ) (b : W4) : Prop := ∃ n0 a0, A.ancs[n0]? = some a0 ∧ b = a0.word I.o P ∧ n0 ≤ n ∧ P.x n ≤ P.x n0 + 1
def celK (c : Body W4 × ℕ) : ℕ ×ₗ ℕ := toLex (nat (encW (c.1.m I.o P)), c.2)
variable {I P}
theorem words_eq (p) : wordsM I.o P p = (cel p).map (wrd I P) := by simp only [wordsM, cellsM, cel, map_flatMap, map_map]; rfl
theorem rises_pw : ∀ l, rises I.o l = true → l.Pairwise fun a b => nat (encW a) < nat (encW b)
  | [], _ | [_], _ => by simp
  | a :: b :: l, h => by
    rw [rises, Bool.and_eq_true] at h; have i := rises_pw _ h.2; have c := of_decide_eq_true ((I.real.lt (encW a) (encW b)).symm.trans h.1)
    exact pairwise_cons.2 ⟨forall_mem_cons.2 ⟨c, fun x m => c.trans ((pairwise_cons.1 i).1 x m)⟩, i⟩
theorem cel_pw {p : Pack W4} (h : rises I.o (p.ids I.o P) = true) : (cel p).Pairwise (celK I P · < celK I P ·) :=
  pairwise_flatMap.2 ⟨fun _ _ => pairwise_map.2 (pairwise_lt_range.imp fun c => by exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, c⟩)),
    (pairwise_map.1 (rises_pw _ h)).imp fun c => forall_mem_map.2 fun _ _ => forall_mem_map.2 fun _ _ => by exact Prod.Lex.toLex_lt_toLex.2 (.inl c)⟩
/-- the model's operations keep bodies -/
theorem agg_sub {X} {A : Arch W4 X} {op ks t z} (h : agg I.o P A op ks = some (t, z)) : t.map (·.1) ⊆ ks.flatten.map (·.1) := by
  unfold agg at h; split at h
  · split at h <;> cases h; exact Subset.refl _
  · cases h; exact map_subset _ fun _ m => mem_append_left _ (mem_filter.1 m).1
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h; simp [Function.comp_def]
  · cases h
variable {σ X : Type} {J : Im} {a : Ad σ} {fd l} (hP : P.Ok) (f : FitU I P (J.uk a)) (h : J.live a fd l = true)
  {Hs vs} {A : Arch W4 X} (c : Ancs I.o P Hs vs A.ancs) {n : ℕ} {an : Anc W4} (e : A.ancs[n]? = some an)
include f in
theorem stm_eq (b L) : J.stm (qw b) (L.map qw) = qw (I.o.H DomainTagNumber.it [chv I.o L, b]) := by rw [J.stm_eq a, ch_eq f]; exact hF_eq f.1.1 f.2.1.1 _ _
theorem lt64 (x : K) : BitVec.toNat (SlotProgramsModel.q2 x 0) < 2 ^ 64 := by
  show ((0#64 ++ x : BitVec (64 + 64))).toNat < _; rw [BitVec.toNat_append]; simpa using x.isLt
include f h in
/-- an admitted stamp of the last rank is a client of the wrap -/
theorem liveW {p π} (i : poolU I P J J.r p π = true) : ∃ W, (J.T.getD J.r ListProofImage.e0).Rows J.tv (Im.pub (ListProofImage.dig (r32 (J.rc J.r) 0) (stmtR I P J.r p))) W := by
  have := Im.close h (Bool.and_eq_true_iff.1 i).2; rwa [stm_eq f] at this
include hP f c e
theorem near_of {b} (v : Under I P A n b) : NearF Rows.E (J.uk a) (qw (an.word I.o P)) (qw an.sp) (qw b) := by
  obtain ⟨n0, a0, e0, rfl, m, x⟩ := v; obtain rfl | m := m.eq_or_lt
  · cases e.symm.trans e0; exact .inl rfl
  obtain ⟨w, g⟩ := Option.isSome_iff_exists.1 (lift_some c m (by have := (List.getElem?_eq_some_iff.1 e).1; have := c.len; omega) x)
  obtain ⟨_, _, y, -, -, lo, q⟩ := lift_valid hP c g; cases e0.symm.trans y; have q := unlift_cons.1 (q [])
  have : w.sp = an.sp := by
    unfold Arch.lift at g; obtain ⟨_, y, g⟩ := Option.bind_eq_some_iff.1 g; cases e.symm.trans y
    dsimp only at g; obtain ⟨_, -, g⟩ := Option.bind_eq_some_iff.1 g; obtain ⟨_, -, g⟩ := Option.bind_eq_some_iff.1 g; cases g; rfl
  exact .inr ⟨w.path.map (Prod.map id qw), by rw [length_map, q.1, f.2.2], by rw [clm_eq f, ← lo, ((lift_ok hP).1 q.2.1).2, this]⟩
include h
attribute [local irreducible] celK cel wrd Im.stamp Im.stm anc NearF qw OP.run Prog.Rows in
/-- LIFT, MERGE, CUT. Two admitted stamps of rank x (q = p allowed), any ordered pack t of their bodies at a later anchor. -/
theorem liveM {x p q t π π'} (x0 : 0 < x) (m : x < J.r) (i : poolU I P J x p π = true) (j : poolU I P J x q π' = true) (v : Under I P A n (ancM I.o p)) (w : Under I P A n (ancM I.o q))
    (r : rises I.o (Pack.ids I.o P t) = true) (s : t.map (·.1) ⊆ (p ++ q).map (·.1)) (z : ancM I.o t = an.word I.o P) : ∃ W, (J.T.getD x ListProofImage.e0).Rows J.tv (Im.pub (stmtR I P (x + 1) t)) W := by
  obtain ⟨i0, i⟩ := Bool.and_eq_true_iff.1 i; obtain ⟨j0, j⟩ := Bool.and_eq_true_iff.1 j
  have s : ∀ y ∈ cel t, y ∈ cel p ∨ y ∈ cel q := fun y g => by
    unfold cel at g ⊢; obtain ⟨b, u, g⟩ := mem_flatMap.1 g; obtain ⟨b', u, k⟩ := mem_map.1 (s (mem_map_of_mem u)); rw [← k] at g
    exact (mem_append.1 u).imp (mem_flatMap.2 ⟨_, ·, g⟩) (mem_flatMap.2 ⟨_, ·, g⟩)
  have g := anc_eq f hP (.ofNat (P.x an.n)) an.rt an.hr an.sp; have v := near_of hP f c e v; have w := near_of hP f c e w
  rw [stmtR, z, ← stm_eq f]; rw [Anc.word, ← g] at v w ⊢; simp only [words_eq, turn] at i j ⊢
  have d : ∀ {p : Pack W4}, rises I.o (p.ids I.o P) = true → Fall (fun c => OrderDual.toDual (celK I P c)) (cel p) := fun h => (cel_pw h).imp OrderDual.toDual_lt_toDual.2
  by_cases o : x % 2 = 0
  · rw [if_pos o, map_map] at i j; rw [if_neg (by omega), ← map_reverse, map_map]
    exact Im.merge h (κ := fun c => OrderDual.toDual (celK I P c)) _ x0 m (d i0) (d j0) (d r) s (lt64 _) i j v w
  · rw [if_neg o, ← map_reverse, map_map] at i j; rw [if_pos (by omega), map_map, ← reverse_reverse (cel t)]
    exact Im.merge h (κ := celK I P) _ x0 m (pairwise_reverse.2 (cel_pw i0)) (pairwise_reverse.2 (cel_pw j0)) (pairwise_reverse.2 (cel_pw r)) (by simpa using s) (lt64 _) i j v w
/-- the model's agg on packs ks of these bodies (p, q, lifted or not), sorted -/
theorem aggM {x p q t π π' op ks y} (x0 : 0 < x) (m : x < J.r) (i : poolU I P J x p π = true) (j : poolU I P J x q π' = true) (v : Under I P A n (ancM I.o p)) (w : Under I P A n (ancM I.o q))
    (k : ks.flatten.map (·.1) ⊆ (p ++ q).map (·.1)) (g : agg I.o P A op ks = some (t, y)) : let t := t.sort I.o P
    rises I.o (t.ids I.o P) = true → ancM I.o t = an.word I.o P → ∃ W, (J.T.getD x ListProofImage.e0).Rows J.tv (Im.pub (stmtR I P (x + 1) t)) W :=
  fun r => liveM hP f h c e x0 m i j v w r fun _ u => k (agg_sub g (map_subset _ (mergeSort_perm ..).subset u))
/-- From leaves. The first slots of the batch S hold the items of p, each body at its own anchor; the batch's proof passes the text that S holds. -/
theorem liveB {p : Pack W4} {S} (ls : S.length = 2 ^ (J.gg 0 + 5)) (v : ∀ y ∈ p, Under I P A n y.2.2) (ne : p ≠ []) : let t : Pack W4 := p.map fun y => (y.1, n, an.word I.o P)
    ((p.facts I.o P).map (Fact.item I.o)).flatMap (fun y => [(qw y).1, (qw y).2]) <+: S → Has Rows.E ⟨a.VT, J.tv, Im.pub (stmtR I P 1 t)⟩ S (J.kd a fd 0) (fd 0) S →
    ∃ W, (J.T.getD 0 ListProofImage.e0).Rows J.tv (Im.pub (stmtR I P 1 t)) W := by
  rintro t ⟨Z, rfl⟩
  obtain ⟨L, l1, l2, l3⟩ : ∃ L : List (W4 × W4 × W4), (p.facts I.o P).map (Fact.item I.o) = L.flatMap (fun y => [I.o.H DomainTagNumber.it [y.1, y.2.1], y.2.2]) ∧ wordsM I.o P t = L.map (fun y => I.o.H DomainTagNumber.it [y.1, y.2.2]) ∧ ∀ y ∈ L, Under I P A n y.2.1 :=
    ⟨p.flatMap fun y => (range y.1.As.length).map fun k => ((y.1.vpub I.o P y.2.2 k).D (val I.o), y.2.2, itemS (val I.o) (y.1.spub I.o P k)),
      by simp [Pack.facts, Body.facts, hP.on, map_flatMap, flatMap_assoc, flatMap_map, Fact.item, itemV]; rfl, by simp only [t, wordsM, cellsM, map_flatMap, flatMap_map, map_map]; rfl,
      forall_mem_flatMap.2 fun y m => forall_mem_map.2 fun _ _ => v y m⟩
  have k : ∀ (L : List (W4 × W4 × W4)) j (m : j < L.length), let S := (L.flatMap fun y => [I.o.H DomainTagNumber.it [y.1, y.2.1], y.2.2]).flatMap (fun y => [(qw y).1, (qw y).2]) ++ Z
      SlotProgramsModel.pr S (2 * j) = qw (I.o.H DomainTagNumber.it [L[j].1, L[j].2.1]) ∧ SlotProgramsModel.pr S (2 * j + 1) = qw L[j].2.2 := fun L => by
    induction L with | nil => nofun | cons y L i => exact fun | 0, _ => ⟨rfl, rfl⟩ | j + 1, m => i j (by simpa using m)
  have b : L.length ≤ 2 ^ (J.gg 0 + 3) := by rw [l1, flatMap_assoc, length_append, length_flatMap] at ls; simp [pow_succ] at ls ⊢; omega
  have := Im.base h (D := fun j => qw (L[j]?.elim an.sp (·.1))) (b := fun j => qw (L[j]?.elim (an.word I.o P) (·.2.1))) (t := (· < L.length)) (rt := qw an.rt) (hr := qw an.hr) (sp := qw an.sp) ls (lt64 (UInt64.ofNat (P.x an.n)).toBitVec)
  dsimp only at this; rw [anc_eq f hP, l1, show filter _ _ = range L.length from by rw [← Nat.add_sub_cancel' b, range_add, filter_append, filter_eq_self.2 (by simp), filter_eq_nil_iff.2 (by simp), append_nil],
    show map _ (range L.length) = (wordsM I.o P t).map qw from l2 ▸ ext_getElem (by simp) fun j u _ => by simp at u; simp only [getElem_map, getElem_range, getElem?_eq_getElem u, Option.elim, (k L j u).2]; exact hF_eq f.1.1 f.2.1.1 _ _, ← map_reverse, stm_eq f] at this
  rw [l1, stmtR, show ancM I.o t = an.word I.o P by cases p; contradiction; rfl]
  refine this (fun j => ?_) fun j u => ?_
  · cases g : L[j]?; exacts [.inl rfl, near_of hP f c e (l3 _ (mem_of_getElem? g))]
  · have u := of_decide_eq_true u; simp only [getElem?_eq_getElem u, Option.elim, (k L j u).1]; exact hF_eq f.1.1 f.2.1.1 _ _
omit hP f h c e
theorem Cfg.fitL {c : Cfg} (F : c.Fit I) (g : c.tagsM J = true) : FitU I c.P (J.uk a) := Cfg.fitM F g rfl
#print axioms aggM
#print axioms liveB
#print axioms liveW
end CompiledCircuits
