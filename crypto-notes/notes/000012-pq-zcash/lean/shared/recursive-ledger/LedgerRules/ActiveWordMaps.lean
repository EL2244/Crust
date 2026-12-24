import LedgerRules.PublicCorrespondence
import LedgerRules.ActiveSlotNames
import LedgerRules.ActiveWorldTransfer
import LedgerRules.ActiveAdmissibility
import LedgerRules.ActivePublicWorld
import LedgerRules.ActiveRunsInStep
import LedgerRules.ActivePublicCorrespond
/-! The device, anchors and seals commute with maps of words; documents whose sets are pinned have one matching. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv
section
variable {A B : Type} (f : A → B)
def mapNt (n : Note A) : Note B := ⟨f n.pk, f n.psi, f n.rcm, n.v⟩
def mapAc (a : Act A) : Act B := ⟨a.sp, mapNt f a.nt, f a.th, a.vr.map (·.map (fn f))⟩
def mapCe (c : Cell A) : Cell B := ⟨c.acts.map (mapAc f), c.blinds.map f, f c.z, f c.rho, c.s, c.x1, c.owed, c.fee.map fun y => (f y.1, f y.2.1, y.2.2)⟩
def mapCo (c : Cond A) : Cond B := ⟨c.j, c.i, c.lk.map (fn f), c.as.map f, mapNt f c.nt, f c.th⟩
def mapQ (q : SReq A) : SReq B := ⟨(mapB f ⟨q.hd, 0, [], 0, q.hd.lane⟩).toHd, q.lo, q.cells.map (mapCe f), q.conds.map (mapCo f), q.tau.map f⟩
theorem n_note (n) : dNote (mapNt f n) = dmap f (dNote n) := rfl
theorem n_sreq (q) : dSReq (mapQ f q) = dmap f (dSReq q) := by
  simp only [dSReq, mapQ, mapB, dHd, dCell, dAct, mapCe, mapAc, mapCo, n_note, n_row, n_link, Option.toList_map, dmap_dl, dl_map, dmap_ws, dmap_dn,
    dmap_db, dmap_list, dmap, List.map_cons, List.map_nil]
variable {f} [DecidableEq A] [DecidableEq B] {o : Ops A} {o' : Ops B} (h : OH o o' f) {P : Par}
def boxI : Auth := { box with au := fun _ x => x }
include h
theorem cm_nat (n : Note A) : (mapNt f n).cm o' = f (n.cm o) :=
  ((cmOf_hom h.hom ..).trans (congrArg (cmOf _ · _ _) (kOf_hom h.hom ..))).symm
theorem desc_nat (s x c) : desc (val o') P s (f x) (f c) = f (desc (val o) P s x c) := by
  have g := h.hom; exact ((g.Hb ..).trans (congrArg ((val o').Hb _ _ _ [_, ·]) (g.u ..))).symm
theorem link_nat (hv : P.vt.Nat) (c : Cell A) (au lo hi) : (mapCe f c).link o' P (f au) lo hi = (c.link o P au lo hi).map (fn f) := by
  have g := h.hom
  have ow : ∀ x, owOf (val o') (f au) (f x) = f (owOf (val o) au x) := fun _ => (owOf_hom g ..).symm
  have ac : ∀ (a : Act A) x, (mapAc f a).a o' P (f x) = f (a.a o P x) := fun a x => by
    unfold Act.a mapAc; cases a.vr
    · simp only [Option.map_none, cm_nat h, desc_nat h]
    · exact (hv.a g ..).symm
  have al : alOf o' P (f c.z) lo hi = f (alOf o P c.z lo hi) := by
    rw [alOf, alOf, h.H]; exact congrArg (o'.H _ [_, ·]) ((g.u ..).trans (congrArg _ (g.n2 ..))).symm
  have rk : ∀ a os, f (rkOf (val o) P a os) = rkOf (val o') P (f a) (os.map f) := rkOf_hom g P
  simp only [Cell.link, Link.map, Cell.as, mapCe, rk, al, h.H, id, List.map_map, Function.comp_def, ow, List.map_append, List.zipIdx_map,
    List.map_replicate, List.length_map, Prod.map, getD_hom, ac, ← zero_nat h, List.map_cons, List.map_nil]
  congr 4; cases c.fee
  · exact zero_nat h
  · exact ((feeDesc_hom g P ..).trans (congrArg (feeDesc _ P · _ _) (kOf_hom g ..))).symm
theorem obeq (a : Option A) (b) : (a.map f == some (f b)) = (a == some b) := by cases a; rfl; exact beq_map h ..
theorem sign_nat (hv : P.vt.Nat) (au) (q : SReq A) : (sign o' P boxI (fun _ => SReq.plain) (f au) (mapQ f q)).map (·.2) =
    (sign o P boxI (fun _ => SReq.plain) au q).map (·.2.map (Prod.map f f)) := by
  have g := h.hom
  have ac : ∀ s, (mapQ f q).acts s = (q.acts s).map (mapNt f) := fun s => by
    simp only [SReq.acts, mapQ, mapCe, List.flatMap_map, ← List.map_flatMap, List.filter_map, List.map_map, Function.comp_def, mapAc, Option.isNone_map]
  have fe : (mapQ f q).fee = q.fee.map fun y => (f y.1, f y.2.1, y.2.2) := by
    simp only [SReq.fee, mapQ, List.getLast?_map]; cases q.cells.getLast? <;> rfl
  have net : (mapQ f q).net o' P = q.net o P := by
    simp only [SReq.net, ac, SReq.chg, fe, sumV, List.map_map, Option.toList_map]; rfl
  have au' : (q.tau.map f).getD (f au) = f (q.tau.getD au) := by cases q.tau <;> rfl
  have ms : (mapQ f q).msg o' P = f (q.msg o P) := by
    rw [SReq.msg, SReq.msg]; erw [m_nat h]; simp only [SReq.hi, mapQ, List.length_map]; exact (msg_hom g ..).symm
  have ck : (mapQ f q).cks o' P boxI (fun _ => SReq.plain) (f au) = q.cks o P boxI (fun _ => SReq.plain) au := by
    have ce : ∀ l : ChainCircuits.Link A U Bool, (l.map (fn f)).cell (val o') P = f (l.cell (val o) P) := fun l => (cell_hom g P l).symm
    simp only [SReq.cks, net, fe, Option.isSome_map, Option.isNone_map]
    simp only [mapQ, boxI, au', SReq.hi, SReq.plain, SReq.ends, List.any_map, mapB, Hd.short, List.length_map, List.zipIdx_map, List.all_map, Function.comp_def, Prod.map, id,
      link_nat h hv, ce, List.getElem?_map, obeq h, List.isEmpty_map, List.map_map, mapCo, cm_nat h, desc_nat h, ← h.H]
    simp only [mapCe, mapAc, List.all_map, Function.comp_def, Option.isNone_map, List.length_map, Link.map, beq_map h]
    congr
  simp only [sign, ck, ms]; split
  · simp only [mapQ, Option.isNone_map, Option.map_some]; split <;> rfl
  · rfl
theorem word_nat (a : Anc A) : (mapAn f a).word o' P = f (a.word o P) := (ancOf_hom h.hom P ..).symm
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
theorem device_eq (p q) : (device (KC P two R lt) (symEnv accts roles lt) p q).map (·.2) =
    (sign (symOps lt) P boxI (fun _ => SReq.plain) (auT (.seed p)) q).map (·.2) := by
  show Option.map _ (Option.map _ (sign (symOps lt) P boxI (fun _ => SReq.plain) (auT (.seed p)) q)) = _
  unfold sign; split
  · refine congrArg some (List.filter_eq_self.2 fun y m => ?_)
    split at m <;> cases m
    · simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact Classical.or_iff_not_imp_right.2 fun n a m e => n ⟨a, m, by cases e; rfl, e⟩
    · contradiction
  · rfl
theorem sign_lt (hv : P.vt = .empty) (c a q) : sign (symOps lt) P boxI c a q = sign (symOps lt') P boxI c a q := by
  cases P; cases hv; set_option smartUnfolding false in rfl
theorem _root_.QuadSlotNames.LedgerRules.Criterion.DP.flat {α β} {Q : α → β → Prop} {d d'} (h : DP Q d d') : flat d → PR Q d d' := by
  induction h with
  | w r => exact fun _ => .w r | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun f => .cons (i f.1) (j f.2) | set => exact False.elim
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.flat {α β} {Q : α → β → Prop} {d d'} (h : PR Q d d') : flat d → flat d' ∧ DP Q d d' := by
  induction h with
  | w r => exact fun _ => ⟨trivial, .w r⟩ | n => exact fun _ => ⟨trivial, .n _⟩ | nil => exact fun _ => ⟨trivial, .nil⟩
  | cons _ _ i j => exact fun f => ⟨⟨(i f.1).1, (j f.2).1⟩, .cons (i f.1).2 (j f.2).2⟩ | set => exact False.elim
macro "flat_simpQ" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [dl, Doc.ws, Doc.tup, flat_list, flat, dn, db, dNote, dHd, dLink, dRow, dPath,
  List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_self, $l,*])
theorem flat_sreq {α} (q : SReq α) : flat (dSReq q) := by flat_simpQ [dSReq, dCell, dAct]
theorem flat_plan {α} (q : Plan α) : flat (dPlan q) := by flat_simpQ [dPlan, dDraft, dAct, dHX, flat_sreq]
theorem flat_facts {α} (l : List (Fact α)) : flat (dl dFact l) := flat_list.2 (List.forall_mem_map.2 fun f _ => by cases f <;> flat_simpQ [dFact])
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.pack {Q : Term → Term → Prop} {k k'} (h : PR Q (dPack k) (dPack k')) : DP Q (dPack k) (dPack k') := by
  cases h with | set h => exact .set (h.flat (flat_list.2 (List.forall_mem_map.2 fun y _ => flat_ent y))).2 (.refl _)
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.blk {Q : Term → Term → Prop} : ∀ {b b'}, PR Q (dl dPack b) (dl dPack b') → DP Q (dl dPack b) (dl dPack b')
  | [], [], _ => .nil | _ :: _, _ :: _, .cons a b => .cons a.pack (QuadSlotNames.LedgerRules.Criterion.PR.blk b)
/-- related requests to devices with related account words get related answers -/
theorem dev_tw (hv : P.vt = .empty) (u : BiU S) {p p' q q'} (a : C2 S (auT (.seed p)) (auT (.seed p'))) (h : DP (C2 S) (dSReq q) (dSReq q')) :
    DP (C2 S) (((device (KC P two R lt) (symEnv accts roles lt) p q).map fun x => docSigs x.2).getD (.n 0))
      (((device (KC P two R lt') (symEnv accts roles lt') p' q').map fun x => docSigs x.2).getD (.n 0)) := by
  obtain ⟨y, rfl, rfl⟩ := lift2 u mapQ dSReq n_sreq Laws.sreq (h.flat (flat_sreq q))
  have e := (device_eq (two := two) (R := R) (accts := accts) (roles := roles) p _).trans (sign_nat (P := P) (oh_l u lt) (hv ▸ empty_nat) ⟨(_, _), a⟩ y)
  have e' := (device_eq (lt := lt') (two := two) (R := R) (accts := accts) (roles := roles) p' _).trans
    ((congrArg (Option.map (·.2)) (sign_lt (lt' := pull lt (back S)) hv _ _ _)).trans (sign_nat (P := P) (oh_r u (pull_ord2 (lt := lt) u)) (hv ▸ empty_nat) ⟨(_, _), a⟩ y))
  have mm : ∀ {γ : Type} (x : Option (γ × List (Term × Term))), (x.map fun x => docSigs x.2) = (x.map (·.2)).map docSigs := fun x => by cases x <;> rfl
  rw [mm, mm, e, e']
  cases sign (ops2 lt) P boxI (fun _ => SReq.plain) ⟨(_, _), a⟩ y with
  | none => exact .n _
  | some z =>
    refine .set ?_ (.refl _)
    dsimp only
    induction z.2 with | nil => exact .nil | cons s _ i => exact .cons (.cons (.w s.1.2) (.cons (.w s.2.2) .nil)) i
theorem arch_rel (u : BiU S) (o : OrdPair lt lt' (C2 S)) {ch ch'} (h : PR (C2 S) (dl (dl dPack) ch) (dl (dl dPack) ch')) {i : Nat} {a a'}
    (e : (arch (symOps lt) P (LedgerRules.BuiltQuadSlot.hx P two R) ch).ancs[i]? = some a) (e' : (arch (symOps lt') P (LedgerRules.BuiltQuadSlot.hx P two R) ch').ancs[i]? = some a') :
    C2 S (a.word (symOps lt) P) (a'.word (symOps lt') P) := by
  obtain ⟨y, rfl, rfl⟩ := lift2 u (F := fun A => List (Blk A)) (fun f => List.map (mapBlk f)) (dl (dl dPack))
    (fun f x => by rw [dl_map, dmap_dl]; simp only [n_blk]) (Laws.dl_iff (Laws.dl_iff Laws.pack)) h
  erw [arch_nat (oh_l u lt), List.getElem?_map] at e; erw [arch_nat (oh_r u o), List.getElem?_map] at e'
  obtain ⟨z, k, rfl⟩ := Option.map_eq_some_iff.1 e
  erw [k] at e'; cases e'
  rw [word_nat (oh_l u lt), word_nat (oh_r u o)]; exact (z.word (ops2 lt) P).2
theorem cl_diag {O : Term → Prop} {l a b} (c : Cl (fun x y => O x ∧ x = y) l a b) : a = b := by induction c <;> simp_all
theorem arch_der {O : Term → Prop} {ch} (h : ∀ x ∈ (dl (dl dPack) ch).words, Der O x) {i : Nat} {a}
    (e : (arch (symOps lt) P (LedgerRules.BuiltQuadSlot.hx P two R) ch).ancs[i]? = some a) : Der O (a.word (symOps lt) P) :=
  arch_rel (fun _ _ _ _ x y => by rw [cl_diag x, cl_diag y]) (fun _ _ _ _ x y => by rw [cl_diag x, cl_diag y]) (pr_refl h) e e

/-- every set of the document is old, single, or a bag of notes whose seals are known from O and what stands to the left -/
inductive Pin : (Term → Prop) → Doc Term → Prop
  | flat {O d} : flat d → Pin O d
  | old {O d} : (∀ x ∈ d.words, Der O x) → Pin O d
  | one {O d} : Pin O d → Pin O (.bag [d])
  | notes {O} {ns : List (Note Term)} : (∀ n ∈ ns, Der O (n.cm (symOps Term.lt))) → Pin O (.bag (ns.map dNote))
  | cons {O a b} : Pin O a → Pin (fun x => O x ∨ x ∈ a.words) b → Pin O (.cons a b)
theorem Pin.mono {O d} (h : Pin O d) : ∀ {O'}, (∀ x, O x → O' x) → Pin O' d := by
  induction h with
  | flat f => exact fun _ => .flat f | one _ i => exact fun m => .one (i m)
  | old k => exact fun m => .old fun x q => (k x q).mono fun a z => .base (m a z)
  | notes k => exact fun m => .notes fun x q => (k x q).mono fun a z => .base (m a z)
  | cons _ _ i j => exact fun m => .cons (i m) (j fun x => .imp_left (m x))
/-- related by the matching and by place -/
def Both (S Z : Term → Term → Prop) (a b : Term) : Prop := C2 S a b ∧ C2 Z a b
variable {Z : Term → Term → Prop}
theorem _root_.QuadSlotNames.LedgerRules.Criterion.Cl.both {a b} (c : C2 (Both S Z) a b) : Both S Z a b := ⟨c.mono fun _ _ => (·.1), c.mono fun _ _ => (·.2)⟩
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.and {α β} {Q Q' : α → β → Prop} {d d'} (a : PR Q d d') (b : PR Q' d d') : PR (fun x y => Q x y ∧ Q' x y) d d' :=
  pr_iff.2 ⟨(pr_iff.1 a).1, fun y m => ⟨(pr_iff.1 a).2 y m, (pr_iff.1 b).2 y m⟩⟩
theorem note_pr {n d} (h : PR (C2 S) (dNote n) d) : ∃ m, d = dNote m ∧ C2 S (n.cm (symOps lt)) (m.cm (symOps lt)) :=
  match h with
  | .cons (.n _) (.cons (.w a) (.cons (.w b) (.cons (.w c) .nil))) =>
    ⟨⟨_, _, _, n.v⟩, rfl, .h _ (.cons (.h _ (.cons c (.cons a .nil))) (.cons b (.cons (.num _) .nil)))⟩
theorem seal_inj {a b : Note Term} (e : a.cm (symOps lt) = b.cm (symOps lt)) : a = b := by
  cases a; cases b
  simp only [Note.cm, cmOf, kOf, val, symOps, Alg.n, Alg.n2, Term.ofList, Term.h.injEq, Term.cons.injEq, Term.num.injEq, Int.natCast_inj, limbs] at e
  simp only [Note.mk.injEq, e, true_and, ← UInt64.toNat_inj]; omega
theorem _root_.QuadSlotNames.LedgerRules.Criterion.DP.dl {α β} {Q : α → β → Prop} {d d'} (h : DP Q d d') : DL Q d d' := by
  induction h with
  | w r => exact .w r | n => exact .n _ | nil => exact .nil | cons _ _ i j => exact .cons i j
  | @set xs ys zs _ p i =>
    have : ∀ x, ∃ y, x ∈ (Doc.list xs).toList → y ∈ (Doc.list zs).toList ∧ DL Q x y := fun x => (Classical.em _).elim
      (fun m => let ⟨y, a, b⟩ := i.mem x m; ⟨y, fun _ => ⟨by rw [toList_list] at a ⊢; exact p.subset a, b⟩⟩) fun n => ⟨.nil, fun m => absurd m n⟩
    obtain ⟨φ, f⟩ := Classical.axiomOfChoice this
    exact .set φ (fun x m => (f x m).1) fun x m => (f x m).2
theorem Pin.both (u : BiU S) (v : BiU Z) {O d} (h : Pin O d) : ∀ {d'}, (∀ x, O x → Lf (Both S Z) x) → DL (C2 S) d d' →
    PR (C2 Z) (d.wire lt) (d'.wire lt') → PR (Both S Z) (d.wire lt) (d'.wire lt') := by
  have der : ∀ {O x}, (∀ x, O x → Lf (Both S Z) x) → Der O x → Lf (Both S Z) x :=
    fun m q => (q.lift (S := Both S Z) fun a z => (m a z).imp fun _ => .base).imp fun _ => Cl.both
  have fla : ∀ {d d' : Doc Term}, Criterion.flat d → DL (C2 S) d d' → PR (C2 S) (d.wire lt) (d'.wire lt') := fun f s => by
    rw [wire_flat f, wire_flat ((s.pr f).flat f).1]; exact s.pr f
  induction h with
  | flat f => exact fun _ s z => (fla f s).and z
  | old k => exact fun m _ z => z.mono fun a q b _ r => let ⟨_, t⟩ := der m (k a (mem_wire.1 q)); (v _ _ _ _ t.2 r).1 rfl ▸ t
  | @one _ d _ i =>
    intro _ m s z
    cases s with | @set _ e φ a b =>
    cases id z with | set z0 =>
    obtain ⟨y, q⟩ : ∃ y, e.toList = [y] := List.length_eq_one_iff.1 (by simpa [Doc.sortOn, wire_toList, toList_list] using z0.len.symm)
    have a := a d (.head _); have b := b d (.head _)
    rw [q, List.mem_singleton] at a
    simp only [Doc.bag, Doc.wire, wire_toList, toList_list, q, Doc.sortOn, List.map_cons, List.map_nil, List.mergeSort_singleton] at z ⊢
    have .set (.cons z _) := z
    exact .set (.cons (i m (a ▸ b) z) .nil)
  | @notes _ ns k =>
    intro _ m s z
    cases s with | set φ _ b =>
    have fn : Criterion.flat (Doc.list (ns.map dNote)) := flat_list.2 (List.forall_mem_map.2 fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
    cases z with | set z =>
    rw [wire_flat fn, toList_list] at z; rw [toList_list] at b
    obtain ⟨l, q, e1, e2⟩ := z.unlist
    simp only [Doc.bag, Doc.wire, wire_flat fn, toList_list, e1, e2]
    refine .set (.list fun y my => PR.and ?_ (q y my))
    have my : y.1 ∈ ns.map dNote := List.mem_mergeSort.1 (e1 ▸ List.mem_map_of_mem my :)
    have b := (b _ my).pr (flat_list.1 fn _ my)
    obtain ⟨n, mn, c⟩ := List.mem_map.1 my
    obtain ⟨_, t⟩ := der m (k n mn)
    generalize φ y.1 = x at b
    obtain ⟨n1, e4, c1⟩ := note_pr (lt := Term.lt) (c ▸ q y ‹_›); obtain ⟨n2, e5, c2⟩ := note_pr (lt := Term.lt) (c ▸ b)
    rw [e4, seal_inj (((v _ _ _ _ c1 t.2).1 rfl).trans ((u _ _ _ _ t.1 c2).1 rfl)), ← e5]; exact b
  | cons _ _ i j =>
    intro _ m s z
    cases s with | cons s1 s2 => cases z with | cons z1 z2 =>
    exact .cons (i m s1 z1) (j (fun x q => q.elim (m x) fun q => let ⟨b, _, t⟩ := (i m s1 z1).left x (mem_wire.2 q); ⟨b, t⟩) s2 z2)
end LedgerRules.Criterion.ActiveSlot
