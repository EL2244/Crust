import LedgerRules.BaseLeakReduction
import LedgerRules.NamingTest
/-! The class of the reduction to L0 as a test on the ideal execution, and the reduction in two forms. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
deriving instance DecidableEq for AllowedLeakage.Plan, AllowedLeakage.Form, AllowedLeakage.Stamp, AllowedLeakage.Src, AllowedLeakage.LEv
/-- shown to somebody -/
def pubE : LEv → Bool
  | .hid => false | .both x _ => pubE x | .send t .. | .list t .. | .read t .. | .job t .. | .plan _ t .. | .no t => !t.isEmpty | _ => true
theorem seen_pub {C} : ∀ {z}, seen C z = true → pubE z = true := by
  intro z; induction z <;> simp_all [seen, pubE] <;> (intro a m _ e; simp [e] at m)
def nrmF (f : Form) : Form := { f with skip := (f.p.f :: f.p.acts.map (·.r)).filter f.skip.contains }
def nrm : LEv → LEv | .held fs => .held (fs.map nrmF) | .both x y => .both (nrm x) (nrm y) | x => x
def feeF (x : LEv) : List (Nat × Note) := (plans x).map fun p => (p.f, p.chg)
/-- equal but for how unproved parts are listed; or shown to nobody and naming the same notes -/
def eqB (z y : LEv) : Bool := nrm z = nrm y || !pubE z && !pubE y && (flat z).flatMap notesOf = (flat y).flatMap notesOf && (flat z).flatMap feeF = (flat y).flatMap feeF
theorem nrm_inv {C} : ∀ z, seen C (nrm z) = seen C z ∧ flat (nrm z) = (flat z).map nrm ∧ (noOr (nrm z) ↔ noOr z) ∧ ev onA C (nrm z) = ev onA C z ∧ relD (nrm z) = relD z := by
  have f : ∀ f, form onA (nrmF f) = form onA f := fun f => by
    have c : ∀ r ∈ f.p.f :: f.p.acts.map (·.r), (nrmF f).skip.contains r = f.skip.contains r := fun r m => by
      rw [Bool.eq_iff_iff, nrmF, List.contains_iff_mem, List.mem_filter]; exact and_iff_right m
    rw [form_eq (on := onA) std_anc, form_eq (on := onA) std_anc, show (nrmF f).p = f.p from rfl, c _ (.head _), List.map_congr_left (f := a21 _ (nrmF f)) (g := a21 _ f) fun a m => by
      unfold a21; rw [c _ (.tail _ (List.mem_map_of_mem m))]; rfl]; rfl
  intro z; induction z with
  | both a b p q => exact ⟨p.1, by simp [nrm, flat, p, q], by cases a <;> rfl, by simp [nrm, ev, p, q], by simp [nrm, relD, p, q]⟩
  | held fs => exact ⟨rfl, rfl, .rfl, by simp [nrm, ev, Function.comp_def, f], rfl⟩
  | _ => exact ⟨rfl, rfl, .rfl, rfl, rfl⟩
theorem eqv_of {C z y} (h : eqB z y = true) (o : seen C y = true → noOr y) : Eqv onA C z y := by
  unfold Eqv; simp only [List.map_flatMap]
  simp only [eqB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨⟨a, b⟩, c⟩, d⟩
  · have p := nrm_inv (C := C) z; have q := nrm_inv (C := C) y; rw [h] at p
    have k : ∀ {β} {F : LEv → List β}, (∀ x, F (nrm x) = F x) → (flat z).flatMap F = (flat y).flatMap F := fun {_ F} e => by
      have := congrArg (List.flatMap F) (p.2.1.symm.trans q.2.1); simpa only [List.flatMap_map, e] using this
    have s := p.1.symm.trans q.1
    refine ⟨s, k fun x => ?_, k fun x => ?_, fun v => ⟨p.2.2.1.1 (q.2.2.1.2 (o (s ▸ v))), o (s ▸ v), p.2.2.2.1.symm.trans q.2.2.2.1, p.2.2.2.2.symm.trans q.2.2.2.2, ?_,
      k fun x => by cases x <;> rfl⟩⟩
    · cases x <;> simp [nrm, notesOf, forms, plans, Function.comp_def, nrmF]
    · cases x <;> simp [nrm, forms, plans, Function.comp_def, nrmF]
    · have : ∀ z, par z = par (nrm z) := fun z => by
        unfold par; rw [(nrm_inv (C := C) z).2.1]; rcases flat z with _ | ⟨a, _⟩; rfl; cases a <;> rfl
      rw [this z, this y, h]
  · have n : ∀ {z}, pubE z = false → seen C z = false := fun e => Bool.eq_false_iff.2 fun v => by simp [seen_pub v] at e
    exact ⟨by rw [n a, n b], c, d, fun v => by simp [n a] at v⟩
theorem ok_noOr {g cl rl xi x} (h : ok0 xi x = true) : noOr (cv g cl rl x) := by
  cases x <;> simp only [ok0, cv, noOr, Bool.false_eq_true] at h ⊢; rename_i a _; cases a <;> simp [ok0, cv] at h ⊢
theorem words_C {on C} : ∀ z, (ev on C z).words = (ev on [] z).words := by
  have rc : ∀ (C t : List LedgerRules.Role), (if on .recv then Doc.list ((t.filter C.contains).map roleD) else (.nil : D)).words = [] := fun C t => by
    split
    · exact List.eq_nil_iff_forall_not_mem.2 fun w m => by obtain ⟨a, _, m⟩ := mem_words_map.1 m; cases a <;> simp [roleD, Doc.tup, Doc.list, Doc.words] at m
    · rfl
  intro z; induction z <;> simp only [ev, Doc.tup, Doc.list, Doc.words, rc, *]
instance (ν N Z) : Decidable (RenOK ν N Z) := by unfold RenOK; infer_instance
instance (F) : Decidable (NamB F) := by unfold NamB; infer_instance
/-- the execution with change folded into the fee note, as the recursive design builds it -/
def star (g : CoreLeakView.Dial) (x : List Ev) : List Ev :=
  let s := CoreLeakView.run g x; let sl (r i : Nat) : Option Nat := ((PassiveNames.ax s r).slot[i]?).join
  let rf : NRef → NRef | .out r i => .out r (((sl r ((PassiveNames.ax s r).ins + i)).getD (PassiveNames.ax s r).slot.length) - (PassiveNames.ax s r).ins) | n => n
  let nt (n : INote) : INote := { n with ref := n.ref.map rf, clsRef := n.clsRef.map rf }
  x.map fun
    | .plan r p t ins outs pub cap chg m l e hk tp ok => let k := (List.range outs.length).filter fun i => (sl r (ins.length + i)).isSome
      .plan r p t (ins.map fun y => (y.1, rf y.2)) (k.filterMap (outs[·]?)) pub (cap + (outs.map (·.2.1)).sum - ((k.filterMap (outs[·]?)).map (·.2.1)).sum)
        chg m l e ((k ++ [outs.length]).map (hk.getD · 0)) tp ok
    | .join r a b o ok => .join r a b (o.filterMap (sl r)) ok | .ask i a t n p to ok => .ask i a t (rf n) p to ok | .credit a n t ok => .credit a (rf n) t ok
    | .reveal (.note n) => .reveal (.note (rf n)) | .deliver a n t => .deliver a (nt n) t
    | .block b p e v fs h ok => .block b p e v (fs.map fun f => { f with ins := f.ins.map nt, outs := f.outs.map nt, chg := f.chg.map nt }) h ok
    | e => e
variable (g : CoreLeakView.Dial) (dc : Decl) (st : List Ev → List Ev)
/-- clause by clause: names of notes differ by a renaming (seeds used once), no seed in use is shown; classes and names of mined bodies (a forged block has no twin);
    the recursive design's events are the tally's with tags; no hostile press, list or clear read is shown and x is the index of the anchor;
    no job, press, plan file or host key is shown -/
def corL (x : List Ev) : List Bool := let s := CoreLeakView.run g x; let U := uBase g dc x (st x); let l := U.zip (zs s); let T := U.map (·.1)
  [RenOK (nu0 g dc x (st x)) (nU (uBase0 g dc x (st x))).eraseDups (zTally g dc x (st x)) && s.seeds.all fun y => s.t.out.all fun z => !pubE z || (ev onA [] z).words.all (·.2 ≠ .rcm (4 * y.2)),
   CoreLeakView.agrees g x && (st x).length = x.length, s.t.nodes.map (·.cls) = (((x.map DeliverySim.PostAnswers.hbit).zip T).foldl cstep2 [(0, 0, [])]).map (·.1) && NamB (bF T),
   U.length = (zs s).length && l.all fun y => eqB y.2.1 (cv g (CoreLeakView.cls s) y.1.2.2 y.1.1),
   l.all fun y => !pubE y.1.1 || ok0 (fun a => g.x (CoreLeakView.ht s a)) y.1.1, l.all fun y => !pubE y.1.1 || exOk (y.1.1, y.1.2.1) y.2.2]
def corS (x : List Ev) : Bool := (corL g dc st x).all id
/-- jobs, presses, plan files and host keys may be shown -/
def corI (x : List Ev) : Bool := ((corL g dc st x).take 5).all id
/-- no read is served, and the recursive design releases new bytes exactly when the tally does -/
def plainS (x : List Ev) : Bool := ((zs (CoreLeakView.run g x)).all fun z => !pubE z.1 || (askOf z.2).isNone) &&
  (uBase g dc x (st x)).all fun u => !pubE u.1 || relD (cv g id u.2.2 u.1) = relD u.1
def askN : Option (Bool × Nat × Nat × Nat × Nat) → Doc AllowedLeakage.Nm | some (a, b, c, d, e) => .list [.n a.toNat, .n b, .n c, .n d, .n e] | none => .nil
/-- L0, the anchor's block and which releases repeat bytes, the ranges of served reads -/
def leakS : Leak := fun C x => number (.cons (leakNm onA C (st x) dc) (.list ((zs (CoreLeakView.run g x)).map fun z =>
  .cons (askN (askOf (exS (.chain :: C) z))) (if seen (.chain :: C) z.1 then relD z.1 else .nil))))
/-- L0, the anchor's block, which releases repeat bytes, and the items of the design's leak -/
def leakI : Leak := fun C x => let s := CoreLeakView.run g x; number (.cons (leakNm onA C (st x) dc) (.cons (CoreLeakView.extras g s (.chain :: C) (vK g s (.chain :: C)))
  (.list ((zs s).map fun z => if seen (.chain :: C) z.1 then relD z.1 else .nil))))
def corBase := corS g dc id
def plain0 := plainS g dc id
def leakC := leakS g dc id
variable {g dc st}
theorem MoveVerdicts.of_zip {S : α → β → Prop} : ∀ {l m}, l.length = m.length → (∀ y ∈ List.zip l m, S y.1 y.2) → All2 S l m
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, e, h => .cons (h _ (.head _)) (MoveVerdicts.of_zip (by simpa using e) fun y m => h y (.tail _ m))
theorem cor_same {x} (h : corI g dc st x = true) (C) : Same0 g dc C x (st x) := by
  simp only [corI, corL, List.take, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h0, h1, h2, ⟨h3, h4⟩, h5, _⟩ := h
  have o := fun y m (v : seen C y.1.1 = true) => (h5 y m).resolve_left (by simp [seen_pub v])
  exact ⟨h1.2, fun y m z u v k w => (h0.2 y m z u).elim (by simp [seen_pub v]) (· _ (words_C z ▸ w) rfl), by simpa only [RenOK, List.mem_eraseDups] using h0.1, h1.1, h2,
    MoveVerdicts.of_zip h3 fun y m => ⟨eqv_of (h4 y m) fun v => ok_noOr (o y m (seen_cv _ ▸ v)), o y m⟩⟩
theorem cor_ex {x} (h : corS g dc st x = true) (C) : Same0 g dc C x (st x) ∧ Ex0 g dc C x (st x) := by
  have a := cor_same (List.all_eq_true.2 fun b m => List.all_eq_true.1 h b (List.mem_of_mem_take m)) C
  simp only [corS, corL, List.all_cons, id, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨a, MoveVerdicts.of_zip (MoveVerdicts.len a.ev) fun y m v => (h.2.2.2.2.2.1 y m).resolve_left (by simp [seen_pub v])⟩
theorem rel_all {C x y xs ys} {Q : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} (a : Same0 g dc C x xs) (b : Same0 g dc C y ys) (q : All2 (fun z z' => DM Q (if seen C z.1 then relD z.1 else .nil)
    (if seen C z'.1 then relD z'.1 else .nil)) (zs (CoreLeakView.run g x)) (zs (CoreLeakView.run g y))) : All2 (fun u u' => seen C u.1 = true → seen C u'.1 = true →
      DM Q (relD (cv g id u.2.2 u.1)) (relD (cv g id u'.2.2 u'.1))) (uBase g dc x xs) (uBase g dc y ys) :=
  MoveVerdicts.imp (MoveVerdicts.comp3 (MoveVerdicts.flip a.ev) q (MoveVerdicts.flip b.ev)) fun u _ u' _ ⟨z, z', e, k, e'⟩ v v' => by
    have s := e.1.1.trans ((seen_cv _).trans v); have s' := e'.1.1.trans ((seen_cv _).trans v')
    rwa [if_pos s, if_pos s', (e.1.2.2.2 s).2.2.2.1, (e'.1.2.2.2 s').2.2.2.1, rel_cl, rel_cl (CoreLeakView.cls _)] at k
/-- Where the design's events agree with the tally's, the design's leak is at most L0 and the listed items. -/
theorem hk_of_I (D : DOk g) {C x y} (a : corI g dc st x = true) (b : corI g dc st y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (h : LeakEq (leakI g dc st C x) (leakI g dc st C y)) : HK g C x y := by
  obtain ⟨Q, B, h⟩ := dm_number h; obtain ⟨p, q⟩ := dm_cons.1 h; obtain ⟨q, r⟩ := dm_cons.1 q
  exact hk_of_items D (cor_same a _) (cor_same b _) hb B p (.inl (rel_all (cor_same a _) (cor_same b _) (MoveVerdicts.unmap (dm_list r)))) q
theorem hbit_pasv {x y : List Ev} (a : DeliverySim.pasv x = true) (b : DeliverySim.pasv y = true) (l : x.length = y.length) : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit := by
  have z : ∀ {x}, DeliverySim.pasv x = true → x.map DeliverySim.PostAnswers.hbit = List.replicate x.length none := fun a => List.eq_replicate_iff.2 ⟨by simp, fun _ m => by
    obtain ⟨e, u, rfl⟩ := List.mem_map.1 m; have := List.all_eq_true.1 (DeliverySim.pasv_hon a) e u; unfold DeliverySim.PostAnswers.hbit; split; cases this; rfl⟩
  rw [z a, z b, l]
variable (D : DOk g) {C : List LedgerRules.Role} {x y : List Ev} (a : corS g dc st x = true) (b : corS g dc st y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
include D a b hb
/-- Reduction to L0. hb: parent and verdict of forged blocks, which the coalition wrote and saw. -/
theorem hk_of_S (h : LeakEq (leakS g dc st C x) (leakS g dc st C y)) : HK g C x y := by
  obtain ⟨Q, B, h⟩ := dm_number h; obtain ⟨p, q⟩ := dm_cons.1 h
  have q := MoveVerdicts.unmap (dm_list q); have a := cor_ex a (.chain :: C); have b := cor_ex b (.chain :: C)
  refine hk_of_0 D a.1 b.1 hb B p (.inl (rel_all a.1 b.1 (MoveVerdicts.imp q fun _ _ _ _ k => (dm_cons.1 k).2))) a.2 b.2 (MoveVerdicts.map_eq.1 (MoveVerdicts.imp q fun z _ z' _ k => ?_))
  replace k := (dm_cons.1 k).1; generalize askOf _ = u at k ⊢; generalize askOf _ = v at k ⊢
  rcases u with _ | ⟨_ | _, _, _, _, _⟩ <;> rcases v with _ | ⟨_ | _, _, _, _, _⟩ <;> simp [askN, Doc.list, Int.natCast_inj] at k ⊢ <;> exact k
/-- Reduction to L0, at L0 and the anchor's block alone, when plainS holds on both sides: no read is served, and the design releases new bytes exactly when the tally does. -/
theorem hk_of_SA (n : plainS g dc st x = true) (n' : plainS g dc st y = true)
    (h : LeakEq (leakBaseAnd .ancBlock dc C (st x)) (leakBaseAnd .ancBlock dc C (st y))) : HK g C x y := by
  obtain ⟨Q, B, h⟩ := dm_number h
  simp only [plainS, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at n n'
  have z : ∀ {x}, (∀ z ∈ zs (CoreLeakView.run g x), pubE z.1 = false ∨ (askOf z.2).isNone = true) →
      (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} n => by
    refine List.eq_replicate_iff.2 ⟨?_, fun _ m => ?_⟩
    · have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
    · obtain ⟨z, u, rfl⟩ := List.mem_map.1 m; have := n z u; unfold exS; split
      · simpa [seen_pub ‹_›] using this
      · rfl
  exact hk_of_0 D (cor_ex a _).1 (cor_ex b _).1 hb B h (.inr fun u m v => ((List.mem_append.1 m).elim (n.2 u) (n'.2 u)).resolve_left (by simp [seen_pub v]))
    (cor_ex a _).2 (cor_ex b _).2 (by rw [z n.1, z n'.1, show x.length = y.length by simpa using congrArg List.length hb])
omit a b hb
theorem hk_of_C (a : corBase g dc x = true) (b : corBase g dc y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit) (h : LeakEq (leakC g dc C x) (leakC g dc C y)) : HK g C x y :=
  hk_of_S D a b hb h
theorem hk_of_A (a : corBase g dc x = true) (b : corBase g dc y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit) (n : plain0 g dc x = true) (n' : plain0 g dc y = true)
    (h : LeakEq (leakBaseAnd .ancBlock dc C x) (leakBaseAnd .ancBlock dc C y)) : HK g C x y := hk_of_SA D a b hb n n' h
#print axioms hk_of_I
#print axioms hk_of_C
#print axioms hk_of_A
end LedgerRules.Priv.TallyMatch
