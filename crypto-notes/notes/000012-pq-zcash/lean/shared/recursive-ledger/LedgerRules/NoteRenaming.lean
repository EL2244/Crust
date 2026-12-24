import LedgerRules.RivalBlockEquality
/-! The names of notes do not matter. ν renames the notes N of one run, keeping key and value. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
/-- the same document, word by word -/
inductive DS (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → DS R (.w x) (.w y) | n (k) : DS R (.n k) (.n k) | nil : DS R .nil .nil
  | cons {a a' b b'} : DS R a a' → DS R b b' → DS R (.cons a b) (.cons a' b') | set {a b} : DS R a b → DS R (.set a) (.set b)
theorem DS.dm {R : α → β → Prop} {a b} (h : DS R a b) : DM R a b := by
  induction h with | w h => exact .w h | n k => exact .n k | nil => exact .nil | cons _ _ p q => exact .cons p q | set _ p => exact p.toSet
theorem DS.all {R : α → β → Prop} {a b} (h : DS R a b) : All2 R a.words b.words := by
  induction h with | w h => exact .cons h .nil | n | nil => exact .nil | cons _ _ p q => exact MoveVerdicts.app p q | set _ p => exact p
theorem DS.refl {R : α → α → Prop} : ∀ {d : Doc α}, (∀ w ∈ d.words, R w w) → DS R d d
  | .w _, h => .w (h _ (.head _)) | .n k, _ => .n k | .nil, _ => .nil | .set d, h => .set (DS.refl (d := d) h)
  | .cons _ _, h => .cons (DS.refl fun w m => h w (List.mem_append_left _ m)) (DS.refl fun w m => h w (List.mem_append_right _ m))
theorem ds_all {R : α → β → Prop} {l m} (h : All2 (DS R) l m) : DS R (.list l) (.list m) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem ds_map {R : α → β → Prop} {f : γ → Doc α} {g : γ → Doc β} {l : List γ} (h : ∀ a ∈ l, DS R (f a) (g a)) : DS R (.list (l.map f)) (.list (l.map g)) := ds_all (all2_map h)
variable (ν : Nt → Nt) (N : List Nt) (Z : List Nat)
def rnA (a : AllowedLeakage.Act) : AllowedLeakage.Act := { a with n := ν a.n }
def rnP (p : Plan) : Plan := { p with acts := p.acts.map (rnA ν), chg := ν p.chg }
def rnF (f : Form) : Form := { f with p := rnP ν f.p, chg := ν f.chg }
def rnS (s : Stamp) : Stamp := { s with forms := s.forms.map (rnF ν) }
def rnQ (q : Nat × AllowedLeakage.Src) : Nat × AllowedLeakage.Src := (q.1, match q.2 with | .nf n j => .nf (ν n) j | .cm n => .cm (ν n) | x => x)
def rn : LEv → LEv
  | .send t s => .send t (rnS ν s) | .block b p e ss => .block b p e (ss.map (rnS ν)) | .held fs => .held (fs.map (rnF ν))
  | .list t s lo vs => .list t s lo (vs.map fun v => (v.1.map (rnQ ν), v.2.map (rnQ ν))) | .read t s u c xs => .read t s u c (xs.map (rnQ ν))
  | .job t f a => .job t (rnF ν f) a | .plan k t p b => .plan k t (rnP ν p) b | .notes ns => .notes (ns.map ν) | .both x y => .both (rn x) (rn y) | x => x
/-- Z: the seeds that are shown; they name no note -/
def RenOK : Prop := ∀ n ∈ N, ((ν n).key = n.key ∧ (ν n).v = n.v ∧ (ν n).hk = n.hk) ∧ (n.cls ∉ Z ∧ n.grp ∉ Z ∧ (ν n).cls ∉ Z ∧ (ν n).grp ∉ Z) ∧
  ∀ m ∈ N, (n.id = m.id ↔ (ν n).id = (ν m).id) ∧ (n.cls = m.cls ↔ (ν n).cls = (ν m).cls) ∧ (n.grp = m.grp ↔ (ν n).grp = (ν m).grp)
def oth : AllowedLeakage.Nm → Prop | .cm _ | .pad _ | .nf .. | .clW _ | .rcm _ => False | _ => True
inductive BN : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop
  | cm {n} : n ∈ N → BN (.cm n.id) (.cm (ν n).id) | pad {n} : n ∈ N → BN (.pad n.id) (.pad (ν n).id)
  | nf {n} (k j e) : n ∈ N → BN (.nf k (2 * n.cls) j e) (.nf k (2 * (ν n).cls) j e)
  | clW {n} : n ∈ N → BN (.clW n.cls) (.clW (ν n).cls) | rcm {n} : n ∈ N → BN (.rcm n.grp) (.rcm (ν n).grp)
  | zp {c} : c ∈ Z → BN (.clW c) (.clW c) | zr {c} : c ∈ Z → BN (.rcm c) (.rcm c) | oth {a} : oth a → BN a a
def BW (x y : AllowedLeakage.Wd) : Prop := x.1 = y.1 ∧ BN ν N Z x.2 y.2
variable {ν N Z} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {xi : Nat → Nat}
theorem seen_rn : ∀ x, seen C (rn ν x) = seen C x := by intro x; induction x <;> simp [rn, seen, *]
theorem flat_rn : ∀ x, flat (rn ν x) = (flat x).map (rn ν) := by intro x; induction x <;> simp [rn, flat, *]
theorem ok0_rn : ∀ x, ok0 xi (rn ν x) = ok0 xi x := by intro x; induction x <;> simp [rn, ok0, rnS, rnF, List.all_map, Function.comp_def, *] <;> rfl
theorem notes_rn (x) : notesOf (rn ν x) = (notesOf x).map ν ∧ (plans (rn ν x)).map (fun p => (p.f, p.chg)) = ((plans x).map fun p => (p.f, p.chg)).map fun q => (q.1, ν q.2) := by
  have : ∀ q, (rnQ ν q).2.notes = q.2.notes.map ν := fun q => by unfold rnQ; cases q.2 <;> rfl
  cases x <;> simp [rn, notesOf, forms, plans, rnS, rnF, rnP, rnA, Plan.notes, List.flatMap_map, List.map_flatMap, List.flatMap_assoc, Function.comp_def, this]
theorem ds_oth {d : D} (h : ∀ w ∈ d.words, oth w.2) : DS (BW ν N Z) d d := DS.refl fun w m => ⟨rfl, .oth (h w m)⟩
theorem ds_listed {p : Plan} {l m : List D} (h : All2 (DS (BW ν N Z)) l m) : DS (BW ν N Z) (listed on p l) (listed on (rnP ν p) m) := by
  have nl : ∀ x y : D, DS (BW ν N Z) x y → (x != .nil) = (y != .nil) := fun x y h => by cases h <;> rfl
  unfold listed; show DS _ (if on .ord && p.ord != [] then _ else _) (if on .ord && p.ord != [] then _ else _); split
  · refine ds_all (MoveVerdicts.filter (all2_map fun i _ => ?_) nl); rw [← MoveVerdicts.len h]
    by_cases k : i < l.length
    · exact MoveVerdicts.get h _ _ i k
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← MoveVerdicts.len h]; omega)]; exact .n _
  · exact .set (ds_all (MoveVerdicts.filter h nl))
theorem ds_memo (z p) : DS (BW ν N Z) (memoD z p) (memoD z p) := ds_oth fun w m => by
  simp only [memoD, Doc.ws, List.map_map, mem_words_map] at m; obtain ⟨_, _, m⟩ := m; cases List.mem_singleton.1 m; trivial
variable (K : RenOK ν N Z)
include K
theorem bn_bij : Bij (BN ν N Z) := by
  intro a b a' b' p q
  have o : ∀ {a b}, BN ν N Z a b → (oth a ↔ oth b) ∧ (oth a → a = b) := fun h => by cases h <;> simp [oth]
  by_cases u : oth a
  · obtain rfl := (o p).2 u; exact ⟨fun e => e.trans ((o q).2 (e ▸ u)), fun e => e.trans ((o q).2 ((o q).1.2 (e ▸ u))).symm⟩
  by_cases v : oth a'
  · obtain rfl := (o q).2 v; exact iff_of_false (fun e => u (e ▸ v)) fun e => u ((o p).1.2 (e ▸ v))
  cases p <;> cases q <;> (try contradiction) <;> (try simp; done) <;> simp only [AllowedLeakage.Nm.cm.injEq, AllowedLeakage.Nm.pad.injEq, AllowedLeakage.Nm.nf.injEq, AllowedLeakage.Nm.clW.injEq, AllowedLeakage.Nm.rcm.injEq]
  case cm.cm p _ q | pad.pad p _ q => exact ((K _ p).2.2 _ q).1
  case nf.nf p _ _ _ _ q => have := ((K _ p).2.2 _ q).2.1; exact and_congr_right fun _ => and_congr_left fun _ => by omega
  case clW.clW p _ q => exact ((K _ p).2.2 _ q).2.1
  case rcm.rcm p _ q => exact ((K _ p).2.2 _ q).2.2
  case clW.zp p _ q | rcm.zr p _ q | zp.clW q _ p | zr.rcm q _ p => have := (K _ p).2.1; grind
theorem ds_open {n} (m : n ∈ N) : DS (BW ν N Z) (opening n) (opening (ν n)) := by
  obtain ⟨⟨a, b, c⟩, _⟩ := K n m; unfold opening; rw [a, b, c]
  exact .cons (.n _) (.cons (.n _) (.cons (ds_oth (by rcases n.key with _ | ⟨p, j⟩ <;> simp [keyD, Doc.words, oth])) (.cons (.w ⟨rfl, .clW m⟩) (.cons (.w ⟨rfl, .rcm m⟩) .nil))))
theorem keys_rn {p : Plan} (h : ∀ n ∈ p.notes, n ∈ N) : inKeys (rnP ν p) = inKeys p := by
  unfold inKeys; simp only [rnP, List.filterMap_map]; congr 1
  have : ∀ l : List AllowedLeakage.Act, (∀ a ∈ l, a.n ∈ N) → l.filterMap ((fun a => if a.spend && a.r = p.me then a.n.key else none) ∘ rnA ν) = l.filterMap fun a => if a.spend && a.r = p.me then a.n.key else none := by
    intro l h; induction l with
    | nil => rfl
    | cons a l ih => rw [List.filterMap_cons, List.filterMap_cons, ih fun b m => h b (.tail _ m)]; simp only [Function.comp, rnA, (K _ (h a (.head _))).1.1]; rfl
  exact this _ fun a m => h _ (.tail _ (List.mem_map_of_mem m))
theorem ds_planD {p : Plan} (h : ∀ n ∈ p.notes, n ∈ N) (ow i r) : DS (BW ν N Z) (.list (planD on p ow i r)) (.list (planD on (rnP ν p) ow i r)) := by
  rw [planD_eq, planD_eq]
  refine .cons (ds_listed ?_) (.cons ?_ .nil)
  · show All2 _ _ ((p.acts.map (rnA ν)).map _); rw [List.map_map]
    refine all2_map fun a m => ?_; have m := h _ (.tail _ (List.mem_map_of_mem m))
    cases e : ow a.r <;> simp only [Function.comp, t24, rnA, rnP, e, (K _ m).1.1, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    · exact ds_oth (by split <;> simp [Doc.words, oth])
    · refine .cons (.n _) (.cons (.w ⟨rfl, .oth trivial⟩) (.cons (.n _) (.cons (ds_open K m) (ds_oth ?_))))
      split <;> split <;> rcases a.n.key with _ | ⟨_, _⟩ <;> simp [akD, Doc.list, Doc.words, oth]
  · cases e : ow p.f <;> simp only [rnP, e, if_true, Bool.false_eq_true, if_false]
    · exact ds_oth (by split <;> simp [Doc.words, oth])
    · exact .cons (.w ⟨rfl, .oth trivial⟩) (ds_open K (h _ (.head _)))
variable (S : Std on)
include S
theorem ds_form {f : Form} (c : f.chg ∈ N) (a : ∀ x ∈ f.p.acts, x.n ∈ N) : DS (BW ν N Z) (form on f) (form on (rnF ν f)) := by
  have l : All2 (DS (BW ν N Z)) (f.p.acts.map (a21 on f)) ((rnF ν f).p.acts.map (a21 on (rnF ν f))) := by
    show All2 _ _ ((f.p.acts.map (rnA ν)).map _); rw [List.map_map]
    refine all2_map fun x m => .cons (.n _) (.cons (ds_oth ?_) (.cons (.set ?_) .nil))
    · split <;> simp [Doc.words, oth]
    · show DS _ (.list (if f.skip.contains x.r then _ else _)) (.list (if f.skip.contains x.r then _ else _)); split
      · exact .nil
      · have k := (K _ (a x m)).1.1
        refine .cons (.w ⟨rfl, ?_⟩) (.cons (.w ⟨rfl, ?_⟩) .nil) <;> simp only [n0, n1, nfn, rnA, rnF, k] <;> split <;> constructor <;> exact a x m
  rw [form_eq S, form_eq S]
  refine .cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (DS.refl (by simp [Doc.list, Doc.words])) (.cons (ds_memo _ _) (.cons (.w ⟨rfl, .oth trivial⟩) (.cons (ds_listed l) (.cons ?_ .nil)))))))
  · show DS _ (if f.skip.contains f.p.f then _ else _) (if f.skip.contains f.p.f then _ else _); split
    · exact .nil
    · exact .w ⟨rfl, .cm c⟩
theorem ds_ev : ∀ {x}, ok0 xi x = true → (∀ y ∈ flat x, (∀ n ∈ notesOf y, n ∈ N) ∧ ∀ c, y = .seed c → c ∈ Z) → DS (BW ν N Z) (ev on C x) (ev on C (rn ν x)) := by
  have st : ∀ s : Stamp, (∀ f ∈ s.forms, DS (BW ν N Z) (form on f) (form on (rnF ν f))) → DS (BW ν N Z) (stamp on true s) (stamp on true (rnS ν s)) := fun s h => by
    have o : ∀ k, DS (BW ν N Z) (.cons (if on .rel then .w (0, .rel s.rel) else .nil) (.list (.n k :: s.own.map .n))) _ :=
      fun k => ds_oth (by split <;> simp [Doc.list, Doc.words, oth, mem_words_map])
    unfold stamp rnS; cases e : s.forms <;> simp only [e, S.t .mark (by decide), if_true, List.map_cons, List.map_nil, List.map_map, List.forall_mem_cons, num, List.all_cons, List.all_map] at h ⊢
    · exact .cons (.n _) (.cons (.n _) (.cons (o _) .nil))
    · exact .cons (.n _) (.cons (.n _) (.cons (o _) (.cons h.1 (.cons (.set (ds_map h.2)) .nil))))
  have fo : ∀ {x f}, (∀ n ∈ notesOf x, n ∈ N) → plans x = (forms x).map (·.p) → f ∈ forms x → DS (BW ν N Z) (form on f) (form on (rnF ν f)) := fun {x f} h e m =>
    ds_form K S (h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))) fun a u =>
      h _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, e ▸ List.mem_map_of_mem m, .tail _ (List.mem_map_of_mem u)⟩))
  have rc : ∀ t : List _root_.LedgerRules.Role, DS (BW ν N Z) (if on .recv then .list ((t.filter C.contains).map roleD) else .nil) _ := fun t => ds_oth (by
    split <;> simp only [mem_words_map, Doc.words, List.not_mem_nil, false_imp_iff, implies_true]; rintro w ⟨a, _, m⟩; cases a <;> simp [roleD, Doc.tup, Doc.list, Doc.words] at m)
  intro x; induction x <;> intro o h <;> simp only [ok0, Bool.false_eq_true, Bool.and_eq_true, Bool.not_eq_true', flat, List.forall_mem_append, List.forall_mem_singleton] at o h
  case both p q => exact .cons (p o.1 h.1) (q o.2 h.2)
  all_goals simp only [ev, rn, S.t .ancPool (by decide), S.t .ancChain (by decide), S.t .group (by decide), S.t .order (by decide), if_true, List.map_map]
  case send => exact .cons (.n _) (.cons (rc _) (.cons (st _ fun f m => fo h.1 rfl m) .nil))
  case block => exact .cons (.n _) (.cons (.n _) (.cons (ds_map fun s u => st _ fun f m => fo h.1 rfl (List.mem_flatMap.2 ⟨s, u, m⟩)) .nil))
  case held => exact .cons (.n _) (.cons (.set (ds_map fun f m => fo h.1 rfl m)) .nil)
  case notes => exact .cons (.n _) (.cons (.set (ds_map fun n m => ds_open K (h.1 n (by simp [notesOf, m])))) .nil)
  case seed => exact .cons (.n _) (.cons (.w ⟨rfl, .zp (h.2 _ rfl)⟩) (.cons (.w ⟨rfl, .zr (h.2 _ rfl)⟩) .nil))
  case job t f a =>
    have n : ∀ n ∈ f.p.notes, n ∈ N := fun n m => h.1 n (by simp [notesOf, plans, forms, m])
    refine .cons (.n _) (.cons (rc _) ?_); split
    · exact .nil
    · exact .cons (.n _) (.cons (.n _) (.cons (by
        rw [show (rnF ν f).p = rnP ν f.p from rfl, keys_rn K n]; exact ds_oth (by simp [Doc.bag, Doc.words, mem_words_map, keyD]; rintro _ _ _ _ _ _ rfl; trivial)) (ds_planD K n _ _ _)))
  case plan k t p b =>
    refine .cons (.n _) (.cons (rc _) ?_); split
    · exact .nil
    · have n : ∀ n ∈ p.notes, n ∈ N := fun n m => h.1 n (by simp [notesOf, plans, m])
      have e : (rnP ν p).net = p.net := by
        simp only [Plan.net, rnP, List.map_map]; congr 2; exact List.map_congr_left fun a m => by simp only [Function.comp, rnA, (K _ (n _ (.tail _ (List.mem_map_of_mem m)))).1.2.1]
      rw [e]; exact .cons (.n _) (.cons (DS.refl (by simp [extD, num, Doc.list, Doc.words])) (.cons (ds_memo _ _) (.cons (.n _) (.cons (.n _) (ds_planD K n _ _ _)))))
  case no => exact .cons (.n _) (.cons (rc _) .nil)
  case read =>
    subst o; refine .cons (.n _) (.cons (rc _) (.cons (.n _) (.cons (.n _) (.cons ?_ .nil)))); split
    · exact .nil
    · exact .set (ds_map fun ⟨e, q⟩ m => .cons (.n _) (.cons (.n _) (.cons .nil .nil)))
  all_goals exact ds_oth (by simp [Doc.tup, Doc.list, Doc.words, oth, keyD, akD, num])
end LedgerRules.Priv.TallyMatch
