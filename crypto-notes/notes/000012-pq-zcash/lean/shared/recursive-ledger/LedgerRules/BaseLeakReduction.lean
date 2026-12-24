import LedgerRules.RenamedRowsMatch
import LedgerRules.CoalitionPlays
/-! Reduction to L0: where the design's events are those of the tally with tags, equal L0 (anchors as blocks) gives what an equal leak of the design gives. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {cl xi : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {U U' : List (LEv × Nat × (Nat → Nat))}
theorem ok_ns {T x d} (h : okK on C T x = some d) (n : nb x) : ns x ∧ NS d := by
  unfold okK at h
  cases x <;> simp only [known.ok, Option.map_eq_some_iff, reduceCtorEq] at h <;> simp only [ns, nb, true_and] at n ⊢ <;>
    obtain ⟨q, _, rfl⟩ := h <;> simp only [Doc.tup, Doc.list, ns_cons, ns_open, true_and] <;> (try simp [NS, Doc.words]; done)
  rcases q.key with _ | ⟨p, j⟩ <;> simp [NS, Doc.words, keyD, ns]
theorem kno_0K (S : Std on) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true) {e} :
    (e ∈ kno on C (tK g cl U) ↔ e ∈ kno on C (tTally U)) ∧ (e ∈ kno on C (tTally U) → NS e) := by
  have v := fun a => vis_0K (g := g) (cl := cl) (a := a) S O
  have c : ∀ a, ns a → (vis on C (tK g cl U)).contains a = (vis on C (tTally U)).contains a := fun a n => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact (v a).1 n
  have pk : pak on C (tK g cl U) = pak on C (tTally U) := by funext a; simp only [pak, npf.2.2, c (.party _) trivial]
  have op : opened on C (tK g cl U) = opened on C (tTally U) := by
    funext a; simp only [opened, pk, c (.clW _) trivial, c (.rcm _) trivial, c (.key _ _) trivial]
  have ok : ∀ x, ns x → okK on C (tK g cl U) x = okK on C (tTally U) x := fun x n => by
    unfold okK; rw [pk, op, (npf (C := C)).1, (npf (C := C)).2.1]; cases x <;> simp only [known.ok, c (.clW _) trivial]; exact absurd n id
  have l : ∀ e, e ∈ l1 on C (tK g cl U) ↔ e ∈ l1 on C (tTally U) := fun e => by
    rw [mem_l1, mem_l1]
    exact ⟨fun ⟨x, m, d, p, q⟩ => have n := (ok_ns p ((v x).2 (.inr m))).1; ⟨x, ((v x).1 n).1 m, d, ok x n ▸ p, q⟩,
      fun ⟨x, m, d, p, q⟩ => have n := (ok_ns p ((v x).2 (.inl m))).1; ⟨x, ((v x).1 n).2 m, d, (ok x n).symm ▸ p, q⟩⟩
  have k : ∀ l a, ns (kn l a) := fun l a => by unfold kn; split <;> trivial
  refine ⟨by simp only [mem_kno, l, (v (.party _)).1 trivial, (v _).1 (k _ _)], fun m => ?_⟩
  rcases mem_kno.1 m with m | ⟨l, a, _, rfl, _⟩
  · obtain ⟨x, z, d, p, rfl⟩ := mem_l1.1 m; have := ok_ns p ((v x).2 (.inl z))
    simp only [Doc.tup, Doc.list, ns_cons, this.2]; simp [NS, Doc.words, this.1]
  · have := k l a; simp [NS, e37, Doc.tup, Doc.list, Doc.words, this]; trivial
theorem pos_0 (g : CoreLeakView.Dial) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true) (O' : ∀ u ∈ U', seen C u.1 = true → ok0 xi u.1 = true) (d : DL on C (tTally U) (tTally U') R π) :
    All2 (fun u u' => seen C u.1 = seen C u'.1 ∧ (seen C u.1 = true → u.2.1 = u'.2.1 ∧ DM R (ev on C u.1) (ev on C u'.1))) U U' := by
  have h := d.b.mono (S := R) fun _ _ _ _ h => h.1
  simp only [body, (es_0K (g := g) (cl := id) O).1, (es_0K (g := g) (cl := id) O').1] at h
  refine MoveVerdicts.imp (MoveVerdicts.unmap (dm_list h)) fun u _ u' _ q => ?_
  cases a : seen C u.1 <;> cases b : seen C u'.1 <;> simp [evS, seen, a, b, ev, Doc.tup, Doc.list, Int.natCast_inj] at q ⊢
  exact q.symm
theorem dl_0K (S : Std on) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true) (O' : ∀ u ∈ U', seen C u.1 = true → ok0 xi u.1 = true)
    (d : DL on C (tTally U) (tTally U') R π) (B : Bij ρ) (hr : All2 (fun u u' => seen C u.1 = true → DM ρ (relD (cv g cl u.2.2 u.1)) (relD (cv g cl u'.2.2 u'.1))) U U') :
    ∃ R' π', DL on C (tK g cl U) (tK g cl U') R' π' ∧ ∀ a b, π' a b → (¬pd a ∧ ¬pd b) ∨ π a b := by
  let P : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop := fun a b => (π a b ∧ ns a ∧ ns b) ∨ (∃ r i r' i', a = .sig r i 0 ∧ b = .sig r' i' 0 ∧ π (.plnW r i) (.plnW r' i')) ∨
    ∃ v v', a = .rel v ∧ b = .rel v' ∧ ρ (.zone 7 (.rel v)) (.zone 7 (.rel v'))
  have kw : ∀ {T e w}, e ∈ kno on C T → w ∈ e.words → w ∈ (all on C T).words := fun m h => List.mem_append_right _ (mem_words_list.2 ⟨_, m, h⟩)
  have k := fun e => kno_0K (g := g) (cl := cl) (e := e) S O; have k' := fun e => kno_0K (g := g) (cl := cl) (e := e) S O'
  refine ⟨fun x y => RS R π ρ x y ∧ x ∈ (all on C (tK g cl U)).words ∧ y ∈ (all on C (tK g cl U')).words,
    fun a b => P a b ∧ (∃ z, (z, a) ∈ (all on C (tK g cl U)).words) ∧ ∃ z, (z, b) ∈ (all on C (tK g cl U')).words,
    ⟨?_, ?_, ⟨fun x m => ?_, fun y m => ?_⟩, ?_, fun _ _ p => p.2, fun i j l r => ?_⟩, by
      rintro _ _ ⟨p | ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩, _⟩ <;> first | exact .inr p.1 | exact .inl ⟨id, id⟩⟩
  · rintro a b a' b' ⟨p | ⟨_, _, _, _, rfl, rfl, p⟩ | ⟨_, _, rfl, rfl, p⟩, _⟩ ⟨q | ⟨_, _, _, _, rfl, rfl, q⟩ | ⟨_, _, rfl, rfl, q⟩, _⟩ <;>
      first
      | exact d.B _ _ _ _ p.1 q.1
      | exact ⟨fun e => by subst e; exact absurd p.2.1 id, fun e => by subst e; exact absurd p.2.2 id⟩
      | exact ⟨fun e => by subst e; exact absurd q.2.1 id, fun e => by subst e; exact absurd q.2.2 id⟩
      | simpa using d.B _ _ _ _ p q
      | simpa using B _ _ _ _ p q
      | simp
  · refine DM.mono (R := RS R π ρ) ?_ fun x u y v r => ⟨⟨r, List.mem_append_left _ u, List.mem_append_left _ v⟩, ?_, ?_⟩
    · have z : DM (RS R π ρ) (.bag []) (.bag []) := DM.nil.toSet
      simp only [body, (es_0K O).2, (es_0K O').2]
      refine dm_of_all2 (MoveVerdicts.app (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (pos_0 g O O' d) hr) fun u m u' m' ⟨q, r⟩ => ?_)) (.cons (.cons (.n _) (.cons z .nil)) .nil))
      simp only [evS, seen_cv, ← q.1]; split
      · exact cv_ev S d.pi (O u m ‹_›) (O' u' m' (q.1 ▸ ‹_›)) (q.2 ‹_›).2 (r ‹_›)
      · exact .nil
    all_goals simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, ‹_›, rfl⟩
  · obtain ⟨y, n, q⟩ := d.k.1 x ((k x).1.1 m)
    exact ⟨y, (k' y).1.2 n, (dm_ns q ((k x).2 ((k x).1.1 m)) ((k' y).2 n)).mono fun a u b v r => ⟨r, kw m u, kw ((k' y).1.2 n) v⟩⟩
  · obtain ⟨x, n, q⟩ := d.k.2 y ((k' y).1.1 m)
    exact ⟨x, (k x).1.2 n, ((dm_ns (π := π) (ρ := ρ) q.symm ((k x).2 n) ((k' y).2 ((k' y).1.1 m))).mono fun a u b v r => ⟨r, kw ((k x).1.2 n) u, kw m v⟩).symm⟩
  · rintro x y ⟨r | ⟨_, _, _, _, rfl, rfl, r⟩ | ⟨_, _, rfl, rfl, r⟩, u, v⟩ n n'
    · exact ⟨.inl ⟨d.pi _ _ r.1 n n', r.2⟩, ⟨_, u⟩, _, v⟩
    · exact ⟨.inr (.inl ⟨_, _, _, _, rfl, rfl, r⟩), ⟨_, u⟩, _, v⟩
    · exact ⟨.inr (.inr ⟨_, _, rfl, rfl, r⟩), ⟨_, u⟩, _, v⟩
  · have f : ∀ {z a y}, RS R π ρ (z, .cm a) y → R (z, .cm a) y := fun h => h.elim (·.1) (·.elim (fun ⟨_, _, _, _, e, _⟩ => by cases e) fun ⟨_, _, e, _⟩ => by cases e)
    exact ⟨fun q => (d.c3 _ _ _ (f r.1)).1 (f q.1), fun q => (d.c3 _ _ _ (f r.1)).2 (f q.1)⟩

def onA : AllowedLeakage.On := fun j => onCore j || j = .ord || j = .ancBlock
def whyOf (k : Nat) : Nat := if k = 11 ∨ 16 ≤ k then 4 else 2
def askOf : CoreLeakView.Ex → Option (Bool × Nat × Nat × Nat × Nat) | .ask a b c d e => some (a, b, c, d, e) | _ => none
def exOk : LEv × Nat → CoreLeakView.Ex → Bool
  | (.no _, k), .why j => j = whyOf k | (.no _, _), _ => false | _, .nil | _, .ask .. => true | _, _ => false
def rels : LEv → List Nat | .send _ s => [s.rel] | .block _ _ _ ss => ss.map (·.rel) | .both x y => rels x ++ rels y | _ => []
/-- the tally's event on xs (x itself, or x with change folded), the kind of move, and the design's release for each event of the tally -/
def uBase0 (g : CoreLeakView.Dial) (dc : Decl) (x xs : List Ev) : List (LEv × Nat × (Nat → Nat)) :=
  (((xs.foldl (lowerEv onA) { d := dc }).out.reverse.zip xs).zip (CoreLeakView.run g x).t.out.reverse).map fun y =>
    (du y.1.1, kind y.1.2, fun v => (((rels (du y.1.1)).zip (rels y.2)).lookup v).getD v)
/-- the recursive design's name of a note, read off the two lists of events -/
def nuOf (l : List (Nt × Nt)) (n : Nt) : Nt := (l.lookup n).getD n
abbrev nu0 (g : CoreLeakView.Dial) (dc : Decl) (x xs : List Ev) : Nt → Nt :=
  nuOf (((nU (uBase0 g dc x xs)).zip (((CoreLeakView.run g x).t.out.reverse.flatMap flat).flatMap notesOf)).filter fun y => y.1 != y.2).eraseDups
def zTally (g : CoreLeakView.Dial) (dc : Decl) (x xs : List Ev) : List Nat := (uBase0 g dc x xs).flatMap fun u => (flat u.1).filterMap fun | .seed c => some c | _ => none
def uBase (g : CoreLeakView.Dial) (dc : Decl) (x xs : List Ev) := rU (nu0 g dc x xs) (uBase0 g dc x xs)
/-- the recursive design's ledger writes the tally's events, with its own names of notes, and the class of the anchor's block and the index of the anchor as tags -/
structure Same0 (g : CoreLeakView.Dial) (dc : Decl) (C : List LedgerRules.Role) (x xs : List Ev) : Prop where
  len : xs.length = x.length
  seeds : ∀ y ∈ (CoreLeakView.run g x).seeds, ∀ z ∈ (CoreLeakView.run g x).t.out, seen C z = true → ∀ k, (k, .rcm (4 * y.2)) ∉ (ev onA C z).words
  ren : RenOK (nu0 g dc x xs) (nU (uBase0 g dc x xs)) (zTally g dc x xs)
  agr : CoreLeakView.agrees g x = true
  cls : let T := (uBase g dc x xs).map (·.1); (CoreLeakView.run g x).t.nodes.map (·.cls) = (((x.map DeliverySim.PostAnswers.hbit).zip T).foldl cstep2 [(0, 0, [])]).map (·.1) ∧ NamB (bF T)
  ev : All2 (fun u z => Eqv onA C z.1 (cv g (CoreLeakView.cls (CoreLeakView.run g x)) u.2.2 u.1) ∧ (seen C u.1 = true →
    ok0 (fun a => g.x (CoreLeakView.ht (CoreLeakView.run g x) a)) u.1 = true)) (uBase g dc x xs) (zs (CoreLeakView.run g x))
/-- no item but refusals and reads -/
def Ex0 (g : CoreLeakView.Dial) (dc : Decl) (C : List LedgerRules.Role) (x xs : List Ev) : Prop :=
  All2 (fun u z => seen C u.1 = true → exOk (u.1, u.2.1) z.2 = true) (uBase g dc x xs) (zs (CoreLeakView.run g x))
theorem MoveVerdicts.comp3 {A : α → β → Prop} {B : α → γ → Prop} {A' : γ → δ → Prop} {l z l'} (a : All2 A l z) (b : All2 B l l') :
    ∀ {z'}, All2 A' l' z' → All2 (fun x y => ∃ u u', A u x ∧ B u u' ∧ A' u' y) z z' := by
  induction a generalizing l' with
  | nil => intro _ c; cases b; cases c; exact .nil
  | cons p _ ih => intro _ c; cases b with | cons q b => cases c with | cons r c => exact .cons ⟨_, _, p, q, r⟩ (ih b c)
theorem MoveVerdicts.map_eq {f : α → γ} {h : β → γ} {l m} : All2 (fun a b => f a = h b) l m ↔ l.map f = m.map h := by
  refine ⟨fun a => by induction a <;> simp [*], fun e => ?_⟩
  induction l generalizing m with
  | nil => cases m <;> simp at e; exact .nil
  | cons a l ih => cases m <;> simp at e; exact .cons e.1 (ih e.2)
theorem rel_cl (cl rl z) : relD (cv g cl rl z) = relD (cv g id rl z) := by induction z <;> simp [cv, relD, cvS, Function.comp_def, *]
theorem par_cv (rl z k) : par (cv g cl rl z) = par (.both z (.own k)) := by
  have : ∀ z, flat z ≠ [] := fun z => by induction z <;> simp_all [flat]
  unfold par; rw [flat_cv, flat]; cases e : flat z with
  | nil => exact absurd e (this z)
  | cons a l => cases a <;> rfl
theorem run_len (g : CoreLeakView.Dial) : ∀ l : List Ev, (CoreLeakView.run g l.reverse).t.out.length = l.length
  | [] => rfl
  | e :: l => by
    obtain ⟨z, _, _, a, _⟩ := step_h g (CoreLeakView.run g l.reverse) e
    rw [show CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e by simp [CoreLeakView.run], a, List.length_cons, run_len g l]; rfl
variable {dc : Decl} {x y xs ys : List Ev}
theorem Eqv.par {z y} (h : Eqv on (.chain :: C) z y) : par z = par y := by
  have n : ∀ {z}, seen (.chain :: C) z = false → TallyMatch.par z = none := fun v => by
    unfold TallyMatch.par; split
    · rw [seen_head ‹_›] at v; simp [seen] at v
    · rfl
  cases v : seen (.chain :: C) z
  · rw [n v, n (h.1 ▸ v)]
  · exact (h.2.2.2 v).2.2.2.2.1
theorem rcm_ev (S : Std on) {T k} (o : ∀ z ∈ T, seen C z = true → noOr z) (h : .rcm k ∈ (leakN on C T).words) :
    ∃ z ∈ T, seen C z = true ∧ ∃ j, (j, .rcm k) ∈ (ev on C z).words := by
  have ok : ∀ x d j, okK on C T x = some d → (j, AllowedLeakage.Nm.rcm k) ∈ d.words → .rcm k ∈ vis on C T := fun x => by
    have op : ∀ {n j}, opened on C T n = true → (j, AllowedLeakage.Nm.rcm k) ∈ (opening n).words → .rcm k ∈ vis on C T := fun {n j} o m => by
      rcases e : n.key with _ | ⟨p, i⟩ <;> simp [opening, opened, e, keyD, Doc.tup, Doc.list, Doc.words] at o m <;> simp [m, o]
    unfold okK; induction x <;> intro d j h m <;> simp only [known.ok, Option.map_eq_some_iff, reduceCtorEq] at h
    case rdW ih =>
      split at h
      · cases h; simp [Doc.tup, Doc.list, Doc.words] at m; rw [m.2]; exact List.contains_iff_mem.1 ‹_›
      · obtain ⟨d, z, rfl⟩ := Option.map_eq_some_iff.1 h; exact ih d j z (by simpa [Doc.tup, Doc.list, Doc.words] using m)
    case nf => obtain ⟨q, _, rfl⟩ := h; rcases e : q.key with _ | ⟨p, i⟩ <;> simp [e, keyD, Doc.tup, Doc.list, Doc.words] at m
    all_goals obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp only [Bool.and_eq_true] at this
              exact op this.1.2 (by simpa [Doc.tup, Doc.list, Doc.words] using m)
  have v : .rcm k ∈ vis on C T := by
    rw [leakN_eq C T S] at h
    obtain ⟨⟨j, a⟩, m, e⟩ := ((rename_words _ _ 0).2 _ h).resolve_right (by simp)
    obtain rfl : a = .rcm k := by unfold keep at e; dsimp only at e; split at e <;> (try split at e) <;> (try split at e) <;> (try split at e) <;> simp_all
    rcases List.mem_append.1 m with m | m
    · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, m, rfl⟩
    · obtain ⟨e, u, m⟩ := mem_words_list.1 m
      rcases mem_kno.1 u with u | ⟨l, a, _, rfl, _⟩
      · obtain ⟨x, s, d, p, rfl⟩ := mem_l1.1 u; simp [Doc.tup, Doc.list, Doc.words] at m
        exact m.elim (fun m => m.2 ▸ s) (ok x d j p)
      · simp [e37, kn, Doc.tup, Doc.list, Doc.words] at m; split at m <;> simp at m
  simp only [vis, body, es_plain o, Doc.list, Doc.bag, Doc.words, List.append_nil, List.mem_eraseDups, List.mem_map, mem_words_map, evS] at v
  obtain ⟨⟨j, _⟩, ⟨z, m, w⟩, rfl⟩ := v
  cases s : seen C z <;> simp [s, Doc.words] at w; exact ⟨z, m, s, j, w⟩
theorem same_0 (on : CoreLeakView.on g = onA) (a : Same0 g dc C x xs) : let s := CoreLeakView.run g x; (AllowedLeakage.lower onA xs dc).map dl = tTally (uBase0 g dc x xs) ∧ (zs s).map (·.1) = s.t.out.reverse ∧
    All2 (Eqv onA C) (CoreLeakView.lower g s C) (tK g (CoreLeakView.cls s) (uBase g dc x xs)) ∧ sdK g s C = [] := by
  have r := run_h g x.reverse; rw [List.reverse_reverse] at r
  have e : (zs (CoreLeakView.run g x)).map (·.1) = (CoreLeakView.run g x).t.out.reverse := by rw [zs, List.map_reverse, List.map_fst_zip (by rw [r.2.1]; exact Nat.le_refl _)]
  have l := run_len g x.reverse; rw [List.reverse_reverse] at l
  have q : All2 (Eqv onA C) (CoreLeakView.run g x).t.out.reverse ((uBase g dc x xs).map fun u => cv g (CoreLeakView.cls (CoreLeakView.run g x)) u.2.2 u.1) := e ▸ MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.flip a.ev) fun _ _ _ _ h => h.1)
  have n : ∀ y ∈ (CoreLeakView.run g x).seeds, ∀ t, t = [] ∨ t = [.notes []] → (leakN (CoreLeakView.on g) C ((CoreLeakView.run g x).t.out.reverse ++ t)).words.contains (.rcm (4 * y.2)) = false :=
    fun y m t ht => Bool.eq_false_iff.2 fun h => by
      rw [on] at h
      obtain ⟨z, u, v, j, w⟩ := rcm_ev std_anc (fun z u v => (List.mem_append.1 u).elim (fun u => let ⟨_, _, k⟩ := MoveVerdicts.mem q z u; (k.2.2.2 v).1)
        fun u => by rcases ht with rfl | rfl <;> simp at u; subst u; trivial) (List.contains_iff_mem.1 h)
      rcases List.mem_append.1 u with u | u
      · exact a.seeds y m z (List.mem_reverse.1 u) v j w
      · rcases ht with rfl | rfl <;> simp at u; subst u; simp [ev, Doc.tup, Doc.list, Doc.bag, Doc.words] at w
  have lo : CoreLeakView.lower g (CoreLeakView.run g x) C = (CoreLeakView.run g x).t.out.reverse ++ [.notes []] := by
    simp only [CoreLeakView.lower]; rw [List.filter_eq_nil_iff.2 fun y m => by have := n y m [] (.inl rfl); rw [List.append_nil] at this; simp only [this, Bool.false_and, Bool.false_eq_true, not_false_eq_true]]; rfl
  refine ⟨?_, e, lo ▸ MoveVerdicts.app q (.cons ⟨rfl, rfl, rfl, fun _ => ⟨trivial, trivial, rfl, rfl, rfl, rfl⟩⟩ .nil), by
    unfold sdK vK; rw [lo, List.filter_eq_nil_iff.2 fun y m => by simp only [n y m _ (.inr rfl), Bool.false_and, Bool.false_eq_true, not_false_eq_true]]; rfl⟩
  unfold AllowedLeakage.lower tTally uBase0; rw [List.map_map, List.map_map]
  conv => lhs; rw [← List.map_fst_zip (l₁ := List.zip _ xs) (l₂ := (CoreLeakView.run g x).t.out.reverse) (by simp [l, ← a.len]; omega), List.map_map]
  rfl
theorem Same0.noOr (a : Same0 g dc C x xs) : ∀ z ∈ tTally (uBase0 g dc x xs), seen C z = true → noOr z := List.forall_mem_map.2 fun u m v => by
  obtain ⟨_, _, q⟩ := MoveVerdicts.mem a.ev _ (List.mem_map_of_mem m)
  have := (ok0_rn _).symm.trans (q.2 ((seen_rn _).trans v)); cases e : u.1 <;> simp [e, ok0, TallyMatch.noOr] at this ⊢
theorem on_A (D : DOk g) : CoreLeakView.on g = onA := by funext j; simp only [CoreLeakView.on, onA, D.ord, Bool.and_true]; rw [Bool.or_right_comm]
/-- L0's rows on the tally give L0's rows on the recursive design's ledger; premise: which releases repeat bytes. -/
theorem dl_of_0 (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    {Q} (B : Bij Q) (h : DM Q (leakNm onA C xs dc) (leakNm onA C ys dc))
    (hr : All2 (fun u u' => seen (.chain :: C) u.1 = true → seen (.chain :: C) u'.1 = true → DM Q (relD (cv g id u.2.2 u.1)) (relD (cv g id u'.2.2 u'.1))) (uBase g dc x xs) (uBase g dc y ys) ∨
      ∀ u ∈ uBase g dc x xs ++ uBase g dc y ys, seen (.chain :: C) u.1 = true → relD (cv g id u.2.2 u.1) = relD u.1) :
    ∃ R' π', DL (CoreLeakView.on g) (.chain :: C) (CoreLeakView.lower g (CoreLeakView.run g x) (.chain :: C)) (CoreLeakView.lower g (CoreLeakView.run g y) (.chain :: C)) R' π' ∧ Lnk Q π' ∧ ∃ R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop,
      All2 (fun u u' => seen (.chain :: C) u.1 = seen (.chain :: C) u'.1 ∧ (seen (.chain :: C) u.1 = true → u.2.1 = u'.2.1 ∧
        DM R (ev onA (.chain :: C) u.1) (ev onA (.chain :: C) u'.1))) (uBase g dc x xs) (uBase g dc y ys) := by
  have S : Std onA := std_anc
  have on := on_A D
  obtain ⟨R, π, d, l1⟩ := dl_of_dm (C := .chain :: C) (T := AllowedLeakage.lower onA xs dc) (T' := AllowedLeakage.lower onA ys dc) S B h
  obtain ⟨a1, a2, a3, a4⟩ := same_0 on a; obtain ⟨b1, b2, b3, b4⟩ := same_0 on b
  replace d := d.du (a1 ▸ a.noOr) (b1 ▸ b.noOr); rw [a1, b1] at d
  have re : ∀ {x xs}, Same0 g dc (.chain :: C) x xs → Ren1 onA (.chain :: C) _ (tTally (uBase0 g dc x xs)) (tTally (uBase g dc x xs)) := fun a => ren1 g S a.ren fun u m v =>
    ⟨let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev _ (List.mem_map_of_mem m); (ok0_rn _).symm.trans (q.2 ((seen_rn _).trans v)),
      fun c f => List.mem_flatMap.2 ⟨u, m, List.mem_filterMap.2 ⟨_, f, rfl⟩⟩⟩
  obtain ⟨R, π, d, l2⟩ := d.ren (bn_bij a.ren) (bn_bij b.ren) (re a) (re b)
  have ht := ht_of2 (g := g) (l := x.reverse) (l' := y.reverse) (by simpa using a.agr) (by simpa using b.agr) (by simp [hb]) (by
    have := DeliverySim.all2_rev (MoveVerdicts.map (S := fun z z' => par z = par z') (f := (·.1)) (h := (·.1)) (MoveVerdicts.imp (MoveVerdicts.comp3 a.ev
      (MoveVerdicts.unmap (MoveVerdicts.and (cov_ev d.b) (MoveVerdicts.flip (cov_ev d.symm.b)))) b.ev) fun z _ z' _ ⟨u, u', p, q, p'⟩ => by
        show par z.1 = par z'.1
        rw [p.1.par, p'.1.par, par_cv _ _ u.2.1, par_cv _ _ u'.2.1]; exact Option.ext fun _ => ⟨par_half S rfl (.head _) q.1, par_half S rfl (.head _) q.2⟩))
    simpa only [a2, b2, List.reverse_reverse] using this)
  simp only [List.reverse_reverse] at ht
  replace ht : CoreLeakView.ht (CoreLeakView.run g x) = CoreLeakView.ht (CoreLeakView.run g y) := funext ht.2
  have O := fun u m v => let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev u m; q.2 v
  have O' := fun u m v => let ⟨_, _, q⟩ := MoveVerdicts.mem b.ev u m; q.2 v
  rw [← ht] at O'
  have ps := pos_0 g O O' d
  have c : CoreLeakView.cls (CoreLeakView.run g x) = CoreLeakView.cls (CoreLeakView.run g y) := funext fun n => by
    have := congrArg (·[n]?) (a.cls.1.trans ((cls_eq S rfl (.head _) d.B d.pi a.cls.2 b.cls.2 (MoveVerdicts.map (MoveVerdicts.imp ps fun u m u' m' q =>
      ⟨q.1, fun v => ⟨O u m v, O' u' m' (q.1 ▸ v), (q.2 v).2⟩⟩)) _).trans (hb ▸ b.cls.1.symm)))
    simp only [List.getElem?_map] at this; unfold CoreLeakView.cls Tab.node
    cases p : (CoreLeakView.run g x).t.nodes[n]? <;> cases q : (CoreLeakView.run g y).t.nodes[n]? <;> simp [p, q] at this ⊢; exact this
  obtain ⟨R', π', d', l3⟩ : ∃ R' π', DL onA (.chain :: C) (tK g (CoreLeakView.cls (CoreLeakView.run g x)) (uBase g dc x xs)) (tK g (CoreLeakView.cls (CoreLeakView.run g x)) (uBase g dc y ys)) R' π' ∧ ∀ a b, π' a b → (¬pd a ∧ ¬pd b) ∨ π a b := by
    rcases hr with hr | hr
    · exact dl_0K S O O' d B (MoveVerdicts.imp (MoveVerdicts.and ps hr) fun u _ u' _ q v => by rw [rel_cl, rel_cl _ u'.2.2]; exact q.2 v (q.1.1 ▸ v))
    · refine dl_0K S O O' d ?_ (MoveVerdicts.imp ps fun u m u' m' q v => by
        rw [rel_cl, rel_cl _ u'.2.2, hr u (List.mem_append_left _ m) v, hr u' (List.mem_append_right _ m') (q.1 ▸ v)]; exact rel_ev S rfl (q.2 v).2)
      rintro _ _ _ _ ⟨_, _, rfl, rfl, p⟩ ⟨_, _, rfl, rfl, q⟩
      simpa using d.B _ _ _ _ (d.pi _ _ p (by simp) (by simp)) (d.pi _ _ q (by simp) (by simp))
  replace d' := d'.eqv a3 (c ▸ b3); rw [← on] at d'
  exact ⟨R', π', d', fun a b p => (l3 a b p).imp_right fun p => let ⟨u, v, q, r⟩ := l2 a b p; ⟨u, v, l1 u v q, r⟩, R, ps⟩
variable (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
  {Q : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} (B : Bij Q) (h : DM Q (leakNm onA C xs dc) (leakNm onA C ys dc))
  (hr : All2 (fun u u' => seen (.chain :: C) u.1 = true → seen (.chain :: C) u'.1 = true → DM Q (relD (cv g id u.2.2 u.1)) (relD (cv g id u'.2.2 u'.1))) (uBase g dc x xs) (uBase g dc y ys) ∨
    ∀ u ∈ uBase g dc x xs ++ uBase g dc y ys, seen (.chain :: C) u.1 = true → relD (cv g id u.2.2 u.1) = relD u.1)
include D a b hb B h hr
/-- The design's leak says no more than L0, the anchor's block, the releases and the items. -/
theorem hk_of_items (k : DM Q (CoreLeakView.extras g (CoreLeakView.run g x) (.chain :: C) (vK g (CoreLeakView.run g x) (.chain :: C))) (CoreLeakView.extras g (CoreLeakView.run g y) (.chain :: C) (vK g (CoreLeakView.run g y) (.chain :: C)))) :
    HK g C x y := by
  obtain ⟨R', π', d', l, _⟩ := dl_of_0 D a b hb B h hr
  have w : ∀ {x xs}, Same0 g dc (.chain :: C) x xs → ∀ n ∈ (CoreLeakView.extras g (CoreLeakView.run g x) (.chain :: C) (vK g (CoreLeakView.run g x) (.chain :: C))).words, pd n := fun a n m => by
    rw [extras_eq _ _ D, (same_0 (on_A D) a).2.2.2] at m
    obtain ⟨e, _, m⟩ := mem_words_map.1 ((List.mem_append.1 m).resolve_left nofun)
    cases e <;> simp only [exD, Doc.list, List.map, Doc.words, List.nil_append, List.append_nil, List.mem_append, List.mem_singleton, List.not_mem_nil] at m
    · subst m; trivial
    · rcases m with m | m <;> split at m <;> simp [Doc.words] at m <;> subst m <;> trivial
  have m : ∀ {a b a' b'}, π' a b → Q a' b' ∧ pd a' ∧ pd b' → (a = a' ↔ b = b') := fun p q => by
    rcases l _ _ p with p | ⟨u, v, p, r, s⟩
    · exact iff_of_false (fun e => p.1 (e ▸ q.2.1)) fun e => p.2 (e ▸ q.2.2)
    · have := B _ _ _ _ p q.1
      exact ⟨fun e => by subst e; obtain rfl := this.1 (r (.inl q.2.1)); exact (s (.inr q.2.2)).symm, fun e => by subst e; obtain rfl := this.2 (s (.inl q.2.2)); exact (r (.inr q.2.1)).symm⟩
  refine ⟨R', π', fun a b => π' a b ∨ (Q a b ∧ pd a ∧ pd b), fun X Y τ τ' p q e => ⟨D, d', ?_, fun _ _ => .inl, k.mono fun _ u _ v r => .inr ⟨r, w a _ u, w b _ v⟩, p, q, e,
    fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩⟩
  rintro _ _ _ _ (p | p) (q | q)
  · exact d'.B _ _ _ _ p q
  · exact m p q
  · exact eq_comm.trans ((m q p).trans eq_comm)
  · exact B _ _ _ _ p.1 q.1
/-- Reduction to L0. Premise: the ranges of the reads that C serves. -/
theorem hk_of_0 (xa : Ex0 g dc (.chain :: C) x xs) (xb : Ex0 g dc (.chain :: C) y ys)
    (k : (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = (zs (CoreLeakView.run g y)).map fun z => askOf (exS (.chain :: C) z)) : HK g C x y := by
  obtain ⟨R', π', d', _, R, ps⟩ := dl_of_0 D a b hb B h hr
  have a4 := (same_0 (on_A D) a).2.2.2; have b4 := (same_0 (on_A D) b).2.2.2
  refine ⟨R', π', π', fun X Y τ τ' p q e => ⟨D, d', d'.B, fun _ _ => id, ?_, p, q, e, fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩⟩
  show DM π' (CoreLeakView.extras g _ (.chain :: C) (vK g _ (.chain :: C))) (CoreLeakView.extras g _ (.chain :: C) (vK g _ (.chain :: C)))
  rw [extras_eq _ _ D, extras_eq _ _ D, a4, b4]
  refine .cons DM.nil.toSet (dm_of_all2 (MoveVerdicts.map (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (MoveVerdicts.comp3 (MoveVerdicts.and a.ev xa) ps (MoveVerdicts.and b.ev xb)) (MoveVerdicts.map_eq.2 k)) ?_))))
  rintro ⟨_, e⟩ _ ⟨_, e'⟩ _ ⟨⟨⟨u, j, _⟩, ⟨u', j', _⟩, ⟨⟨⟨s, _⟩, _⟩, p⟩, q, ⟨⟨s', _⟩, _⟩, p'⟩, w⟩
  simp only [exS, s, s', seen_cv, ← q.1] at w p p' q ⊢
  split
  · rename_i v; simp only [v, if_true] at w; obtain ⟨rfl, dq⟩ := q.2 v; replace p := p v; replace p' := p' v
    have no : ∀ {R t z}, DM R (ev onA (.chain :: C) (.no t)) (ev onA (.chain :: C) z) → ∃ t', z = .no t' := fun {R t z} h => by
      by_cases l : leaf z
      · kind z l h; exact ⟨_, rfl⟩
      · cases z <;> first | exact absurd trivial l | exact absurd h (leaf_both trivial)
    by_cases n : ∃ t, u = .no t
    · obtain ⟨t, rfl⟩ := n; obtain ⟨t', rfl⟩ := no dq
      cases e <;> cases e' <;> simp [exOk] at p p'; subst p p'; exact .n _
    · have n' : ¬∃ t, u' = .no t := fun ⟨t, e⟩ => n (no (e ▸ dq.symm))
      have z : ∀ {u : LEv} {e}, (¬∃ t, u = .no t) → exOk (u, j) e = true → e = .nil ∨ ∃ a b c d f, e = .ask a b c d f := fun {u e} n p => by
        cases e <;> cases u <;> simp [exOk] at n p ⊢
      rcases z n p with rfl | ⟨_, _, _, _, _, rfl⟩ <;> rcases z n' p' with rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp [askOf, exD, Doc.list] at w ⊢
      simp [w]
  · exact .nil
end LedgerRules.Priv.TallyMatch
