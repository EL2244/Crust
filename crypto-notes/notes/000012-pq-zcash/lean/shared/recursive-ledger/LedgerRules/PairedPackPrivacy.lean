import LedgerRules.IndexTurnStamps
/-! The chain of privacy steps for any list of tally events and forms that carry their index above bit 32 of the expiry. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.IndexedForms
open AnchorStamps (bag_len)
variable [AnchorStamps.Ix]
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (g : CoreLeakView.Dial) (cl rl : Nat → Nat) (xi : Nat → Nat → Nat)
def cvF (a : Nat) (f : Form) : Form := cvG (CoreLeakView.tagF g (cvG (f.p.ext.till % 2 ^ 32) f, a)).p.ext.till f
def cvS (st : Stamp) : Stamp := { st with anchor := cl st.anchor, rel := rl st.rel, forms := st.forms.map (cvF g (cl st.anchor)) }
def cv : LEv → LEv
  | .send t s => .send t (cvS g cl rl s) | .block b p e ss => .block b p e (ss.map (cvS g cl rl)) | .job t f a => .job t f (cl a)
  | .held fs => .held (fs.map fun f => cvG f.p.ext.till f) | .both x y => .both (cv x) (cv y) | x => x
/-- what C may see in this setting; xi: the index of an anchor -/
def ok0 : LEv → Bool
  | .send _ s => s.forms.all (fun f => f.e = xi s.anchor f.p.ext.till) | .block _ _ _ ss => ss.all fun s => s.forms.all (fun f => f.e = xi s.anchor f.p.ext.till)
  | .both x y => ok0 x && ok0 y | .read _ _ _ c _ => !c | .list .. | .oracle _ | .used .. => false | _ => true
variable {g cl rl xi} {rl' : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
theorem simple {x} (o : ok0 xi x = true) (l : leaf x) : (cv g cl rl x = x ∧ NS (ev on C x)) ∨ (∃ t s, x = .send t s) ∨ (∃ b p e ss, x = .block b p e ss) ∨ (∃ fs, x = .held fs) ∨ ∃ t f a, x = .job t f a := by
  have n : ∀ k, NS (.n k) := fun _ => by simp [NS, Doc.words]
  have z : NS .nil := by simp [NS, Doc.words]
  cases x <;> simp only [ok0, leaf, Bool.false_eq_true, Bool.not_eq_true', List.isEmpty_iff] at o l
  case send => exact .inr (.inl ⟨_, _, rfl⟩)
  case block => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  case held => exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  case job => exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
  all_goals refine .inl ⟨rfl, ?_⟩; simp only [ev, Doc.tup, Doc.list, ns_cons, n, z, ns_rc, num, true_and, and_true]
  case read => subst o; split
               · exact z
               · refine ns_list (l := _) fun q => ?_; simp only [ns_cons, n, z, Bool.false_and, Bool.false_eq_true, if_false, true_and, and_true]
  case notes => exact ns_list ns_open
  case plan => split; exact z; simp only [ns_cons, n, z, ns_memo, ns_planD, extD, Doc.list, num, and_self]
  all_goals simp [NS, Doc.words, ns, keyD, akD]
variable (S : Std on)
include S
variable (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2)
include pi
theorem cv_stamp {s s'} (o : ∀ f ∈ s.forms, f.e = xi s.anchor f.p.ext.till) (o' : ∀ f ∈ s'.forms, f.e = xi s'.anchor f.p.ext.till) (h : DM R (stamp on true s) (stamp on true s'))
    (r : ρ (.zone 7 (.rel (rl s.rel))) (.zone 7 (.rel (rl' s'.rel)))) :
    DM (RS R π ρ) (stamp on true (cvS g cl rl s)) (stamp on true (cvS g cl rl' s')) := by
  have an := (cov_stamp S h).1.1
  have n : DM (RS R π ρ) (if on .rel then .w (0, .rel (rl s.rel)) else .nil) (if on .rel then .w (0, .rel (rl' s'.rel)) else .nil) := by
    split
    · exact .w (.inr (.inr ⟨_, _, rfl, rfl, r⟩))
    · exact .nil
  have n' : ∀ l : List Int, NS (.list (l.map .n)) := fun l => ns_list fun _ => by simp [NS, Doc.words]
  unfold stamp at h ⊢; unfold cvS
  cases e : s.forms <;> cases e' : s'.forms <;>
    simp only [e, e', ← an, S.t .mark (by decide), if_true, Doc.tup, Doc.list, dm_cons, num, dm_n, dm_nil, no_cons_nil, no_nil_cons, and_false, true_and, and_true,
      List.map_cons, List.map_nil, List.forall_mem_cons, List.map_map, List.all_cons, List.all_map] at h o o' ⊢
  · exact ⟨n, dm_ns h.2 (n' _) (n' _)⟩
  · exact ⟨⟨n, h.1.2.1, dm_ns h.1.2.2 (n' _) (n' _)⟩, cv_form S pi (by simp only [CoreLeakView.tagF, cvG, form_till S h.2.1, o.1, o'.1]) h.2.1,
      dm_of_bag2 ((dm_bag2 h.2.2).imp fun a u b v q => cv_form S pi (by simp only [CoreLeakView.tagF, cvG, form_till S q, o.2 a u, o'.2 b v]) q)⟩
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {g : CoreLeakView.Dial} {cl rl rl' : Nat → Nat} {xi : Nat → Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
theorem cv_ev (S : Std on) (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2) : ∀ {x y}, ok0 xi x = true → ok0 xi y = true → DM R (ev on C x) (ev on C y) →
    DM ρ (relD (cv g cl rl x)) (relD (cv g cl rl' y)) → DM (RS R π ρ) (ev on C (cv g cl rl x)) (ev on C (cv g cl rl' y)) := by
  have lf : ∀ {x y}, leaf x → leaf y → ok0 xi x = true → ok0 xi y = true → DM R (ev on C x) (ev on C y) →
      DM ρ (relD (cv g cl rl x)) (relD (cv g cl rl' y)) → DM (RS R π ρ) (ev on C (cv g cl rl x)) (ev on C (cv g cl rl' y)) := by
    intro x y l l' o o' h r
    by_cases c : (∃ t s, x = .send t s) ∨ (∃ b p e ss, x = .block b p e ss) ∨ (∃ fs, x = .held fs) ∨ ∃ t f a, x = .job t f a
    · rcases c with ⟨t, s, rfl⟩ | ⟨b, p, e, ss, rfl⟩ | ⟨fs, rfl⟩ | ⟨t, f, a, rfl⟩
      · obtain ⟨_, _, rfl, q⟩ := cov_send S l' h
        simp only [ev, cv, relD, dm_w, Doc.tup, Doc.list, dm_cons, dm_n, dm_nil, S.t .ancPool (by decide), ok0, List.all_eq_true, decide_eq_true_eq] at h o o' r ⊢
        exact ⟨trivial, dm_ns h.2.1 (ns_rc _) (ns_rc _), cv_stamp S pi o o' h.2.2.1 r, trivial⟩
      · obtain ⟨_, _, _, _, rfl, _⟩ := cov_block S l' h
        simp only [ev, cv, relD, Doc.tup, Doc.list, dm_cons, dm_n, dm_nil, num, S.t .ancChain (by decide), S.t .group (by decide), S.t .order (by decide), if_true, ok0,
          List.all_eq_true, decide_eq_true_eq, List.map_map] at h o o' r ⊢
        exact ⟨trivial, h.2.1, dm_of_all2 (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (MoveVerdicts.unmap (dm_list h.2.2.1)) (MoveVerdicts.unmap (dm_list r))) fun a u b v q =>
          cv_stamp S pi (o a u) (o' b v) q.1 (dm_w.1 q.2))), trivial⟩
      · obtain ⟨_, rfl⟩ := cov_held l' h
        simp only [ev, cv, Doc.tup, Doc.list, dm_cons, dm_n, dm_nil, List.map_map] at h ⊢
        exact ⟨trivial, dm_of_bag2 ((dm_bag2 h.2.1).imp fun _ _ _ _ q => cv_form S pi (form_till S q) q), trivial⟩
      · obtain ⟨_, _, rfl, _⟩ := cov_job S l' h
        refine dm_ns ?_ (ns_job _ _ _) (ns_job _ _ _)
        simp only [ev, cv, S.t .job (by decide), Bool.not_true, Bool.false_eq_true, if_false, Doc.tup, Doc.list, dm_cons, dm_n] at h ⊢; exact h
    · have a := (simple (g := g) (cl := cl) (rl := rl) (on := on) (C := C) o l).resolve_right c
      rcases simple (g := g) (cl := cl) (rl := rl') (on := on) (C := C) o' l' with b | ⟨t, s, rfl⟩ | ⟨b, p, e, ss, rfl⟩ | ⟨fs, rfl⟩ | ⟨t, f, n, rfl⟩
      · rw [a.1, b.1]; exact dm_ns h a.2 b.2
      · obtain ⟨_, _, rfl, q⟩ := cov_send S l h.symm; exact absurd (.inl ⟨_, _, rfl⟩) c
      · obtain ⟨_, _, _, _, rfl, _⟩ := cov_block S l h.symm; exact absurd (.inr (.inl ⟨_, _, _, _, rfl⟩)) c
      · obtain ⟨_, rfl⟩ := cov_held l h.symm; exact absurd (.inr (.inr (.inl ⟨_, rfl⟩))) c
      · obtain ⟨_, _, rfl, _⟩ := cov_job S l h.symm; exact absurd (.inr (.inr (.inr ⟨_, _, _, rfl⟩))) c
  intro x; induction x with
  | both a b p q =>
    intro y o o' h r; cases y with
    | both a' b' => simp only [ev, cv, relD, dm_cons, ok0, Bool.and_eq_true] at h o o' r ⊢; exact ⟨p o.1 o'.1 h.1 r.1, q o.2 o'.2 h.2 r.2⟩
    | _ => exact absurd h.symm (leaf_both trivial)
  | _ => intro y o o' h r; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => exact lf trivial trivial o o' h r
theorem ev_words (S : Std on) (w : AllowedLeakage.Wd) : ∀ {x}, ok0 xi x = true → (ns w.2 → (w ∈ (ev on C (cv g cl rl x)).words ↔ w ∈ (ev on C x).words)) ∧
    (w ∈ (ev on C x).words ∨ w ∈ (ev on C (cv g cl rl x)).words → nb w.2) := by
  have st : ∀ s : Stamp, w ∈ (stamp on true s).words ↔ (on .rel = true ∧ w = (0, .rel s.rel)) ∨ ∃ f ∈ s.forms, w ∈ (form on f).words := fun s => by
    have : w ∉ (Doc.list (s.own.map (.n : Int → D))).words := by simp [mem_words_list, Doc.words]
    unfold stamp; cases e : s.forms <;> cases on .rel <;> simp [S.t .mark (by decide), Doc.tup, Doc.list, Doc.bag, Doc.words, num, this, mem_words_map]
  have sw : ∀ s : Stamp, (ns w.2 → (w ∈ (stamp on true (cvS g cl rl s)).words ↔ w ∈ (stamp on true s).words)) ∧
      (w ∈ (stamp on true s).words → nb w.2) := fun s => by
    rw [st, st]; refine ⟨fun n => or_congr (iff_of_false (fun e => by rw [e.2] at n; exact n) fun e => by rw [e.2] at n; exact n) ?_, ?_⟩
    · simp only [cvS, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, m, rfl⟩, h⟩ => ⟨f, m, ((form_words S f _ w).1 n).1 h⟩, fun ⟨f, m, h⟩ => ⟨_, ⟨f, m, rfl⟩, ((form_words S f _ w).1 n).2 h⟩⟩
    · rintro (⟨_, rfl⟩ | ⟨f, _, h⟩)
      · trivial
      · exact (form_words S f 0 w).2 h
  have lf : ∀ {x}, leaf x → ok0 xi x = true → (ns w.2 → (w ∈ (ev on C (cv g cl rl x)).words ↔ w ∈ (ev on C x).words)) ∧
      (w ∈ (ev on C x).words ∨ w ∈ (ev on C (cv g cl rl x)).words → nb w.2) := by
    intro x l o
    rcases simple (g := g) (cl := cl) (rl := rl) (on := on) (C := C) o l with a | ⟨t, s, rfl⟩ | ⟨b, p, e, ss, rfl⟩ | ⟨fs, rfl⟩ | ⟨t, f, n, rfl⟩
    · rw [a.1]; exact ⟨fun _ => .rfl, fun m => (a.2 w (m.elim id id)).nb⟩
    · simp only [ev, cv, Doc.tup, Doc.list, Doc.words, S.t .ancPool (by decide), List.mem_append, List.nil_append, List.not_mem_nil, or_false]
      exact ⟨fun n => or_congr .rfl ((sw s).1 n), fun m => m.elim (·.elim (fun m => (ns_rc _ w m).nb) (sw _).2) (·.elim (fun m => (ns_rc _ w m).nb) (sw _).2)⟩
    · simp only [ev, cv, Doc.tup, Doc.list, Doc.words, num, S.t .ancChain (by decide), S.t .group (by decide), S.t .order (by decide), if_true, List.mem_append,
        List.nil_append, List.not_mem_nil, or_false, mem_words_list, List.mem_map]
      refine ⟨fun n => ⟨fun ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, h⟩ => ⟨_, ⟨s, m, rfl⟩, ((sw s).1 n).1 h⟩, fun ⟨_, ⟨s, m, rfl⟩, h⟩ => ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, ((sw s).1 n).2 h⟩⟩, ?_⟩
      rintro (⟨_, ⟨s, _, rfl⟩, h⟩ | ⟨_, ⟨s, _, rfl⟩, h⟩) <;> exact (sw s).2 h
    · simp only [ev, cv, Doc.tup, Doc.list, Doc.bag, Doc.words, List.nil_append, List.append_nil, List.map_map, mem_words_map]
      exact ⟨fun n => exists_congr fun f => and_congr_right fun _ => (form_words S f _ w).1 n, fun m => m.elim (fun ⟨f, _, h⟩ => (form_words S f 0 w).2 h) fun ⟨f, _, h⟩ => (form_words S _ 0 w).2 h⟩
    · exact ⟨fun _ => by simp [ev, cv, S.t .job (by decide), Doc.tup, Doc.list, Doc.words], fun m => m.elim (fun m => (ns_job _ _ _ w m).nb) fun m => (ns_job _ _ _ w m).nb⟩
  intro x; induction x with
  | both a b p q =>
    intro o; simp only [ev, cv, ok0, Bool.and_eq_true, Doc.words, List.mem_append] at o ⊢
    exact ⟨fun n => or_congr ((p o.1).1 n) ((q o.2).1 n), fun m => m.elim (·.elim (fun m => (p o.1).2 (.inl m)) fun m => (q o.2).2 (.inl m))
      (·.elim (fun m => (p o.1).2 (.inr m)) fun m => (q o.2).2 (.inr m))⟩
  | _ => exact lf trivial
theorem seen_cv : ∀ x, seen C (cv g cl rl x) = seen C x := by intro x; induction x <;> simp [cv, seen, *]
theorem flat_cv : ∀ x, flat (cv g cl rl x) = (flat x).map (cv g cl rl) := by intro x; induction x <;> simp [cv, flat, *]
variable (g cl) (U : List (LEv × Nat × (Nat → Nat)))
def tK : List LEv := U.map (fun u => cv g cl u.2.2 u.1) ++ [.notes []]
variable {g cl U}
theorem fm_eq {F : LEv → List β} (p : LEv → Bool) (a : ∀ rl x, F (cv g cl rl x) = F x) (b : ∀ k, F (.own k) = []) (c : F (.notes []) = [])
    (d : ∀ rl x k, p (cv g cl rl x) = p x ∧ p (.both x (.own k)) = p x) :
    (((tK g cl U).filter p).flatMap flat).flatMap F = (((tTally U).filter p).flatMap flat).flatMap F := by
  unfold tK tTally; induction U with
  | nil => simp only [List.map_nil, List.nil_append, List.filter_cons]; split <;> simp [flat, c]
  | cons u U ih =>
    simp only [List.map_cons, List.cons_append, List.filter_cons, (d u.2.2 u.1 u.2.1).1, (d u.2.2 u.1 u.2.1).2]; split
    · simp only [List.flatMap_cons, List.flatMap_append, ih, flat, flat_cv, List.flatMap_map, a, b, List.flatMap_nil, List.append_nil]
    · exact ih
theorem npf : notes (tK g cl U) = notes (tTally U) ∧ fees (tK g cl U) = fees (tTally U) ∧ paks C (tK g cl U) = paks C (tTally U) := by
  have t : ∀ l : List LEv, l.filter (fun _ => true) = l := fun l => by simp
  refine ⟨congrArg List.eraseDups ?_, ?_, congrArg List.eraseDups (fm_eq _ (fun _ x => by cases x <;> rfl) (fun _ => rfl) rfl fun _ x k => ⟨seen_cv x, rfl⟩)⟩
  · rw [← t (tK g cl U), ← t (tTally U)]
    refine fm_eq _ (fun _ x => ?_) (fun _ => rfl) rfl fun _ _ _ => ⟨rfl, rfl⟩
    cases x <;> simp [cv, cvS, notesOf, forms, plans, List.flatMap_map, List.map_flatMap, List.flatMap_assoc, Function.comp_def, cvF, cvG, Plan.notes]
  · unfold fees; rw [List.map_flatMap, List.map_flatMap, ← t (tK g cl U), ← t (tTally U)]
    refine fm_eq _ (fun _ x => ?_) (fun _ => rfl) rfl fun _ _ _ => ⟨rfl, rfl⟩
    cases x <;> simp [cv, cvS, forms, plans, List.flatMap_map, List.map_flatMap, Function.comp_def, cvF, cvG]
variable (S : Std on) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true)
include O
theorem es_0K : es on C (tTally U) = U.map (fun u => evS on C (.both u.1 (.own u.2.1))) ∧
    es on C (tK g cl U) = U.map (fun u => evS on C (cv g cl u.2.2 u.1)) ++ [ev on C (.notes [])] := by
  refine ⟨(es_plain fun z m v => ?_).trans (by simp [tTally]), (es_plain fun z m v => ?_).trans (by simp [tK, evS, seen])⟩
  · obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; have := O u y v; cases e : u.1 <;> simp [e, ok0, noOr] at this ⊢
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; have := O u y (seen_cv _ ▸ v)
      rcases e : u.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩ | _ | _ | _ | _ <;> simp only [e, ok0, cv, noOr, Bool.false_eq_true] at this ⊢
      cases a <;> simp [ok0, cv] at this ⊢
    · cases List.mem_singleton.1 m; trivial
include S
theorem vis_0K {a} : (ns a → (a ∈ vis on C (tK g cl U) ↔ a ∈ vis on C (tTally U))) ∧
    (a ∈ vis on C (tTally U) ∨ a ∈ vis on C (tK g cl U) → nb a) := by
  have p : a ∈ vis on C (tTally U) ↔ ∃ u ∈ U, seen C u.1 = true ∧ ∃ z, (z, a) ∈ (ev on C u.1).words := by
    simp only [vis, body, (es_0K (g := g) (cl := cl) O).1, Doc.list, Doc.bag, Doc.words, List.append_nil, List.mem_eraseDups, List.mem_map, mem_words_list, evS, seen]
    refine ⟨fun ⟨w, ⟨_, ⟨u, m, rfl⟩, h⟩, e⟩ => ⟨u, m, ?_⟩, fun ⟨u, m, v, z, h⟩ => ⟨_, ⟨_, ⟨u, m, rfl⟩, by simpa [v, ev, Doc.tup, Doc.list, Doc.words] using h⟩, rfl⟩⟩
    subst e; cases v : seen C u.1 <;> simp [v, ev, Doc.tup, Doc.list, Doc.words] at h; exact ⟨rfl, _, h⟩
  have q : a ∈ vis on C (tK g cl U) ↔ ∃ u ∈ U, seen C u.1 = true ∧ ∃ z, (z, a) ∈ (ev on C (cv g cl u.2.2 u.1)).words := by
    simp only [vis, body, (es_0K (g := g) (cl := cl) O).2, Doc.list, Doc.bag, Doc.words, List.append_nil, List.mem_eraseDups, List.mem_map, mem_words_list, evS, seen_cv,
      List.mem_append, List.mem_singleton]
    refine ⟨fun ⟨w, ⟨_, k, h⟩, e⟩ => ?_, fun ⟨u, m, v, z, h⟩ => ⟨_, ⟨_, .inl ⟨u, m, rfl⟩, by simpa [v] using h⟩, rfl⟩⟩
    subst e; rcases k with ⟨u, m, rfl⟩ | rfl
    · cases v : seen C u.1 <;> simp [v, Doc.words] at h; exact ⟨u, m, v, _, h⟩
    · simp [ev, Doc.tup, Doc.list, Doc.bag, Doc.words] at h
  rw [p, q]
  refine ⟨fun n => exists_congr fun u => and_congr_right fun m => and_congr_right fun v => exists_congr fun z => (ev_words S (z, a) (O u m v)).1 n, ?_⟩
  rintro (⟨u, m, v, z, h⟩ | ⟨u, m, v, z, h⟩)
  · exact (ev_words (g := g) (cl := cl) (rl := id) S (z, a) (O u m v)).2 (.inl h)
  · exact (ev_words S (z, a) (O u m v)).2 (.inr h)
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {F F' : List Form} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop}
theorem ok_head {xi} : ∀ {z x}, ok0 xi z = true → x ∈ flat z → ok0 xi x = true := by
  intro z; induction z with
  | both a b p q => intro x o m; simp only [ok0, Bool.and_eq_true, flat, List.mem_append] at o m; exact m.elim (p o.1) (q o.2)
  | _ => intro x o m; cases List.mem_singleton.1 m; exact o
theorem cls_eq {xi T T'} (S : Std on) (pa : on .parent = true) (ch : .chain ∈ C) (B : Bij π) (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2)
    (N : NamB (bF T)) (N' : NamB (bF T')) (h : All2 (fun z z' => seen C z = seen C z' ∧ (seen C z = true → ok0 xi z = true ∧ ok0 xi z' = true ∧
      DM R (ev on C z) (ev on C z'))) T T') (H) :
    ((List.zip H T).foldl cstep2 [(0, 0, [])]).map (·.1) = ((List.zip H T').foldl cstep2 [(0, 0, [])]).map (·.1) := by
  have sn : ∀ {z y}, bss z = some y → seen C z = true ∧ ∃ b e, (flat z).head? = some (.block b y.1 e y.2) := fun {z y} e => by
    unfold bss at e; split at e <;> cases e; exact ⟨by rw [seen_head ‹_›]; simpa [seen] using ch, _, _, ‹_›⟩
  have hf : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {z z' y}, bss z = some y → DM R (ev on C z) (ev on C z') → ∃ ss', bss z' = some (y.1, ss') ∧
      All2 (fun s s' => DM R (stamp on true s) (stamp on true s')) y.2 ss' := fun {R z z' y} e d => by
    obtain ⟨_, b, e, q⟩ := sn e; have a := flat_dm d; have l := @leaf_flat z'; unfold bss
    generalize flat z = u at a q; generalize flat z' = w at a l
    cases a with
    | nil => cases q
    | cons a _ => cases q; obtain ⟨_, _, _, _, rfl, b, c⟩ := cov_block S (l (.head _)) a; exact ⟨_, by simp [b pa], c⟩
  have k : All2 (BR (rho π (bF T) (bF T'))) T T' := MoveVerdicts.imp h fun z m z' m' q => by
    unfold BR; cases e : bss z with
    | none => cases e' : bss z' with
      | none => trivial
      | some y => obtain ⟨_, c, _⟩ := hf e' (q.2 (q.1 ▸ (sn e').1)).2.2.symm; rw [e] at c; cases c
    | some y =>
      obtain ⟨o, o', d⟩ := q.2 (sn e).1; obtain ⟨ss', e', c⟩ := hf e d; rw [e']
      obtain ⟨_, _, _, u⟩ := sn e; obtain ⟨_, _, _, u'⟩ := sn e'
      have o := ok_head o (List.mem_of_mem_head? u); have o' := ok_head o' (List.mem_of_mem_head? u')
      simp only [ok0, List.all_eq_true, decide_eq_true_eq] at o o'
      have f : ∀ {T z y s f}, z ∈ T → bss z = some y → s ∈ y.2 → f ∈ s.forms → f ∈ bF T := fun m e u v =>
        List.mem_flatMap.2 ⟨_, m, by rw [e]; exact List.mem_flatMap.2 ⟨_, u, v⟩⟩
      refine ⟨rfl, MoveVerdicts.imp c fun s v s' v' r => ?_⟩
      have a := cov_stamp S r; have a' := cov_stamp S r.symm
      refine ⟨fun x w => ?_, fun x w => ?_⟩ <;> obtain ⟨g, w, t⟩ := List.mem_flatMap.1 w
      · obtain ⟨g', w', r⟩ := a.2.mem g w
        obtain ⟨y, p, q⟩ := nm_half S pi N N' (f m e v w) (f m' e' v' w') (by rw [o s v g w, o' s' v' g' w', a.1.1, form_till S r]) r x t
        exact ⟨y, List.mem_flatMap.2 ⟨g', w', p⟩, q⟩
      · obtain ⟨g', w', r⟩ := a'.2.mem g w
        obtain ⟨y, p, q⟩ := nm_half (π := flip π) S (fun x y r a b => pi y x r b a) N' N (f m' e' v' w) (f m e v w') (by rw [o s v g' w', o' s' v' g w, a.1.1, form_till S r]) r x t
        exact ⟨y, List.mem_flatMap.2 ⟨g', w', p⟩, q.imp (fun ⟨e, a, b⟩ => ⟨e, b, a⟩) (·.imp (fun q => ⟨q.1, q.2.2, q.2.1⟩)
          fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨c, d, a, b, e, f.symm, h, g⟩)⟩
  have B := rho_bij B N N'; have fr : ∀ e, rho π (bF T) (bF T') (.fresh e) (.fresh e) := fun e => .inl ⟨e, rfl, rfl⟩
  generalize rho π _ _ = ρ at k B fr
  suffices ∀ l l', SR ρ l l' → ((List.zip H T).foldl cstep2 l).map (·.1) = ((List.zip H T').foldl cstep2 l').map (·.1) from this _ _ (.cons ⟨rfl, rfl, .nil⟩ .nil)
  have z : ∀ {l l'}, SR ρ l l' → l.map (·.1) = l'.map (·.1) := fun s => by induction s <;> simp_all
  clear h N N'; induction k generalizing H with
  | nil => intro l l' s; simpa using z s
  | cons p _ ih =>
    intro l l' s; rcases H with _ | ⟨_ | ⟨q, _ | _⟩, H⟩
    · exact z s
    · exact ih _ _ _ (cstep_rel B s p)
    · exact ih _ _ _ s
    · refine ih _ _ _ (MoveVerdicts.app s (.cons ⟨MoveVerdicts.len s, sr_get s q, .cons ?_ .nil⟩ .nil)); rw [MoveVerdicts.len s]; simp [NR, fr]
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (ν : Nt → Nt) (N : List Nt) (Z : List Nat)
variable {ν N Z} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {xi : Nat → Nat → Nat}
theorem ok0_rn : ∀ x, ok0 xi (rn ν x) = ok0 xi x := by intro x; induction x <;> simp [rn, ok0, rnS, rnF, List.all_map, Function.comp_def, *] <;> rfl
variable (K : RenOK ν N Z)
include K
variable (S : Std on)
include S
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
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {ν ν' : Nt → Nt} {Z Z' : List Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {xi : Nat → Nat → Nat} {U U' : List (LEv × Nat × (Nat → Nat))}
theorem ren1 (g : CoreLeakView.Dial) (S : Std on) (K : RenOK ν (nU U) Z) (O : ∀ u ∈ U, seen C u.1 = true → ok0 xi u.1 = true ∧ ∀ c, .seed c ∈ flat u.1 → c ∈ Z) :
    Ren1 on C (BW ν (nU U) Z) (tTally U) (tTally (rU ν U)) := by
  have B := bn_bij K; have O1 := fun u m v => (O u m v).1
  have O2 : ∀ u ∈ rU ν U, seen C u.1 = true → ok0 xi u.1 = true := fun u m v => by
    obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; rw [ok0_rn]; exact O1 u y (seen_rn _ ▸ v)
  have t : tTally (rU ν U) = (tTally U).map (rn ν) := by simp [tTally, rU, rn]
  have fl : (tTally (rU ν U)).flatMap flat = ((tTally U).flatMap flat).map (rn ν) := by rw [t, List.flatMap_map, List.map_flatMap]; simp only [flat_rn]
  have b : DS (BW ν (nU U) Z) (body on C (tTally U)) (body on C (tTally (rU ν U))) := by
    unfold body; rw [(es_0K (g := g) (cl := id) O1).1, (es_0K (g := g) (cl := id) O2).1, rU, List.map_map]
    refine ds_map fun u m => ?_
    cases s : seen C u.1 <;> simp only [Function.comp, evS, seen, seen_rn, s, if_true, Bool.false_eq_true, if_false]
    · exact .nil
    · refine .cons (ds_ev K S (O1 u m s) fun y f => ⟨fun n k => ?_, fun c e => (O u m s).2 c (e ▸ f)⟩) (.cons (.n _) (.cons (.n _) .nil))
      exact List.mem_flatMap.2 ⟨y, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, List.mem_append_left _ f⟩, k⟩
  have w1 : ∀ {d d' a}, DS (BW ν (nU U) Z) d d' → (∃ z, (z, a) ∈ d.words) → ∃ b, BN ν (nU U) Z a b ∧ ∃ z, (z, b) ∈ d'.words := fun h ⟨_, m⟩ =>
    let ⟨y, u, v⟩ := MoveVerdicts.mem h.all _ m; ⟨y.2, v.2, y.1, u⟩
  have w2 : ∀ {d d' b}, DS (BW ν (nU U) Z) d d' → (∃ z, (z, b) ∈ d'.words) → ∃ a, BN ν (nU U) Z a b ∧ ∃ z, (z, a) ∈ d.words := fun h ⟨_, m⟩ =>
    let ⟨y, u, v⟩ := MoveVerdicts.mem (MoveVerdicts.flip h.all) _ m; ⟨y.2, v.2, y.1, u⟩
  have w : ∀ {d d' a b}, DS (BW ν (nU U) Z) d d' → BN ν (nU U) Z a b → ((∃ z, (z, a) ∈ d.words) ↔ ∃ z, (z, b) ∈ d'.words) := fun h p =>
    ⟨fun m => let ⟨_, q, u⟩ := w1 h m; (B _ _ _ _ q p).1 rfl ▸ u, fun m => let ⟨_, q, u⟩ := w2 h m; (B _ _ _ _ q p).2 rfl ▸ u⟩
  have mv : ∀ {T a}, a ∈ vis on C T ↔ ∃ z, (z, a) ∈ (body on C T).words := by simp [vis]
  have v : ∀ {x y}, BN ν (nU U) Z x y → (y ∈ vis on C (tTally (rU ν U)) ↔ x ∈ vis on C (tTally U)) := fun p => by rw [mv, mv]; exact (w b p).symm
  have c : ∀ {x y}, BN ν (nU U) Z x y → (vis on C (tTally (rU ν U))).contains y = (vis on C (tTally U)).contains x := fun p => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact v p
  have pa : paks C (tTally (rU ν U)) = paks C (tTally U) := congrArg List.eraseDups (show List.flatMap pakF _ = List.flatMap pakF _ by
    rw [t, List.filter_map, List.flatMap_map, show seen C ∘ rn ν = seen C from funext seen_rn, List.flatMap_assoc, List.flatMap_assoc]
    refine congrArg List.flatten (List.map_congr_left fun z m => ?_); rw [flat_rn, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun y f => ?_)
    cases y <;> first | rfl | exact keys_rn K fun n k => List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨z, (List.mem_filter.1 m).1, f⟩, by simp [notesOf, plans, forms, k]⟩)
  have pk : pak on C (tTally (rU ν U)) = pak on C (tTally U) := by funext a; simp only [pak, pa, c (.oth (a := .party _) trivial)]
  have op : ∀ n ∈ nU U, opened on C (tTally (rU ν U)) (ν n) = opened on C (tTally U) n := fun n m => by
    simp only [opened, pk, c (.clW m), c (.rcm m), c (.oth (a := .key _ _) trivial), (K n m).1.1]
  have fn : ∀ {p q : Nt → Bool}, (∀ n ∈ nU U, q (ν n) = p n) → (notes (tTally (rU ν U))).find? q = ((notes (tTally U)).find? p).map ν := fun h => by
    unfold notes; rw [find_dups _ _ _ (Nat.le_refl _), find_dups _ _ _ (Nat.le_refl _), fl, List.flatMap_map]
    simp only [(notes_rn _).1, ← List.map_flatMap]; rw [List.find?_map]; exact congrArg _ (find_congr h)
  have mn : ∀ {p n}, (notes (tTally U)).find? p = some n → n ∈ nU U := fun h => List.mem_eraseDups.1 (List.mem_of_find?_eq_some h)
  have mf : ∀ q ∈ fees (tTally U), q.2 ∈ nU U := fun q m => by
    obtain ⟨p, u, rfl⟩ := List.mem_map.1 m; obtain ⟨x, u, k⟩ := List.mem_flatMap.1 u
    exact List.mem_flatMap.2 ⟨x, u, List.mem_append_right _ (List.mem_flatMap.2 ⟨p, k, .head _⟩)⟩
  have fe : fees (tTally (rU ν U)) = (fees (tTally U)).map fun q => (q.1, ν q.2) := by
    unfold fees; rw [fl, List.flatMap_map]; simp only [List.map_flatMap, (notes_rn _).2]
  have ok : ∀ {x y}, BN ν (nU U) Z x y → nb x → OR (DS (BW ν (nU U) Z)) (okK on C (tTally U) x) (okK on C (tTally (rU ν U)) y) := fun {x y} p n => by
    have z : OR (DS (BW ν (nU U) Z)) none none := ⟨nofun, nofun⟩
    unfold okK; cases p with
    | cm m | pad m =>
      simp only [known.ok]; rw [fn fun a u => by rw [op a u, decide_eq_decide.2 ((K a u).2.2 _ m).1.symm], Option.map_map]
      exact or_map fun a e => .cons (.n _) (.cons (ds_open K (mn e)) .nil)
    | @nf b k j e m =>
      simp only [known.ok, nfc_std S]
      rw [fn fun a u => by rw [pk, c (.clW u), (K a u).1.1, decide_eq_decide.2 (show 2 * (ν a).cls = 2 * (ν b).cls ↔ 2 * a.cls = 2 * b.cls by have := ((K a u).2.2 _ m).2.1; omega)], Option.map_map]
      refine or_map fun a e => ?_; simp only [Function.comp, (K a (mn e)).1.1]
      exact .cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (ds_oth (by rcases a.key with _ | ⟨p, j⟩ <;> simp [keyD, Doc.words, oth])) (.cons (.w ⟨rfl, .clW (mn e)⟩) .nil))))
    | oth o =>
      cases x <;> (try exact z) <;> (try exact absurd o id) <;> (try exact absurd n id)
      simp only [known.ok]; rw [fe, List.find?_map, find_congr (p := _ ∘ _) fun q u => by simp only [Function.comp, op _ (mf q u)]; rfl, Option.map_map]
      exact or_map fun a e => .cons (.n _) (.cons (ds_open K (mf _ (List.mem_of_find?_eq_some e))) .nil)
    | _ => exact z
  have nbv : ∀ {x}, x ∈ vis on C (tTally U) → nb x := fun m => (vis_0K (g := g) (cl := id) S O1).2 (.inl m)
  have l : (∀ e ∈ l1 on C (tTally U), ∃ e' ∈ l1 on C (tTally (rU ν U)), DS (BW ν (nU U) Z) e e') ∧ ∀ e' ∈ l1 on C (tTally (rU ν U)), ∃ e ∈ l1 on C (tTally U), DS (BW ν (nU U) Z) e e' := by
    refine ⟨fun e m => ?_, fun e m => ?_⟩ <;> obtain ⟨x, u, d, p, rfl⟩ := mem_l1.1 m
    · obtain ⟨y, q, s⟩ := w1 b (mv.1 u); obtain ⟨d', r, k⟩ := (ok q (nbv u)).1 d p
      exact ⟨_, mem_l1.2 ⟨y, mv.2 s, d', r, rfl⟩, .cons (.n _) (.cons (.w ⟨rfl, q⟩) (.cons k .nil))⟩
    · obtain ⟨y, q, s⟩ := w2 b (mv.1 u); obtain ⟨d', r, k⟩ := (ok q (nbv (mv.2 s))).2 d p
      exact ⟨_, mem_l1.2 ⟨y, mv.2 s, d', r, rfl⟩, .cons (.n _) (.cons (.w ⟨rfl, q⟩) (.cons k .nil))⟩
  have k : ∀ l a, oth (kn l a) := fun l a => by unfold kn; split <;> trivial
  have e7 : ∀ l a, DS (BW ν (nU U) Z) (e37 l a) (e37 l a) := fun l a => ds_oth (by have := k l a; simp [e37, Doc.tup, Doc.list, Doc.words, this]; trivial)
  refine ⟨b, fun e m => ?_, fun e m => ?_⟩ <;> rcases mem_kno.1 m with u | ⟨i, a, le, rfl, p, q⟩
  · obtain ⟨e', s, r⟩ := l.1 e u; exact ⟨e', mem_kno.2 (.inl s), r⟩
  · exact ⟨_, mem_kno.2 (.inr ⟨i, a, le, rfl, (v (.oth (a := .party _) trivial)).2 p, q.imp (v (.oth (k i a))).2
      fun ⟨d, u, s⟩ => let ⟨d', u', r⟩ := l.1 d u; ⟨d', u', (w r (.oth (k i a))).1 s⟩⟩), e7 i a⟩
  · obtain ⟨e', s, r⟩ := l.2 e u; exact ⟨e', mem_kno.2 (.inl s), r⟩
  · exact ⟨_, mem_kno.2 (.inr ⟨i, a, le, rfl, (v (.oth (a := .party _) trivial)).1 p, q.imp (v (.oth (k i a))).1
      fun ⟨d, u, s⟩ => let ⟨d', u', r⟩ := l.2 d u; ⟨d', u', (w r (.oth (k i a))).2 s⟩⟩), e7 i a⟩
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {cl : Nat → Nat} {xi : Nat → Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {U U' : List (LEv × Nat × (Nat → Nat))}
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

/-- the tally's event on xs (x itself, or x with change folded), the kind of move, and the design's release for each event of the tally -/
def uBase0 (g : CoreLeakView.Dial) (dc : Decl) (x xs : List Ev) : List (LEv × Nat × (Nat → Nat)) :=
  (((AnchorStamps.Ix.out dc xs).zip xs).zip (CoreLeakView.run g x).t.out.reverse).map fun y =>
    (y.1.1, kind y.1.2, fun v => (((rels y.1.1).zip (rels y.2)).lookup v).getD v)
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
    ok0 (fun a => AnchorStamps.Ix.ix (g.x (CoreLeakView.ht (CoreLeakView.run g x) a))) u.1 = true)) (uBase g dc x xs) (zs (CoreLeakView.run g x))
/-- no item but refusals and reads -/
def Ex0 (g : CoreLeakView.Dial) (dc : Decl) (C : List LedgerRules.Role) (x xs : List Ev) : Prop :=
  All2 (fun u z => seen C u.1 = true → exOk (u.1, u.2.1) z.2 = true) (uBase g dc x xs) (zs (CoreLeakView.run g x))
theorem rel_cl (cl rl z) : relD (cv g cl rl z) = relD (cv g id rl z) := by induction z <;> simp [cv, relD, cvS, Function.comp_def, *]
theorem par_cv (rl z k) : par (cv g cl rl z) = par (.both z (.own k)) := by
  have : ∀ z, flat z ≠ [] := fun z => by induction z <;> simp_all [flat]
  unfold par; rw [flat_cv, flat]; cases e : flat z with
  | nil => exact absurd e (this z)
  | cons a l => cases a <;> rfl
variable {dc : Decl} {x y xs ys : List Ev}
theorem same_0 (on : CoreLeakView.on g = onA) (a : Same0 g dc C x xs) : let s := CoreLeakView.run g x; (zs s).map (·.1) = s.t.out.reverse ∧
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
  exact ⟨e, lo ▸ MoveVerdicts.app q (.cons ⟨rfl, rfl, rfl, fun _ => ⟨trivial, trivial, rfl, rfl, rfl, rfl⟩⟩ .nil), by
    unfold sdK vK; rw [lo, List.filter_eq_nil_iff.2 fun y m => by simp only [n y m _ (.inr rfl), Bool.false_and, Bool.false_eq_true, not_false_eq_true]]; rfl⟩
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
theorem ok_noOr {g cl rl xi x} (h : ok0 xi x = true) : noOr (cv g cl rl x) := by
  cases x <;> simp only [ok0, cv, noOr, Bool.false_eq_true] at h ⊢; rename_i a _; cases a <;> simp [ok0, cv] at h ⊢
end
section
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {cl : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {dc : Decl} {x y xs ys : List Ev}
variable (g C x y) in
def RelM : Prop := CoreLeakView.cls (CoreLeakView.run g x) = CoreLeakView.cls (CoreLeakView.run g y) → ∃ ρ, Bij ρ ∧
  All2 (fun z z' => seen (.chain :: C) z.1 = true → seen (.chain :: C) z'.1 = true → DM ρ (relD z.1) (relD z'.1)) (zs (CoreLeakView.run g x)) (zs (CoreLeakView.run g y))
theorem dl_of_R (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    {R π} (d : DL onA (.chain :: C) (tTally (uBase0 g dc x xs)) (tTally (uBase0 g dc y ys)) R π)
    (r : RelM g C x y) :
    ∃ R' π', DL (CoreLeakView.on g) (.chain :: C) (CoreLeakView.lower g (CoreLeakView.run g x) (.chain :: C)) (CoreLeakView.lower g (CoreLeakView.run g y) (.chain :: C)) R' π' ∧ ∃ R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop,
      All2 (fun u u' => seen (.chain :: C) u.1 = seen (.chain :: C) u'.1 ∧ (seen (.chain :: C) u.1 = true → u.2.1 = u'.2.1 ∧
        DM R (ev onA (.chain :: C) u.1) (ev onA (.chain :: C) u'.1))) (uBase g dc x xs) (uBase g dc y ys) := by
  have S : Std onA := std_anc
  have on := on_A D
  obtain ⟨a2, a3, a4⟩ := same_0 on a; obtain ⟨b2, b3, b4⟩ := same_0 on b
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
    obtain ⟨ρ, B, q⟩ := r c
    refine dl_0K S O O' d B (MoveVerdicts.imp (MoveVerdicts.and ps (MoveVerdicts.comp3 (MoveVerdicts.flip a.ev) q (MoveVerdicts.flip b.ev))) fun u _ u' _ ⟨p, z, z', e, k, e'⟩ v => ?_)
    have s := e.1.1.trans ((seen_cv _).trans v); have s' := e'.1.1.trans ((seen_cv _).trans (p.1 ▸ v))
    have k := k s s'; rwa [(e.1.2.2.2 s).2.2.2.1, (e'.1.2.2.2 s').2.2.2.1, ← c] at k
  replace d' := d'.eqv a3 (c ▸ b3); rw [← on] at d'
  exact ⟨R', π', d', R, ps⟩
theorem hk_of_R (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    {R π} (d : DL onA (.chain :: C) (tTally (uBase0 g dc x xs)) (tTally (uBase0 g dc y ys)) R π) (r : RelM g C x y) (xa : Ex0 g dc (.chain :: C) x xs) (xb : Ex0 g dc (.chain :: C) y ys)
    (k : (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = (zs (CoreLeakView.run g y)).map fun z => askOf (exS (.chain :: C) z)) : HK g C x y := by
  obtain ⟨R', π', d', R, ps⟩ := dl_of_R D a b hb d r
  have a4 := (same_0 (on_A D) a).2.2; have b4 := (same_0 (on_A D) b).2.2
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
end
end LedgerRules.Priv.TallyMatch.IndexedForms
