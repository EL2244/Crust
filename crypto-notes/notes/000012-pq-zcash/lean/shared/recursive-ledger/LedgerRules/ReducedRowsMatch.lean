import LedgerRules.TaggedEvents
/-! Reduction to L0: L0's rows on the tally's events match, so they match on the recursive design's. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {g : CoreLeakView.Dial} {cl rl rl' xi : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
theorem mem_words_map {f : α → Doc β} {l : List α} {w} : w ∈ (Doc.list (l.map f)).words ↔ ∃ a ∈ l, w ∈ (f a).words := by
  rw [mem_words_list]; exact ⟨fun ⟨_, m, h⟩ => let ⟨a, u, e⟩ := List.mem_map.1 m; ⟨a, u, e ▸ h⟩, fun ⟨a, u, h⟩ => ⟨_, List.mem_map_of_mem u, h⟩⟩
theorem leaf_both {x a b} (l : leaf x) : ¬DM R (ev on C x) (ev on C (.both a b)) := fun h => by
  rcases ev_shape (on := on) (C := C) x with e | ⟨p, q, e, k⟩ <;> rw [e] at h <;> simp [ev] at h
  obtain ⟨k, rfl⟩ := k l; rcases ev_shape (on := on) (C := C) a with e | ⟨_, _, e, _⟩ <;> simp [e] at h
theorem cov_held {fs y} (l : leaf y) (h : DM R (ev on C (.held fs)) (ev on C y)) : ∃ fs', y = .held fs' := by kind y l h; exact ⟨_, rfl⟩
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
/-- L0's own row of releases -/
theorem rel_ev (S : Std on) (K : on .rel = true) : ∀ {x y}, DM R (ev on C x) (ev on C y) →
    DM (fun a b => ∃ v v', a = .zone 7 (.rel v) ∧ b = .zone 7 (.rel v') ∧ R (0, .rel v) (0, .rel v')) (relD x) (relD y) := by
  intro x; induction x with
  | both a b p q =>
    intro y h; cases y with
    | both a' b' => simp only [ev, relD, dm_cons] at h ⊢; exact ⟨p h.1, q h.2⟩
    | _ => exact absurd h.symm (leaf_both trivial)
  | send => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, q⟩ := cov_send S (by trivial) h; cases e <;> exact .w ⟨_, _, rfl, rfl, (cov_stamp S q).1.2 K⟩
  | block => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, _, _, e, _, q⟩ := cov_block S (by trivial) h
           cases e <;> exact dm_of_all2 (MoveVerdicts.map (MoveVerdicts.imp q fun _ _ _ _ q => .w ⟨_, _, rfl, rfl, (cov_stamp S q).1.2 K⟩))
  | _ => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | send => obtain ⟨_, _, e, _⟩ := cov_send S (by trivial) h.symm; cases e
    | block => obtain ⟨_, _, _, _, e, _⟩ := cov_block S (by trivial) h.symm; cases e
    | _ => exact .nil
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
def evS (on : AllowedLeakage.On) (C : List LedgerRules.Role) (z : LEv) : D := if seen C z then ev on C z else .nil
def pakF : LEv → List Acct | .pak a => [a] | .job _ f _ => inKeys f.p | _ => []
def noOr : LEv → Prop | .oracle _ | .both (.oracle _) _ => False | _ => True
theorem es_plain {T : List LEv} (h : ∀ z ∈ T, seen C z = true → noOr z) : es on C T = T.map (evS on C) := by
  suffices ∀ l, T.foldl (stepE on C) l = l ++ T.map (evS on C) by simpa [es] using this []
  induction T with
  | nil => simp
  | cons z T ih =>
    intro l; rw [List.foldl_cons, ih fun y m => h y (.tail _ m), List.map_cons, List.append_cons l]; congr 2
    have := h z (.head _); unfold evS stepE; cases v : seen C z
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]; split <;> first | exact absurd (this v) id | rfl
/-- two events that the leak cannot tell apart -/
def Eqv (on : AllowedLeakage.On) (C : List LedgerRules.Role) (z y : LEv) : Prop := seen C z = seen C y ∧ (flat z).flatMap notesOf = (flat y).flatMap notesOf ∧
  ((flat z).flatMap plans).map (fun p => (p.f, p.chg)) = ((flat y).flatMap plans).map (fun p => (p.f, p.chg)) ∧
  (seen C z = true → noOr z ∧ noOr y ∧ ev on C z = ev on C y ∧ relD z = relD y ∧ par z = par y ∧ (flat z).flatMap pakF = (flat y).flatMap pakF)
theorem eqv_all {T T' : List LEv} (h : All2 (Eqv on C) T T') : body on C T = body on C T' ∧ vis on C T = vis on C T' ∧ kno on C T = kno on C T' ∧ all on C T = all on C T' := by
  have b : body on C T = body on C T' := by
    unfold body; rw [es_plain fun z m v => let ⟨_, _, q⟩ := MoveVerdicts.mem h z m; (q.2.2.2 v).1, es_plain fun z m v => let ⟨_, _, q⟩ := MoveVerdicts.mem (MoveVerdicts.flip h) z m; (q.2.2.2 (q.1 ▸ v)).2.1]
    congr 1; induction h with | nil => rfl | cons p _ ih => simp only [List.map_cons, ih, evS, ← p.1]; split; rw [(p.2.2.2 ‹_›).2.2.1]; rfl
  have n : notes T = notes T' := congrArg List.eraseDups (by clear b; induction h with | nil => rfl | cons p _ ih => simp only [List.flatMap_cons, List.flatMap_append, ih, p.2.1])
  have f : fees T = fees T' := by
    clear b n; unfold fees; induction h with | nil => rfl | cons p _ ih => simp only [List.flatMap_cons, List.flatMap_append, List.map_append, ih, p.2.2.1]
  have k : paks C T = paks C T' := congrArg List.eraseDups (show List.flatMap pakF _ = List.flatMap pakF _ by
    clear b n f; induction h with
    | nil => rfl
    | cons p _ ih => simp only [List.filter_cons, ← p.1]; split; simp only [List.flatMap_cons, List.flatMap_append, ih, (p.2.2.2 ‹_›).2.2.2.2.2]; exact ih)
  simp only [vis, kno, all, b, n, f, k, and_self]
theorem DL.eqv {T T' Z Z'} (d : DL on C T T' R π) (a : All2 (Eqv on C) Z T) (b : All2 (Eqv on C) Z' T') : DL on C Z Z' R π := by
  obtain ⟨a1, a2, a3, a4⟩ := eqv_all a; obtain ⟨b1, b2, b3, b4⟩ := eqv_all b
  exact ⟨d.B, by rw [a1, a2, b1, b2]; exact d.b, by rw [a3, b3]; exact d.k, d.pi, by rw [a4, b4]; exact d.mem, d.c3⟩
/-- an event of the tally without the empty list of extracts -/
def du : LEv → LEv | .both a (.both b (.used [] [])) => .both a b | x => x
theorem du_cases (x) : (du x = x ∧ ∀ a b, x ≠ .both a (.both b (.used [] []))) ∨ ∃ a b, x = .both a (.both b (.used [] [])) := by
  unfold du; split; exact .inr ⟨_, _, rfl⟩; exact .inl ⟨rfl, ‹_›⟩
theorem du_form {a b y} (h : DM R (ev on C (.both a (.both b (.used [] [])))) (ev on C y)) : ∃ a' b', y = .both a' (.both b' (.used [] [])) := by
  have f : ∀ {a b y}, DM R (ev on C (.both a b)) (ev on C y) → ∃ a' b', y = .both a' b' ∧ DM R (ev on C b) (ev on C b') := fun {a b y} h => by
    cases y with | both => exact ⟨_, _, rfl, (dm_cons.1 h).2⟩ | _ => exact absurd h.symm (leaf_both trivial)
  obtain ⟨_, _, rfl, h1⟩ := f h; clear h; obtain ⟨_, y, rfl, h⟩ := f h1; clear h1
  by_cases l : leaf y
  · kind y l h; rename_i ns ps
    have e : ∀ {l}, DM R (.bag []) (.bag l) → l = [] := fun h => by obtain ⟨_, p, q⟩ := dm_bag1 h; cases q; exact p.symm.eq_nil
    have p1 := (fun {l} (h : DM R (.list []) (.list l)) => (by cases dm_list h; rfl : l = [])) h.2.1
    cases List.map_eq_nil_iff.1 p1; cases List.map_eq_nil_iff.1 (e h.2.2.1); exact ⟨_, _, rfl⟩
  · cases y <;> first | exact absurd trivial l | exact absurd h (leaf_both trivial)
theorem du_ev {x y} (h : DM R (ev on C x) (ev on C y)) : DM R (ev on C (du x)) (ev on C (du y)) := by
  rcases du_cases x with a | ⟨_, _, rfl⟩
  · rcases du_cases y with b | ⟨_, _, rfl⟩
    · rwa [a.1, b.1]
    · obtain ⟨_, _, e⟩ := du_form h.symm; exact absurd e (a.2 _ _)
  · obtain ⟨_, _, rfl⟩ := du_form h; exact .cons (dm_cons.1 h).1 (dm_cons.1 (dm_cons.1 h).2).1
theorem du_inv (x) : seen C (du x) = seen C x ∧ (ev on C (du x)).words = (ev on C x).words ∧ (flat (du x)).head? = (flat x).head? ∧
    ∀ {β : Type} (F : LEv → List β), F (.used [] []) = [] → (flat (du x)).flatMap F = (flat x).flatMap F := by
  rcases du_cases x with a | ⟨a, _, rfl⟩
  · rw [a.1]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  · have : ∀ z, flat z ≠ [] := fun z => by induction z <;> simp_all [flat]
    exact ⟨rfl, by simp [du, ev, Doc.tup, Doc.list, Doc.bag, Doc.words], by simp only [du, flat]; cases e : flat a; exact absurd e (this a); rfl, fun F e => by simp [du, flat, e]⟩
def dl : LEv → LEv | .both u k => .both (du u) k | x => x
theorem DL.du {T T'} (d : DL on C T T' R π) (o : ∀ z ∈ T.map dl, seen C z = true → noOr z) (o' : ∀ z ∈ T'.map dl, seen C z = true → noOr z) :
    DL on C (T.map dl) (T'.map dl) R π := by
  have s : ∀ x, seen C (dl x) = seen C x := fun x => by cases x <;> first | rfl | exact (du_inv (on := on) _).1
  have w : ∀ x, (evS on C (dl x)).words = (evS on C x).words := fun x => by
    rw [evS, evS, s]; split
    · cases x <;> first | rfl | exact congrArg (· ++ _) (du_inv _).2.1
    · rfl
  have n : ∀ {T : List LEv}, (∀ z ∈ T.map dl, seen C z = true → noOr z) → ∀ z ∈ T, seen C z = true → noOr z := fun o z m v => by
    have := o _ (List.mem_map_of_mem m) ((s z).trans v)
    cases z with
    | both a => cases a <;> first | exact this | trivial
    | _ => exact this
  have fl : ∀ {β : Type} (F : LEv → List β), F (.used [] []) = [] → ∀ T : List LEv, ((T.map dl).flatMap flat).flatMap F = (T.flatMap flat).flatMap F := fun F e T => by
    simp only [List.flatMap_assoc, List.flatMap_map]; refine congrArg (List.flatMap · T) (funext fun x => ?_)
    cases x <;> first | rfl | simp only [dl, flat, List.flatMap_append, (du_inv (on := on) (C := C) _).2.2.2 F e]
  have k : ∀ {T : List LEv}, (∀ z ∈ T.map dl, seen C z = true → noOr z) → vis on C (T.map dl) = vis on C T ∧ kno on C (T.map dl) = kno on C T ∧
      (all on C (T.map dl)).words = (all on C T).words := fun {T} o => by
    have b : (body on C (T.map dl)).words = (body on C T).words := by
      simp only [body, es_plain o, es_plain (n o)]; clear o
      induction T with | nil => rfl | cons a _ i => simp only [List.map_cons, Doc.list, Doc.words, w, i]
    have v : vis on C (T.map dl) = vis on C T := by rw [vis, vis, b]
    have k : kno on C (T.map dl) = kno on C T := by
      rw [kno, kno, v, notes, notes, fees, fees, paks, paks, fl _ rfl, fl _ rfl, List.filter_map, fl _ rfl, show seen C ∘ dl = seen C from funext s]
    exact ⟨v, k, by simp only [all, Doc.words, b, k]⟩
  refine ⟨d.B, ?_, by rw [(k o).2.1, (k o').2.1]; exact d.k, d.pi, by rw [(k o).2.2, (k o').2.2]; exact d.mem, d.c3⟩
  have h := d.b; rw [(k o).1, (k o').1]
  simp only [body, es_plain o, es_plain o', es_plain (n o), es_plain (n o')] at h ⊢
  refine dm_of_all2 (MoveVerdicts.map (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.unmap (dm_list h)) fun x _ y _ q => ?_)))
  simp only [evS, s] at q ⊢
  cases x with
  | both => cases y with
    | both => split at q <;> split at q <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> first | exact .cons (du_ev (dm_cons.1 q).1) (dm_cons.1 q).2 | exact q | cases q
    | _ => split at q <;> split at q <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> first | exact absurd q.symm (leaf_both trivial) | exact q | cases q
  | _ => cases y with
    | both => split at q <;> split at q <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> first | exact absurd q (leaf_both trivial) | exact q | cases q
    | _ => exact q
theorem seen_cv : ∀ x, seen C (cv g cl rl x) = seen C x := by intro x; induction x <;> simp [cv, seen, *]
theorem flat_cv : ∀ x, flat (cv g cl rl x) = (flat x).map (cv g cl rl) := by intro x; induction x <;> simp [cv, flat, *]
variable (g cl) (U : List (LEv × Nat × (Nat → Nat)))
def tTally : List LEv := U.map fun u => .both u.1 (.own u.2.1)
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
end LedgerRules.Priv.TallyMatch
