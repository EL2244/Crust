import LedgerRules.IndexTurnPrivacy
/-! The stamps of a block read as one, under an anchor given from outside. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.AnchorStamps
open LedgerRules.Priv LedgerRules.AllowedLeakage
/-- the stamp on the oldest anchor names the release -/
def low (s : Stamp) (r : List Stamp) : Stamp := r.foldl (fun b s => if s.anchor < b.anchor then s else b) s
def mrg (a : Nat) : List Stamp → List Stamp | [] => [] | s :: r => [⟨a, (s :: r).flatMap (·.forms), (low s r).rel, s.own⟩]
def mv (a : Nat) : LEv → LEv
  | .send t s => .send t { s with anchor := a } | .block b p e ss => .block b p e (mrg a ss) | .job t f _ => .job t f a | .both x y => .both (mv a x) (mv a y) | x => x
def mvL (A : Nat → Nat) (T : List LEv) : List LEv := T.zipIdx.map fun y => mv (A y.2) y.1
variable {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {a : Nat} {A : Nat → Nat}
abbrev FR (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (f f' : Form) : Prop := DM R (form onA f) (form onA f')
def HB (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) : List Form → List Form → Prop | [], [] => True | f :: l, f' :: l' => FR R f f' ∧ Bag2 (FR R) l l' | _, _ => False
theorem HB.bag : ∀ {l l'}, HB R l l' → Bag2 (FR R) l l' | [], [], _ => ⟨[], .nil, .nil⟩ | _ :: _, f :: _, ⟨p, k, u, v⟩ => ⟨f :: k, u.cons f, .cons p v⟩
theorem HB.app {m m'} (g : HB R m m') : ∀ {l l'}, HB R l l' → HB R (l ++ m) (l' ++ m')
  | [], [], _ => g | _ :: _, _ :: _, ⟨p, k, u, v⟩ => let ⟨j, x, y⟩ := g.bag; ⟨p, k ++ j, u.append x, MoveVerdicts.app v y⟩
theorem stamp_iff {s s'} : DM R (stamp onA true s) (stamp onA true s') ↔ s.anchor = s'.anchor ∧ R (0, .rel s.rel) (0, .rel s'.rel) ∧
    s.forms.all (·.coin) = s'.forms.all (·.coin) ∧ DM R (.list (s.own.map .n)) (.list (s'.own.map .n)) ∧ HB R s.forms s'.forms := by
  have c : ∀ b b' : Bool, ((if b = true then (1 : Int) else 0) = if b' = true then 1 else 0) ↔ b = b' := by decide
  unfold stamp; generalize s.forms.all _ = b; generalize s'.forms.all _ = b'
  cases s.forms <;> cases s'.forms <;> simp only [show onA .mark = true from rfl, show onA .rel = true from rfl, show onA .ext = true from rfl, Bool.true_and, if_true, Doc.tup, Doc.list,
    dm_cons, num, dm_n, dm_w, dm_nil, no_cons_nil, no_nil_cons, and_false, true_and, and_true, HB, c, Int.natCast_inj, and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ⟨dm_bag2, dm_of_bag2⟩))))
theorem low_dm {l l'} (q : All2 (fun s s' => DM R (stamp onA true s) (stamp onA true s')) l l') : ∀ {s s'}, DM R (stamp onA true s) (stamp onA true s') →
    DM R (stamp onA true (low s l)) (stamp onA true (low s' l')) := by
  induction q with
  | nil => exact id
  | cons p _ i => intro s s' h; refine i ?_; dsimp only; rw [(stamp_iff.1 p).1, (stamp_iff.1 h).1]; split <;> assumption
theorem mv_ev : ∀ {x y}, DM R (ev onA C x) (ev onA C y) → DM R (ev onA C (mv a x)) (ev onA C (mv a y)) := by
  have S : Std onA := std_anc
  intro x; induction x with
  | both _ _ p q =>
    intro y h; cases y with
    | both => exact .cons (p (dm_cons.1 h).1) (q (dm_cons.1 h).2)
    | _ => exact absurd h.symm (leaf_both trivial)
  | send => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, q⟩ := cov_send S (by trivial) h
           cases e <;> exact .cons (.n _) (.cons (dm_cons.1 (dm_cons.1 h).2).1 (.cons (stamp_iff.2 ⟨rfl, (stamp_iff.1 q).2⟩) .nil))
  | job => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, _⟩ := cov_job S (by trivial) h
           cases e <;> (cases h with | cons u h => cases h with | cons v h => cases h with | cons w h => cases h with | cons _ h => exact .cons u (.cons v (.cons w (.cons (.n _) h))))
  | block => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ =>
      obtain ⟨_, _, _, _, e, _, q⟩ := cov_block S (by trivial) h
      cases e <;> refine .cons (.n _) (.cons (dm_cons.1 (dm_cons.1 h).2).1 (.cons ?_ .nil))
      all_goals
        have k : ∀ {l l' : List Stamp}, All2 (fun s s' => DM R (stamp onA true s) (stamp onA true s')) l l' → (l.flatMap (·.forms)).all (·.coin) = (l'.flatMap (·.forms)).all (·.coin) ∧
            HB R (l.flatMap (·.forms)) (l'.flatMap (·.forms)) := fun q => by
          induction q with
          | nil => exact ⟨rfl, trivial⟩
          | cons p _ i => have p := stamp_iff.1 p; exact ⟨by simp only [List.flatMap_cons, List.all_append, p.2.2.1, i.1], i.2.app p.2.2.2.2⟩
        have z := k q
        cases q with
        | nil => exact .nil
        | cons p q => exact .cons (stamp_iff.2 ⟨rfl, (stamp_iff.1 (low_dm q p)).2.1, z.1, (stamp_iff.1 p).2.2.2.1, z.2⟩) .nil
  | _ => intro y h; cases y with
    | both => exact absurd h (leaf_both trivial)
    | send => obtain ⟨_, _, e, _⟩ := cov_send S (by trivial) h.symm; cases e
    | block => obtain ⟨_, _, _, _, e, _⟩ := cov_block S (by trivial) h.symm; cases e
    | job => obtain ⟨_, _, e, _⟩ := cov_job S (by trivial) h.symm; cases e
    | _ => exact h
def nr : AllowedLeakage.Nm → Prop | .rel _ => False | _ => True
theorem mv_words {w : AllowedLeakage.Wd} (n : nr w.2) : ∀ x, w ∈ (ev onA C (mv a x)).words ↔ w ∈ (ev onA C x).words := by
  have st : ∀ s : Stamp, w ∈ (stamp onA true s).words ↔ ∃ f ∈ s.forms, w ∈ (form onA f).words := fun s => by
    have : w ∉ (Doc.list (s.own.map (.n : Int → D))).words := by simp [mem_words_list, Doc.words]
    have r : w ≠ (0, .rel s.rel) := fun e => by rw [e] at n; exact n
    unfold stamp; cases e : s.forms <;> simp [show onA .mark = true from rfl, show onA .rel = true from rfl, Doc.tup, Doc.list, Doc.bag, Doc.words, num, this, mem_words_map, r]
  intro x; induction x with
  | both _ _ p q => simp only [mv, ev, Doc.words, List.mem_append, p, q]
  | send => simp only [mv, ev, Doc.tup, Doc.list, Doc.words, show onA .ancPool = true from rfl, List.mem_append, st]
  | block _ _ _ ss =>
    simp only [mv, ev, Doc.tup, Doc.list, Doc.words, num, show onA .ancChain = true from rfl, show onA .group = true from rfl, show onA .order = true from rfl, if_true, List.mem_append,
      List.nil_append, List.not_mem_nil, or_false, mem_words_map, st]
    cases ss; rfl
    simp only [mrg, List.mem_singleton, exists_eq_left, List.mem_flatMap]
    exact ⟨fun ⟨f, ⟨s, u, v⟩, z⟩ => ⟨s, u, f, v, z⟩, fun ⟨s, u, f, v, z⟩ => ⟨f, ⟨s, u, v⟩, z⟩⟩
  | _ => rfl
theorem seen_mv : ∀ x, seen C (mv a x) = seen C x := by intro x; induction x <;> simp [mv, seen, *]
theorem or_mv (x) : noOr (mv a x) ↔ noOr x := by cases x with | both y => cases y <;> rfl | _ => rfl
theorem all2_mv (T : List LEv) : All2 (fun v t => ∃ a, v = mv a t) (mvL A T) T := by
  unfold mvL; generalize 0 = k; induction T generalizing k with | nil => exact .nil | cons _ _ i => exact .cons ⟨_, rfl⟩ (i _)
theorem kno_mv {T V} (h : All2 (fun v t => ∃ a, v = mv a t) V T) (o : ∀ z ∈ V, seen C z = true → noOr z) (b : ∀ a ∈ vis onA C V, nb a) {e} :
    (∀ z ∈ T, seen C z = true → noOr z) ∧ (e ∈ kno onA C V ↔ e ∈ kno onA C T) := by
  have o' : ∀ z ∈ T, seen C z = true → noOr z := fun z m v => by
    obtain ⟨_, u, _, rfl⟩ := MoveVerdicts.mem (MoveVerdicts.flip h) z m; exact (or_mv z).1 (o _ u ((seen_mv z).trans v))
  have v : ∀ a, nr a → (a ∈ vis onA C V ↔ a ∈ vis onA C T) := fun a n => by
    simp only [vis, body, es_plain o, es_plain o', Doc.list, Doc.bag, Doc.words, List.append_nil, List.mem_eraseDups, List.mem_map, mem_words_map]
    refine exists_congr fun w => and_congr_left fun q => ?_
    have k : ∀ c z, w ∈ (evS onA C (mv c z)).words ↔ w ∈ (evS onA C z).words := fun c z => by unfold evS; rw [seen_mv]; split; exact mv_words (q ▸ n) z; rfl
    exact ⟨fun ⟨z, m, r⟩ => by obtain ⟨t, u, _, rfl⟩ := MoveVerdicts.mem h z m; exact ⟨t, u, (k ..).1 r⟩,
      fun ⟨z, m, r⟩ => by obtain ⟨_, u, _, rfl⟩ := MoveVerdicts.mem (MoveVerdicts.flip h) z m; exact ⟨_, u, (k ..).2 r⟩⟩
  have fm : ∀ c x, forms (mv c x) = forms x := fun c x => by
    cases x with | block _ _ _ ss => cases ss <;> simp [mv, mrg, forms] | _ => rfl
  have fl : ∀ {γ} {F : LEv → List γ} (p : LEv → Bool), (∀ c x, p (mv c x) = p x) → (∀ c x, leaf x → F (mv c x) = F x) →
      ((V.filter p).flatMap flat).flatMap F = ((T.filter p).flatMap flat).flatMap F := fun {_ F} p s k => by
    have z : ∀ c x, (flat (mv c x)).flatMap F = (flat x).flatMap F := fun c x => by
      induction x with
      | both _ _ i j => simp only [mv, flat, List.flatMap_append, i, j]
      | _ => exact congrArg (· ++ []) (k c _ trivial)
    clear o o' b v; induction h with
    | nil => rfl
    | cons q _ i => obtain ⟨_, rfl⟩ := q; simp only [List.filter_cons, s]; split; simp only [List.flatMap_cons, List.flatMap_append, z, i]; exact i
  have t : ∀ l : List LEv, l.filter (fun _ => true) = l := fun l => by simp
  have pl : ∀ c x, leaf x → plans (mv c x) = plans x := fun c x l => by cases x <;> first | rfl | exact congrArg (List.map _) (fm c _)
  have n1 : notes V = notes T := by
    unfold notes; rw [← t V, ← t T, fl _ (fun _ _ => rfl) fun c x l => by unfold notesOf; rw [fm, pl c x l]; cases x <;> rfl]
  have n2 : fees V = fees T := by unfold fees; rw [← t V, ← t T, fl _ (fun _ _ => rfl) pl]
  have n3 : paks C V = paks C T := by unfold paks; rw [fl _ (fun _ => seen_mv) fun c x l => by cases x <;> rfl]
  have c : ∀ a, nr a → (vis onA C V).contains a = (vis onA C T).contains a := fun a n => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact v a n
  have pk : pak onA C V = pak onA C T := by funext a; simp only [pak, n3, c (.party _) trivial]
  have op : opened onA C V = opened onA C T := by funext a; simp only [opened, pk, c (.clW _) trivial, c (.rcm _) trivial, c (.key _ _) trivial]
  have ok : ∀ x, nb x → okK onA C V x = okK onA C T x := fun x n => by
    unfold okK; rw [pk, op, n1, n2]; cases x <;> simp only [known.ok, c (.clW _) trivial]; exact absurd n id
  have r : ∀ {Z x d}, okK onA C Z x = some d → nr x := fun {Z x d} p => by cases x <;> first | trivial | cases p
  have l : ∀ e, e ∈ l1 onA C V ↔ e ∈ l1 onA C T := fun e => by
    rw [mem_l1, mem_l1]
    exact ⟨fun ⟨x, m, d, p, q⟩ => ⟨x, (v x (r p)).1 m, d, ok x (b x m) ▸ p, q⟩,
      fun ⟨x, m, d, p, q⟩ => have m := (v x (r p)).2 m; ⟨x, m, d, (ok x (b x m)).symm ▸ p, q⟩⟩
  have k : ∀ l a, nr (kn l a) := fun l a => by unfold kn; split <;> trivial
  exact ⟨o', by simp only [mem_kno, l, v (.party _) trivial, v _ (k _ _)]⟩
theorem dl_mv {T T'} (d : DL onA C T T' R π) (o : ∀ z ∈ mvL A T, seen C z = true → noOr z) (b : ∀ a ∈ vis onA C (mvL A T), nb a)
    (o' : ∀ z ∈ mvL A T', seen C z = true → noOr z) (b' : ∀ a ∈ vis onA C (mvL A T'), nb a) : ∃ R π, DL onA C (mvL A T) (mvL A T') R π := by
  have k := fun e => kno_mv (e := e) (all2_mv T) o b; have k' := fun e => kno_mv (e := e) (all2_mv T') o' b'
  have kw : ∀ {T e w}, e ∈ kno onA C T → w ∈ e.words → w ∈ (all onA C T).words := fun m h => List.mem_append_right _ (mem_words_list.2 ⟨_, m, h⟩)
  have h : DM R (body onA C (mvL A T)) (body onA C (mvL A T')) := by
    have h := d.b.mono (S := R) fun _ _ _ _ h => h.1
    simp only [body, es_plain o, es_plain o', es_plain (k .nil).1, es_plain (k' .nil).1] at h ⊢
    refine dm_of_all2 (MoveVerdicts.map ?_)
    have h := MoveVerdicts.unmap (dm_list h); clear k k' o o' b b' d; unfold mvL; generalize 0 = j
    rename_i z; clear z
    induction h generalizing j with
    | nil => exact .nil
    | @cons x y _ _ p _ i =>
      refine .cons ?_ (i _)
      have nn : ∀ z, ∃ u v, ev onA C z = .cons u v ∨ seen C z = false := fun z => by cases z <;> first | exact ⟨_, _, .inl rfl⟩ | exact ⟨.nil, .nil, .inr rfl⟩
      unfold evS at p ⊢; simp only [seen_mv]; cases u : seen C x <;> cases v : seen C y <;> simp only [u, v, if_true, Bool.false_eq_true, if_false] at p ⊢
      · exact .nil
      · obtain ⟨_, _, e | e⟩ := nn y; rw [e] at p; cases p; cases e.symm.trans v
      · obtain ⟨_, _, e | e⟩ := nn x; rw [e] at p; cases p; cases e.symm.trans u
      · exact mv_ev p
  refine ⟨fun x y => R x y ∧ x ∈ (all onA C (mvL A T)).words ∧ y ∈ (all onA C (mvL A T')).words,
    fun a b => π a b ∧ (∃ z, (z, a) ∈ (all onA C (mvL A T)).words) ∧ ∃ z, (z, b) ∈ (all onA C (mvL A T')).words,
    fun _ _ _ _ p q => d.B _ _ _ _ p.1 q.1, h.mono fun x u y v r => ⟨⟨r, List.mem_append_left _ u, List.mem_append_left _ v⟩,
      List.mem_eraseDups.2 (List.mem_map_of_mem u), List.mem_eraseDups.2 (List.mem_map_of_mem v)⟩, ⟨fun x m => ?_, fun x m => ?_⟩,
    fun x y r p q => ⟨d.pi x y r.1 p q, ⟨_, r.2.1⟩, _, r.2.2⟩, fun _ _ p => p.2, fun i j l r => ⟨fun q => (d.c3 i j l r.1).1 q.1, fun q => (d.c3 i j l r.1).2 q.1⟩⟩
  · obtain ⟨y, u, q⟩ := d.k.1 x ((k x).2.1 m); have u := (k' y).2.2 u
    exact ⟨y, u, q.mono fun _ s _ t r => ⟨r, kw m s, kw u t⟩⟩
  · obtain ⟨y, u, q⟩ := d.k.2 x ((k' x).2.1 m); have u := (k y).2.2 u
    exact ⟨y, u, q.mono fun _ s _ t r => ⟨r, kw u t, kw m s⟩⟩
end LedgerRules.Priv.TallyMatch.AnchorStamps
