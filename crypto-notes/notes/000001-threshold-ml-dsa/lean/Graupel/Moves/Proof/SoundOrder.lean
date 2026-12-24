import Graupel.Moves.Proof.SoundChain
/-! # What later states keep -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-! ## The orders -/
theorem Grows.refl (w : World E L kem) : Grows w w := ⟨List.suffix_rfl, fun _ => id, List.suffix_rfl, fun _ => id, fun _ => id, fun _ => rfl⟩
theorem Grows.trans (h : Grows w w') (h' : Grows w' w'') : Grows w w'' := ⟨h.l.trans h'.l, fun _ a => h'.hashed (h.hashed a),
  h.strings.trans h'.strings, fun _ a => h'.log (h.log a), fun _ a => h'.fallen (h.fallen a), fun s => (h'.hk s).trans (h.hk s)⟩
theorem Fine.anti (f : Fine C w') (h : Grows w w') : Fine C w :=
  ⟨⟨fun x a y b => f.1.1 x (h.hashed a) y (h.hashed b), f.1.2.1.sublist h.strings.sublist, fun d m v l a => f.1.2.2 d m v l (h.hashed a)⟩,
    fun e => f.2.1 (Ever.mono e h.l), fun e => f.2.2 (Ever.mono e h.l)⟩
theorem Entry.Le.refl (y : Entry L CT) : y.Le y := ⟨rfl, rfl, rfl, fun _ _ => id, fun _ => id, fun _ => id, id⟩
theorem Entry.Le.trans {y y' y'' : Entry L CT} (h : y.Le y') (h' : y'.Le y'') : y.Le y'' := ⟨h'.o.trans h.o, h'.tid.trans h.tid,
  h'.nonce.trans h.nonce, fun k z a => h'.cap k z (h.cap k z a), fun d a => h'.rid d (h.rid d a), fun d a => h'.view d (h.view d a),
  fun a => h'.dealt (h.dealt a)⟩
theorem Keeps.of_eq {v v' : Vault L kem} {o} (a : Keeps v s o) (e : v'.origin s = v.origin s) : Keeps v' s o := by
  unfold Keeps at *; rwa [e]
theorem Keeps.of_origin {v : Vault L kem} {o} (a : v.origin s = some o) : Keeps v s (some o.1) := ⟨by simp [a], by simp [a]⟩
theorem Le.refl (w : World E L kem) : Le w w := ⟨.refl w, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ a => ⟨a, rfl⟩, fun _ _ y a => ⟨y, a, .refl y⟩⟩
theorem Le.trans (h : Le w w') (h' : Le w' w'') : Le w w'' where
  toGrows := h.toGrows.trans h'.toGrows
  keeps s o a := have x := h.keeps s o a; have y := h'.keeps s o (a.of_eq x.1); ⟨y.1.trans x.1, y.2.trans x.2⟩
  link s r k n a := have x := h.link s r k n a; have y := h'.link s r k n x.1; ⟨y.1, y.2.trans x.2⟩
  g s r y a := let ⟨y', b, p⟩ := h.g s r y a; let ⟨y'', c, p'⟩ := h'.g s r y' b; ⟨y'', c, p.trans p'⟩
theorem Still.refl (w : World E L kem) : Still w w := ⟨.refl w, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Still.trans (h : Still w w') (h' : Still w' w'') : Still w w'' := ⟨h.toGrows.trans h'.toGrows, h'.still.trans h.still,
  h'.ring.trans h.ring, h'.dest.trans h.dest, h'.link.trans h.link, h'.origin.trans h.origin, h'.inner.trans h.inner⟩
theorem Still.le (h : Still w w') (g : ∀ s r, ∀ y ∈ w.g s r, ∃ y' ∈ w'.g s r, y.Le y') : Le w w' :=
  ⟨h.toGrows, fun _ _ _ => by simp [h.origin, h.ring], fun _ _ _ _ a => ⟨h.link ▸ a, by rw [h.ring]⟩, g⟩
theorem Quiet.refl (w : World E L kem) : Quiet w w := ⟨.refl w, rfl⟩
theorem Quiet.trans (h : Quiet w w') (h' : Quiet w' w'') : Quiet w w'' := ⟨h.toStill.trans h'.toStill, h'.g.trans h.g⟩
theorem Quiet.le (h : Quiet w w') : Le w w' := h.toStill.le fun _ _ y a => ⟨y, h.g ▸ a, .refl y⟩
theorem Still.even' (h : Still w w') (g : ∀ s' r', (s', r') ≠ (s, r) → w'.g s' r' = w.g s' r') (le : Le w w') : Even C s r w w' :=
  ⟨⟨⟨h.toGrows, h.still, fun s' r' n => ⟨g s' r' n, by rw [h.ring], by rw [h.dest], by rw [h.link]⟩,
    fun _ _ => ⟨by rw [h.origin], by rw [h.ring]⟩, fun _ => le⟩, by rw [h.origin], by rw [h.ring]⟩, h.inner⟩
theorem Quiet.even (h : Quiet w w') (s r) : Even C s r w w' := h.toStill.even' (fun _ _ _ => by rw [h.g]) h.le
theorem Quiet.mark (w : World E L kem) (e) : Quiet w (w.mark e) :=
  ⟨⟨⟨List.suffix_cons .., fun _ => id, List.suffix_rfl, fun _ => id, fun _ => id, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Quiet.note (w : World E L kem) (e) : Quiet w (w.note e) := ⟨⟨⟨List.suffix_cons .., fun _ => id, List.suffix_rfl,
  List.subset_cons_self .., fun _ => id, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Step.refl (w : World E L kem) : Step C s r w w := ((Quiet.refl w).even s r).toStep
theorem Step.trans (h : Step C s r w w') (h' : Step C s r w' w'') : Step C s r w w'' where
  toGrows := h.toGrows.trans h'.toGrows
  still := h'.still.trans h.still
  apart s' r' n := have x := h.apart s' r' n; have y := h'.apart s' r' n
    ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.trans x.2.2.2⟩
  others s' n := ⟨(h'.others s' n).1.trans (h.others s' n).1, (h'.others s' n).2.trans (h.others s' n).2⟩
  le f := (h.le (f.anti h'.toGrows)).trans (h'.le f)
theorem Soft.refl (w : World E L kem) : Soft C s r w w := ((Quiet.refl w).even s r).toSoft
theorem Soft.trans (h : Soft C s r w w') (h' : Soft C s r w' w'') : Soft C s r w w'' :=
  ⟨h.toStep.trans h'.toStep, h'.origin.trans h.origin, h'.held.trans h.held⟩
theorem Even.refl (w : World E L kem) : Even C s r w w := (Quiet.refl w).even s r
theorem Even.trans (h : Even C s r w w') (h' : Even C s r w' w'') : Even C s r w w'' := ⟨h.toSoft.trans h'.toSoft, h'.inner.trans h.inner⟩
@[simp] theorem edit_same (w : World E L kem) (s r f) : w.edit s r f s r = f (w.g s r) := by simp [World.edit]
theorem edit_ne (w : World E L kem) (f) {s' r'} (n : (s', r') ≠ (s, r)) : w.edit s r f s' r' = w.g s' r' := by
  by_cases e : s' = s
  · subst e; simp [World.edit, update_of_ne fun e : r' = r => n (by rw [e])]
  · simp [World.edit, update_of_ne e]
/-- An edit of the entry of one run that keeps its values. -/
theorem Still.even (h : Still w w') {f : Entry L kem.CT → Entry L kem.CT} (g : w'.g = w.edit s r (Option.map f)) (le : ∀ y, Entry.Le y (f y)) :
    Even C s r w w' ∧ Le w w' := by
  have m := h.le fun s' r' y a => by
    by_cases e : (s', r') = (s, r)
    · cases e; exact ⟨f y, by simp [g, Option.mem_def.1 a], le y⟩
    · exact ⟨y, by rwa [g, edit_ne w _ e], .refl y⟩
  exact ⟨h.even' (fun _ _ n => by rw [g, edit_ne w _ n]) m, m⟩
theorem grown_hashed (l : Trace E L) (x : KeyCall L CT) : (grown l x).hashed = l.hashed := by unfold grown; split <;> rfl
theorem grown_strings (l : Trace E L) (x : KeyCall L CT) : l.strings <:+ (grown l x).strings := by
  unfold grown; split <;> first | exact List.suffix_cons .. | exact List.suffix_rfl
/-- The state on which the store runs differs in the strings, in one mark and in the marks of runs alone. -/
theorem joins_same (b) (w : World E L kem) (x : KeyCall L kem.CT) : let u := joins b w x
    Grows w u ∧ u.v.fallen = w.v.fallen ∧ u.v.ring = w.v.ring ∧ u.v.dest = w.v.dest ∧ u.v.link = w.v.link ∧ u.v.origin = w.v.origin ∧
      u.g = w.g ∧ u.v.log = w.v.log ∧ ∀ e ∈ u.l, e ∈ w.l ∨ ∃ d, e = .joined d := by
  unfold joins; split
  · exact ⟨⟨List.suffix_cons .., fun _ => id, List.suffix_rfl, fun _ => id, fun _ => id, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun e a => (List.mem_cons.1 a).elim (fun a => .inr ⟨_, a⟩) .inl⟩
  · exact ⟨⟨List.suffix_rfl, fun _ a => (grown_hashed ..).symm ▸ a, grown_strings .., fun _ => id, fun _ => id, fun _ => rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inl⟩
theorem joins_soft (b) (w : World E L kem) (x : KeyCall L kem.CT) : Soft C s r w (joins b w x) ∧ Le w (joins b w x) := by
  obtain ⟨a, f, g, d, l, o, y, -⟩ := joins_same b w x
  have m : Le w (joins b w x) :=
    ⟨a, fun _ _ _ => by simp [o, g], fun _ _ _ _ a => ⟨l ▸ a, by rw [g]⟩, fun _ _ z a => ⟨z, y ▸ a, .refl z⟩⟩
  exact ⟨⟨⟨a, f, fun _ _ _ => by simp [y, g, d, l], fun _ _ => by simp [o, g], fun _ => m⟩, by rw [o], by rw [g]⟩, m⟩

/-! ## Facts that stay -/
section
variable {h : Label L kem.CT} {rid view handle : Digest} {me k : Number} {y : Entry L kem.CT} (m : Le w w')
include m
theorem Keeps.mono {o} (a : Keeps w.v s o) : Keeps w'.v s o := a.of_eq (m.keeps s o a).1
theorem held_mono {j o} (a : Keeps w.v s o) : w'.v.label s (.held j) = w.v.label s (.held j) := by
  simp only [Vault.label, (m.keeps s o a).1]
theorem label_mono (a : w.v.label s (slot r me k) = some h) (o : me.val < 128 → ∃ o, Keeps w.v s o) :
    w'.v.label s (slot r me k) = some h := by
  unfold slot at *; split
  · rename_i p; rw [if_pos p] at a; obtain ⟨o, x⟩ := o p.1; rwa [held_mono m x]
  · rename_i p; rw [if_neg p] at a; exact (m.link s r k h a).1
theorem At.mono (a : At w rid me s r y) : ∃ y', At w' rid me s r y' ∧ y.Le y' :=
  let ⟨y', b, p⟩ := m.g s r y a.1; ⟨y', ⟨b, p.rid _ a.2.1, p.o ▸ a.2.2⟩, p⟩
theorem Toward.mono (a : Toward w h rid me k) : Toward w' h rid me k :=
  let ⟨s, r, _, a, l, o⟩ := a; let ⟨y', b, _⟩ := a.mono m; ⟨s, r, y', b, label_mono m l o, fun p => (o p).imp fun _ x => x.mono m⟩
theorem Heard.mono {name} (a : Heard w h rid name view me k) : Heard w' h rid name view me k :=
  let ⟨s, r, _, a, l, o, v, d⟩ := a; let ⟨y', b, p⟩ := a.mono m
  ⟨s, r, y', b, label_mono m l o, fun p => (o p).imp fun _ x => x.mono m, fun e => p.view _ (v e), fun e => p.dealt (d e)⟩
theorem link_mono (a : (w.v.link s r k).isSome) : (w'.v.link s r k).isSome ∧ (w'.v.ring s).made r k = (w.v.ring s).made r k :=
  let ⟨h, e⟩ := Option.isSome_iff_exists.1 a; ⟨by simp [(m.link s r k h e).1], (m.link s r k h e).2⟩
theorem Tied.mono {o} (a : Tied w s r o) : Tied w' s r o := fun k p n => (link_mono m (a k p fun x => n (m.fallen x))).1
theorem Owns.mono {string} (a : Owns w s string) : Owns w' s string := let ⟨o, k, u, x, a, b⟩ := a; ⟨o, k, u, x, a.mono m, m.log b⟩
theorem KeyFits.mono {κ} (a : KeyFits w κ h) : KeyFits w' κ h := by
  cases h with
  | hk s => exact a.trans (m.hk s).symm
  | coin s o => exact ⟨a.1.mono m, (m.keeps s o a.1).2 ▸ a.2⟩
  | pair c o i j => obtain ⟨x, y, n, p, q, k, e⟩ := a; exact ⟨x, y, n, p, q, k.mono m, (m.keeps _ o k).2 ▸ e⟩
  | capsule c x y => exact m.log a
  | link tid lo hi x y => obtain ⟨s, r, j, l, e⟩ := a; exact ⟨s, r, j, (m.link s r j _ l).1, (m.link s r j _ l).2 ▸ e⟩
theorem InFits.mono {b x} (a : InFits C w h b x) : InFits C w' h b x := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _
  · obtain ⟨c, o, e, p⟩ := a; exact ⟨c, o, e, p.mono m.hashed⟩
  · obtain ⟨c, o, e, p⟩ := a; exact ⟨c, o, e, p.mono m.hashed⟩
  · exact m.strings.subset a
  · exact a
  · exact a.imp (·.mono m) (·.mono m)
  · refine ⟨a.1.imp (·.mono m) (·.mono m), fun p => ?_⟩
    obtain ⟨lo, hi, s, r, y, t, l, e⟩ := a.2 p
    obtain ⟨y', t', z⟩ := t.mono m
    exact ⟨lo, hi, s, r, y', t', (m.link _ _ _ _ l).1, z.o ▸ e⟩
  · exact m.strings.subset a
  · exact m.strings.subset a
  · obtain ⟨s, k, e, p⟩ := a; exact ⟨s, k, e, m.l.subset p⟩
  · exact a.imp (·.mono m) (·.mono m)
theorem Fits.mono {e} (a : Fits C w e) : Fits C w' e := by
  rcases e with (_ | _ | _ | _) | _ | _ | _ | _ | ⟨s, _, _, _⟩ | _ | _ | _ | _ | _
  any_goals exact trivial
  · exact ⟨a.1.mono m, a.2.mono m⟩
  · obtain ⟨k, n, lo, hi, p⟩ := a; exact ⟨k, n, lo, hi, p.mono m⟩
  · obtain ⟨e, rid, N, share, o, p, c⟩ := a
    have x := m.keeps s _ (.of_origin o)
    have y : card w' s share N = card w s share N := by simp only [card, x.2]
    exact ⟨e.trans (m.hk s).symm, rid, N, share, x.1 ▸ o, y ▸ m.log p, y ▸ c⟩
  · obtain ⟨y, a, p⟩ := a
    obtain ⟨y', b, z⟩ := m.g _ _ y a
    exact ⟨y', b, by rwa [z.o, z.tid]⟩
theorem Began.mono (a : Began C w s r y) : Began C w' s r y where
  names := a.names.mono m.hashed
  admits := a.admits
  seat := a.seat
  part := a.part
  keeps p := (a.keeps p).imp fun _ x => ⟨x.1.mono m, x.2.mono m.hashed⟩
  drew := m.l.subset a.drew
  own := by
    obtain ⟨h, k, l, u⟩ := a.own
    refine ⟨h, k, ?_, m.log u⟩
    unfold coinOf at *; split
    · rename_i p; rw [if_pos p] at l; obtain ⟨o, x, -⟩ := a.keeps p; rwa [held_mono m x]
    · rename_i p; rw [if_neg p] at l; exact l
  cap k z p := ⟨(a.cap k z p).1, m.log (a.cap k z p).2⟩
  rid d p := (a.rid d p).imp fun _ x => ⟨m.hashed x.1, x.2⟩
  view d p := let ⟨e, x, v⟩ := a.view d p; ⟨e, x, v.mono m.hashed⟩
theorem Linked.mono {y' z got} (a : Linked C w s r k y z got) (l : (w.v.link s r k).isSome) (e : y.Le y') : Linked C w' s r k y' z got := by
  unfold Linked at *
  rw [e.o, e.tid, (link_mono m l).2]
  exact a.imp (fun ⟨κ, a, b, c, d⟩ => ⟨κ, m.log a, m.log b, m.log c, d⟩) (.imp (m.fallen ·) fun ⟨t, a, b⟩ => ⟨t, a.trans m.l, b⟩)
theorem Stored.mono {N} (a : Stored C w s rid handle N) (o : ∃ o, Keeps w.v s o) : Stored C w' s rid handle N := by
  obtain ⟨r, y, t, n, j, hd, p⟩ := a
  obtain ⟨y', t', -⟩ := t.mono m
  obtain ⟨o, o'⟩ := o
  refine ⟨r, y', t', n, m.l.subset j, hd.mono m.hashed, fun j a b c => ?_⟩
  obtain ⟨h, l, u, v, x⟩ := p j a b fun z => c (m.fallen z)
  exact ⟨h, (m.link _ _ _ _ l).1, u.mono m, (m.link _ _ _ _ l).2 ▸ m.log v, (m.keeps s o o').2 ▸ x⟩
end
theorem Heard.toward {h : Label L kem.CT} {rid name view me k} (a : Heard w h rid name view me k) : Toward w h rid k me :=
  let ⟨s, r, y, a, l, o, _⟩ := a; ⟨s, r, y, a, l, o⟩

/-! ## The invariant under changes that leave the stores alone -/
theorem Base.same (b : Base C w) (m : Le w w') (ring : w'.v.ring = w.v.ring) (dest : w'.v.dest = w.v.dest) (link : w'.v.link = w.v.link)
    (origin : w'.v.origin = w.v.origin)
    (g : ∀ s r, ∀ y' ∈ w'.g s r, Began C w' s r y' ∧ ∃ y ∈ w.g s r, y'.nonce = y.nonce ∧ y'.cap = y.cap)
    (new : ∀ e ∈ w'.l, e ∈ w.l ∨ Fits C w' e) : Base C w' where
  top := m.hashed b.top
  marks e a := (new e a).elim (fun a => (b.marks e a).mono m) id
  runs s r y a := (g s r y a).1
  nonces s r s' r' y a y' a' e := let ⟨z, p, n, _⟩ := (g s r y a).2; let ⟨z', p', n', _⟩ := (g s' r' y' a').2
    b.nonces s r s' r' z p z' p' (n.symm.trans (e.trans n'))
  caps s r k s' r' k' y a y' a' c x c' x' := let ⟨z, p, _, n⟩ := (g s r y a).2; let ⟨z', p', _, n'⟩ := (g s' r' y' a').2
    b.caps s r k s' r' k' z p z' p' c (n ▸ x) c' (n' ▸ x')
  sent s r k z a := by
    obtain ⟨y, p, x, c⟩ := b.sent s r k z (ring ▸ a)
    obtain ⟨y', p', e⟩ := m.g s r y p
    exact ⟨y', p', by rw [e.o, e.tid]; exact m.l.subset x, fun d => e.cap k z (c (dest ▸ d))⟩
  dest s r k d a := by
    obtain ⟨y, p, x⟩ := b.dest s r k d (dest ▸ a)
    obtain ⟨y', p', e⟩ := m.g s r y p
    exact ⟨y', p', e.o ▸ x⟩
  link s r k h a := by
    have a' : w.v.link s r k = some h := link ▸ a
    obtain ⟨y, p, z, c, got, n, x⟩ := b.link s r k h a'
    obtain ⟨y', p', e⟩ := m.g s r y p
    exact ⟨y', p', z, e.cap k z c, got, by rwa [e.o, e.tid], x.mono m (by simp [a']) e⟩
  links := by rw [ring, link]; exact b.links
  origin s o a := have a' : w.v.origin s = some o := origin ▸ a; (b.origin s o a').mono m ⟨_, .of_origin a'⟩
  pairs c x y o n p q := ring ▸ b.pairs c x y o n (p.of_eq (by rw [origin])) (q.of_eq (by rw [origin]))
theorem Base.quiet (b : Base C w) (h : Quiet w w') (new : ∀ e ∈ w'.l, e ∈ w.l ∨ Fits C w' e) : Base C w' :=
  b.same h.le h.ring h.dest h.link h.origin (fun s r y a => ⟨(b.runs s r y (h.g ▸ a)).mono h.le, y, h.g ▸ a, rfl, rfl⟩) new
theorem Base.edit (b : Base C w) (h : Still w w') {f : Entry L kem.CT → Entry L kem.CT} (g : w'.g = w.edit s r (Option.map f))
    (le : ∀ y, Entry.Le y (f y) ∧ (f y).cap = y.cap) (began : ∀ y ∈ w.g s r, Began C w' s r (f y)) (new : ∀ e ∈ w'.l, e ∈ w.l ∨ Fits C w' e) :
    Base C w' := by
  have m := (h.even (C := C) g fun y => (le y).1).2
  refine b.same m h.ring h.dest h.link h.origin (fun s' r' y a => ?_) new
  by_cases e : (s', r') = (s, r)
  · cases e
    rw [g, edit_same] at a
    obtain ⟨z, p, rfl⟩ := Option.map_eq_some_iff.1 a
    exact ⟨began z p, z, p, (le z).1.nonce, (le z).2⟩
  · rw [g, edit_ne w _ e] at a
    exact ⟨(b.runs _ _ y a).mono m, y, a, rfl, rfl⟩
theorem Base.joins (a : Base C w) (b) (x : KeyCall L kem.CT) : Base C (joins b w x) := by
  obtain ⟨-, -, g, d, l, o, y, -, new⟩ := joins_same b w x
  have m := (joins_soft (C := C) (s := (0, 0)) (r := 0) b w x).2
  exact a.same m g d l o (fun s r z p => ⟨(a.runs s r z (y ▸ p)).mono m, z, y ▸ p, rfl, rfl⟩)
    fun e p => (new e p).imp_right fun ⟨_, p⟩ => p ▸ trivial

/-! ## One run for each number under a name -/
section
variable {h h' : Label L kem.CT} {rid : Digest} {me me' k : Number} {y y' : Entry L kem.CT} {s' : Seat L} {r' : ℕ} (b : Base C w)
include b
theorem At.runs (a : At w rid me s r y) : ∃ u, Runs C w.tr.hashed rid y.o.q u ∧ u me = some y.nonce :=
  have x := b.runs s r y a.1; let ⟨u, m, e, n⟩ := x.rid rid a.2.1; ⟨u, ⟨_, x.names, m, e⟩, a.2.2 ▸ n⟩
theorem At.request (f : Fine C w) (a : At w rid me s r y) (a' : At w rid me' s' r' y') : y.o.q = y'.o.q ∧ y.tid = y'.tid := by
  have x := b.runs s r y a.1
  have x' := b.runs s' r' y' a'.1
  obtain ⟨u, m, e, -⟩ := x.rid rid a.2.1
  obtain ⟨u', m', e', -⟩ := x'.rid rid a'.2.1
  have z := f.1.1 _ m _ m' (e.symm.trans e')
  simp only [Sum.inr.injEq, RunInput.run.injEq] at z
  exact ⟨x.names.unique f.1 (z.1 ▸ x'.names), z.1⟩
theorem At.unique (f : Fine C w) (a : At w rid me s r y) (a' : At w rid me s' r' y') : s = s' ∧ r = r' ∧ y = y' := by
  obtain ⟨u, p, n⟩ := a.runs b
  obtain ⟨u', p', n'⟩ := a'.runs b
  obtain rfl := (p.unique f.1 p').2
  obtain ⟨rfl, rfl⟩ := b.nonces s r s' r' y a.1 y' a'.1 (Option.some.inj (n.symm.trans n'))
  exact ⟨rfl, rfl, Option.some.inj (a.1.symm.trans a'.1)⟩
theorem Toward.unique (f : Fine C w) (a : Toward w h rid me k) (a' : Toward w h' rid me k) : h = h' := by
  obtain ⟨s, r, y, t, l, -⟩ := a
  obtain ⟨s', r', y', t', l', -⟩ := a'
  obtain ⟨rfl, rfl, -⟩ := t.unique b f t'
  exact Option.some.inj (l.symm.trans l')
/-- The ends of the key that a participant reads toward another one. -/
theorem ends_slot (g : w.g s r = some y) (_p : y.o.q.Old k ∨ y.o.q.New k) (n : k ≠ y.o.me) (a : w.v.label s (slot r y.o.me k) = some h) :
    h.ends = (s, y.o.q.seat k) ∨ h.ends = (y.o.q.seat k, s) := by
  unfold slot at a; split at a
  · rename_i c
    have e : s = (y.o.q.old, y.o.me.party) := by simpa [Request.seat, c.1] using (b.runs s r y g).seat
    have e' : y.o.q.seat k = (y.o.q.old, k.party) := by simp [Request.seat, c.2]
    have d : k.party ≠ y.o.me.party := fun x => n (by rw [← old_party c.2, x, old_party c.1])
    rw [e'] ; subst e
    simp only [Vault.label, if_neg d, Option.some.injEq] at a; subst a
    rcases le_total y.o.me.party k.party with x | x <;> simp [Label.ends, x]
  · obtain ⟨z, g', c, -, got, rfl, -⟩ := b.link s r k h a
    obtain rfl := Option.some.inj (g.symm.trans g')
    unfold named; split <;> simp [Label.ends]
/-- A machine that keeps a share of a later committee is a member, and the size is that of its committee. -/
theorem origin_size {o} (a : w.v.origin s = some o) : o.2.2 = L.n s.1 ∧ s.2.val < L.n s.1 ∧ s.1 ≠ 0 := by
  obtain ⟨r, y, t, n, -⟩ := b.origin s o a
  have x := b.runs s r y t.1
  have lt : ¬ (newNo s.2).val < 128 := not_lt.2 (le_new _)
  have e : s.1 = y.o.q.new := by simpa [Request.seat, t.2.2, lt] using congrArg Prod.fst x.seat
  refine ⟨n, ?_, e ▸ (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) x.admits.2.2))⟩
  rcases t.2.2 ▸ x.part with p | p
  · exact (lt p.1).elim
  · exact e ▸ party_new s.2 ▸ p.2
end
theorem ref_slot {o : Role L} {k : Number} (_me : o.q.Old o.me ∨ o.q.New o.me) (p : o.q.Old k ∨ o.q.New k) (n : k ≠ o.me) :
    o.ref r k = if o.me.val < 128 ∧ k.val < 128 then .held k.party else .made r k := by
  unfold Role.ref Request.Keyed
  split <;> split <;> try rfl
  · rename_i a c; rcases a.2 with x | x
    · exact absurd x.1 (not_le.2 c.2)
    · exact absurd x.2 (not_le.2 c.1)
  · rename_i a c; exact (a ⟨n, p.symm.imp_right fun x => ⟨x, not_lt.1 fun y => c ⟨y, x.1⟩⟩⟩).elim
end Graupel.Reshare.Moves.Sound
