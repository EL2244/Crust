import Refine.Yedoma.Proof.Batch.RoundParts
/-! # The code follows the steps of the rounding -/
namespace Refine.Yedoma.Proof.Batch.Round
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

/-- A run of attempts, and the sides of ties, as the step reads them. -/
abbrev runOf (x : Usize × Usize × alloc.vec.Vec Usize) : ℕ × ℕ × List ℕ := (x.1.val, x.2.1.val, nats x.2.2.val)
abbrev sidesOf (l : List (Usize × alloc.vec.Vec U32)) : List (ℕ × List ℕ) := l.map fun x => (x.1.val, nats x.2.val)
/-- The late numbers and sides of the code read as x. -/
def Noted (n : Slice Deal.Secrets) (s : alloc.vec.Vec (Usize × alloc.vec.Vec U32)) (x : List (List ℕ) × List (ℕ × List ℕ)) : Prop :=
  Deal.secrets n.val = x.1 ∧ sidesOf s.val = x.2

theorem may_pair {σ α : Type} {o : Option α} {s t : σ} {a} (e : may o s = some (a, t)) : o = some a ∧ s = t :=
  ⟨(run_may.1 e).1, (run_may.1 e).2.symm⟩
theorem look_pair {α : Type} {x : Plays α} {s t a} (e : Mind.look x s = some (a, t)) : (∃ u, x s = some (a, u)) ∧ s = t :=
  ⟨(run_look.1 e).1, (run_look.1 e).2.symm⟩

variable (B : Below) {c : batch.Batch} {b : Mind} {r : X.Run} (h : Is c b) {A : Matrix} {a : mldsa.ring.Matrix} (ha : Mldsa.IsMatrix a A)
include h in
theorem parts_of : Deal.IsDealing c.layout.dealing b.d ∧ b.p = .of c.layout.profile ∧ b.layout.slots = slotsOf c.layout.slots.val ∧
    c.me.val = b.me := ⟨h.is.2.1.1, congrArg Layout.profile h.is.2.1.2, congrArg Layout.slots h.is.2.1.2, h.is.2.2.1⟩
include B h ha

theorem forms_spec {l t t'} (first count : Usize) (form : Slice U32) (hs : first.val + count.val ≤ 64)
    (e : ((List.range count.val).foldlM (init := nats form.val) (fun form k =>
      may do subtract (← b.images A (first.val + k) 1 (some ·.y)) (rounded b.p count.val k) form) : Plays _) t = some (l, t')) :
    batch.Batch.forms c a first count form ⦃ r => nats r.val = l ∧ t' = t ⦄ := by
  unfold batch.Batch.forms batch.Batch.forms_loop
  refine range_follows _ _ (fun _ s y u => nats s.val = y ∧ u = t) _ count form rfl e ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' s y u z u' hk nx ⟨rfl, rfl⟩ e
    obtain ⟨e', rfl⟩ := may_pair e
    obtain ⟨x, e1, e2⟩ := Option.bind_eq_some_iff.1 e'
    simp only [batch.Batch.forms_loop.body, nx, bind_tc_ok]
    step with minus_spec B h ha first count k s hs hk e1 e2 as ⟨s', hs'⟩
    exact ⟨_, rfl, hs'⟩
  · rintro it it' s nx hJ
    simp only [batch.Batch.forms_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
theorem difference_spec (i : Usize) (hi : i.val < b.layout.slots.length) (e : (b.layout.slots[i.val].2.rounding.forM fun r => do
      let low ← entry b.layout.slots[i.val].2.lots (b.layout.slots[i.val].2.lots.length - 1)
      let form ← (List.range low.count).foldlM (init := ← Mind.look (b.d.mixed r.lines)) fun form k =>
        may do subtract (← b.images A (low.first + k) 1 (some ·.y)) (rounded b.p low.count k) form
      Pieces.give r.opened form : Plays Unit) c.run = some ((), r)) :
    batch.Batch.difference c a i ⦃ c' => c' = { c with run := r } ⦄ := by
  obtain ⟨hd, hp, hl, -⟩ := (parts_of h)
  have F := (h.formed.2.2 _ (List.getElem_mem hi)).1.lots.2
  have hi' : i.val < c.layout.slots.val.length := by simpa [hl, slotsOf] using hi
  have es : b.layout.slots[i.val].2 = .of c.layout.slots.val[i.val].2 := by simp [hl, slotsOf]
  rw [es] at e F
  unfold batch.Batch.difference
  step as ⟨s, l, hsl⟩
  rw [← hsl] at e F
  dsimp only [Slot.of] at e F
  cases hr : l.rounding with
  | none => rw [hr] at e; cases e; simp
  | some R =>
    rw [hr] at e
    obtain ⟨low, t1, e1, e⟩ := run_bind.1 e
    obtain ⟨mixed, t2, e2, e⟩ := run_bind.1 e
    obtain ⟨form, t3, e3, e⟩ := run_bind.1 e
    obtain ⟨hlow, e1⟩ := run_entry.1 e1
    cases e1
    obtain ⟨⟨t, e2'⟩, rfl⟩ := look_pair e2
    have F := (F _ (List.getElem_mem hlow)).2
    simp only [List.length_map] at hlow
    simp only [List.length_map, List.getElem_map] at e3 F
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift,
      alloc.vec.Vec.deref_mut]
    step as ⟨i2, h2⟩
    step as ⟨low, hlow'⟩
    have el : low = l.sorts.val[l.sorts.val.length - 1] := by simp [hlow', h2]
    rw [← el] at e3 F
    step with (B.plays B.words _ _ hd c.run R.lines c.me (slice [])).2.1 _ e2' as ⟨z, hz⟩
    step with forms_spec B h ha low.first low.count z.val.slice F (by rw [← hz] at e3; exact e3) as ⟨s1, h3, h4⟩
    subst h4
    step with (((B.pieces B.words).2.2.1 c.run R.opened.deref).1 (alloc.vec.Vec.deref ⟨s1⟩)) r (by simpa [h3, Rounding.of] using e) as ⟨r1, h5⟩
    rw [h5]
theorem _root_.Refine.Yedoma.Proof.Batch.differences_follows (e : b.differences A c.run = some ((), r)) :
    batch.Batch.differences c a ⦃ c' => c' = { c with run := r } ⦄ := by
  unfold Mind.differences at e
  rw [forM_as_fold] at e
  have hl := (parts_of h).2.2.1
  unfold batch.Batch.differences batch.Batch.differences_loop
  refine list_follows _ _ _ (fun _ s _ t => s = { c with run := t }) _ 0#usize _ c (by simp [hl, slotsOf]) e rfl ?_ ?_
  · rintro i it it' s _ t _ u - hi nx rfl hi' e
    simp only [batch.Batch.differences_loop.body, nx, bind_tc_ok]
    step with difference_spec B (h.run t) ha i (by simpa using hi') (by simpa using e) as ⟨s', hs'⟩
    rw [hs']
  · rintro it it' s nx hJ
    simp only [batch.Batch.differences_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩

theorem led_word_spec {x} (run : Usize × Usize × alloc.vec.Vec Usize) (w : Usize) (e : b.ledWord A (runOf run) w.val = some x) :
    batch.Batch.led_word c a run w ⦃ p o => nats p.val = x.1 ∧ Deal.secret o = x.2 ⦄ := by
  obtain ⟨hd, hp, -, hm⟩ := (parts_of h)
  obtain ⟨first, count, v⟩ := run
  simp only [Mind.ledWord, Option.bind_eq_bind, ite_bind, Option.bind_eq_some_iff, given_eq, nats, List.length_map, List.getElem?_map,
    Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨hs, -⟩, points, e1, _, ⟨k, ek, rfl⟩, E, eE, own, e2, last, e3, e⟩ := e
  cases e
  obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 ek
  obtain ⟨hE, rfl⟩ := List.getElem?_eq_some_iff.1 eE
  simp only [batch.Batch.led_word, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift,
    alloc.vec.Vec.deref_mut]
  step as ⟨f, hf⟩
  have hf : f.val = v.val.length - 1 := by simpa using hf
  rw [← hf] at e1 e3
  refine spec_bind (Pₘ := fun p : alloc.vec.Vec U32 => nats p.val = points) ?_ fun p h1 => ?_
  · split
    · next hw => exact led_points_spec h ha first count w hs (by rwa [if_pos (by scalar_tac)] at e1)
    · next hw => rw [if_neg (by scalar_tac)] at e1; cases e1; simp [nats]
  step as ⟨i3, h3⟩
  subst h3
  step with (((B.lanes B.words).2.2.2.2.2 _ _ hd).2 _ c.me hE (by have := h.small.1; omega)) as ⟨k, hk⟩
  rw [hm, getElem!_pos b.d.entries _ hE] at hk
  refine spec_bind (Pₘ := fun o => Deal.secret o = own) ?_ fun o h2 => ?_
  · split
    · next hk' => exact led_values_spec h ha first count hs (by rwa [if_pos (hk.1 hk')] at e2)
    · next hk' => rw [if_neg (hk' ∘ hk.2)] at e2; cases e2; simp [nats, Deal.secret]
  split
  · next hw =>
    rw [if_pos (by scalar_tac), hp, ← h2] at e3
    step with (((B.profiles B.words).2.2 c.layout.profile).2.2.2 (hp ▸ h.formed.1)).1 as ⟨code, hc, hk⟩
    step with last_words_spec code o.val.slice hc hk B.codes e3 as ⟨s1, h4⟩
    exact ⟨h1, h4⟩
  · next hw =>
    rw [if_neg (by scalar_tac)] at e3
    cases e3
    exact (spec_ok _).2 ⟨h1, h2⟩
theorem led_spec {x y t t'} (run : Usize × Usize × alloc.vec.Vec Usize) (n s) (hn : Noted n s x)
    (e : ((runOf run).2.2.zipIdx.foldlM (init := x) (fun x (e, w) => do
      let (points, own) ← may (b.ledWord A (runOf run) w)
      need (e < x.1.length ∧ x.2.length < lanes)
      pure (x.1.set e own, x.2 ++ [(e, points)])) : Plays _) t = some (y, t')) :
    batch.Batch.led c a run n s ⦃ n' s' => Noted n' s' y ∧ t' = t ⦄ := by
  obtain ⟨first, count, v⟩ := run
  unfold batch.Batch.led batch.Batch.led_loop
  refine list_follows _ _ _ (fun _ z x u => Noted z.1 z.2 x ∧ u = t) _ 0#usize _ (n, s) (by simp [nats]) e ⟨hn, rfl⟩ ?_ ?_
  · rintro w it it' ⟨n, s⟩ ⟨x1, x2⟩ u z u' - hw nx ⟨⟨rfl, rfl⟩, rfl⟩ hw' e
    simp only [nats, List.getElem_zipIdx, List.getElem_map] at e
    obtain ⟨⟨points, own⟩, t1, e1, e⟩ := run_bind.1 e
    obtain ⟨_, t2, e2, e⟩ := run_bind.1 e
    obtain ⟨e1', rfl⟩ := may_pair e1
    obtain ⟨⟨g1, g2⟩, e2'⟩ := run_need.1 e2
    cases e2'; cases e
    have := lanes_le
    simp only [Deal.secrets, List.length_map] at g1 g2
    simp only [batch.Batch.led_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step with led_word_spec B h ha (first, count, v) w (by simpa using e1') as ⟨p, o, h1, h2⟩
    have hw : w.val < v.val.length := by simpa using hw
    have g1 : (v.val[w.val]).val < n.val.length := by simpa using g1
    step as ⟨i2, h3⟩
    subst h3
    step as ⟨z, back, hz, hb⟩
    subst hz hb
    step as ⟨s1, h4⟩
    step as ⟨i3, h5⟩
    step as ⟨s2, h6⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [h4, Deal.secrets, List.map_set, h2]
    · simp [h6, h5, h1]
  · rintro it it' ⟨n, s⟩ nx hJ
    simp only [batch.Batch.led_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
theorem all_led_spec {x y t t'} (R : layout.Rounding) (n s) (hn : Noted n s x)
    (e : ((Rounding.of R).runs.foldlM (init := x) (fun x run => run.2.2.zipIdx.foldlM (init := x) fun x (e, w) => do
      let (points, own) ← may (b.ledWord A run w)
      need (e < x.1.length ∧ x.2.length < lanes)
      pure (x.1.set e own, x.2 ++ [(e, points)])) : Plays _) t = some (y, t')) :
    batch.Batch.all_led c a R n s ⦃ n' s' => Noted n' s' y ∧ t' = t ⦄ := by
  unfold batch.Batch.all_led batch.Batch.all_led_loop
  refine list_follows _ _ _ (fun _ z x u => Noted z.1 z.2 x ∧ u = t) _ 0#usize _ (n, s) (by simp [Rounding.of]) e ⟨hn, rfl⟩ ?_ ?_
  · rintro k it it' ⟨n, s⟩ x u z u' - hk nx ⟨hn, rfl⟩ hk' e
    simp only [batch.Batch.all_led_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    have hk : k.val < R.runs.val.length := by simpa using hk
    step as ⟨run, h1⟩
    step with led_spec B h ha run n s hn (by subst h1; simpa [Rounding.of] using e) as ⟨n', s', h2, h3⟩
    exact ⟨_, rfl, h2, h3⟩
  · rintro it it' ⟨n, s⟩ nx hJ
    simp only [batch.Batch.all_led_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
theorem late_in_spec {x y} (i : Usize) (n s) (hn : Noted n s x) (hi : i.val < b.layout.slots.length)
    (e : (b.layout.slots[i.val].2.rounding.elim (pure x) fun r => do
      let (numbers, sides) ← r.runs.foldlM (init := x) fun x run => run.2.2.zipIdx.foldlM (init := x) fun x (e, w) => do
        let (points, own) ← may (b.ledWord A run w)
        need (e < x.1.length ∧ x.2.length < lanes)
        pure (x.1.set e own, x.2 ++ [(e, points)])
      let shift ← may ((Pieces.opened (← shown) r.opened).bind (less · b.p.codeOf.roundingConstant))
      if shift = [] then pure (numbers, sides) else do
        need (r.lines.count < lanes)
        pure (← b.d.absorb b.me r.lines (shift.take r.lines.count ++ .replicate (r.lines.count - shift.length) 0) numbers, sides) :
          Plays _) c.run = some (y, r)) :
    batch.Batch.late_in c a i n s ⦃ c' n' s' => c' = { c with run := r } ∧ Noted n' s' y ⦄ := by
  obtain ⟨hd, hp, hl, hm⟩ := (parts_of h)
  have hi' : i.val < c.layout.slots.val.length := by simpa [hl, slotsOf] using hi
  have es : b.layout.slots[i.val].2 = .of c.layout.slots.val[i.val].2 := by simp [hl, slotsOf]
  rw [es] at e
  unfold batch.Batch.late_in
  step as ⟨k, l, hsl⟩
  rw [← hsl] at e
  dsimp only [Slot.of] at e
  cases hr : l.rounding with
  | none => rw [hr] at e; cases e; simpa using hn
  | some R =>
    rw [hr] at e
    obtain ⟨⟨numbers, sides⟩, t1, e1, e'⟩ := run_bind.1 e
    obtain ⟨y', t2, e2, e''⟩ := run_bind.1 e'
    obtain ⟨shift, t3, e3, e4⟩ := run_bind.1 e''
    clear e e' e''
    simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with all_led_spec B h ha R n s hn e1 as ⟨n1, s1, h1, h2⟩
    obtain ⟨h1, h1'⟩ := h1
    subst h2
    cases e2
    obtain ⟨e3', rfl⟩ := may_pair e3
    obtain ⟨v, ev, el⟩ := Option.bind_eq_some_iff.1 e3'
    step with ((B.pieces B.words).2.2.1 c.run R.opened.deref).2 v (by simpa [Rounding.of] using ev) as ⟨o, ho, _, _⟩
    step with (((B.profiles B.words).2.2 c.layout.profile).2.2.2 (hp ▸ h.formed.1)).1 as ⟨code, hc, hk⟩
    step with (B.codes.2.2 _ _ hc hk).2.2.2.2.2.1 as ⟨k, hk'⟩
    step with less_spec o.slice k (by rw [hk', ← hp, ← el, ← ho]; rfl) as ⟨s3, h3⟩
    step as ⟨z, hz⟩
    have hz : z = true ↔ shift = [] := by simp [hz, ← h3, nats]
    split
    · next g =>
      rw [if_pos (hz.1 g)] at e4
      cases e4
      exact (spec_ok _).2 ⟨rfl, h1, h1'⟩
    · next g =>
      rw [if_neg (g ∘ hz.2)] at e4
      obtain ⟨_, t4, e5, e6⟩ := run_bind.1 e4
      obtain ⟨g5, e5'⟩ := run_need.1 e5
      cases e5'
      obtain ⟨all, t5, e7, e8⟩ := run_bind.1 e6
      cases e8
      step with ((B.lanes B.words).1 R.lines).1 (le_trans g5.le lanes_le) as ⟨i2, h4⟩
      step as ⟨s4, h5⟩
      have h5 : nats s4.deref.val = shift.take i2.val ++ .replicate (i2.val - shift.length) 0 := by
        simp [h5, ← h3, nats, List.resize, List.map_take]
      step with (B.plays B.words _ _ hd c.run R.lines c.me n1).2.2.2 s4.deref all r (by rw [h5, h4, hm, h1]; exact e7) as ⟨r1, n2, h6, h7⟩
      exact ⟨by rw [h6], h7, h1'⟩
omit ha B in
theorem sides_spec (s : alloc.vec.Vec (Usize × alloc.vec.Vec U32))
    (e : ((sidesOf s.val).reverse.forM fun (e, points) => do (← entry b.d.entries e).side.forM (giveResidues · points) : Plays Unit) c.run =
      some ((), r)) : batch.Batch.late_loop1 s c ⦃ c' => c' = { c with run := r } ⦄ := by
  have hd := (parts_of h).1.2.2.2
  unfold batch.Batch.late_loop1
  refine loop.spec_decr_nat (fun x => x.1.val.length) (fun x => ∃ t, x.2 = { c with run := t } ∧ ((sidesOf x.1.val).reverse.forM
    fun (e, points) => do (← entry b.d.entries e).side.forM (giveResidues · points) : Plays Unit) t = some ((), r)) _ _ _ ?_ ⟨c.run, rfl, e⟩
  rintro ⟨s, _⟩ ⟨t, rfl, e⟩
  simp only [batch.Batch.late_loop1.body]
  step as ⟨o, s', ho, hs⟩
  rcases List.eq_nil_or_concat s.val with g | ⟨l, ⟨k, points⟩, g⟩
  · simp only [g, List.getLast?_nil] at ho
    simp only [g, sidesOf, List.map_nil, List.reverse_nil] at e
    cases e
    simp [ho]
  · simp only [g, List.concat_eq_append, List.getLast?_concat, List.dropLast_concat] at ho hs
    simp only [g, List.concat_eq_append, sidesOf, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append] at e
    obtain ⟨_, u, e1, e2⟩ := run_bind.1 e
    obtain ⟨E, u', e3, e4⟩ := run_bind.1 e1
    obtain ⟨hk, e5⟩ := run_entry.1 e3
    cases e5
    have hk' : k.val < c.layout.dealing.entries.val.length := by rw [hd] at hk; simpa using hk
    have eE : b.d.entries[k.val].side = c.layout.dealing.entries.val[k.val].side := by
      have : b.d.entries = c.layout.dealing.entries.val.map .of := congrArg Deal.Dealing.entries hd
      simp [this, Deal.Entry.of]
    rw [eE] at e4
    simp only [ho]
    step as ⟨E, hE⟩
    rw [← hE] at e4
    cases hside : E.side with
    | none =>
      rw [hside] at e4
      cases e4
      simp only [spec_ok]
      exact ⟨⟨_, rfl, by rw [hs]; exact e2⟩, by simp [hs, g]⟩
    | some w =>
      rw [hside] at e4
      obtain ⟨-, e6⟩ := run_changes.1 (show giveResidues w (nats points.val) t = _ from e4)
      simp only [words_of_nats, vec_of_val] at e6
      simp only [yedoma.seed_engine.run.Run.give_residues, e6, bind_tc_ok, spec_ok]
      exact ⟨⟨_, rfl, by rw [hs]; exact e2⟩, by simp [hs, g]⟩
theorem _root_.Refine.Yedoma.Proof.Batch.late_follows (e : b.late A c.run = some ((), r)) :
    batch.Batch.late c a ⦃ c' => c' = { c with run := r } ⦄ := by
  obtain ⟨hd, hp, hl, hm⟩ := (parts_of h)
  obtain ⟨⟨numbers, sides⟩, t1, e1, e'⟩ := run_bind.1 e
  obtain ⟨_, t2, e2, e3⟩ := run_bind.1 e'
  unfold batch.Batch.late batch.Batch.late_loop0
  step with ((B.lanes B.words).2.2.2.2.2 _ _ hd).1 as ⟨n0, h0⟩
  refine spec_bind (list_follows _ _ _
    (fun _ (z : batch.Batch × alloc.vec.Vec Deal.Secrets × _) x t => z.1 = { c with run := t } ∧ Noted z.2.1.slice z.2.2 x)
    (fun z => z.1 = { c with run := t1 } ∧ Noted z.2.1.slice z.2.2 (numbers, sides)) 0#usize _ (c, n0, _) (by simp [hl, slotsOf]) e1
    ⟨rfl, h0, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, n, s⟩ x t y u - hi nx ⟨rfl, hn⟩ hi' e
    simp only [batch.Batch.late_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    step with late_in_spec B (h.run t) ha i n.slice s hn (by simpa using hi') (by simpa using e) as ⟨c', n', s', h1, h2⟩
    exact ⟨_, rfl, h1, h2⟩
  · rintro it it' ⟨c', n, s⟩ nx hJ
    simp only [batch.Batch.late_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  rintro ⟨_, n, s⟩ ⟨rfl, h1, h2⟩
  dsimp only at h1 h2 ⊢
  step with sides_spec (h.run t1) s (by rw [h2]; exact e2) as ⟨c2, h3⟩
  subst h3
  step with (B.plays B.words _ _ hd t2 ⟨true, 0#usize, 0#usize, .new _, .new _⟩ c.me n.deref).2.2.1 true r
    (by rw [hm]; rw [← h1] at e3; rw [show n.deref.val = n.slice.val by simp; rfl]; exact e3) as ⟨r1, h4⟩
  rw [h4]

end Refine.Yedoma.Proof.Batch.Round
