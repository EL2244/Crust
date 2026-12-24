import Refine.MoulinHelped.Proof.Tags.Link
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # tags.rs: the tag test as the model's tagTest

The test sends four lists among the parties that store the share. The entries of each list open at 0, or the test aborts.
The last list must open to zero. These lemmas give each message and each opening, and key generation and resharing place
them in their rounds. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped
open Refine.Helped.Ext (ExtIs)
variable {G : Setup}

variable {l : Link G} {t : MoulinHelped.Task G} {ch : channel.Channel} {tt : tags.TagTest} {n : ℕ} {x test s : Vals} {more : Check.Kp × Kq → Vals} {i : ℕ}
  {z : List Vals} {party : Prop}
/-- Openings read no hash, so any hash functions serve. -/
local instance : moulin_majority.Ext := @moulin_majority.Ext.mk ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ _ => fail .panic)
  (fun _ => fail .panic) fun _ _ => fail .panic

theorem testers_toFinset (t : MoulinHelped.Task G) : (testersOf t).toFinset = t.testers := by
  unfold testersOf Task.testers; split <;> exact sort_toFinset _ _
theorem testers_facts (h : Sound t) : (testersOf t).Nodup ∧ testersOf t ⊆ partyList t ∧ t.degree true + 1 ≤ (testersOf t).length ∧
    ∃ ρ, ∀ j ∈ testersOf t, j ∈ G.members ρ := by
  unfold testersOf
  split
  · refine ⟨sort_nodup _ _, fun j h => List.mem_append_left _ h, ?_, t.committee, fun j hj => h.task.1 (mem_olds.1 hj)⟩
    have := h.olds_pos.1
    rcases t with _ | _ | ⟨S, key, ρ⟩ <;> first | exact this | exact absurd ‹_› h.task.2.2.2.2.2.ne_empty
  · rcases t with _ | _ | ⟨S, key, ρ⟩ <;> try exact absurd rfl ‹_›
    refine ⟨sort_nodup _ _, fun j h => List.mem_append_right _ h, ?_, ρ, fun j hj => mem_news.1 hj⟩
    have := ((h.setup.2 ρ).2.2.resolve_left ‹_›).2.1
    rw [Task.receiverList, length_sort]
    exact (Nat.succ_le_succ (by show G.f ρ ≤ 2 * G.f ρ; omega)).trans ((le_max_right _ _).trans this)
theorem new_zero {g : group.Group} (hg : GroupIs g t) : g.new = 0#usize ↔ t.receivers = ∅ := by
  rw [← card_eq_zero, ← hg.new]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
theorem testers_spec (hg : GroupIs ch.group t) : tags.testers ch ⦃ r => nats r.1.val = placesOf t (testersOf t) ∧ r.2.val = t.degree true ⦄ := by
  unfold tags.testers testersOf
  have f := hg.f; have g := hg.newF
  by_cases c : t.receivers = ∅
  · rw [if_pos ((new_zero hg).2 c), if_pos c]
    refine spec_bind hg.olds_spec fun v hv => (spec_ok _).2 ⟨hv, ?_⟩
    rcases t with _ | _ | ⟨S, key, ρ⟩ <;> first | exact f | exact absurd c hg.sound.task.2.2.2.2.2.ne_empty
  · rw [if_neg (mt (new_zero hg).1 c), if_neg c]
    refine spec_bind hg.news_spec fun v hv => (spec_ok _).2 ⟨hv, ?_⟩
    rcases t with _ | _ | ⟨S, key, ρ⟩ <;> first | exact g | exact absurd rfl c
theorem count_le (t : MoulinHelped.Task G) (i : ℕ) : 1 ≤ countOf t i ∧ countOf t i ≤ 3 ∧ (i = 2 → 2 ≤ countOf t i) ∧ (i ≠ 2 → countOf t i = 1) := by
  unfold countOf; split_ifs <;> omega
theorem formOf_succ (c : ℕ) : formOf (c + 1) = formOf c ++ [(false, 8), (true, 16)] := by simp [formOf, List.replicate_succ']
theorem pack_formOf (c : ℕ) (v : Vals) : MoulinHelped.pack (formOf (c + 1)) v =
    MoulinHelped.pack (formOf c) v ++ MoulinHelped.pack [(false, 8)] (skip (8 * c, 16 * c) v) ++ MoulinHelped.pack [(true, 16)] (skip (8 * c, 16 * c) v) := by
  induction c generalizing v with
  | zero => simp [formOf, MoulinHelped.pack, skip, span]
  | succ c ih =>
    have e (c) : formOf (c + 1) = (false, 8) :: (true, 16) :: formOf c := by simp [formOf, List.replicate_succ]
    rw [e, MoulinHelped.pack, MoulinHelped.pack, ih, e c, MoulinHelped.pack, MoulinHelped.pack]
    simp [MoulinHelped.pack, skip, span, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
theorem form_spec (c : I32) {k : ℕ} (hc : c.val = k) (hk : k ≤ 3) :
    tags.TagTest.list_loop ⟨0#i32, c⟩ (alloc.vec.Vec.new _) ⦃ f => List.Forall₂ FormIs f.val (formOf k) ⦄ := by
  unfold tags.TagTest.list_loop
  refine loop.spec_decr_nat (fun s => (c.val - s.1.start.val).toNat) (fun s => s.1.end = c ∧ ∃ p : ℕ, s.1.start.val = (p : ℤ) ∧ p ≤ k ∧
    List.Forall₂ FormIs s.2.val (formOf p)) _ _ _ ?_ ⟨rfl, 0, rfl, by omega, .nil⟩
  rintro ⟨it, f⟩ ⟨h1, p, h2, h3, h4⟩
  dsimp only at h1 h2 h4 ⊢
  unfold tags.TagTest.list_loop.body
  refine spec_bind (Ext.next_i32 it) ?_
  rintro ⟨o, it'⟩ ⟨e1, e2⟩
  dsimp only at e1 e2 ⊢
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    have lf : f.val.length ≤ 6 := by rw [h4.length_eq]; simp [formOf]; omega
    simp only [Std.lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    refine spec_bind (extend_spec' _ vector_clone f _ (by simp; scalar_tac)) fun f' ef => (spec_ok _).2 ⟨e2, ⟨p + 1, by dsimp only; omega, by omega, ?_⟩, by dsimp only; omega⟩
    rw [ef, formOf_succ]
    exact List.rel_append h4 (by simpa [Array.make, suite.D, suite.DQ] using And.intro hv hw)
  · subst e1
    exact (spec_ok _).2 (by rwa [show k = p by omega])
theorem more_bytes (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice moulin_helped.U8.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => (show alloc.vec.Vec U8 from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_bind (extend_spec' _ (fun _ => rfl) v s h) fun _ e => (spec_ok _).2 e
theorem entry_loop_spec (hw : Usize.max = 2 ^ 64 - 1) {u : alloc.vec.Vec field.Fp} {v : alloc.vec.Vec field.Fq} {c : Usize} {y : Vals} (hc : c.val ≤ 3)
    (hu : HoldsP u.val (8 * c.val) y) (hv : HoldsQ v.val (16 * c.val) y) : tags.TagTest.entry_loop ⟨0#usize, c⟩ u v (alloc.vec.Vec.new U8) ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack (formOf c.val) y ⦄ := by
  have hu := holds_p.2 hu; have hv := holds_q.2 hv; have lu := hu.1; have lv := hv.1
  have d : suite.D.val = 8 := by unfold suite.D; rfl
  have dq : suite.DQ.val = 16 := by unfold suite.DQ; rfl
  unfold tags.TagTest.entry_loop
  refine index_loop _ (fun p (o : alloc.vec.Vec U8) => bytes o.val = MoulinHelped.pack (formOf p) y ∧ o.val.length = 90 * p) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro p it it' o hp e ⟨J, lo⟩
    simp only [tags.TagTest.entry_loop.body, e, bind_tc_ok, secret_deref]
    step as ⟨a1, f1⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    step as ⟨s1, g1, _⟩
    rw [d] at f1 f3
    have h1 : HoldsP s1.val 8 (skip (8 * p.val, 16 * p.val) y) := holds_p.1 (by
      rw [g1, List.slice, f1, show a3.val - 8 * p.val = 8 by omega]; exact (hu.drop _ (by omega)).take _ (by omega))
    refine spec_bind (entry_spec (b := false) side_p (holdsIn_p.2 h1) (by rw [hw]; norm_num)) fun b1 k1 => ?_
    have l1 : (show alloc.vec.Vec U8 from b1).val.length = 44 := by rw [← bytes_length, k1, Byte.pack_length]; rfl
    refine spec_bind (more_bytes o _ (by rw [deref_val', l1]; omega)) fun o1 m1 => ?_
    step as ⟨b1', f4⟩
    step as ⟨b2, f5⟩
    step as ⟨b3, f6⟩
    step as ⟨s2, g2, _⟩
    rw [dq] at f4 f6
    have h2 : HoldsQ s2.val 16 (skip (8 * p.val, 16 * p.val) y) := holds_q.1 (by
      rw [g2, List.slice, f4, show b3.val - 16 * p.val = 16 by omega]; exact (hv.drop _ (by omega)).take _ (by omega))
    refine spec_bind (entry_spec (b := true) side_q (holdsIn_q.2 h2) (by rw [hw]; norm_num)) fun c1 k2 => ?_
    have l2 : (show alloc.vec.Vec U8 from c1).val.length = 46 := by rw [← bytes_length, k2, Byte.pack_length]; rfl
    rw [deref_val'] at m1
    refine spec_bind (more_bytes o1 _ (by rw [deref_val', l2, m1, List.length_append, l1]; omega)) fun o2 m2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [m2, m1, deref_val', bytes_append, bytes_append, J, k1, k2, pack_formOf]
    · rw [m2, m1, deref_val', List.length_append, List.length_append, l1, l2]; omega
  · rintro it it' o e ⟨J, -⟩
    simp only [tags.TagTest.entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩
/-- List i + 1, on the values p and q that list i opened. -/
theorem list_spec (hg : GroupIs ch.group l.task) (hk : l.picks = []) {z' : List Vals} (h : TagIs l.task party tt n x test s more i z) (hi : i ≤ 3)
    (hp : ch.is_party ⦃ b => b = decide party ⦄) {p : Slice field.Fp} {q : Slice field.Fq} (hz : z'.length = i) (h0 : 2 ≤ i → z'.getD 0 0 = z.getD 0 0)
    (ho : 1 ≤ i → HoldsP p.val (8 * countOf l.task i) (z'.getD (i - 1) 0) ∧ HoldsQ q.val (16 * countOf l.task i) (z'.getD (i - 1) 0)) :
    tt.list ch p q ⦃ r => Sends l (i + 1) party (entryOf n x test s more (i + 1) z') r.1 ∧
      TagIs l.task party r.2 n x test s more (i + 1) z' ∧ r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held ⦄ := by
  have hw := hg.sound.max; have st := h.step; have T := testers_facts hg.sound; have cn := count_le l.task i; have cn' := count_le l.task (i + 1)
  unfold tags.TagTest.list
  step as ⟨j, ej⟩
  have ej : j.val = i + 1 := by omega
  refine spec_bind (testers_spec hg) ?_
  rintro ⟨pl, dg⟩ ⟨hpl, -⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = text (nameOf (i + 1))) ?_ fun nm hnm => ?_
  · rw [ej]
    simp only [Std.lift, bind_tc_ok]
    interval_cases i <;> exact spec_mono (to_vec_any _ (fun _ => rfl) _) fun v e => by rw [e]; simp [Array.make]; decide
  refine spec_bind (Pₘ := fun c : I32 => c.val = countOf l.task 2) ?_ fun c2 h2 => spec_bind (Pₘ := fun c : I32 => c.val = countOf l.task (i + 1)) ?_ fun c hc => ?_
  · by_cases c : l.task.receivers = ∅
    · rw [if_pos ((new_zero hg).2 c)]; simp [countOf, c]
    · rw [if_neg (mt (new_zero hg).1 c)]; simp [countOf, c]
  · split
    · exact (spec_ok _).2 (by rw [h2, show i + 1 = 2 by scalar_tac])
    · exact (spec_ok _).2 (by rw [cn'.2.2.2 (by scalar_tac)]; rfl)
  refine spec_bind (form_spec c hc cn'.2.1) fun f hf => spec_bind hp fun b hb => ?_
  refine spec_bind (Pₘ := fun r : tags.TagTest × alloc.vec.Vec U8 => (party → bytes r.2.val = MoulinHelped.pack (formOf (countOf l.task (i + 1))) (entryOf n x test s more (i + 1) z')) ∧
    TagIs l.task party r.1 n x test s more (i + 1) z' ∧ r.1.p.held = tt.p.held ∧ r.1.q.held = tt.q.held) ?_ ?_
  · split
    · have pa : party := by simp_all
      obtain ⟨dl, ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d, sz⟩, dd⟩ := h.brings pa
      refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 × tags.TagTest => (party → bytes r.1.val = MoulinHelped.pack (formOf (countOf l.task (i + 1))) (entryOf n x test s more (i + 1) z')) ∧
        TagIs l.task party r.2 n x test s more (i + 1) z' ∧ r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held) ?_ fun ⟨_, _⟩ e => (spec_ok _).2 e
      unfold tags.TagTest.entry
      refine spec_bind (points_p (t := l.task) (more := more) (z := z') (no := 8 * countOf l.task i) hw a1 b1 c1 sz ?_ ej (by omega)
        (fun c => ⟨(ho (by omega)).1, by omega, by omega⟩) fun c => h0 (by omega) ▸ (h.coin pa (by omega)).1) ?_
      · intro e2
        rw [dd (by omega)] at d
        unfold Dealt at d; split at d
        · rw [if_pos ‹_›]; exact d.1
        · rw [if_neg ‹_›]; obtain ⟨m, y, e, g⟩ := d; exact ⟨m, y, e.1, g⟩
      rintro ⟨u, sp⟩ ⟨hu, cp, dp, rfl, ep, kp⟩
      refine spec_bind (points_q (t := l.task) (more := more) (z := z') (no := 16 * countOf l.task i) hw a2 b2 c2 sz ?_ ej (by omega)
        (fun c => ⟨(ho (by omega)).2, by omega, by omega⟩) fun c => h0 (by omega) ▸ (h.coin pa (by omega)).2) ?_
      · intro e2
        rw [dd (by omega)] at d
        unfold Dealt at d; split at d
        · rw [if_pos ‹_›]; exact d.2
        · rw [if_neg ‹_›]; obtain ⟨m, y, e, g⟩ := d; exact ⟨m, y, e.2, g⟩
      rintro ⟨v, sq⟩ ⟨hv, cq, dq', rfl, eq', kq⟩
      have lu := (holds_p.2 hu).1
      have d8 : suite.D.val = 8 := by unfold suite.D; rfl
      simp only [empty_eq, secret_deref, bind_tc_ok]
      step as ⟨k, ek⟩
      have ek : k.val = countOf l.task (i + 1) := by scalar_tac
      refine spec_bind (entry_loop_spec hw (by omega) (ek ▸ hu) (ek ▸ hv)) fun o eo => (spec_ok _).2
        ⟨fun _ => ek ▸ eo, ⟨fun _ => ⟨dl, ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d, sz⟩, fun c => (dd (by omega)).trans (Prod.ext (ep c).symm (eq' c).symm)⟩, ej, by omega, fun _ c => ⟨kp c, kq c⟩⟩, rfl, rfl⟩
    · have pa : ¬ party := by simp_all
      simp only [empty_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨fun c => absurd c pa, ⟨fun c => absurd c pa, ej, by omega, fun c => absurd c pa⟩, rfl, rfl⟩
  rintro ⟨tt', e⟩ ⟨he, ht⟩
  exact spec_bind (new_echo hg (w := nameOf (i + 1)) (by rw [hk, deref_val', hnm, List.append_nil]) (by rwa [deref_val']) T.2.1 T.1 (by rwa [deref_val'])
    (by rwa [deref_val'])) fun c hc => spec_bind (single_spec c e) fun m ⟨m1, m2⟩ => (spec_ok _).2 ⟨⟨c, e, m1, m2, hc, he⟩, ht⟩
/-- The elements of one field in a list of c elements with d values each. -/
theorem opened_spec {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] (L : Laws I (modulus h)) (hg : GroupIs ch.group t)
    {d : wire.Landed} {w : Party G → Vals} {c k : ℕ} (hk : k = if h then 16 else 8) (hc3 : c ≤ 3) (first : Usize) (hf : first.val ≤ 1)
    (hr : ∀ e < c, ∀ v : Usize, v.val = 2 * e + first.val → RowsAre L d 0#usize v t (testersOf t) k fun j => skip (8 * e, 16 * e) (w j))
    (hc : ∃ f ∈ d.fields.val[0]?, ∃ v ∈ f.entry.val[0]?, v.val.length = 2 * c) :
    tags.opened I ch d first ⦃ Opened L t.testers (t.degree true) (k * c) w (k * c) (· 0) ⦄ := by
  obtain ⟨f, hf1, v, hv1, lv⟩ := hc
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hf1
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hv1
  obtain ⟨nd, sub, deg, ρ, on⟩ := testers_facts hg.sound
  have hw := hg.sound.max
  have k16 : k ≤ 16 := by rw [hk]; split <;> omega
  have sk (e j) (y : Vals) : half h (skip (8 * e, 16 * e) y j) = half h (y (k * e + j)) := by rw [half_skip, hk]; cases h <;> rfl
  unfold tags.opened
  refine spec_bind (testers_spec hg) ?_
  rintro ⟨pl, dg⟩ ⟨hpl, hdg⟩
  dsimp only at hpl hdg
  step as ⟨f, ef⟩
  subst ef
  step as ⟨v, ev⟩
  step as ⟨c', ec⟩
  have ec : c'.val = c := by subst ev; scalar_tac
  unfold tags.opened_loop
  refine spec_bind (index_loop _ (fun p (r : alloc.vec.Vec F × Bool) => r.1.val.length ≤ k * p ∧ if r.2 then ¬ FitsIn h t.testers (t.degree true) (k * c) w else
    FitsIn h t.testers (t.degree true) (k * p) w ∧ ∀ u, OnCurve h t.testers (t.degree true) (k * p) w u → Holds L r.1.val (k * p) fun j => half h (u 0 j))
    (fun r => if r.2 then ¬ FitsIn h t.testers (t.degree true) (k * c) w else FitsIn h t.testers (t.degree true) (k * c) w ∧
      ∀ u, OnCurve h t.testers (t.degree true) (k * c) w u → Holds L r.1.val (k * c) fun j => half h (u 0 j)) _ _ _ (by simp)
    ⟨by simp, by simpa using ⟨⟨0, fun _ _ _ a => absurd a (by simp)⟩, fun _ _ => holds_nil _⟩⟩ ?_ ?_) ?_
  · rintro p it it' ⟨all, bad⟩ hp e ⟨la, J⟩
    dsimp only at la J
    have m1 : k * (p.val + 1) ≤ k * c := Nat.mul_le_mul_left _ (by omega)
    have m2 : k * c ≤ 16 * 3 := Nat.mul_le_mul k16 hc3
    simp only [tags.opened_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (at_zero_spec hg.sound.wide hg (hr p.val (by omega) i2 (by omega)) nd sub on _ (by rwa [deref_val']) dg (by omega) (by omega)) fun r o => ?_
    rw [testers_toFinset, hdg] at o
    have part {u n} (a : OnCurve h t.testers (t.degree true) n w u) (hn : k * p.val + k ≤ n) :
        OnCurve h t.testers (t.degree true) k (fun j => skip (8 * p.val, 16 * p.val) (w j)) fun e => skip (8 * p.val, 16 * p.val) (u e) :=
      fun j hj y hy => by rw [curve_skip, sk, sk]; exact a j hj _ (by omega)
    rw [Nat.mul_succ] at m1
    cases r with
    | Err a => exact (spec_ok _).2 ⟨_, rfl, la.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)), fun ⟨u, hu⟩ => o.2 ⟨_, part hu m1⟩⟩
    | Ok y =>
      obtain ⟨⟨u', hu'⟩, o⟩ := o
      have ly := (o u' hu').length
      refine spec_bind (extend_spec' _ L.clone all _ (by rw [deref_val']; omega)) fun all' ea => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [ea, deref_val', List.length_append, Nat.mul_succ]; omega
      cases bad
      swap
      · exact J
      obtain ⟨⟨u, hu⟩, J⟩ := J
      refine ⟨⟨fun e => cat (8 * p.val, 16 * p.val) (u e) (u' e), fun j hj y hy => ?_⟩, fun u hu => ?_⟩
      · have kp : (if h then 16 * p.val else 8 * p.val) = k * p.val := by rw [hk]; cases h <;> rfl
        simp only [half_curve, half_cat, kp]
        split
        · rw [hu j hj y ‹_›, half_curve]
        · have := hu' j hj (y - k * p.val) (by rw [Nat.mul_succ] at hy; omega)
          rwa [sk, half_curve, show k * p.val + (y - k * p.val) = y by omega] at this
      · rw [Nat.mul_succ] at hu ⊢
        show Holds L all'.val _ _
        rw [ea, deref_val']
        exact (J u fun j hj y hy => hu j hj y (by omega)).append ((holds_iff.2 (o _ (part hu le_rfl))).congr fun j _ => sk ..)
  · rintro it it' ⟨all, bad⟩ e ⟨-, J⟩
    simp only [tags.opened_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ec ▸ J⟩
  rintro ⟨all, bad⟩ J
  cases bad
  · exact (spec_ok _).2 ⟨J.1, fun u hu => holds_iff.1 (J.2 u hu)⟩
  · exact (spec_ok _).2 ⟨rfl, J⟩
theorem wide_eq_zero {v : Vals} : wide v = 0 ↔ (∀ k < 8, (v k).1 = 0) ∧ ∀ k < 16, (v k).2 = 0 := by
  simp only [wide, Prod.mk_eq_zero, map_eq_zero_iff _ (LinearEquiv.injective _), funext_iff, Pi.zero_apply, Fin.forall_iff]
theorem zeros_holds {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {v : Slice F} {k : Usize} {y} (h : Holds L v.val k.val y) :
    tags.zeros I v k ⦃ b => (b = true ↔ ∀ j < k.val, y j = 0) ⦄ :=
  spec_mono (zeros_spec v k h.goods) fun _ e => e.trans ⟨fun a j hj => (h.get hj).2 ▸ a.2 _ (List.getElem_mem _), fun a => ⟨h.1, fun _ hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact (h.get (h.1 ▸ hj)).2.trans (a j (h.1 ▸ hj))⟩⟩

theorem new_spec {held test' sums dealt : Pair} (h : party → Brings t held test' sums dealt n x test s more) :
    tags.TagTest.new held test' sums dealt ⦃ tt => TagIs t party tt n x test s more 0 [] ∧ (tt.p.held, tt.q.held) = held ⦄ := by
  obtain ⟨_, _⟩ := held; obtain ⟨_, _⟩ := test'; obtain ⟨_, _⟩ := sums; obtain ⟨_, _⟩ := dealt
  unfold tags.TagTest.new
  exact spec_bind k_zero fun _ _ => spec_bind (Ext.zero_spec fqLaws (5 : Fq)) fun _ _ => (spec_ok _).2 ⟨⟨fun p => ⟨_, h p, fun _ => rfl⟩, rfl, rfl, fun _ c => by omega⟩, rfl⟩
/-- The first list: each party sends its share of the coin. -/
theorem start_spec (hg : GroupIs ch.group l.task) (hk : l.picks = []) (h : TagIs l.task party tt n x test s more 0 [])
    (hp : ch.is_party ⦃ b => b = decide party ⦄) : tt.start ch ⦃ r => Sends l 1 party (entryOf n x test s more 1 []) r.1 ∧
      TagIs l.task party r.2 n x test s more 1 [] ∧ r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held ⦄ := by
  unfold tags.TagTest.start
  simp only [Std.lift, bind_tc_ok]
  exact list_spec hg hk h (by omega) hp rfl (by omega) (by omega)
/-- The reply to list i holds the entries w. They open at 0, or the test ends as Inconsistent. Then the next list follows,
or after the fourth the test passes just when the values are zero. -/
theorem step_spec (hg : GroupIs ch.group l.task) (hk : l.picks = []) (h : TagIs l.task party tt n x test s more i z) (hi : 1 ≤ i ∧ i ≤ 4)
    (hp : ch.is_party ⦃ b => b = decide party ⦄) {d : wire.Landed} {w : Party G → Vals}
    (hw : ∀ j ∈ l.task.testers, w j = cut (8 * countOf l.task i, 16 * countOf l.task i) (w j))
    (hr : ∀ k < countOf l.task i, ∀ v : Usize,
      (v.val = 2 * k → RowsAre (h := false) fpLaws d 0#usize v l.task (testersOf l.task) 8 fun j => skip (8 * k, 16 * k) (w j)) ∧
      (v.val = 2 * k + 1 → RowsAre (h := true) fqLaws d 0#usize v l.task (testersOf l.task) 16 fun j => skip (8 * k, 16 * k) (w j)))
    (hc : ∃ f ∈ d.fields.val[0]?, ∃ v ∈ f.entry.val[0]?, v.val.length = 2 * countOf l.task i) :
    tags.TagTest.impl.step tt ch d ⦃ r => r.2.p.held = tt.p.held ∧ r.2.q.held = tt.q.held ∧
      match fit G.point l.task.testers (l.task.degree true) w with
      | none => r.1 = .Err .Inconsistent
      | some c => if i < 4 then ∃ m, r.1 = .Ok (some m) ∧ Sends l (i + 1) party (entryOf n x test s more (i + 1) (z ++ [c 0])) m ∧
          TagIs l.task party r.2 n x test s more (i + 1) (z ++ [c 0])
        else r.1 = if wide (c 0) = 0 then .Ok none else .Err .FalseRelation ⦄ := by
  have cn := count_le l.task i; have st := h.step; have lz := h.opened
  have both := fit_iff_halves (f := l.task.degree true) hw
  have tk {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
  have te {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
  have tb (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  unfold tags.TagTest.impl.step
  refine spec_bind (opened_spec (h := false) fpLaws hg rfl cn.2.1 0#usize (by simp) (fun e he v ev => (hr e he v).1 ev) hc) fun r o => ?_
  cases r with
  | Err a =>
    simp only [te, tb, bind_tc_ok, spec_ok]
    rw [Option.not_isSome_iff_eq_none.1 fun c => o.2 (both.1 c).1, o.1]; exact ⟨trivial, trivial, rfl⟩
  | Ok p =>
    simp only [tk, bind_tc_ok]
    refine spec_bind (opened_spec (h := true) fqLaws hg rfl cn.2.1 1#usize (by simp) (fun e he v ev => (hr e he v).2 ev) hc) fun r o' => ?_
    cases r with
    | Err a =>
      simp only [te, tb, bind_tc_ok, spec_ok]
      rw [Option.not_isSome_iff_eq_none.1 fun c => o'.2 (both.1 c).2, o'.1]; exact ⟨trivial, trivial, rfl⟩
    | Ok q =>
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (both.2 ⟨o.1, o'.1⟩)
      have hp' : HoldsP p.val (8 * countOf l.task i) (c 0) := holdsIn_p.1 (o.2 c (onCurve_of_fit ec _ _))
      have hq' : HoldsQ q.val (16 * countOf l.task i) (c 0) := holdsIn_q.1 (o'.2 c (onCurve_of_fit ec _ _))
      simp only [tk, bind_tc_ok, ec]
      by_cases c4 : i < 4
      · rw [if_pos (by scalar_tac)]
        have last : (z ++ [c 0]).getD (i - 1) 0 = c 0 := by rw [List.getD_append_right _ _ _ _ (by omega), show i - 1 - z.length = 0 by omega]; rfl
        refine spec_bind (list_spec hg hk (z' := z ++ [c 0]) h (by omega) hp (by simp; omega) (fun _ => List.getD_append _ _ _ _ (by omega))
          fun _ => by rw [last, deref_val', deref_val']; exact ⟨hp', hq'⟩) ?_
        rintro ⟨m, tt'⟩ ⟨a, b, e1, e2⟩
        exact (spec_ok _).2 ⟨e1, e2, by rw [if_pos c4]; exact ⟨m, rfl, a, b⟩⟩
      · rw [if_neg (by scalar_tac)]
        rw [cn.2.2.2 (by omega)] at hp' hq'
        have d : suite.D.val = 8 := by unfold suite.D; rfl
        have dq : suite.DQ.val = 16 := by unfold suite.DQ; rfl
        refine spec_bind (zeros_holds (k := suite.D) (by rw [d]; exact (holds_p.2 hp').deref)) fun b hb =>
          spec_bind (Pₘ := fun b : Bool => b = true ↔ wide (c 0) = 0) ?_ fun b1 h1 => ?_
        · rw [wide_eq_zero]
          split
          · exact spec_mono (zeros_holds (k := suite.DQ) (by rw [dq]; exact (holds_q.2 hq').deref)) fun _ e => e.trans (by rw [dq, and_iff_right (d ▸ hb.1 ‹_›)])
          · exact (spec_ok _).2 (iff_of_false (by simp) fun a => ‹¬ b = true› (hb.2 (d ▸ a.1)))
        · rw [require_eq, bind_tc_ok]
          cases b1 <;> simp only [Bool.false_eq_true, if_false, if_true, tk, te, tb, bind_tc_ok, spec_ok, if_neg c4, true_and]
          exacts [(if_neg fun a => by simp [a] at h1).symm, (if_pos (h1.1 rfl)).symm]
/-- The test gives the share back. -/
theorem held_spec (tt : tags.TagTest) : tt.held = ok (tt.p.held, tt.q.held) := rfl
/-- The echo by which the parties say that they stored their shares. -/
theorem stored_spec (hg : GroupIs ch.group l.task) (hk : l.picks = []) :
    tags.stored ch ⦃ m => ∃ c, ∃ entry : alloc.vec.Vec U8, m.1.val = [c] ∧ m.2.val = [entry] ∧ entry.val = [] ∧
      FieldIs l c (.echo "stored" (testersOf l.task) (testersOf l.task) [] []) ⦄ := by
  have T := testers_facts hg.sound
  unfold tags.stored
  refine spec_bind (testers_spec hg) ?_
  rintro ⟨pl, dg⟩ ⟨hpl, -⟩
  simp only [Std.lift, bind_tc_ok, empty_eq]
  exact spec_bind (new_echo hg (w := "stored") (F := []) (by rw [hk]; simp [Array.make]; decide) (by rwa [deref_val']) T.2.1 T.1 (by rwa [deref_val'])
    (by simp [Std.Array.empty])) fun c hc => spec_mono (single_spec c _) fun m ⟨m1, m2⟩ => ⟨c, _, m1, m2, rfl, hc⟩

end Refine.Helped.Tags
