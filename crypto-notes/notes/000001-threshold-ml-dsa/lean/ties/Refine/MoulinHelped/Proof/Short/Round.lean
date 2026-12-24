import Refine.MoulinHelped.Proof.Short.Facts
import Refine.MoulinHelped.Proof.Short.Phase
import Refine.MoulinHelped.Proof.Sign.Opens
import Refine.MoulinHelped.Proof.Sign.Spend
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The rounds of a short phase -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded LiveIs chosen liveOf rel_get req_true req_false try_ok try_err try_back)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H0 H : Here G} {keep o : OutputShares} {p : ReadyBatch} {ts : List ℕ} {mu : Bytes}
  {r : ℕ} {b : deposit.Ready} {s : short.Short} {k : Rest G} {y : Slice U8} {a : Host} {x : Cut G} {common : Bytes} {d c}

theorem holds_block {l l' : List U32} {n w i : ℕ} {f g : ℕ → Fq} (h : Tags.Holds fqLaws l n f) (h' : Tags.Holds fqLaws l' w fun k => g (i + k)) (hn : i + w ≤ n)
    (e : ∀ k < n, k < i ∨ i + w ≤ k → f k = g k) : Tags.Holds fqLaws (l.setSlice! i l') n g := by
  have l1 := h.1; have l2 := h'.1
  have : l.setSlice! i l' = l.take i ++ l' ++ l.drop (i + w) := by
    simp [List.setSlice!, show min i l.length = i by omega, show min l'.length (l.length - i) = w by omega, List.take_of_length_le l2.le]
  rw [this, show n = i + w + (n - (i + w)) by omega]
  exact (((h.take i (by omega)).congr fun k hk => e k (by omega) (.inl hk)).append h').append
    ((h.drop _ hn).congr fun k hk => e _ (by omega) (.inr (by omega)))
/-- The images of the first i attempts, and zeros at the follower. -/
def imagesTo (role : Role) (p : ReadyBatch) (ts : List ℕ) (keep : OutputShares) (i k : ℕ) : Fq :=
  if k < 1536 * i ∧ role ≠ .follower then (inRow ts (0, 1536) (wShare p keep) k).2 else 0
theorem start_loop (hb : Signer role b H0 keep o p) (h32 : ts.length ≤ 32) {z : sign.Spent} (hc : ChannelIs role false 0 z.ch H)
    (hl : LiveIs role keep pub (Sign.imageIn p ts) z.live.val ts) {gs : alloc.vec.Vec (Option deposit.Guard)}
    (hg : List.Forall₂ (fun g τ => ∃ x, g = some x ∧ GuardIs H0.l.task o τ x) gs.val ts) {v : alloc.vec.Vec U32}
    (hv : Tags.Holds fqLaws v.val (1536 * ts.length) fun _ => 0) :
    short.Short.start_loop ⟨0#usize, z.live.len⟩ b z.ch z.live gs (.new _) v ⦃ r => r.1 = b ∧
      WaitingIs role H0.l.task keep o pub (Sign.imageIn p ts) r.2.1.val ts ∧
      Tags.Holds fqLaws (alloc.vec.Vec.val r.2.2) (1536 * ts.length) (imagesTo role p ts keep ts.length) ⦄ := by
  have ll : z.live.len.val = ts.length := by simpa using hl.length_eq
  unfold short.Short.start_loop
  refine index_loop _ (fun i (r : deposit.Ready × alloc.vec.Vec (Option sign.Attempt) × alloc.vec.Vec (Option deposit.Guard) ×
        alloc.vec.Vec (Option (sign.Attempt × deposit.Guard)) × alloc.vec.Vec U32) => r.1 = b ∧
      (r.2.1.val.length = ts.length ∧ ∀ j, i ≤ j → r.2.1.val[j]? = z.live.val[j]?) ∧ (r.2.2.1.val.length = ts.length ∧ ∀ j, i ≤ j → r.2.2.1.val[j]? = gs.val[j]?) ∧
      WaitingIs role H0.l.task keep o pub (Sign.imageIn p ts) r.2.2.2.1.val (ts.take i) ∧
      Tags.Holds fqLaws r.2.2.2.2.val (1536 * ts.length) (imagesTo role p ts keep i)) _ _ _ _ (by simp)
    ⟨rfl, ⟨hl.length_eq, fun _ _ => rfl⟩, ⟨hg.length_eq, fun _ _ => rfl⟩, by simp [WaitingIs], hv.congr (by simp [imagesTo])⟩ ?_ ?_
  · rintro i it it' ⟨b', l1, l2, l3, w⟩ hi e ⟨eb, ⟨a1, a2⟩, ⟨b1, b2⟩, J, Jw⟩
    obtain rfl : b = b' := eb.symm
    have hi : i.val < ts.length := by omega
    obtain ⟨h1, u, eu, hu⟩ := rel_get hl hi
    obtain ⟨h2, g, eg, hg'⟩ := rel_get hg hi
    dsimp only at a1 a2 b1 b2 J Jw
    simp only [short.Short.start_loop.body, e, bind_tc_ok, unc]
    step as ⟨c1, back1, ec1, eb1⟩
    step as ⟨c2, back2, ec2, eb2⟩
    have e1 : c1 = some u := by
      have := a2 i.val le_rfl
      rw [List.getElem?_eq_getElem (a1 ▸ hi), List.getElem?_eq_getElem h1, eu] at this
      exact ec1.trans (Option.some.inj this)
    have e2 : c2 = some g := by
      have := b2 i.val le_rfl
      rw [List.getElem?_eq_getElem (b1 ▸ hi), List.getElem?_eq_getElem h2, eg] at this
      exact ec2.trans (Option.some.inj this)
    subst e1 e2
    simp only [core.option.Option.take]
    refine spec_bind hc.is_party fun q eq => spec_bind (Pₘ := fun r : deposit.Ready × alloc.vec.Vec U32 × sign.Attempt => r.1 = b ∧ r.2.2 = u ∧
      Tags.Holds fqLaws r.2.1.val (1536 * ts.length) (imagesTo role p ts keep (i.val + 1))) ?_ ?_
    · split
      · have nf : role ≠ .follower := by simpa [eq] using ‹q = true›
        have := Jw.1
        simp only [secret_deref_mut, secret_deref, Steer.LEN_K_eq, bind_tc_ok, unc]
        step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i5, e5⟩
        step as ⟨t, back, _, lt, eb⟩
        refine spec_bind (Sign.image_spec hb.key (by rw [deref_val]; exact Sign.holdsQ_tab.1 (hu.mask nf))) fun im him => ?_
        have l4 : t.length = (alloc.vec.Vec.deref im).length := by
          rw [lt, show (alloc.vec.Vec.deref im).length = 1536 by simpa using him.1]; omega
        step as ⟨t', et⟩
        rw [eb, et, show (alloc.vec.Vec.setSlice! w i2.val _).val = w.val.setSlice! (1536 * i.val) (alloc.vec.Vec.val im) by
          simp [alloc.vec.Vec.setSlice!, e2]; rfl]
        refine holds_block Jw ((holds_q.2 him).congr fun k hk => ?_) (by omega) fun k _ u => by
          simp only [imagesTo]; exact if_congr (by constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by omega, ‹_›⟩) rfl rfl
        simp only [imagesTo]
        rw [if_pos ⟨by omega, nf⟩, inRow_q (w := (0, 1536)) hi hk]; rfl
      · have nf : role = .follower := by simpa [eq] using ‹¬ q = true›
        exact (spec_ok _).2 ⟨rfl, rfl, Jw.congr fun k _ => by simp [imagesTo, nf]⟩
    rintro ⟨b', w', u'⟩ ⟨f1, f2, Jw'⟩
    obtain rfl : b = b' := f1.symm
    obtain rfl : u = u' := f2.symm
    have := J.length_eq
    rw [List.length_take] at this
    simp only [unc]
    refine spec_bind (alloc.vec.Vec.push_spec l3 _ (by rw [hb.wide]; omega)) fun l3' el => (spec_ok _).2 ⟨_, rfl, rfl,
      by simp [eb1, a1], fun j hj => by simp [eb1, List.getElem?_set_ne (show i.val ≠ j by omega), a2 j (by omega)],
      by simp [eb2, b1], fun j hj => by simp [eb2, List.getElem?_set_ne (show i.val ≠ j by omega), b2 j (by omega)], ?_, Jw'⟩
    rw [WaitingIs, el, List.take_succ_eq_append_getElem hi]
    exact List.rel_append J (.cons ⟨_, _, rfl, hu, hg'⟩ .nil)
  · rintro it it' ⟨b', l1, l2, l3, w⟩ e ⟨eb, -, -, J, Jw⟩
    obtain rfl : b = b' := eb.symm
    simp only [short.Short.start_loop.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [ll] using J, ll ▸ Jw⟩
/-- Round 1 sends the shares of the secret part of w. -/
theorem start_spec (hb : Signer role b H0 keep o p) (ha : Sign.Asked ts) (ph : InShort H0 ts 0 H) {z : sign.Spent} (hc : ChannelIs role false 0 z.ch H)
    (hl : LiveIs role keep pub (Sign.imageIn p ts) z.live.val ts) {gs : alloc.vec.Vec (Option deposit.Guard)}
    (hg : List.Forall₂ (fun g τ => ∃ x, g = some x ∧ GuardIs H0.l.task o τ x) gs.val ts) (hn : nats z.numbers.val = ts)
    (ha' : H.asked.map (·.val) = ts) (hd : H.masked = p.maskedKey) (m : Slice U8) :
    short.Short.start (X := X.ext) b z gs m ⦃ e => let H' := sentAs X role o H (first p ts)
      bytes e.2.val = sentAt X role H' H'.l.last ∧ ShortAt X role pub H0 keep o p ts (Sign.muAt X p (bytes m.val)) 0 0 e.1 H'
        (after1 H0.l.task (placeAs role H0) p ts (Sign.muAt X p (bytes m.val))) ⦄ := by
  let _ := X.ext
  have h32 := ha.le
  have ll : z.live.len.val = ts.length := by simpa using hl.length_eq
  unfold short.Short.start
  simp only [Steer.LEN_K_eq, bind_tc_ok]
  step as ⟨n, en⟩
  step with alloc.vec.from_elem_spec field.Fq.Insts.CoreCloneClone field.Fq.ZERO n rfl as ⟨v, ev, _⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (start_loop hb h32 hc hl hg (by rw [ev, show n.val = 1536 * ts.length by simpa [ll] using en]; exact holds_zero zero_q _)) ?_
  rintro ⟨b', l3, w⟩ ⟨e, J, Jw⟩
  obtain rfl : b = b' := e.symm
  simp only [secret_deref_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, unc, deal_none]
  refine spec_bind (weigh_spec (b := true) (L := fqLaws) hc hb.sorted.1 (ph.t ▸ hb.sorted.2.1) (ph.t ▸ hb.sorted.2.2) (v := w.slice) Jw) fun w1 h1 =>
    spec_bind (Fips.mu_spec (X := X.core) hb.key m) fun u eu => ?_
  have hw : Both (.new _, ⟨w1⟩) (0 * ts.length, 1536 * ts.length) (inRow ts (0, 1536) (wShare p o)) := by
    refine ⟨by rw [zero_mul]; exact holds_nil _, h1.congr fun k hk => ?_⟩
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < ts.length ∧ j < 1536 ∧ k = 1536 * i + j := ⟨k / 1536, k % 1536, by omega, by omega, by omega⟩
    simp only [imagesTo]
    rw [inRow_q (w := (0, 1536)) hi hj, inRow_q (w := (0, 1536)) hi hj, sort_toFinset, ph.party]
    refine Eq.trans ?_ (hb.imaged _ j).symm
    split
    · rfl
    · have nf : role = .follower := by_contra fun u => ‹¬ (_ ∧ _)› ⟨hk, u⟩
      rw [weightAs, if_pos nf]; exact (mul_zero _).trans (zero_mul _).symm
  replace eu : bytes u.val = Sign.muAt X p (bytes m.val) := eu
  have key := send_row (X := X) (s := ⟨z.ch, u, z.numbers, z.ch.view, l3, .new _, (alloc.vec.Vec.new _, alloc.vec.Vec.new _)⟩) hb ha ph (by decide) hc eu ts (0, 1536) (wShare p) (.w p.A (Sign.imageIn p ts))
    (fun _ => False) (fun _ => True) (hc.view (ph.ne hb.past)) true (by simp) hw (if_pos rfl).symm (by rw [sizeAt, List.getD_cons_zero, zero_mul]) (fun h => absurd rfl h) (by simp)
  refine spec_bind key ?_
  rintro ⟨v, _⟩ ⟨e1, c, full, rfl, -, e2⟩
  exact (spec_ok _).2 ⟨e1, e2 rfl, .one J rfl hn ha' hd⟩

variable {w : Vals} (h : ShortAt X role pub H0 keep o p ts mu r w s H k) (hb : Signer role b H0 keep o p) (ht : Took X role s H y a x common d c)
include h ht
omit hb in
theorem landed_p (hn : (sizeAt H0 ts H.l.live r).1 ≠ 0) : wire.Landed.values field.Fp.Insts.Moulin_coreFieldScalar d 0#usize 0#usize ⦃ v =>
    Tags.Holds fpLaws v.deref.val (sizeAt H0 ts H.l.live r).1 fun k => ((H.landingAt X x common).r.sum k).1 ⦄ :=
  spec_mono (ht.landed.values_sum (b := false) side_p (n := 0#usize) (v := 0#usize) (by rw [h.fields]; rfl) (by simp [formOf, hn]) _ _ _ _) fun _ e =>
    deref ((in_p.2 e).congr fun k _ => by simp [skip, Form.span, half]; rfl)
omit hb in
theorem landed_q (hn : (sizeAt H0 ts H.l.live r).2 ≠ 0) {i : Usize} (hi : i.val = if (sizeAt H0 ts H.l.live r).1 = 0 then 0 else 1) :
    wire.Landed.values field.Fq.Insts.Moulin_coreFieldScalar d 0#usize i ⦃ v =>
      Tags.Holds fqLaws v.deref.val (sizeAt H0 ts H.l.live r).2 fun k => ((H.landingAt X x common).r.sum k).2 ⦄ :=
  spec_mono (ht.landed.values_sum (b := true) side_q (n := 0#usize) (v := i) (by rw [h.fields]; rfl) (by rw [hi, formOf]; split <;> simp [hn]) _ _ _ _) fun _ e =>
    deref ((in_q.2 e).congr fun k _ => by rw [hi, formOf]; split <;> simp [skip, Form.span, span, half] <;> rfl)
include hb
/-- A round on a reply that the channel took. -/
theorem step_took : short.Short.step (X := X.ext) s b y ⦃ Goes X role pub H0 keep o p ts mu (r + 1)
    (if r = 0 then (H.landingAt X x common).r.sum else w) (H.afterAt X a x common)
    (answered X (k (H.landingAt X x common).r (H.landingAt X x common).lst)) ⦄ := by
  let _ := X.ext
  obtain ⟨ph, lv, fu⟩ := h.phase.after (X := X) hb.past a x common
  have h32 := h.asked.le; have nd := h.asked.nodup
  have n0 := hb.count.2.1
  obtain ⟨cx1, cx2, cx3⟩ := context_after (X := X) (h.phase.ne hb.past) a x common
  have empty {l} {R : short.Live → ℕ → Prop} {v : List short.Live} (e : List.Forall₂ R v l) : v.isEmpty = decide (l = []) := by cases e <;> simp
  unfold short.Short.step
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, unc, ph.round ht.ch]
  have hh := h.stands
  cases hh with
  | one a1 a2 a3 a4 a5 =>
    refine spec_bind (landed_q h ht (by simpa [sizeAt] using h.asked.ne) (by simp [sizeAt])) fun v hv =>
      spec_bind (pick_spec (s := { s with ch := c }) hb a1 a2 a3 nd h.asked.low h32 hv) ?_
    rintro _ ⟨⟨l1, l2, rfl⟩, hl, dr⟩
    rw [show bytes s.mu.val = mu from h.digest] at hl
    let w := (H.landingAt X x common).r.sum
    have mem (τ) : τ ∈ liveOf ts (picked X H0 p ts mu w) ↔ τ < 32 ∧ decide (chosen (picked X H0 p ts mu w) τ ≠ none) = true := by
      refine List.mem_filter.trans ⟨fun u => ⟨h.asked.low _ u.1, u.2⟩, fun u => ⟨by_contra fun z => ?_, u.2⟩⟩
      simp [chosen, picked, Sign.pickAt, digits, List.idxOf?_eq_none_iff.2 z] at u
    have cnt : (List.range 32).countP (fun τ => decide (chosen (picked X H0 p ts mu w) τ ≠ none)) = (liveOf ts (picked X H0 p ts mu w)).length := by
      rw [List.countP_eq_length_filter, ← Sign.rising_eq (h.asked.rises.filter _) mem]; rfl
    have l32 : (liveOf ts (picked X H0 p ts mu w)).length ≤ 32 := cnt ▸ List.countP_le_length.trans (by simp)
    have re : liveOf ts (picked X H0 p ts mu w) = (List.range 32).filter fun τ => chosen (picked X H0 p ts mu w) τ ≠ none :=
      Sign.rising_eq (h.asked.rises.filter _) mem
    refine spec_bind (picks_spec hb hl l32) fun f ef => spec_bind (turn_spec (X := X) ht.landed f.deref) ?_
    rintro _ ⟨cx, rfl, ex⟩
    replace ex : bytes cx.val = (H.afterAt X a x common).contextAt X (.testValue (chosen (picked X H0 p ts mu w))) := by
      rw [ex, deref_val, cx1, a5, ← h.context, ef.trans (facts_eq re a4 p.maskedKey)]
    have pk : (Here.picksOf (chosen (picked X H0 p ts mu w))).length / 256 = (liveOf ts (picked X H0 p ts mu w)).length := by
      rw [Here.picksOf, ← flatMap_some, ← re, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun τ m => by
        obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (of_decide_eq_true ((mem τ).1 m).2)
        rw [e, Option.elim_some, List.length_ofFn]]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_div_cancel _ (by decide)]
    refine spec_bind (second_spec (s := { s with ch := c, context := cx, waiting := l1, live := l2 }) hb ht.ch ph.t ph.party hl l32 X) fun sh hs => ?_
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, empty hl, after1, answered, onPicks, decide_eq_true_eq, deal_none]
    split <;> rename_i e
    · have z : l2.val = [] := by have := hl.length_eq; rw [e] at this; simpa using this
      exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, ph.belongs hb.past ht.ch, ht.closed, z, z, dr, rfl, rfl⟩
    have ne : (liveOf ts (picked X H0 p ts mu w)).length ≠ 0 := by simpa using e
    refine spec_bind (send_row (X := X) (s := { s with ch := c, context := cx, waiting := l1, live := l2 }) hb h.asked ph (by decide) ht.ch h.digest _ (1, 8) _
      (.testValue (chosen (picked X H0 p ts mu w))) (fun _ => False) (fun _ => True) ex true (by simp) hs rfl (congrArg (sizeAt H0 ts · 1) cnt) (fun _ => cnt.trans_ne ne) (by simp)) ?_
    rintro ⟨v, _⟩ ⟨e1, c', full, rfl, -, e2⟩
    have e2 := e2 rfl
    exact (spec_ok _).2 ⟨v, e1, by
      erw [if_neg fun u => absurd ((e2.phase.last e2.fields).1 u) (by decide)]
      exact ⟨rfl, e2, .two ⟨rfl, e, cnt, hl, dr⟩ pk⟩⟩
  | @two l a1 a2 =>
    have ne : l.length ≠ 0 := by simpa using a1.ne
    have l32 : l.length ≤ 32 := a1.count ▸ h.phase.live
    have lv' := lv.trans a1.count
    refine spec_bind (landed_p h ht (by simpa [sizeAt, a1.count] using a1.ne)) fun v hv =>
      spec_bind (landed_q h ht (by simpa [sizeAt, a1.count] using a1.ne) (by simpa [sizeAt, a1.count] using a1.ne)) fun u hu => ?_
    simp only [sizeAt, a1.count, List.getD_cons_succ, List.getD_cons_zero, one_mul] at hv hu
    refine spec_bind (reported_spec hb hv hu l32) fun f ef => spec_bind (turn_spec (X := X) (s := { s with ch := c }) ht.landed f.deref) ?_
    rintro _ ⟨cx, rfl, ex⟩
    have lt : H.l.later (H.landingAt X x common).r.sum common = bytes f.val := by
      rw [ef, Link.later, if_pos (by rw [h.phase.n, h.phase.start]), a2, h.phase.t]
      exact congrArg (_ ++ · ++ _) (cells_eq (m := 8 * l.length) (by' := H0.l.task.signers.sort (· ≤ ·)) ht.landed (by simp [h.fields, formOf, sizeAt, a1.count, a1.ne]) _ _ _ _ a2).symm
    replace ex : bytes cx.val = (H.afterAt X a x common).contextAt X (.accept (Sign.gvOf l (H.landingAt X x common).r.sum)) := by
      rw [ex, deref_val, cx2, lt, ← h.context]
    refine spec_bind (third_spec (s := { s with ch := c, context := cx }) hb a1.all l32 (a1.eq ▸ nd.filter _) hv hu) fun sh hs => ?_
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, empty a1.all, a1.ne, decide_false, Bool.false_eq_true, if_false]
    refine spec_bind (send_row (X := X) (s := { s with ch := c, context := cx }) hb h.asked ph (by decide) ht.ch h.digest l (4, 8 * #H0.l.task.signers) _
      (.accept (Sign.gvOf l (H.landingAt X x common).r.sum)) (Own H0.l.task (placeAs role H0) l.length) (fun _ => True) ex true (by simp) hs rfl
      (congrArg (sizeAt H0 ts · 2) lv') (fun _ => lv'.trans_ne ne) (fun k hk => by simp [Own, hk])) ?_
    rintro ⟨v, _⟩ ⟨e1, c', full, rfl, -, e2⟩
    have e2 := e2 rfl
    exact (spec_ok _).2 ⟨v, e1, by
      erw [if_neg fun u => absurd ((e2.phase.last e2.fields).1 u) (by decide)]
      exact ⟨rfl, e2, .three ⟨a1.eq, a1.ne, lv', a1.all, a1.drained⟩⟩⟩
  | @three l z a1 =>
    have ne : l.length ≠ 0 := by simpa using a1.ne
    have l32 : l.length ≤ 32 := a1.count ▸ h.phase.live
    have lv' := lv.trans a1.count
    let Y := (H.landingAt X x common).r.sum
    let H1 := H.afterAt X a x common
    refine spec_bind (Pₘ := fun e => Goes X role pub H0 keep o p ts mu 3 w H1 (.send (fourth H0.l.task (placeAs role H0) l (chosen (picked X H0 p ts mu w)) z Y)
      fun _ _ => .fail) (.Ok e.1, e.2)) ?_ fun e he => (spec_ok _).2 he
    unfold short.Short.finish
    refine spec_bind (landed_p h ht (by simpa [sizeAt, a1.count] using a1.ne)) fun v hv => ?_
    simp only [sizeAt, a1.count, List.getD_cons_succ, List.getD_cons_zero] at hv
    refine spec_bind (landed_q h ht (by simp [sizeAt, a1.count, a1.ne, hb.some.ne_empty]) (by simpa [sizeAt, a1.count] using a1.ne)) fun u hu =>
      spec_bind (passes_spec (s := { s with ch := c }) (n := l.length) (full := H1.full) hb ht.ch ph.t ph.party (by simpa [sizeAt, a1.count] using hu)
        (by simpa [sizeAt, a1.count, H1, fu] using h.last.2)) fun q eq => ?_
    simp only [ct.open, bind_tc_ok, secret_new]
    refine spec_bind (Pₘ := fun e : short.Short × alloc.vec.Vec U64 => e.1 = { s with ch := c } ∧ Tags.Holds fpLaws e.2.val (1280 * l.length) fun k =>
      ((if q then inRow l (1280, 0) (zShare H0.l.task l (chosen (picked X H0 p ts mu w)) Y o) else 0) k).1) ?_ ?_
    · split
      · exact spec_bind (fourth_spec (s := { s with ch := c }) hb ht.ch ph.t ph.party a1.all l32 (a1.eq ▸ nd.filter _) hv) fun t e => (spec_ok _).2 ⟨rfl, e⟩
      · have ll : s.live.len.val = l.length := by simpa using a1.all.length_eq
        simp only [Steer.LEN_L_eq, bind_tc_ok]
        step as ⟨n, en⟩
        step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO n rfl as ⟨v, ev, _⟩
        rw [ev, show n.val = 1280 * l.length by simpa [ll] using en]; exact holds_zero zero_p _
    rintro ⟨_, t⟩ ⟨rfl, et⟩
    simp only [unc]
    refine spec_bind (write_p hb.wide hv (by omega)) fun f ef => spec_bind (turn_spec (X := X) (s := { s with ch := c }) ht.landed f.deref) ?_
    rintro _ ⟨cx, rfl, ex⟩
    have lt : H.l.later Y common = bytes f.val := by
      rw [ef.1, Link.later, if_neg (by rw [h.phase.n, h.phase.start]; omega), a1.count, min_eq_left l32]
    replace ex : bytes cx.val = H1.contextAt X (.release (Sign.gvOf l z)) := by rw [ex, deref_val, cx3, lt, ← h.context]
    refine spec_bind (send_row (X := X) (s := { s with ch := c, context := cx }) hb h.asked ph (by decide) ht.ch h.digest l (1280, 0)
      (zShare H0.l.task l (chosen (picked X H0 p ts mu w)) Y) (.release (Sign.gvOf l z)) (fun _ => False) (Passes H0.l.task (placeAs role H0) l.length Y) ex q eq
      (both := (t, .new _)) ⟨et, by rw [zero_mul]; exact holds_nil _⟩ rfl (congrArg (sizeAt H0 ts · 3) lv') (fun _ => lv'.trans_ne ne) (by simp)) ?_
    rintro ⟨v, _⟩ ⟨e1, c', full, rfl, e3, e2⟩
    have ph' := ph.sent (X := X) (role := role) (o := o) (fourth H0.l.task (placeAs role H0) l (chosen (picked X H0 p ts mu w)) z Y)
    have last : (sentAs X role o H1 (fourth H0.l.task (placeAs role H0) l (chosen (picked X H0 p ts mu w)) z Y)).IsLast :=
      (ph'.last (ph'.fields hb h.asked (by decide) fun _ => lv'.trans_ne ne)).2 rfl
    refine spec_bind e3.is_party fun f ef => ?_
    split
    · have nf : role ≠ .follower := by simpa [ef] using ‹f = true›
      simp only [close_eq, deal_none, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, e1, by
        rw [if_pos last]; exact ⟨by rw [eq]; rfl, ph'.belongs (s := { s with ch := c' }) hb.past e3, by rw [if_neg nf]; exact ⟨rfl, rfl, a1.drained, rfl, rfl⟩⟩⟩
    · have nf : role = .follower := by simpa [ef] using ‹¬ f = true›
      have : q = true := by
        rw [eq, decide_eq_true_eq]
        exact fun k hk => absurd hk.2 (by rw [placeAs, if_pos nf]; exact (Nat.mod_lt _ n0).ne)
      exact (spec_ok _).2 ⟨v, e1, by
        rw [if_pos last]; exact ⟨by rw [eq]; rfl, ph'.belongs hb.past e3, by rw [if_pos nf]; exact ⟨e2 this, l, a1.eq, a1.ne, lv', a1.all, a1.drained⟩⟩⟩
omit h ht in
/-- A round on a reply that the channel refused. -/
theorem step_refused (h : Belongs role H0 s) {e c} (ht : channel.Channel.take (X := X.ext) s.ch y = ok (.Err e, c)) :
    short.Short.step (X := X.ext) s b y = ok (.Err e, { s with ch := c }) := by
  unfold short.Short.step
  simp only [belongs_eq h hb, req_true, try_ok, try_err, try_back, bind_tc_ok, ht, unc]
end Refine.Helped.Short
