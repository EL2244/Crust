import Refine.Yedoma.Proof.Give.FollowParts
import Refine.Yedoma.Proof.Give.FollowBits
import Refine.Yedoma.Proof.Give.Returns
import Refine.Yedoma.Proof.Request
import Refine.Yedoma.Proof.Builder.Follow
/-! # The points of bits and of residues modulo p -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign
open Refine.SeedEngine (Words64)
open Common (q)

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m →
    l.length = m.length ∧ ∀ i (h : i < l.length) (h' : i < m.length), f l[i] = some m[i]
  | [], m, e => by simp at e; simp [← e]
  | a :: l, m, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, r, hr, rfl⟩ := e
    obtain ⟨h1, h2⟩ := mapM_get hr
    refine ⟨by simp [h1], fun i h h' => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact h2 i (by simpa using h) (by simpa using h')

variable [X : Engine] (W : Words64) {k : key.Share} {m : Usize} {c : sign.Script} {pool : pool.Pool} {places : Slice (Usize × Usize)}
  {gate : Slice U32} {held : List Held} (hp : places.val.mapM (Held.at pool) = some held)
  (h : Supplied (.of k) m.val (.of c) held (nats gate.val))

include hp h in
/-- What the code reads for attempt a. -/
theorem at_attempt {a : Usize} (ha : a.val < (Script.of c).tries.length) : ∃ (h1 : a.val < c.tries.val.length) (h2 : a.val < places.val.length),
    (Script.of c).tries[a.val]! = .of c.tries.val[a.val] ∧ Held.at pool places.val[a.val] = some held[a.val]! ∧ held[a.val]!.Fits (.of c.p) ∧
      (Facts.of c.tries.val[a.val].facts).Fits (.of c.p) := by
  obtain ⟨e1, e2⟩ := mapM_get hp
  have l1 : a.val < c.tries.val.length := by simpa [Script.of] using ha
  have l2 : a.val < held.length := h.items.1 ▸ ha
  have e : (Script.of c).tries[a.val]! = .of c.tries.val[a.val] := by rw [get_pos ha]; simp [Script.of]
  refine ⟨l1, e1 ▸ l2, e, by rw [get_pos l2]; exact e2 _ _ _, by rw [get_pos l2]; exact h.items.2.1 _ (List.getElem_mem _), ?_⟩
  have := h.asks.1.2.2.2.2 _ (List.getElem_mem ha)
  rwa [← get_pos ha, e] at this
include h in
theorem degree_range : 0 < m.val ∧ m.val ≤ 8 := by
  rw [h.share.2.2, Profile.degree, SeedEngine.degree]; split_ifs <;> omega
include h in
theorem same_profile : Profile.of k.group.profile = .of c.p := h.share.2.1

include W hp h in
theorem bits_spec (w : sign.Want) (hw : (Want.of w).Fair (.of c)) : give.bits m c pool places w ⦃ o =>
    o.map (·.val) = (points (.of k) m.val (.of c) held (nats gate.val) (.of w)).getLeft? ⦄ := by
  have hm := degree_range h
  cases w with
  | Top a r first n =>
    obtain ⟨ha, hr, hn⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, -⟩ := at_attempt hp h ha
    obtain ⟨h3, h4, e⟩ := held_at e2
    obtain ⟨-, l1, l2⟩ := e3.1
    have l3 := (l2.1 _ hr).trans (congrArg (· * _) h.share.2.2.symm)
    have small := top_le h.asks.1.1 r.val
    rw [e] at l1 l3
    simp only [Low.of, List.length_map] at l1
    have hr' : r.val < pool.attempts.val[places.val[a.val].1.val].low.w1.val.length := l1 ▸ hr
    have ew : held[a.val]!.low.w1[r.val]! = pool.attempts.val[places.val[a.val].1.val].low.w1.val[r.val].val := by
      rw [e, get_pos (by simpa [Low.of] using hr')]; simp [Low.of]
    rw [← e, ew] at l3
    unfold give.bits
    step as ⟨i, j, hi⟩
    have ei : i = places.val[a.val].1 := by rw [← hi]
    subst ei
    step as ⟨x, hx⟩
    subst hx
    step as ⟨v, hv⟩
    step with top_spec W m v.deref first n hm (by rw [deref_val, hv]; exact l3) (by simp only [upTo, lanes, Script.of] at *; omega)
      (by simp only [upTo, Script.of] at *; omega) as ⟨o, ho⟩
    simp only [points, Want.of, Sum.getLeft?, Option.map_some, ho, ew, deref_val, hv]
  | Mark a part side =>
    obtain ⟨ha, hpart, hs, hv⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, -⟩ := at_attempt hp h ha
    obtain ⟨-, -, -, -, f1, f2, f3⟩ := near_fits e3 hpart
    have ev : (Try.of c.tries.val[a.val]).parts[part.val]!.v = nats (c.tries.val[a.val].parts.val[part.val]'(by simpa using hpart)).v.val := by
      rw [get_pos (by simpa [Try.of] using hpart)]; simp [Try.of, Places.of]
    rw [e1, ev] at hv
    unfold give.bits
    step as ⟨x, hx⟩
    step with near_spec (hx ▸ e2) part as ⟨y, hy⟩
    step as ⟨t, ht⟩
    step as ⟨z, hz⟩
    subst ht hz
    rw [← hy, Profile.Planes] at f1 f2 f3
    rw [show (Profile.of c.p).degree = m.val from h.share.2.2.symm] at f1 f2 f3
    step with mark_spec W m y _ side hm (shape_small part.val).1 (by rw [deref_val]; exact hv) hs f1 f2 f3 as ⟨o, ho⟩
    simp only [points, Want.of, Sum.getLeft?, Option.map_some, ho, hy, e1, ev, deref_val]
  | _ => simp [give.bits, points, Want.of]

omit X in
theorem kind_of (part : Usize) (hp : part.val < 3) : Array.index_usize sign.PARTS part = ok (partKind part.val) := by
  obtain ⟨k, e, ek⟩ := spec_imp_exists (Array.index_usize_spec sign.PARTS part (by simpa using hp))
  rw [e, ek]; obtain ⟨p, hp'⟩ : ∃ p, part.val = p := ⟨_, rfl⟩
  simp only [hp'] at hp ⊢
  interval_cases p <;> simp [sign.PARTS, partKind]
omit X in
theorem shape_rows (part : ℕ) : (partShape part).inner ≤ 6 := by
  match part with
  | 0 | 1 | _ + 2 => simp [partShape, partKind, shape]

include W hp h in
theorem short_spec (w : sign.Want) (hw : (Want.of w).Fair (.of c)) (hr : (Want.of w).ring = .Short) : give.short k c pool places w ⦃ o =>
    points (.of k) m.val (.of c) held (nats gate.val) (.of w) = .inr (nats o.val) ⦄ := by
  have pr := same_profile h
  have held_in : ∀ (a part r : Usize) (h1 : a.val < c.tries.val.length), part.val < 3 → (Facts.of c.tries.val[a.val].facts).Fits (.of c.p) →
      sign.Facts.held_in c.tries.val[a.val].facts k.group.profile part r ⦃ l =>
        nats l.val = (Facts.of c.tries.val[a.val].facts).heldIn (.of c.p) part.val r.val ⦄ := fun a part r h1 hpart f => by
    rw [← pr]
    refine held_in_spec W _ _ part r (pr ▸ h.asks.1.1) hpart ?_
    rw [get_pos (by rw [f.1]; exact hpart)]
    exact (f.2.2.1 _ (List.getElem_mem _)).trans (by decide)
  cases w with
  | Shifts a part r =>
    obtain ⟨ha, hpart, hs, hb⟩ := hw
    obtain ⟨h1, h2, e1, -⟩ := at_attempt hp h ha
    obtain ⟨-, -, -, l1, l2⟩ := h.share.1
    have hr' : r.val < k.short.val.length := by
      simp only [Share.of, List.length_map, Group.of, pr] at l1; rw [l1]; exact hs
    have es : (Share.of k).short[r.val]! = nats k.short.val[r.val].val := by rw [get_pos (by simpa [Share.of] using hr')]; simp [Share.of]
    unfold give.short
    step as ⟨t, ht⟩
    step as ⟨v, hv⟩
    subst ht hv
    rw [e1] at hb
    refine spec_mono (shifts_spec _ hb _ part hpart (by
      rw [deref_val, ← es, get_pos (by simpa [Share.of] using hr')]; exact l2 _ (List.getElem_mem _)) (by rw [deref_val]; exact es)) fun o ho => ?_
    simp only [points, Want.of, e1, ho]
  | Inner a part r =>
    obtain ⟨ha, hpart, hs⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, e4⟩ := at_attempt hp h ha
    obtain ⟨-, -, f, -⟩ := near_fits e3 hpart
    obtain ⟨s, es, hs⟩ := spec_imp_exists (Proof.shape_spec (partKind part.val))
    have := shape_rows part.val
    have ei : s.inner.val = (partShape part.val).inner := by rw [partShape, ← hs]; rfl
    unfold give.short
    step as ⟨t, ht⟩
    subst ht
    step with held_in a part r h1 hpart e4 as ⟨l, hl⟩
    step as ⟨x, hx⟩
    step with near_spec (hx ▸ e2) part as ⟨y, hy⟩
    simp only [kind_of part hpart, es, bind_tc_ok]
    step as ⟨z, hz⟩
    · have : System.Platform.numBits = 64 := W
      scalar_tac
    have ez : z.val = 2 ^ (partShape part.val).inner := by
      rw [hz, ei, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (((shape_small part.val).2.1).trans_lt (by scalar_tac))
    rw [← hy] at f
    refine spec_mono (inner_spec _ _ z (n := (partShape part.val).slots) (by rw [deref_val, ez]; simpa [Near.of, nats, partShape] using f.1)
      (by rw [ez]; positivity) (by rw [deref_val, hl]; exact fun _ => held_lt) (by
        have := held_length (Facts.of c.tries.val[a.val].facts) (.of c.p) part.val r.val
        rw [← hl] at this; simpa [nats] using this)) fun o ho => ?_
    simp only [points, Want.of, e1, ho, deref_val, hl, ez, ← hy]; rfl
  | Outer a part r =>
    obtain ⟨ha, hpart, hs⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, e4⟩ := at_attempt hp h ha
    obtain ⟨-, f, -⟩ := near_fits e3 hpart
    obtain ⟨s, es, hs⟩ := spec_imp_exists (Proof.shape_spec (partKind part.val))
    have := shape_rows part.val
    have ei : s.inner.val = (partShape part.val).inner := by rw [partShape, ← hs]; rfl
    have ep : s.places.val = (partShape part.val).places := by rw [partShape, ← hs]; rfl
    unfold give.short
    step as ⟨t, ht⟩
    subst ht
    step with held_in a part r h1 hpart e4 as ⟨l, hl⟩
    step as ⟨x, hx⟩
    step with near_spec (hx ▸ e2) part as ⟨y, hy⟩
    simp only [kind_of part hpart, es, bind_tc_ok, profile.Shape.rows]
    step as ⟨z, hz⟩
    · have : System.Platform.numBits = 64 := W
      scalar_tac
    have ez : z.val = (partShape part.val).rows := by rw [hz, ei, ep, Nat.shiftRight_eq_div_pow]; rfl
    rw [← hy] at f
    refine spec_mono (outer_spec _ _ z (n := (partShape part.val).slots)
      (by rw [deref_val, ez]; simpa [Near.of, nats, partShape, Shape.rows] using f.1) (by rw [deref_val, hl]; exact fun _ => held_lt) (by
        have := held_length (Facts.of c.tries.val[a.val].facts) (.of c.p) part.val r.val
        rw [← hl] at this; simpa [nats] using this)) fun o ho => ?_
    simp only [points, Want.of, e1, ho, deref_val, hl, ez, ← hy]; rfl
  | Masks a part r =>
    obtain ⟨ha, hpart, hs⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, e4⟩ := at_attempt hp h ha
    obtain ⟨-, -, -, f, -⟩ := near_fits e3 hpart
    unfold give.short
    step as ⟨t, ht⟩
    subst ht
    step with held_in a part r h1 hpart e4 as ⟨l, hl⟩
    step as ⟨x, hx⟩
    step with near_spec (hx ▸ e2) part as ⟨y, hy⟩
    rw [← hy] at f
    have lz : y.zeta.val.length = (partShape part.val).slots := by simpa [Near.of, nats, partShape] using f.1
    refine spec_mono (gather_spec _ _ _ _ (by simp) (by rw [deref_val, deref_val, hl, lz]; exact fun _ => held_lt)) fun o ho => ?_
    rw [deref_val, deref_val, show (0#usize).val = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp [nats]), hl] at ho
    simp only [points, Want.of, e1, ho, ← hy]; rfl
  | _ => simp [Want.of, Want.ring] at hr

end Refine.Yedoma.Proof.Give
