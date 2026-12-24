import Refine.Yedoma.Proof.Batch.Base
/-! # The code forms the images of the parts of attempts -/
namespace Refine.Yedoma.Proof.Batch.Round
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

omit X in
theorem flat_two {β γ : Type} (f : β → List γ) (h : ∀ x, (f x).length = 2) (l : List β) (a i : ℕ) (hi : i < 2) :
    (l.flatMap f)[2 * a + i]? = l[a]?.bind fun x => (f x)[i]? := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases a with
    | zero => rw [List.getElem?_append_left (by rw [h]; omega)]; simp
    | succ a => rw [List.getElem?_append_right (by rw [h]; omega), h, show 2 * (a + 1) + i - 2 = 2 * a + i by omega, ih]; simp
omit X in
theorem mapM_some {β γ : Type} {g : β → Option γ} {l : List β} {m : List γ} : l.mapM g = some m ↔ List.Forall₂ (g · = some ·) l m := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons x l ih =>
    cases m with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons y m => simp [List.mapM_cons, Option.bind_eq_some_iff, ih]
omit X in
theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (x y : Option α) (f : α → Option β) :
    (if p then x.bind f else y.bind f) = (if p then x else y).bind f := by split <;> rfl
omit X in
theorem low_val : profile.LOW.val = 1536 := by simp [profile.LOW]
omit X in
/-- One image for each attempt. -/
theorem images_parts {b : Mind} {A first count f l} (e : b.images A first count f = some l) : ∃ m : List (List ℕ), l = m.flatten ∧
    m.length = count ∧ ∀ k (h : k < m.length), ∃ x y u v, b.part (first + k) 0 = some x ∧ b.part (first + k) 1 = some y ∧
      f x = some u ∧ f y = some v ∧ times A u v = some m[k] := by
  obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have e := mapM_some.1 e'
  have hl : m.length = count := by simpa using e.length_eq.symm
  refine ⟨m, rfl, hl, fun k h => ?_⟩
  have := e.get (i := k) (by simpa using hl ▸ h) h
  simp only [List.get_eq_getElem, List.getElem_range', one_mul, Option.bind_eq_bind, Option.bind_eq_some_iff] at this
  obtain ⟨x, hx, u, hu, y, hy, v, hv, e⟩ := this
  exact ⟨x, y, u, v, hx, hy, hu, hv, e⟩
omit X in
theorem take_flat {m : List (List ℕ)} (h : ∀ k (hk : k < m.length), m[k].length = 1536) (k : ℕ) : (m.take k).flatten.length ≤ 1536 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m.length
    · rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.length_append, List.flatten_singleton, h k hk]; omega
    · rw [List.take_of_length_le (by omega)]; rw [List.take_of_length_le (by omega)] at ih; omega

omit X in
theorem subtract_spec (B : Below) {l} (p : profile.Profile) (count k : Usize) (x form : Slice U32) (hp : (Profile.of p).Valid)
    (hc : count.val ≤ 64) (hk : k.val < count.val)
    (e : subtract (nats x.val) (rounded (.of p) count.val k.val) (nats form.val) = some l) :
    batch.subtract p count k x form ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨⟨⟨hl, hx⟩, hf, hr⟩, rfl⟩ := given_eq.1 e
  simp only [nats, List.length_map] at hl hr
  unfold batch.subtract batch.subtract_loop
  refine spec_mono (fold_loop _ (nats ·.val) (fun out n => out.set (rounded (.of p) count.val k.val n)
      (((nats x.val)[n]! + q / 2 + q - out[rounded (.of p) count.val k.val n]!) % q))
    (fun _ s => s.val.length = form.val.length ∧ Under q (nats s.val)) 0#usize profile.LOW form (by simp) ⟨rfl, hf⟩ ?_ ?_)
    fun r h => by simpa [low_val, List.range_eq_range'] using h.1
  · rintro n it it' s - hn nx ⟨h1, h2⟩
    rw [low_val] at hn
    simp only [batch.subtract_loop.body, nx, bind_tc_ok]
    step with (B.replies B.words).1 p count k n hp hc hk hn as ⟨lane, hlane⟩
    have hlt : lane.val < s.val.length := by rw [hlane, h1]; exact hr _ hn
    have qv := Mldsa.Q_val
    have qn : q = 8380417 := rfl
    step as ⟨v, hv⟩
    have hvq : v.val < q := hx _ (by rw [hv]; exact List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    step as ⟨half, hh⟩
    step with Mldsa.add_spec v half hvq (by omega) as ⟨i2, b2, e2⟩
    step as ⟨w, hw⟩
    have hwq : w.val < q := h2 _ (by rw [hw]; exact List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    step with Mldsa.sub_spec i2 w b2 hwq as ⟨i4, b4, e4⟩
    step as ⟨s', hs'⟩
    have val : i4.val = (v.val + q / 2 + q - w.val) % q := by
      have : ((i4.val : ℕ) : ZMod q) = ((v.val + q / 2 + q - w.val : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rw [e4, e2, hh, qv, ← qn, add_zero]
      rw [← Nat.mod_eq_of_lt b4]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
    refine ⟨_, rfl, ?_, by simp [hs', h1], ?_⟩
    · rw [hs', ← hlane]
      simp only [Slice.set_val_eq, nats, List.map_set, val]
      congr 3
      · rw [hv, getElem!_pos _ _ (by simpa using hl ▸ hn)]; simp
      · rw [hw, getElem!_pos _ _ (by simpa using hlt)]; simp
    · intro a ha
      simp only [hs', Slice.set_val_eq, nats, List.map_set] at ha
      rcases List.mem_or_eq_of_mem_set ha with h | rfl
      · exact h2 a h
      · exact b4
  · intro it it' s nx
    simp [batch.subtract_loop.body, nx]

omit X in
theorem times_vec {A : Matrix} {l} {a : mldsa.ring.Matrix} (ha : Mldsa.IsMatrix a A) (u v out : alloc.vec.Vec U32)
    (h : times A (nats u.val) (nats v.val) = some l) (room : out.val.length < 2 ^ 31) :
    batch.times a u.deref v.deref out ⦃ r => nats r.val = nats out.val ++ l ⦄ := times_spec a _ _ out ha (by simpa using h) room

variable (B : Below) {c : batch.Batch} {b : Mind} (h : Is c b) {A : Matrix} {a : mldsa.ring.Matrix} (ha : Mldsa.IsMatrix a A)
include h in
theorem of_spec {x} (k i : Usize) (hi : i.val < 2) (e : b.part k.val i.val = some x) : batch.Batch.of c k i ⦃ r => Held.of r = x ⦄ := by
  obtain ⟨-, -, -, hh, hn, -⟩ := h.is
  dsimp only at hh hn
  simp only [Mind.part, Option.bind_eq_bind, Option.bind_eq_some_iff, ← hh, ← hn] at e
  obtain ⟨y, e1, l, e2, e3⟩ := e
  rw [flat_two _ (by simp [Deal.pairs]) _ _ _ hi, Option.bind_eq_some_iff] at e1
  obtain ⟨z, ez, e1⟩ := e1
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ez
  simp only [Deal.pairs, List.getElem?_map, Option.map_eq_some_iff] at e1 e2
  obtain ⟨w, ew, rfl⟩ := e1
  obtain ⟨v, ev, rfl⟩ := e2
  obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 ew
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.1 ev
  simp only [List.getElem?_map, Option.map_eq_some_iff] at e3
  obtain ⟨u, eu, rfl⟩ := e3
  obtain ⟨hu, rfl⟩ := List.getElem?_eq_some_iff.1 eu
  unfold batch.Batch.of
  step as ⟨a1, h1⟩
  subst h1
  step as ⟨x1, x2, h2⟩
  obtain ⟨rfl, rfl⟩ : x1 = _ ∧ x2 = _ := ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  step as ⟨v, h3⟩
  subst h3
  step as ⟨r, h4⟩
  rw [h4]

include h ha
theorem led_values_spec {l} (first count : Usize) (hs : first.val + count.val ≤ 64)
    (e : b.images A first.val count.val (some ·.own) = some l) : batch.Batch.led_values c a first count ⦃ r => Deal.secret r = l ⦄ := by
  obtain ⟨m, rfl, hl, hm⟩ := images_parts e
  have := low_val
  have := usize_big
  unfold batch.Batch.led_values batch.Batch.led_values_loop
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  step as ⟨i1, h1⟩
  refine span_loop stepsSize _ (fun k s => Deal.secret s = (m.take (k - first.val)).flatten) _ _ _ _
    (by simp [Deal.secret, hz, alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro k it it' s h2 h3 nx hs
    obtain ⟨x, y, u, v, ex, ey, eu, ev, et⟩ := hm (k.val - first.val) (by omega)
    rw [show first.val + (k.val - first.val) = k.val by omega] at ex ey
    cases eu; cases ev
    have room := take_flat (fun k hk => let ⟨_, _, _, _, _, _, _, _, e⟩ := hm k hk; (times_facts e).1) (k.val - first.val)
    rw [← hs] at room
    simp only [batch.Batch.led_values_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with of_spec h k 0#usize (by simp) ex as ⟨x', hx'⟩
    step with of_spec h k 1#usize (by simp) ey as ⟨y', hy'⟩
    subst hx' hy'
    step with times_vec ha x'.own.val y'.own.val s.val et (by simp [Deal.secret, nats] at room; omega) as ⟨o, ho⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [show k.val + 1 - first.val = k.val - first.val + 1 by omega, List.take_succ_eq_append_getElem (by omega), List.flatten_append, ← hs]
    simpa [Deal.secret] using ho
  · intro it it' s nx hs
    simp only [batch.Batch.led_values_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by omega)]⟩
theorem led_points_spec {l} (first count w : Usize) (hs : first.val + count.val ≤ 64)
    (e : b.images A first.val count.val (·.summands[w.val]?) = some l) : batch.Batch.led_points c a first count w ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨m, rfl, hl, hm⟩ := images_parts e
  have := low_val
  have := usize_big
  unfold batch.Batch.led_points batch.Batch.led_points_loop
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine span_loop stepsSize _ (fun k s => nats s.val = (m.take (k - first.val)).flatten) _ _ _ _
    (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro k it it' s h2 h3 nx hs
    obtain ⟨x, y, u, v, ex, ey, eu, ev, et⟩ := hm (k.val - first.val) (by omega)
    rw [show first.val + (k.val - first.val) = k.val by omega] at ex ey
    have room := take_flat (fun k hk => let ⟨_, _, _, _, _, _, _, _, e⟩ := hm k hk; (times_facts e).1) (k.val - first.val)
    rw [← hs] at room
    simp only [batch.Batch.led_points_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with of_spec h k 0#usize (by simp) ex as ⟨x', hx'⟩
    subst hx'
    simp only [Held.of, List.getElem?_map, Option.map_eq_some_iff] at eu
    obtain ⟨u', eu, rfl⟩ := eu
    obtain ⟨hu, rfl⟩ := List.getElem?_eq_some_iff.1 eu
    step as ⟨v1, h1'⟩
    step with of_spec h k 1#usize (by simp) ey as ⟨y', hy'⟩
    subst hy'
    simp only [Held.of, List.getElem?_map, Option.map_eq_some_iff] at ev
    obtain ⟨v', ev, rfl⟩ := ev
    obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.1 ev
    step as ⟨v3, h3'⟩
    subst h1' h3'
    step with times_vec ha _ _ s et (by simp [nats] at room; omega) as ⟨o, ho⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [show k.val + 1 - first.val = k.val - first.val + 1 by omega, List.take_succ_eq_append_getElem (by omega), List.flatten_append, ← hs]
    simpa using ho
  · intro it it' s nx hs
    simp only [batch.Batch.led_points_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by omega)]⟩
include B in
theorem minus_spec {x l} (first count k : Usize) (form : Slice U32) (hs : first.val + count.val ≤ 64) (hk : k.val < count.val)
    (e : b.images A (first.val + k.val) 1 (some ·.y) = some x) (e' : subtract x (rounded b.p count.val k.val) (nats form.val) = some l) :
    batch.Batch.minus c a (first, count, k) form ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨m, rfl, hl, hm⟩ := images_parts e
  obtain ⟨x, y, u, v, ex, ey, eu, ev, et⟩ := hm 0 (by omega)
  cases eu; cases ev
  obtain ⟨m0, rfl⟩ := List.length_eq_one_iff.1 hl
  have hp : b.p = .of c.layout.profile := congrArg Layout.profile h.is.2.1.2
  have := usize_big
  simp only [batch.Batch.minus, zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨i, hi⟩
  step with of_spec h i 0#usize (by simp) (by rw [hi]; exact ex) as ⟨x', hx'⟩
  step as ⟨i1, hi1⟩
  step with of_spec h i1 1#usize (by simp) (by rw [hi1]; exact ey) as ⟨y', hy'⟩
  subst hx' hy'
  step with times_vec ha x'.y.val y'.y.val (alloc.vec.Vec.with_capacity U32 profile.LOW) et (by simp [alloc.vec.Vec.with_capacity]) as ⟨o, ho⟩
  refine subtract_spec B _ _ _ _ _ (hp ▸ h.formed.1) (by omega) hk ?_
  rw [← hp, ← e']
  simpa [alloc.vec.Vec.with_capacity, nats] using congrArg (subtract · _ _) ho

end Refine.Yedoma.Proof.Batch.Round
