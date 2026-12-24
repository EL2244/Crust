import Refine.Glaze.Proof.Base
/-! # The reader of messages -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Rd
end Rd
open Rd

/-- The reader has the bytes s left. -/
def Left (r : session.Reader) (s : Bytes) : Prop :=
  r.at.val ≤ r.b.length ∧ s = (bytes r.b.val).drop r.at.val
/-- A read gave what the parser gives on s, or Malformed if the parser fails. -/
def Parsed {α β : Type} (R : α → β → Prop) (p : Parse β) (s : Bytes) (r : session.Reader)
    (x : core.result.Result α session.Abort × session.Reader) : Prop :=
  x.2.b = r.b ∧ match p.run s with
  | some (y, s') => ∃ a, x.1 = .Ok a ∧ R a y ∧ Left x.2 s'
  | none => x.1 = .Err .Malformed

theorem Parsed.cases {α β : Type} {R : α → β → Prop} {p : Parse β} {s r x} (h : Parsed R p s r x) :
    (∃ a y s', p.run s = some (y, s') ∧ x.1 = .Ok a ∧ R a y ∧ Left x.2 s' ∧ x.2.b = r.b) ∨
    (p.run s = none ∧ x.1 = .Err .Malformed ∧ x.2.b = r.b) := by
  obtain ⟨h1, h2⟩ := h
  cases e : p.run s with
  | none => rw [e] at h2; exact .inr ⟨rfl, h2, h1⟩
  | some y => rw [e] at h2; obtain ⟨a, h3, h4, h5⟩ := h2; exact .inl ⟨a, y.1, y.2, rfl, h3, h4, h5, h1⟩
theorem Parsed.ok {α β : Type} {R : α → β → Prop} {p : Parse β} {s r y s' a r'} (e : p.run s = some (y, s')) (h : R a y)
    (hl : Left r' s') (hb : r'.b = r.b) : Parsed R p s r (.Ok a, r') := ⟨hb, by rw [e]; exact ⟨a, rfl, h, hl⟩⟩
theorem Parsed.err {α β : Type} {R : α → β → Prop} {p : Parse β} {s r r'} (e : p.run s = none) (hb : r'.b = r.b) :
    Parsed R p s r (.Err .Malformed, r') := ⟨hb, by rw [e]⟩

theorem Rd.run_map {α β : Type} (f : α → β) (p : Parse α) (s : Bytes) :
    (f <$> p).run s = (p.run s).map fun x => (f x.1, x.2) := by
  simp only [StateT.run_map]; rfl
theorem Rd.run_bind {α β : Type} (p : Parse α) (f : α → Parse β) (s : Bytes) :
    (p >>= f).run s = (p.run s).bind fun x => (f x.1).run x.2 := by
  simp only [StateT.run_bind]; rfl
theorem Rd.all_bind_some {α β : Type} {p : Parse α} {s y s'} (e : p.run s = some (y, s')) (f : α → Parse β) :
    (p >>= f).all s = (f y).all s' := by
  simp only [Parse.all, run_bind, e, Option.bind_some]
theorem Rd.all_bind_none {α β : Type} {p : Parse α} {s} (e : p.run s = none) (f : α → Parse β) :
    (p >>= f).all s = .error .malformed := by
  simp only [Parse.all, run_bind, e, Option.bind_none]
theorem Rd.all_pure {α : Type} (x : α) (s : Bytes) : (pure x : Parse α).all s = if s = [] then .ok x else .error .malformed := by
  cases s <;> rfl
/-- The form in which the tactic step leaves pure. -/
theorem Rd.all_pure' {α : Type} (x : α) (s : Bytes) : Parse.all (StateT.pure x) s = if s = [] then .ok x else .error .malformed :=
  all_pure x s
theorem Rd.all_some {α : Type} {p : Parse α} {s y s'} (e : p.run s = some (y, s')) :
    p.all s = if s' = [] then .ok y else .error .malformed := by
  cases s' <;> simp [Parse.all, e]
theorem Rd.all_none {α : Type} {p : Parse α} {s} (e : p.run s = none) : p.all s = .error .malformed := by
  simp [Parse.all, e]
theorem Rd.run_take (n : ℕ) (s : Bytes) : (Parse.take n).run s = if n ≤ s.length then some (s.take n, s.drop n) else none := rfl
theorem Rd.take_some {n s x s'} (h : (Parse.take n).run s = some (x, s')) : n ≤ s.length ∧ x = s.take n ∧ s' = s.drop n := by
  rw [run_take] at h
  split at h
  · cases h; exact ⟨‹_›, rfl, rfl⟩
  · cases h
theorem Rd.take_length {n s x s'} (h : (Parse.take n).run s = some (x, s')) : x.length = n := by
  obtain ⟨h1, rfl, -⟩ := take_some h
  simp [h1]

theorem Rd.branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem Rd.branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem Rd.residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem reader_new_spec' (b : Slice U8) : session.Reader.new b ⦃ r => r.b = b ∧ r.at.val = 0 ∧ Left r (bytes b.val) ⦄ := by
  simp only [session.Reader.new, spec_ok, Left]
  exact ⟨trivial, rfl, by simp, by simp⟩
theorem reader_new_spec (b : Slice U8) (_ : b.length < 2 ^ 32) :
    session.Reader.new b ⦃ r => r.b = b ∧ r.at.val = 0 ∧ Left r (bytes b.val) ⦄ := reader_new_spec' b

theorem take_spec {r s} (h : Left r s) (n : Usize) :
    session.Reader.take r n ⦃ x => Parsed (fun a y => bytes a.val = y) (Parse.take n.val) s r x ⦄ := by
  obtain ⟨h1, rfl⟩ := h
  have big : r.b.val.length ≤ Usize.max := by scalar_tac
  unfold session.Reader.take
  step as ⟨i, hi⟩
  have hl : ((bytes r.b.val).drop r.at.val).length = i.val := by simp [hi]
  split
  · rename_i c
    refine (spec_ok _).2 (Parsed.err ?_ rfl)
    rw [run_take, if_neg (by scalar_tac)]
  · rename_i c
    step as ⟨j, hj⟩
    step as ⟨x, hx1, hx2⟩
    step as ⟨k, hk⟩
    refine Parsed.ok (by rw [run_take, if_pos (by scalar_tac)]) ?_ ⟨by scalar_tac, ?_⟩ rfl
    · rw [hx1, List.slice, bytes_take, bytes_drop, show j.val - r.at.val = n.val by omega]
    · simp [hk]

theorem array_spec {r s} (h : Left r s) (K : Usize) :
    session.Reader.array K r ⦃ x => Parsed (fun a y => bytes a.val = y) (Parse.take K.val) s r x ⦄ := by
  unfold session.Reader.array
  step as ⟨t, back, ht, hback⟩
  step with take_spec h as ⟨x, r', hx⟩
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok]
    have hl : a.length = K.val := by have := take_length e; rw [← h2] at this; simpa using this
    step as ⟨u, hu⟩
    refine Parsed.ok e ?_ h3 h4
    rw [← h2, hback, hu]; simp [hl]
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err e h4

theorem u16_spec {r s} (h : Left r s) : session.Reader.u16 r ⦃ x => Parsed (fun a y => a.val = y) (Parse.num 2) s r x ⦄ := by
  unfold session.Reader.u16
  step with array_spec h as ⟨x, r', hx⟩
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok, lift, spec_ok]
    exact Parsed.ok (by rw [Parse.num, run_map, show (Parse.take 2).run s = _ from e]; rfl) (by rw [u16_from_le, h2]) h3 h4
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err (by rw [Parse.num, run_map, show (Parse.take 2).run s = _ from e]; rfl) h4

theorem u32_spec {r s} (h : Left r s) : session.Reader.u32 r ⦃ x => Parsed (fun a y => a.val = y) (Parse.num 4) s r x ⦄ := by
  unfold session.Reader.u32
  step with array_spec h as ⟨x, r', hx⟩
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok, lift, spec_ok]
    exact Parsed.ok (by rw [Parse.num, run_map, show (Parse.take 4).run s = _ from e]; rfl) (by rw [u32_from_le, h2]) h3 h4
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err (by rw [Parse.num, run_map, show (Parse.take 4).run s = _ from e]; rfl) h4

theorem Rd.range_push {α : Type} (f : ℕ → α) (k : ℕ) : (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  rw [List.range_succ, List.map_append]; rfl

theorem Rd.arrays_loop_spec (hw : Words64) {K : Usize} (r : session.Reader) (b : Slice U8) (n : Usize) (hb : b.length = n.val * K.val)
    (hn : n.val * K.val < 2 ^ 60) (out : Vec (Std.Array U8 K)) (ho : out.val = []) :
    session.Reader.arrays_loop ⟨0#usize, n⟩ r b out ⦃ x => x.1 = r.b ∧ x.2.1 = r.at ∧
      strs x.2.2.val = (List.range n.val).map fun i => ((bytes b.val).drop (K.val * i)).take K.val ⦄ := by
  have big := hw.max
  unfold session.Reader.arrays_loop
  refine index_loop _ (fun k (v : Vec (Std.Array U8 K)) =>
    strs v.val = (List.range k).map fun i => ((bytes b.val).drop (K.val * i)).take K.val) _ _ _ _ (by simp) (by simp [ho, strs]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa [strs] using congrArg List.length hv
    have h1 : (i.val + 1) * K.val ≤ n.val * K.val := Nat.mul_le_mul_right _ hi
    have h2 : (i.val + 1) * K.val = i.val * K.val + K.val := by ring
    have h3 := n.hBounds
    simp only [session.Reader.arrays_loop.body, e, bind_tc_ok]
    step as ⟨t, back, ht, hback⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e4 : i3.val = i1.val + K.val := by rw [e3, e2, e1, h2]
    step as ⟨x, hx1, hx2⟩
    have : x.length = K.val := by omega
    have ht' : t.length = x.length := by rw [this, Slice.length, ht]; simp
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [range_push, ← hv, hw, strs, List.map_append, strs]
    congr 1
    simp only [List.map_cons, List.map_nil, hback, hu, List.cons.injEq, and_true]
    rw [Array.from_slice_val _ _ (by simpa using this), hx1, List.slice, bytes_take, bytes_drop, e4, e1, Nat.mul_comm]
    simp
  · intro it it' v e hv
    simp only [session.Reader.arrays_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hv⟩

theorem arrays_spec (hw : Words64) {r s} (h : Left r s) (K n : Usize) (hn : n.val * K.val < 2 ^ 60) :
    session.Reader.arrays K r n ⦃ x => Parsed (fun a y => strs a.val = y) (Parse.many K.val n.val) s r x ⦄ := by
  have big := hw.max
  unfold session.Reader.arrays
  step as ⟨m, hm⟩
  step with take_spec h as ⟨x, r', hx⟩
  rw [hm] at hx
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok]
    have hl : a.length = n.val * K.val := by have := take_length e; rw [← h2] at this; simpa using this
    step with arrays_loop_spec hw r' a n hl hn (alloc.vec.Vec.with_capacity _ n) rfl as ⟨b1, a1, v, q1, q2, q3⟩
    subst q1 q2
    exact Parsed.ok (by rw [Parse.many, run_map, e]; rfl) (by rw [q3, h2]) h3 h4
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err (by rw [Parse.many, run_map, e]; rfl) h4

theorem many_length {w n s x s'} (h : (Parse.many w n).run s = some (x, s')) : x.length = n ∧ ∀ b ∈ x, b.length = w := by
  rw [Parse.many, run_map] at h
  obtain ⟨⟨y, t⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have hl := take_length e
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left _ (List.mem_range.1 hi)
  rw [List.length_take, List.length_drop, hl, Nat.mul_comm n w]
  rw [Nat.mul_succ] at this
  omega

theorem parties_spec (hw : Words64) {r s} (h : Left r s) (n : Usize) (hn : n.val < 2 ^ 50) : session.Reader.parties r n ⦃ x =>
    Parsed (fun a y => nats a.val = y) ((·.map number) <$> Parse.many 2 n.val) s r x ⦄ := by
  have big := hw.max
  unfold session.Reader.parties
  step with arrays_spec hw h 2#usize n (by scalar_tac) as ⟨x, r', hx⟩
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok]
    have hl : a.val.length = n.val := by have := (many_length e).1; rw [← h2] at this; simpa [strs] using this
    have loop : session.Reader.parties_loop ⟨0#usize, n⟩ r' a (alloc.vec.Vec.with_capacity Usize n) ⦃ x =>
        x.1 = r'.b ∧ x.2.1 = r'.at ∧ nats x.2.2.val = (strs a.val).map number ⦄ := by
      unfold session.Reader.parties_loop
      refine index_loop _ (fun k (v : Vec Usize) => nats v.val = ((strs a.val).take k).map number) _ _ _ _ (by simp)
        (by simp [nats]) ?_ ?_
      · intro i it it' v hi e hv
        have hv' : v.val.length = i.val := by have := congrArg List.length hv; simp [strs] at this; omega
        simp only [session.Reader.parties_loop.body, e, bind_tc_ok]
        step as ⟨u, hu⟩
        step as ⟨j, hj⟩
        step as ⟨k, hk⟩
        step as ⟨w, hw⟩
        refine ⟨w, rfl, ?_⟩
        have ej : j.val = number (bytes u.val) := by rw [← fromLE_toNat]; exact congrArg BitVec.toNat hj
        have ek : k.val = number (bytes u.val) := by rw [hk, ← ej]; scalar_tac
        rw [hw, nats_append, hv, List.take_add_one, List.map_append]
        congr 1
        simp [strs, nats, ek, hu, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]
      · intro it it' v e hv
        simp only [session.Reader.parties_loop.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
        rw [hv, List.take_of_length_le (by simp [strs, hl])]
    step with loop as ⟨b1, a1, v, q1, q2, q3⟩
    subst q1 q2
    exact Parsed.ok (by rw [run_map, show (Parse.many 2 n.val).run s = _ from e]; rfl) (by rw [q3, h2]) h3 h4
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err (by rw [run_map, show (Parse.many 2 n.val).run s = _ from e]; rfl) h4

theorem Rd.run_elements (n : ℕ) (s : Bytes) : (Parse.elements n).run s = ((Parse.many 6 n).run s).bind fun x =>
    if ∀ v ∈ x.1.map number, v < Moulin.P then some ((x.1.map number).map Nat.cast, x.2) else none := by
  rw [Parse.elements, run_bind]
  congr 1
  funext x
  dsimp only
  split <;> rfl
theorem elements_length {n s x s'} (h : (Parse.elements n).run s = some (x, s')) : x.length = n := by
  rw [run_elements] at h
  obtain ⟨⟨y, t⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; simpa using (many_length e).1
  · cases h

theorem Rd.FP_val : session.FP_BYTES.val = 6 := by simp [session.FP_BYTES]

theorem Rd.fps_loop_spec (hw : Words64) (r : session.Reader) (b : Slice U8) (n : Usize) (hb : b.length = n.val * 6)
    (hn : n.val < 2 ^ 50) (out : Vec Fp) (ho : out.val = []) :
    let l := (List.range n.val).map fun i => number (((bytes b.val).drop (6 * i)).take 6)
    session.Reader.fps_loop ⟨0#usize, n⟩ r b out true ⦃ x => x.1 = r.b ∧ x.2.1 = r.at ∧
      Holds x.2.2.1.val (l.map Nat.cast) ∧ (x.2.2.2 = true ↔ ∀ v ∈ l, v < Moulin.P) ⦄ := by
  have big := hw.max
  have six := FP_val
  intro l
  unfold session.Reader.fps_loop
  refine index_loop _ (fun k (v : Vec Fp × Bool) =>
    let l := (List.range k).map fun i => number (((bytes b.val).drop (6 * i)).take 6)
    Holds v.1.val (l.map Nat.cast) ∧ (v.2 = true ↔ ∀ v ∈ l, v < Moulin.P)) _ _ _ _ (by simp)
    ⟨by simpa [ho] using Holds.nil, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, c⟩ hi e ⟨hv, hc⟩
    have hl : v.val.length = i.val := by simpa using hv.length
    simp only [session.Reader.fps_loop.body, e, bind_tc_ok]
    step as ⟨t, back, ht1, ht2, hback⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, hx1, hx2⟩
    rw [six] at e1 e3 ht2
    have ht' : t.length = x.length := by omega
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨p, hp⟩
    step as ⟨f, hf1, hf2⟩
    step as ⟨w, hw⟩
    have ez : z.val = number (((bytes b.val).drop (6 * i.val)).take 6) := by
      have x6 : x.val.length = 6 := show x.length = 6 by omega
      have : z.val = number (bytes (back u).val) := by rw [← fromLE_toNat]; exact congrArg BitVec.toNat hz
      rw [this, hback, hu, show (Array.repeat 8#usize 0#u8).val.setSlice! 0 x.val = x.val ++ List.replicate 2 0#u8 by
        simp [List.setSlice!, x6], bytes_append, show bytes (List.replicate 2 0#u8) = List.replicate 2 0 from rfl, number_zeros,
        hx1, List.slice, bytes_take, bytes_drop, show i3.val - i1.val = 6 by omega, e1, Nat.mul_comm]
    refine ⟨(w, c && decide (z < p)), rfl, ?_, ?_⟩
    · rw [range_push, List.map_append, hw]
      exact hv.push hf1 (by rw [hf2, ez])
    · rw [range_push, List.forall_mem_append, ← hc, List.forall_mem_singleton, ← ez, ← hp]
      simp
  · rintro it it' ⟨v, c⟩ e hv
    simp only [session.Reader.fps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hv⟩

theorem fps_spec (hw : Words64) {r s} (h : Left r s) (n : Usize) (hn : n.val < 2 ^ 50) :
    session.Reader.fps r n ⦃ x => Parsed (fun a y => Holds a.val y) (Parse.elements n.val) s r x ⦄ := by
  have big := hw.max
  have six := FP_val
  unfold session.Reader.fps
  step as ⟨m, hm⟩
  step with take_spec h as ⟨x, r', hx⟩
  rw [hm, six] at hx
  rcases hx.cases with ⟨a, y, s', e, h1, h2, h3, h4⟩ | ⟨e, h1, h4⟩ <;> dsimp only at h1 <;> subst h1
  · simp only [branch_ok, bind_tc_ok]
    have hl : a.length = n.val * 6 := by have := take_length e; rw [← h2] at this; simpa using this
    step with fps_loop_spec hw r' a n hl hn (alloc.vec.Vec.with_capacity _ n) rfl as ⟨b1, a1, v, c, q1, q2, q3, q4⟩
    subst q1 q2 h2
    have e' : (Parse.many 6 n.val).run s = some ((List.range n.val).map fun i => ((bytes a.val).drop (6 * i)).take 6, s') := by
      rw [Parse.many, run_map, e]; rfl
    split
    · rename_i hc
      refine (spec_ok _).2 (Parsed.ok ?_ q3 h3 h4)
      rw [run_elements, e', Option.bind_some, List.map_map]; exact if_pos (q4.1 hc)
    · rename_i hc
      refine (spec_ok _).2 (Parsed.err ?_ h4)
      rw [run_elements, e', Option.bind_some, List.map_map]; exact if_neg fun c => hc (q4.2 c)
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Parsed.err (by rw [run_elements, Parse.many, run_map, e]; rfl) h4

theorem done_spec {r s} (h : Left r s) : session.Reader.done r ⦃ x => x = if s = [] then .Ok () else .Err .Malformed ⦄ := by
  obtain ⟨h1, rfl⟩ := h
  unfold session.Reader.done
  dsimp only
  split
  · rename_i c
    rw [spec_ok, if_pos (List.drop_eq_nil_of_le (by simp; scalar_tac))]
  · rename_i c
    rw [spec_ok, if_neg]
    rw [List.drop_eq_nil_iff]; simp; scalar_tac

end Refine.Glaze
