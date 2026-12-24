import Refine.MoulinMajorityFull.Proof.Task
open Common MoulinMajority
open _root_.Rust moulin_majority_full.task
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
open Refine.MoulinMajorityFull.Early (span_loop stepsSize)

theorem Code.byte_spec (s : Slice U8) : task.byte s ⦃ r => r.elim (s.val.length ≠ 1) fun c => bytes s.val = [Rust.byte c] ⦄ := by
  unfold task.byte
  dsimp only
  split
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (show s.val.length = 1 by ((try simp only [nums] at *) <;> omega))
    step as ⟨c, hc⟩
    simp [hc, hx]
  · exact (spec_ok _).2 (by show s.val.length ≠ 1; ((try simp only [nums] at *) <;> omega))
theorem Code.narrowed_spec (w : Slice U8) : task.narrowed w ⦃ r =>
    r.elim (∀ c l, bytes w.val ≠ c :: spaced l) fun v => ∃ c l, bytes v.val = c :: l ∧ bytes w.val = c :: spaced l ⦄ := by
  have := usize_big
  have := w.property
  unfold task.narrowed task.narrowed_loop
  step as ⟨i, hi⟩
  split
  · refine (spec_ok _).2 fun c l e => ?_
    have := congrArg List.length e
    rw [List.length_cons, spaced_length] at this
    ((try simp only [nums] at *) <;> omega)
  have odd : w.val.length % 2 = 1 := by ((try simp only [nums] at *) <;> omega)
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  · rw [with_capacity_val, List.length_nil]; omega
  step as ⟨n, hn⟩
  have en : w.val.length = 2 * n.val + 1 := by ((try simp only [nums] at *) <;> omega)
  have first : (bytes w.val).take 1 = [Rust.byte c] := by
    rw [← bytes_take, List.take_succ_eq_append_getElem (by omega), hc]; rfl
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec U8) => ∃ l, bytes o.val = Rust.byte c :: l ∧ l.length = k ∧
    (bytes w.val).take (2 * k + 1) = Rust.byte c :: spaced l) _ _ _ _ ⟨[], by rw [hv]; rfl, rfl, first⟩ ?_ ?_
  · rintro k it it' o - hk e ⟨l, ho, ll, hl⟩
    have lo : o.val.length = k.val + 1 := by rw [← bytes_length, ho, List.length_cons, ll]
    simp only [task.narrowed_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have ey : y.val = 2 * k.val + 1 + 1 := by omega
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, fun c' l' e => ?_⟩)
      have := vb_getD (l := w.val) (i := y.val) (by omega)
      rw [← hz, e, ey, List.getD_cons_succ, spaced_odd] at this
      change 0 = _ at this
      ((try simp only [nums] at *) <;> omega)
    step as ⟨x', hx'⟩
    step as ⟨y', hy'⟩
    step as ⟨z', hz'⟩
    step as ⟨o', ho'⟩
    have ey' : y'.val = 2 * k.val + 1 := by omega
    refine .inl ⟨_, rfl, l ++ [Rust.byte z'], by rw [ho', bytes_append, ho]; rfl, by simp [ll], ?_⟩
    have zero : z = 0#u8 := by ((try simp only [nums] at *) <;> omega)
    rw [spaced_snoc, ← List.cons_append, ← hl, ← bytes_take, ← bytes_take, show 2 * (k.val + 1) + 1 = 2 * k.val + 1 + 1 + 1 by omega,
      List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega), List.append_assoc, bytes_append]
    simp only [← ey, ← ey', ← hz, ← hz', zero]
    rfl
  · rintro it it' o e ⟨l, ho, -, hl⟩
    simp only [task.narrowed_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, _, l, ho, by rwa [List.take_of_length_le (by simp; omega)] at hl⟩
theorem Code.wide_bind (w : Slice U8) {β : Type} {f : alloc.vec.Vec U8 → Result (Option β)} {post : Option β → Prop}
    (no : (∀ l, Rising l → widened l ≠ bytes w.val) → (ok none : Result (Option β)) ⦃ post ⦄)
    (yes : ∀ v, Rising (nats v.val) → widened (nats v.val) = bytes w.val → f v ⦃ post ⦄) :
    (do let o ← task.narrowed w
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | .Continue v => do
          let o1 ← task.rising (alloc.vec.Vec.deref v)
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | .Continue v1 => f v1
          | .Break r => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β r
        | .Break r => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β r) ⦃ post ⦄ := by
  refine spec_bind (narrowed_spec w) fun o ho => ?_
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact no fun l hl e => ho _ _ (e.symm.trans (widened_eq hl.2.2))
  obtain ⟨c, l, hv, hw⟩ := ho
  refine spec_bind (rising_spec _) fun o ho => ?_
  rw [deref_val, hv] at ho
  rcases o with _ | v1 <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · refine no fun s hs e => theOne_eq_none.1 ho.symm s ⟨hs, ?_⟩
    rw [hw, widened_eq hs.2.2, List.cons.injEq] at e
    rw [counted_cons, e.1, spaced_inj e.2]
  · obtain ⟨hs, e⟩ := risingIn_eq_some.1 ho.symm
    rw [counted_cons, List.cons.injEq] at e
    exact yes v1 hs (by rw [widened_eq hs.2.2, hw, e.1, e.2])

def Code.Gives (p : List Bytes) (o : Option task.Task) : Prop :=
  o.elim (∀ a : Asked, a.Fits → a.parts ≠ p) fun t => (asked t).Fits ∧ (asked t).parts = p
section
variable {b : Slice U8} {l : Slice hash.Span} {more : List Bytes} (tries : U8) (roster : Array U8 64#usize)
theorem Code.len_of {s : Slice U8} {y : Bytes} (e : bytes s.val = y) : s.val.length = y.length := by rw [← e, bytes_length]
theorem Code.key_generation_spec {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [1], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.key_generation tries roster b l ⦃ o => Gives ([version, [1], [Rust.byte tries], bytes roster.val, p4, p5] ++ more) o ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [1], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ MoulinMajority.counted a.parties = p4 ∧ [] = p5 ∧ [] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, -, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    obtain ⟨rfl, rfl, rfl⟩ : x = none ∧ y = none ∧ z = none := by simpa using c
    exact ⟨h, by simpa using e⟩
  unfold task.Task.key_generation
  dsimp only
  split
  · exact (spec_ok _).2 fun a h e => by rw [← (known a h e).2.2.2] at ll; ((try simp only [nums] at *) <;> omega)
  obtain rfl : more = [] := List.length_eq_zero_iff.1 (by ((try simp only [nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => ?_
  step as ⟨e, he⟩
  split
  swap
  · next no => exact (spec_ok _).2 fun a h e => no (by simp [he, bytes_injective (a₂ := []) (e5.trans (known a h e).2.2.1.symm)])
  next yes =>
  obtain rfl : p5 = [] := by rw [← e5, show s5.val = [] by simpa [yes] using he]; rfl
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => spec_bind (rising_spec s4) fun o ho => ?_
  rw [e4] at ho
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => theOne_eq_none.1 ho.symm _ ⟨(known a h e).1, (known a h e).2.1⟩
  obtain ⟨hs, rfl⟩ := risingIn_eq_some.1 ho.symm
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (Asked.of_key (by simp) hs _)
theorem Code.batch_spec {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [2], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.batch tries roster b l ⦃ o => Gives ([version, [2], [Rust.byte tries], bytes roster.val, p4, p5] ++ more) o ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [2], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ MoulinMajority.counted a.parties = p4 ∧ p5.length = 64 ∧ ∃ y, y.length = 64 ∧ [y] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, long, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    cases x <;> cases y <;> cases z <;> simp at c long e
    exact ⟨h, e.1, e.2.1 ▸ long.1, _, long.2, e.2.2⟩
  unfold task.Task.batch
  dsimp only
  split
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, -, rfl⟩ := (known a h e).2.2.2; ((try simp only [nums] at *) <;> omega)
  obtain ⟨p6, rfl⟩ := List.length_eq_one_iff.1 (show more.length = 1 by ((try simp only [nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => spec_bind (rising_spec s4) fun o ho => ?_
  rw [e4] at ho
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => theOne_eq_none.1 ho.symm _ ⟨(known a h e).1, (known a h e).2.1⟩
  obtain ⟨hs, rfl⟩ := risingIn_eq_some.1 ho.symm
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (digest_spec s5) fun o h5 => ?_
  rcases o with _ | x <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => h5 ((len_of e5).trans (known a h e).2.2.1)
  refine part_bind hp _ (by simp) fun s6 (e6 : _ = p6) => spec_bind (digest_spec s6) fun o h6 => ?_
  rcases o with _ | y <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, c, ⟨⟩⟩ := (known a h e).2.2.2; exact h6 ((len_of e6).trans c)
  rw [← e5, ← e6, ← show x.val = _ from h5, ← show y.val = _ from h6]
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (Asked.of_batch (by simp) hs (by simp) (by simp) _)
theorem Code.resharing_spec {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [3], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    Task.resharing tries roster b l ⦃ o => Gives ([version, [3], [Rust.byte tries], bytes roster.val, p4, p5] ++ more) o ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [3], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ widened a.parties = p4 ∧ p5.length = 64 ∧ ∃ y z, y.length = 64 ∧ z.length = 64 ∧ [y, z] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, long, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    cases x <;> cases y <;> cases z <;> simp at c long e
    exact ⟨h, e.1, e.2.1 ▸ long.1, _, _, long.2.1, long.2.2, e.2.2⟩
  unfold Task.resharing
  dsimp only
  split
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, -, -, rfl⟩ := (known a h e).2.2.2; ((try simp only [nums] at *) <;> omega)
  obtain ⟨p6, p7, rfl⟩ := List.length_eq_two.1 (show more.length = 2 by ((try simp only [nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => wide_bind s4 (fun no => ?_) fun v hs e => ?_
  · exact (spec_ok _).2 fun a h e => no _ (known a h e).1 ((known a h e).2.1.trans e4.symm)
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (digest_spec s5) fun o h5 => ?_
  rcases o with _ | x <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => h5 ((len_of e5).trans (known a h e).2.2.1)
  refine part_bind hp _ (by simp) fun s6 (e6 : _ = p6) => spec_bind (digest_spec s6) fun o h6 => ?_
  rcases o with _ | y <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, c, -, ⟨⟩⟩ := (known a h e).2.2.2; exact h6 ((len_of e6).trans c)
  refine part_bind hp _ (by simp) fun s7 (e7 : _ = p7) => spec_bind (digest_spec s7) fun o h7 => ?_
  rcases o with _ | z <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, -, c, ⟨⟩⟩ := (known a h e).2.2.2; exact h7 ((len_of e7).trans c)
  rw [← e4, ← e, ← e5, ← e6, ← e7, ← show x.val = _ from h5, ← show y.val = _ from h6, ← show z.val = _ from h7]
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (Asked.of_reshare (by simp) hs (by simp) (by simp) (by simp) _)
theorem Code.packed_spec {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [4], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.packed tries roster b l ⦃ o => Gives ([version, [4], [Rust.byte tries], bytes roster.val, p4, p5] ++ more) o ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [4], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ MoulinMajority.counted a.parties = p4 ∧ p5.length = 64 ∧ ∃ y z, y.length = 2 ∧ z.length = 64 ∧ [y, z] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, long, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    cases q <;> cases x <;> cases y <;> cases z <;> simp at c long e hq
    exact ⟨h, e.1, e.2.1 ▸ long.1, _, _, rfl, long.2, e.2.2⟩
  unfold task.Task.packed
  rcases more with _ | ⟨p6, more⟩
  · rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice hash.Span) l 6#usize = ok none by
      simp [core.slice.Slice.get, core.slice.index.Usize.get]; simpa using ll.le, bind_tc_ok]
    exact attempt_none rfl ((spec_ok _).2 fun a h e => by obtain ⟨_, _, -, -, ⟨⟩⟩ := (known a h e).2.2.2)
  have h6 : 6 < l.val.length := by rw [ll]; simp
  rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice hash.Span) l 6#usize = ok (some l.val[6]) by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, h6], bind_tc_ok]
  refine attempt_some ?_
  dsimp only
  have := part_bind (β := Slice U8) (f := ok) (post := fun s => bytes s.val = p6) hp 6#usize (by simp) fun s e => (spec_ok _).2 e
  rw [show Slice.index_usize l 6#usize = ok l.val[6] by simp [Slice.index_usize, h6], bind_tc_ok] at this
  refine spec_bind (Pₘ := fun s => bytes s.val = p6) (by rwa [show (hash.Span.of l.val[6] b >>= ok) = _ from bind_pure _] at this) fun s6 (e6 : bytes s6.val = p6) => ?_
  split
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, -, -, ⟨⟩⟩ := (known a h e).2.2.2; ((try simp only [nums] at *) <;> omega)
  obtain ⟨p7, rfl⟩ := List.length_eq_one_iff.1 (show more.length = 1 by ((try simp only [nums] at *) <;> omega))
  split
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, c, -, ⟨⟩⟩ := (known a h e).2.2.2; have := len_of e6; ((try simp only [nums] at *) <;> omega)
  obtain ⟨k, w, ekw⟩ := List.length_eq_two.1 (show s6.val.length = 2 by ((try simp only [nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => spec_bind (rising_spec s4) fun o ho => ?_
  rw [e4] at ho
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => theOne_eq_none.1 ho.symm _ ⟨(known a h e).1, (known a h e).2.1⟩
  obtain ⟨hs, rfl⟩ := risingIn_eq_some.1 ho.symm
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (digest_spec s5) fun o h5 => ?_
  rcases o with _ | x <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => h5 ((len_of e5).trans (known a h e).2.2.1)
  refine part_bind hp _ (by simp) fun s7 (e7 : _ = p7) => spec_bind (digest_spec s7) fun o h7 => ?_
  rcases o with _ | z <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 fun a h e => by obtain ⟨_, _, -, c, ⟨⟩⟩ := (known a h e).2.2.2; exact h7 ((len_of e7).trans c)
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  obtain rfl : i2 = k := by simp [e2, ekw]
  obtain rfl : i3 = w := by simp [e3, ekw]
  rw [← e5, ← e6, ← e7, ← show x.val = _ from h5, ← show z.val = _ from h7, ekw]
  exact Asked.of_packed (by simp) hs (by simp) (by simp) _ _ _
end

theorem task_read_spec (b : Slice U8) : task.Task.read b ⦃ o => o.map asked = taskIn (bytes b.val) ⦄ := by
  have short : ∀ a : Asked, a.Fits → ShortParts a.parts := fun a h p hp => ((Asked.parts_le h).2 p hp).trans_lt (by decide)
  unfold task.Task.read
  step as ⟨o, ho⟩
  rcases o with _ | l <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (theOne_eq_none.2 fun a x => ho _ (short a x.1) (Asked.parts_le x.1).1 x.2).symm
  obtain ⟨p, hp, hs, -, he⟩ := ho
  have ll := hp.length
  have gives : ∀ o, Gives p o → o.map asked = taskIn (bytes b.val) := fun o h => by
    rcases o with _ | t
    · exact (theOne_eq_none.2 fun a x => h a x.1 (encode_inj (short a x.1) hs (x.2.trans he.symm))).symm
    · exact (taskIn_eq_some.2 ⟨h.1, h.2 ▸ he⟩).symm
  have fail : (∀ a : Asked, a.Fits → a.parts ≠ p) → (ok none : Result (Option task.Task)) ⦃ o => o.map asked = taskIn (bytes b.val) ⦄ :=
    fun h => (spec_ok _).2 (gives none h)
  split
  · exact fail fun a _ e => by rw [← e, Asked.parts] at ll; ((try simp only [Code.nums] at *) <;> omega)
  obtain ⟨p0, p1, p2, p3, p4, p5, more, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 more, p = [p0, p1, p2, p3, p4, p5] ++ more := by
    match p, (show 6 ≤ p.length by ((try simp only [Code.nums] at *) <;> omega)) with
    | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  have known : ∀ a : Asked, a.parts = [p0, p1, p2, p3, p4, p5] ++ more → version = p0 ∧ [a.kind] = p1 ∧ [a.attempts] = p2 ∧ a.committee = p3 :=
    fun a e => by
      simp only [Asked.parts, List.cons_append, List.cons.injEq] at e
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩
  refine vec_part_bind hp _ (by simp) fun s0 (e0 : _ = p0) => ?_
  rw [shared_ne, bind_tc_ok, vb_version, e0]
  split
  · next ne => exact fail fun a _ e => of_decide_eq_true ne (known a e).1.symm
  next v0 =>
  obtain rfl : p0 = version := by simpa using v0
  refine vec_part_bind hp _ (by simp) fun s1 (e1 : _ = p1) => spec_bind (byte_spec s1) fun o h1 => ?_
  rcases o with _ | k <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun a _ e => h1 (by rw [len_of e1, ← (known a e).2.1]; rfl)
  refine vec_part_bind hp _ (by simp) fun s2 (e2 : _ = p2) => spec_bind (byte_spec s2) fun o h2 => ?_
  rcases o with _ | t <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun a _ e => h2 (by rw [len_of e2, ← (known a e).2.2.1]; rfl)
  refine vec_part_bind hp _ (by simp) fun s3 (e3 : _ = p3) => spec_bind (digest_spec s3) fun o h3 => ?_
  rcases o with _ | r <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun a h e => h3 (by rw [len_of e3, ← (known a e).2.2.2, h.committee])
  obtain rfl : p1 = [Rust.byte k] := e1.symm.trans h1
  obtain rfl : p2 = [Rust.byte t] := e2.symm.trans h2
  obtain rfl : p3 = bytes r.val := e3.symm.trans (congrArg bytes (show r.val = _ from h3).symm)
  rw [← Code.deref_val l] at hp
  split
  · exact spec_mono (key_generation_spec t r hp) gives
  · exact spec_mono (batch_spec t r hp) gives
  · exact spec_mono (resharing_spec t r hp) gives
  · exact spec_mono (packed_spec t r hp) gives
  · next n1 n2 n3 n4 =>
    refine fail fun a h e => ?_
    have ek : a.kind = Rust.byte k := by simpa using (known a e).2.1
    rcases h.kind with c | c | c | c
    · exact n1 (byte_injective (ek.symm.trans c.1))
    · exact n2 (byte_injective (ek.symm.trans c.1))
    · exact n3 (byte_injective (ek.symm.trans c.1))
    · exact n4 (byte_injective (ek.symm.trans c.1))
end Refine.MoulinMajorityFull
