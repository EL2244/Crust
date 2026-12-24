import Refine.MoulinCore.Proof.Fips.Bits
import Refine.MoulinCore.Proof.Gauss.DrawLaw
import Refine.MoulinCore.Proof.Sponge.FourJoin
import Refine.MoulinCore.Statement
/-! # The calls that stop -/
noncomputable section
namespace Refine.MoulinCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core Refine.Moulin
open Rust (nats)

variable {α β : Type} {x : Result α} {f : α → Result β}
theorem Stops.left (h : Stops x) : Stops (x >>= f) := let ⟨e, h⟩ := h; ⟨e, by rw [h, bind_tc_fail]⟩
theorem Stops.right {P : α → Prop} (h : x ⦃ P ⦄) (k : ∀ a, P a → Stops (f a)) : Stops (x >>= f) := by
  obtain ⟨a, rfl, p⟩ := spec_imp_exists h
  rw [bind_tc_ok]; exact k a p
theorem Stops.assert {p : Prop} [Decidable p] (h : ¬ p) : Stops (massert p) := ⟨_, if_neg h⟩

/-- A writer after n bits of any values: its place, and whether a value was too wide. -/
def Loose (o n : ℕ) (wide : Prop) (w : pack.Writer) (out : alloc.vec.Vec U8) : Prop :=
  w.held.val < 64 ∧ 8 * out.val.length + w.held.val = 8 * o + n ∧ (wide → w.over.val ≠ 0)
theorem push_loose {o n : ℕ} {wide : Prop} {w : pack.Writer} {out : alloc.vec.Vec U8} (h : Loose o n wide w out) (y : U64) (b : U32)
    (hb : b.val ≤ 64) (room : 8 * o + n + b.val ≤ 2 ^ 34) : w.push out y b ⦃ r => Loose o (n + b.val) (wide ∨ 2 ^ b.val ≤ y.val) r.1 r.2 ⦄ := by
  letI := Keccak.standard
  obtain ⟨a1, a2, a3⟩ := h
  have big := Code.usize_big
  unfold pack.Writer.push
  step as ⟨z, hz⟩
  have ez : z.val = y.val := by scalar_tac
  step as ⟨u, hu, _⟩
  step as ⟨ov, ho, _⟩
  step as ⟨z', _⟩
  step as ⟨s, _, _⟩
  step as ⟨p, _, _⟩
  step as ⟨held, hh⟩
  have wider : wide ∨ 2 ^ b.val ≤ y.val → ov.val ≠ 0 := fun c e => by
    rw [ho, UScalar.val_or, Nat.or_eq_zero_iff, hu, ez, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at e
    have := Nat.two_pow_pos b.val
    exact c.elim (fun c => a3 c e.1) fun c => by omega
  split
  · rename_i ge
    have ge : 64 ≤ held.val := ge
    step as ⟨c, _⟩
    step with Bits.put_spec as ⟨o', ho'⟩
    step as ⟨p2, _, _⟩
    step as ⟨h2, e2⟩
    have : o'.val.length = out.val.length + 8 := by simpa using congrArg List.length ho'
    exact ⟨by dsimp only; omega, by dsimp only; omega, wider⟩
  · rename_i lt
    exact (spec_ok _).2 ⟨not_le.1 (show ¬ 64 ≤ held.val from lt), by dsimp only; omega, wider⟩
theorem end_stops {o : ℕ} {w : pack.Writer} {out : alloc.vec.Vec U8} {v : pack.Vector} {l : List ℕ} (count : Usize) (hc : count.val = l.length)
    (h : Loose o (v.bits.val * l.length) (∃ y ∈ l, 2 ^ v.bits.val ≤ y) w out) (hb : v.bits.val ≤ 64) (hv : v.count.val ≤ 2 ^ 25)
    (hl : l.length ≤ 2 ^ 25) (ho : o ≤ 2 ^ 30) (bad : Misfit v l) : Stops (w.end out count v) := by
  letI := Keccak.standard
  obtain ⟨a1, a2, a3⟩ := h
  have big := Code.usize_big
  have m1 : v.bits.val * l.length ≤ 64 * 2 ^ 25 := Nat.mul_le_mul hb hl
  have m2 : v.count.val * v.bits.val ≤ 2 ^ 25 * 64 := Nat.mul_le_mul hv hb
  have c : (UScalar.cast .Usize v.bits).val = v.bits.val := by scalar_tac
  unfold pack.Writer.end
  simp only [Std.lift, Bits.black_box_eq, bind_tc_ok]
  refine .right (P := fun j => j.val ≤ 8) (by step as ⟨j, hj⟩; omega) fun j hj => .right (Bits.put_spec _ _ _ hj (by omega)) fun _ _ => ?_
  by_cases z : w.over = 0#u128
  · rw [show massert (w.over = 0#u128) = ok () from if_pos z, bind_tc_ok]
    refine .right (Usize.mul_spec (by rw [c, hc, Nat.mul_comm]; omega)) fun i ei => .right (Usize.mul_spec (by rw [c]; omega)) fun k ek =>
      .left (.assert fun same => ?_)
    have := congrArg UScalar.val same
    rw [ei, ek, c, hc] at this
    exact bad.elim (fun wide => a3 wide (congrArg UScalar.val z)) fun ⟨p, q⟩ => q (Nat.eq_of_mul_eq_mul_right p this)
  · exact .left (.assert z)
theorem values_stop {F} (I : field.Scalar F) (word : F → ℕ) (hw : ∀ a, I.value a ⦃ r => r.val = word a ⦄) (v : pack.Vector)
    (out : alloc.vec.Vec U8) (x : Slice F) (hb : v.bits.val ≤ 64) (hv : v.count.val ≤ 2 ^ 25) (hl : x.val.length ≤ 2 ^ 25)
    (ho : out.val.length ≤ 2 ^ 30) (bad : Misfit v (x.val.map word)) : Stops (pack.Vector.write_values I v out x) := by
  letI := Keccak.standard
  have big := Code.usize_big
  have m2 : v.count.val * v.bits.val ≤ 2 ^ 25 * 64 := Nat.mul_le_mul hv hb
  unfold pack.Vector.write_values pack.Writer.new
  rw [bind_tc_ok]
  refine .right (Bits.len_spec v (by omega)) fun m hm => ?_
  rw [alloc.vec.Vec.reserve, if_pos (by omega), bind_tc_ok]
  refine .right (P := fun r => r.1 = v ∧ Loose out.val.length (v.bits.val * (x.val.map word).length)
    (∃ y ∈ x.val.map word, 2 ^ v.bits.val ≤ y) r.2.2 r.2.1) ?_ ?_
  · unfold pack.Vector.write_values_loop
    refine loop.spec_decr_nat (fun s => x.val.length - s.2.2.val) (fun s => s.2.2.val ≤ x.val.length ∧ Loose out.val.length
      (v.bits.val * s.2.2.val) (∃ y ∈ (x.val.take s.2.2.val).map word, 2 ^ v.bits.val ≤ y) s.2.1 s.1) _ _ _ ?_ ⟨by simp, by simp [Loose]⟩
    rintro ⟨o, w, i⟩ ⟨a1, a2⟩
    unfold pack.Vector.write_values_loop.body
    dsimp only at *
    split
    · rename_i lt
      have lt : i.val < x.val.length := lt
      have : v.bits.val * i.val ≤ 64 * 2 ^ 25 := Nat.mul_le_mul hb (by omega)
      step as ⟨t, et⟩
      refine spec_bind (hw t) fun y ey => spec_bind (push_loose a2 y v.bits hb (by omega)) ?_
      rintro ⟨w', o'⟩ ⟨b1, b2, b3⟩
      step as ⟨j, ej⟩
      refine ⟨by omega, ⟨b1, by rw [ej, Nat.mul_succ]; exact b2, fun c => b3 ?_⟩, by omega⟩
      rw [ej, List.take_succ_eq_append_getElem lt, ← et, List.map_append] at c
      simpa [ey, or_and_right, exists_or] using c
    · rename_i ge
      have : i.val = x.val.length := by have : ¬ i.val < x.val.length := ge; omega
      exact (spec_ok _).2 ⟨rfl, by simpa [this] using a2⟩
  · rintro ⟨_, o, w⟩ ⟨rfl, h⟩
    exact end_stops _ (by simp) h hb hv (by simpa using hl) ho bad
theorem lanes_stop (Y : moulin_core_hash.Ext) (s : Slice moulin_core_hash.hash.Stream) (hn : s.val.length ≤ 4) (hf : ∀ x ∈ s.val, Keccak.Formed x)
    (bad : ∃ x ∈ s.val, x.sponge.at.val ≠ 136) : Stops (moulin_core_hash.hash.Four.join s) := by
  let t : ℕ → Xof := fun l => (s.val[l]?.map fun x => Keccak.coming x.sponge).getD 0
  unfold moulin_core_hash.hash.Four.join moulin_core_hash.hash.aligned
  refine .right (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
  simp only [Keccak.new_eq, Keccak.deref_eq, bind_tc_ok]
  generalize hs : (Usize.ofNatCore (Y.place % 4) _) = start
  have h4 : start.val < 4 := by rw [← hs]; simpa using Nat.mod_lt Y.place (show 0 < 4 by decide)
  refine .left ?_
  unfold moulin_core_hash.hash.Four.join_loop0
  have go (n : ℕ) : ∀ (i : Usize) (r : alloc.vec.Vec U64), i.val + n = s.val.length → Keccak.Laid start.val t i.val r →
      (∃ x ∈ s.val.drop i.val, x.sponge.at.val ≠ 136) → Stops (loop (fun (p : Rust.Span × alloc.vec.Vec U64) =>
        moulin_core_hash.hash.Four.join_loop0.body s start p.1 p.2) (⟨i, s.len⟩, r)) := by
    induction n with
    | zero => rintro i r e - ⟨x, hx, -⟩; rw [List.drop_of_length_le (by omega)] at hx; cases hx
    | succ n ih =>
      rintro i r e h ⟨x, hx, ne⟩
      have lt : i.val < s.val.length := by omega
      obtain ⟨⟨o, it⟩, en, h1, h2, h3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i, s.len⟩ (by simpa using lt))
      rw [loop.eq_def]
      by_cases c : s.val[i.val].sponge.at.val = 136
      · refine Stops.right (P := fun q => ∃ v', q = cont (it, v') ∧ Keccak.Laid start.val t (i.val + 1) v') ?_ ?_
        · simp only [moulin_core_hash.hash.Four.join_loop0.body, en, show o = some i from h1, Keccak.deref_mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
          step as ⟨y, hy⟩
          exact Keccak.lay_room (hf y (hy ▸ List.getElem_mem _)) (hy ▸ c) h4 (by omega) h (by simp [t, lt, hy]) it
        · rintro _ ⟨v', rfl, h'⟩
          obtain ⟨j, _⟩ := it
          obtain rfl := (show _ = s.len from h3)
          have ej : j.val = i.val + 1 := h2
          rw [List.drop_eq_getElem_cons lt] at hx
          exact ih j v' (by omega) (ej ▸ h') ⟨x, ej ▸ (List.mem_cons.1 hx).resolve_left fun e => ne (e ▸ c), ne⟩
      · have := h.1
        refine Stops.left ?_
        simp only [moulin_core_hash.hash.Four.join_loop0.body, en, show o = some i from h1, Keccak.deref_mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
        refine .right (Slice.index_usize_spec s i lt) fun y hy => .right (Usize.add_spec (by scalar_tac)) fun k ek =>
          .right (P := fun _ => True) (by step) fun ⟨_, _⟩ _ => .left ?_
        unfold moulin_core_hash.hash.Sponge.lay
        exact .left (.assert fun e => c (hy ▸ congrArg UScalar.val e))
  exact go _ 0#usize v (Nat.zero_add _) ⟨lv, nofun⟩ bad
/-- write_words is write_values on words that stand for themselves. -/
theorem words_eq (v : pack.Vector) (out : alloc.vec.Vec U8) (x : Slice U64) : v.write_words out x =
    pack.Vector.write_values { field.Fp.Insts.Moulin_coreFieldScalar with value := fun a => ok a } v out x := by
  unfold pack.Vector.write_words pack.Vector.write_values pack.Vector.write_words_loop pack.Vector.write_values_loop
    pack.Vector.write_words_loop.body pack.Vector.write_values_loop.body
  simp only [bind_tc_ok]
theorem refusals : Refusals := by
  refine ⟨fun v out x a b c d e => (words_eq v out x).symm ▸ values_stop { field.Fp.Insts.Moulin_coreFieldScalar with value := fun a => ok a }
      (fun a : U64 => a.val) (fun _ => (spec_ok _).2 rfl) v out x a b c d e,
    values_stop, fun X streams law count h1 h2 h3 => ?_, fun I fit rows h1 h2 h => ?_, lanes_stop, fun a h => ⟨?_, ?_⟩⟩
  · unfold gauss.sample
    refine .right (Draw.top_spec law h1 h3) fun i a => .right (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide)) fun j b =>
      .left (.assert fun (lt : i.val < j.val) => ?_)
    have b := b.1
    simp [U64.size, U64.numBits] at b
    omega
  · have big := Code.usize_big
    unfold shamir.Fit.open shamir.Fit.read
    refine .left ?_
    by_cases z : fit.parties.val = 0
    · exact .left ⟨.divisionByZero, by
        rw [show fit.parties = 0#usize from UScalar.eq_of_val_eq z]; simp [HDiv.hDiv, UScalar.div]⟩
    refine .right (Usize.div_spec _ z) fun n en => .right (Usize.add_spec (by omega)) fun i ei =>
      .right (Usize.sub_spec (by simpa [ei] using h2)) fun _ _ =>
      .right (Usize.mul_spec (by rw [en]; exact (Nat.div_mul_le_self ..).trans (by scalar_tac))) fun m em => ?_
    rw [if_neg fun same => h ⟨n.val, by rw [mul_comm, ← em, ← same]; simp⟩]
    exact ⟨.panic, by unfold core.fmt.Arguments.from_str; exact bind_tc_ok ..⟩
  · unfold ntt.forward
    exact .left (.assert fun e => h (by simpa [ntt.N] using congrArg UScalar.val e))
  · unfold ntt.inverse
    exact .left (.assert fun e => h (by simpa [ntt.N] using congrArg UScalar.val e))
end Refine.MoulinCore
