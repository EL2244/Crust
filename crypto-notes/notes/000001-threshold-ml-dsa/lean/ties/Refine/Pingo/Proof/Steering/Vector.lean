import Refine.Pingo.Proof.Steering.Pairs
/-! # One vector, again until it is long -/
noncomputable section
namespace Refine.Pingo.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical pingo Finset
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs retry roundedUp draws firstKept two)
open Refine.Glaze.Rotation

open latent.rotation

/-- A loop that tests the last try, and tries again if it is not kept. -/
theorem Runs.again {σ γ α : Type} (body : σ → Result (ControlFlow σ γ)) (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (I : σ → α × ℕ → Prop)
    (post : γ → α × ℕ → Prop) (h1 : ∀ s x, I s x → keep x.1 → body s ⦃ r => ∃ y, r = ControlFlow.done y ∧ post y x ⦄)
    (h2 : ∀ s x, I s x → ¬ keep x.1 → Runs (body s) (t x.2) fun r x' => ∃ s', r = cont s' ∧ I s' x') (s x) (h : I s x) :
    Runs (loop body s) (if keep x.1 then some x else retry t keep x.2) post := by
  have fin (s x) (h : I s x) (k : keep x.1) : loop body s ⦃ r => post r x ⦄ := by
    obtain ⟨_, e, y, rfl, p⟩ := spec_imp_exists (h1 s x h k)
    rw [Glaze.loop_turn, e]; simpa using p
  split
  · exact fin s x h ‹_›
  rename_i nk
  cases e : retry t keep x.2 with
  | none =>
    refine Glaze.loop_div' body (fun s => ∃ x, I s x ∧ ¬ keep x.1 ∧ retry t keep x.2 = none) ?_ s ⟨x, h, nk, e⟩
    rintro s ⟨x, a, b, c⟩
    have := h2 s x a b
    rw [Glaze.retry_eq] at c
    cases e' : t x.2 with
    | none => rw [e'] at this; exact .inl this
    | some y =>
      rw [e'] at this c
      rw [Option.bind_some] at c
      split at c
      · cases c
      · exact .inr (spec_mono this fun _ ⟨s', e, q⟩ => ⟨s', e, y, q, ‹_›, c⟩)
  | some z =>
    have key : ∀ n s x, I s x → ¬ keep x.1 → (∃ y ∈ Glaze.tried t n x.2 >>= t, keep y.1) → retry t keep x.2 = some z →
        loop body s ⦃ r => post r z ⦄ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro s x a b ⟨y, hy, ky⟩ c
        have := h2 s x a b
        rw [Glaze.retry_eq] at c
        cases e' : t x.2 with
        | none => rw [e'] at c; cases c
        | some w =>
          rw [e'] at this c
          rw [Option.bind_some] at c
          obtain ⟨_, e, s', rfl, q⟩ := spec_imp_exists this
          rw [Glaze.loop_turn, e, bind_tc_ok]
          split at c
          · cases c; exact fin s' _ q ‹_›
          · rename_i nw
            cases n with
            | zero => simp [Glaze.tried, e'] at hy; exact absurd (hy ▸ ky) nw
            | succ n => exact ih n (by omega) s' w q nw ⟨y, by simpa [Glaze.tried_shift, e'] using hy, ky⟩ c
    have : ∃ n, ∃ y ∈ Glaze.tried t n x.2 >>= t, keep y.1 := by
      by_contra c
      rw [retry, dif_neg c] at e; cases e
    exact key _ s x h nk this.choose_spec e

theorem entries_small {m f i p} (h : entries m f i = some p) : ∀ v ∈ p.1, v ^ 2 ≤ 63 * 2 ^ 56 := by
  obtain ⟨⟨ps, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hv)
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨a, b, e'⟩ := draws_mem e p hp
  have := pair_norm e'
  have := sq_nonneg (roundedUp p.1 20); have := sq_nonneg (roundedUp p.2 20)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> dsimp only at * <;> omega

theorem squares_loop (v : Slice I64) (a m : Usize) (x : List ℤ) (hl : x.length = m.val) (hm : m.val ≤ 257) (hv : a.val + m.val ≤ v.length)
    (h : ∀ i < m.val, (v.val[a.val + i]!).val = x[i]!) (hx : ∀ u ∈ x, u ^ 2 ≤ 63 * 2 ^ 56) :
    vector_loop1 ⟨0#usize, m⟩ v a 0#u128 ⦃ r => (r.val : ℤ) = Glaze.sq x ⦄ := by
  unfold vector_loop1
  refine index_loop _ (fun k (s : U128) => (s.val : ℤ) = ∑ i ∈ range k, x[i]! ^ 2 ∧ s.val ≤ k * 2 ^ 62) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨g1, g2⟩
    have := v.property
    simp only [vector_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a1, f1⟩
    step as ⟨u, fu⟩
    step as ⟨a2, f2⟩
    step as ⟨w, fw⟩
    have eu : u.val = x[i.val]! := by rw [← h _ hi, fu, getElem!_pos _ _ (by scalar_tac)]; simp [f1]
    have ew : w.val = x[i.val]! := by rw [← h _ hi, fw, getElem!_pos _ _ (by scalar_tac)]; simp [f2]
    have b := hx x[i.val]! (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    have b0 := sq_nonneg x[i.val]!
    have p : (core.num.I64.wrapping_mul u w).val = x[i.val]! ^ 2 := by
      rw [core.num.I64.wrapping_mul, IScalar.wrapping_mul_val_eq, eu, ew, ← pow_two]
      exact bmod_small (k := 63) (by rw [abs_of_nonneg b0]; omega)
    have q : ((IScalar.hcast .U128 (core.num.I64.wrapping_mul u w)).val : ℤ) = x[i.val]! ^ 2 := by
      rw [IScalar.hcast_val_eq, p]
      generalize x[i.val]! ^ 2 = z at b b0
      show ((z % 2 ^ 128 : ℤ).toNat : ℤ) = _
      omega
    generalize IScalar.hcast .U128 (core.num.I64.wrapping_mul u w) = z at q
    have r : (core.num.U128.wrapping_add s z).val = s.val + z.val := by
      rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
    exact ⟨_, rfl, by rw [r, sum_range_succ, ← g1, ← q]; push_cast; rfl, by rw [r]; omega⟩
  · rintro it it' s e ⟨g, -⟩
    simp only [vector_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [g, sq_eq_sum, hl]⟩

def Long (m : ℕ) (x : List ℤ) : Prop := (m : ℤ) * 2 ^ 56 ≤ 4 * Glaze.sq x
theorem lent (v : alloc.vec.Vec I64) : (alloc.vec.Vec.deref_mut v).1.val = v.val ∧ ∀ s, ((alloc.vec.Vec.deref_mut v).2 s).val = s.val :=
  ⟨rfl, fun _ => rfl⟩
/-- w is v with x written from the place a on. -/
def Wrote (v w : List I64) (a : ℕ) (x : List ℤ) : Prop :=
  w.length = v.length ∧ (∀ n < a, w[n]! = v[n]!) ∧ ∀ i < x.length, (w[a + i]!).val = x[i]!
variable [Ext] (hp : Proposes) (hx : Laws) {fs : ℕ → Flow}
include hp hx
theorem vector_runs {P j} (h : At fs P j) (v : Slice I64) (a m : Usize) (hm : m.val ≤ 257) (hv : a.val + m.val + 1 ≤ v.length) :
    Runs (latent.rotation.vector src P v a m) (entries m.val (laced fs) j) fun r y =>
      (r.1.val : ℤ) = Glaze.sq y.1 ∧ At fs r.2.1 y.2 ∧ Wrote v.val r.2.2.val a.val y.1 := by
  have half : core.num.Usize.div_ceil m 2#usize ⦃ r => r.val = (m.val + 1) / 2 ⦄ := by
    exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by scalar_tac
  have big := v.property
  unfold latent.rotation.vector
  refine Glaze.Runs.step (spec_mono half fun n hn => ?_)
  have fill : Runs (vector_loop0 src ⟨0#usize, n⟩ P v a) (draws (Glaze.Rotation.pair (laced fs)) n.val j) fun r y =>
      At fs r.1 y.2 ∧ Wrote v.val r.2.val a.val (Glaze.Rotation.flat y.1) := by
    unfold vector_loop0
    refine Glaze.Runs.draws_loop _ _ (fun xs j (s : Pairs stream.Four × Slice I64) => At fs s.1 j ∧ Wrote v.val s.2.val a.val (Glaze.Rotation.flat xs)) _ n _ j
      ⟨h, rfl, fun _ _ => rfl, by simp [Glaze.Rotation.flat]⟩ ?_ ?_
    · rintro k it it' ⟨Q, w⟩ xs j hk e l ⟨g, w1, w2, w3⟩
      dsimp only at g w1 w2 w3
      simp only [vector_loop0.body, e, bind_tc_ok]
      rw [← Option.map_id' (x := Glaze.Rotation.pair (laced fs) j)]
      refine Glaze.Runs.map (pair_runs hp hx g) ?_
      rintro ⟨⟨b, c⟩, Q'⟩ y - ⟨q1, q2⟩
      simp only [uncurry_apply_pair]
      step as ⟨a1, f1⟩
      step as ⟨a2, f2⟩
      step as ⟨u1, g1⟩
      step as ⟨a3, f3⟩
      step as ⟨a4, f4⟩
      step as ⟨a5, f5⟩
      step as ⟨u2, g2⟩
      have e2 : u2.val = (w.val.set (a.val + 2 * k.val) b).set (a.val + 2 * k.val + 1) c := by simp [g2, g1, f1, f2, f3, f4, f5]
      have fl := flat_length xs
      have wl : a.val + 2 * k.val + 1 < w.val.length := by simp only [Slice.length] at hv; omega
      refine ⟨_, rfl, q2, by simp [e2, w1], fun n hn => ?_, fun i hi => ?_⟩
      · rw [← w2 n hn, e2]; simp_lists
      · rw [flat_snoc] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        obtain ⟨q3, q4⟩ := Prod.mk.inj q1
        dsimp only at q3 q4 ⊢
        rw [e2, ← q3, ← q4]
        rcases (show i < 2 * k.val ∨ i = 2 * k.val ∨ i = 2 * k.val + 1 by omega) with c | rfl | rfl
        · have := w3 i (by omega)
          rw [List.append_assoc, getElem!_pos (_ ++ _) _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ i (by omega), ← this]
          simp_lists
        · simp_lists
        · rw [← Nat.add_assoc]; simp_lists
    · rintro it it' ⟨Q, w⟩ xs j e l g
      simp only [vector_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  have ee : entries m.val (laced fs) j = (draws (Glaze.Rotation.pair (laced fs)) n.val j).map fun p => ((Glaze.Rotation.flat p.1).take m.val, p.2) := by
    rw [hn]; rfl
  have sm := @entries_small m.val (laced fs) j
  rw [ee] at sm ⊢
  refine Glaze.Runs.map fill ?_
  rintro ⟨Q, w⟩ y hy ⟨g, w1, w2, w3⟩
  have l := Glaze.draws_length hy
  have fl := flat_length y.1
  have lt : ((Glaze.Rotation.flat y.1).take m.val).length = m.val := by rw [List.length_take]; omega
  have w4 : ∀ i < m.val, (w.val[a.val + i]!).val = ((Glaze.Rotation.flat y.1).take m.val)[i]! := fun i hi => by
    rw [w3 i (by omega)]; simp_lists
  simp only [uncurry_apply_pair]
  step with squares_loop w a m _ lt hm (by simp only [Slice.length] at hv ⊢; dsimp only at w1; omega) w4
    (sm (by rw [Option.mem_def.1 hy]; rfl)) as ⟨n2, e2⟩
  exact ⟨e2, g, w1, w2, by rwa [lt]⟩
theorem long_runs {P j} (h : At fs P j) (v : alloc.vec.Vec I64) (a m : Usize) (hm : m.val ≤ 257) (hv : a.val + m.val + 1 ≤ v.length)
    {δ : Type} (f : Pairs stream.Four × alloc.vec.Vec I64 × U128 → Result δ) (g : List ℤ × ℕ → List (List ℤ) × ℕ) (R : δ → List (List ℤ) × ℕ → Prop)
    (hf : ∀ r, ∀ y ∈ retry (entries m.val (laced fs)) (Long m.val) j,
      (r.2.2.val : ℤ) = Glaze.sq y.1 → At fs r.1 y.2 → Wrote v.val r.2.1.val a.val y.1 → f r ⦃ z => R z (g y) ⦄) :
    Runs (do
      let (n2, pairs1, s1) ← latent.rotation.vector src P (alloc.vec.Vec.deref_mut v).1 a m
      Rotation.read_loop0_loop0 src pairs1 ((alloc.vec.Vec.deref_mut v).2 s1) a m n2 >>= f)
      ((retry (entries m.val (laced fs)) (Long m.val) j).map g) R := by
  have eb : ENTRY_BITS.val = 28 := by simp [ENTRY_BITS]
  have loopr : ∀ (s : Pairs stream.Four × alloc.vec.Vec I64 × U128) (x : List ℤ × ℕ), ((s.2.2.val : ℤ) = Glaze.sq x.1 ∧ At fs s.1 x.2 ∧
      Wrote v.val s.2.1.val a.val x.1 ∧ Glaze.sq x.1 ≤ 2 ^ 70) → Runs (Rotation.read_loop0_loop0 src s.1 s.2.1 a m s.2.2)
      (if Long m.val x.1 then some x
        else retry (entries m.val (laced fs)) (Long m.val) x.2)
      fun r y => (r.2.2.val : ℤ) = Glaze.sq y.1 ∧ At fs r.1 y.2 ∧ Wrote v.val r.2.1.val a.val y.1 := by
    have test (n2 : U128) (hn : n2.val ≤ 2 ^ 70) {β : Type} (k : U128 → U128 → Result β) : ∃ i i3 : U128, i.val = 4 * n2.val ∧
        i3.val = m.val * 2 ^ 56 ∧ (do
          let i ← 4#u128 * n2
          let i2 ← 2#u32 * ENTRY_BITS
          let i3 ← (UScalar.cast .U128 m) <<< i2
          k i i3) = k i i3 := by
      have cm : (UScalar.cast .U128 m).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      obtain ⟨i, e1, q1⟩ := spec_imp_exists (U128.mul_spec (x := 4#u128) (y := n2) (by scalar_tac))
      obtain ⟨i2, e2, q2⟩ := spec_imp_exists (U32.mul_spec (x := 2#u32) (y := ENTRY_BITS) (by scalar_tac))
      have : (UScalar.cast .U128 m <<< i2 : Result U128) ⦃ r => r.val = m.val * 2 ^ 56 ⦄ := by
        have q2' : i2.val = 56 := by rw [q2, eb]; rfl
        step as ⟨r, er⟩
        rw [er, cm, q2', Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
      obtain ⟨i3, e3, q3⟩ := spec_imp_exists this
      exact ⟨i, i3, q1, q3, by simp only [e1, e2, e3, bind_tc_ok]⟩
    intro s x h
    unfold Rotation.read_loop0_loop0
    refine Runs.again _ _ (Long m.val) (fun (s : Pairs stream.Four × alloc.vec.Vec I64 × U128) x =>
      (s.2.2.val : ℤ) = Glaze.sq x.1 ∧ At fs s.1 x.2 ∧ Wrote v.val s.2.1.val a.val x.1 ∧ Glaze.sq x.1 ≤ 2 ^ 70) _ ?_ ?_ (s.1, s.2.1, s.2.2) x h
    · rintro ⟨Q, w, n2⟩ x ⟨q1, q2, q3, q4⟩ k
      dsimp only [Long] at q1 q2 q3 k
      simp only [Rotation.read_loop0_loop0.body, lift, bind_tc_ok]
      obtain ⟨i, i3, e1, e3, e⟩ := test n2 (by omega) fun i i3 => if i < i3 then (do
        let (n21, pairs1, s1) ← latent.rotation.vector src Q (alloc.vec.Vec.deref_mut w).1 a m
        ok (cont (pairs1, (alloc.vec.Vec.deref_mut w).2 s1, n21))) else ok (ControlFlow.done (Q, w, n2))
      refine e ▸ ?_
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, q1, q2, q3⟩
    · rintro ⟨Q, w, n2⟩ x ⟨q1, q2, q3, q4⟩ k
      dsimp only [Long] at q1 q2 q3 k
      simp only [Rotation.read_loop0_loop0.body, lift, bind_tc_ok]
      obtain ⟨i, i3, e1, e3, e⟩ := test n2 (by omega) fun i i3 => if i < i3 then (do
        let (n21, pairs1, s1) ← latent.rotation.vector src Q (alloc.vec.Vec.deref_mut w).1 a m
        ok (cont (pairs1, (alloc.vec.Vec.deref_mut w).2 s1, n21))) else ok (ControlFlow.done (Q, w, n2))
      refine e ▸ ?_
      rw [if_pos (by scalar_tac), ← Option.map_id' (x := entries m.val (laced fs) x.2)]
      refine Glaze.Runs.map (vector_runs hp hx q2 _ a m hm (by have := q3.1; show _ ≤ w.val.length; simp only [alloc.vec.Vec.length] at hv; omega)) ?_
      rintro ⟨n3, Q', s⟩ y hy ⟨p1, p2, p3⟩
      have := entries_sq hy
      refine (spec_ok _).2 ⟨_, rfl, p1, p2, ⟨p3.1.trans q3.1, fun n hn => (p3.2.1 n hn).trans (q3.2.1 n hn), p3.2.2⟩, by omega⟩
  have ee := Glaze.retry_eq (entries m.val (laced fs)) (Long m.val) j
  rw [ee, Option.map_bind]
  refine Glaze.Runs.bind (vector_runs hp hx h _ a m hm hv) ?_
  rintro ⟨n2, Q, s⟩ y hy ⟨p1, p2, p3⟩
  have := entries_sq hy
  rw [Function.comp_apply]
  refine Glaze.Runs.map (loopr (Q, (alloc.vec.Vec.deref_mut v).2 s, n2) y ⟨p1, p2, p3, by omega⟩) fun r z hz ⟨c1, c2, c3⟩ =>
    hf r z (by rw [ee, Option.mem_def.1 hy]; exact hz) c1 c2 c3

end Refine.Pingo.Turn
