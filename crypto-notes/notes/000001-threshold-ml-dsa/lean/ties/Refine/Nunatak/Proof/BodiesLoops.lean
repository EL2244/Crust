import Refine.Nunatak.Statement.Bodies
import Refine.Nunatak.Proof.Fill
import Refine.Mldsa.Proof.Keccak
/-! # The samplers of src/hash.rs -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical

/-- A loop whose body always goes on never returns. -/
theorem loop_div {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → Prop)
    (h : ∀ x, I x → body x ⦃ r => ∃ x', r = cont x' ∧ I x' ⦄) (x : α) (hx : I x) : loop body x = div := by
  have : ∀ x, I x → dspec (loop body x) fun _ => False := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) fun _ => False) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y fun _ => False) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      obtain ⟨r, e, x', rfl, hx'⟩ := spec_imp_exists (h x hx)
      simp only [e, bind_ok]
      exact ih x' hx'
  have d := this x hx
  generalize loop body x = m at d
  cases d with
  | ret a => exact a.elim
  | div => rfl

namespace Rule
variable (R : Rule) (f : Flow) (i : ℕ)
theorem place_zero : R.place f i 0 = i := rfl
theorem place_succ (n : ℕ) : R.place f i (n + 1) = R.place f (R.place f i n) 1 := Function.iterate_succ_apply' _ _ _
theorem place_add (a b : ℕ) : R.place f (R.place f i a) b = R.place f i (a + b) := by
  unfold place; rw [Nat.add_comm, Function.iterate_add_apply]
theorem kept_add (a b : ℕ) : R.kept f (R.place f i a) b = R.kept f i (a + b) := by unfold kept; rw [place_add]
theorem Serves.drop {R : Rule} {f : Flow} {i a b : ℕ} (h : R.Serves f i (a + b)) : R.Serves f (R.place f i a) b :=
  fun k hk => by rw [place_add]; exact h _ (by omega)
theorem Serves.mono {R : Rule} {f : Flow} {i a b : ℕ} (h : R.Serves f i b) (l : a ≤ b) : R.Serves f i a :=
  fun k hk => h k (by omega)
theorem Serves.lt {R : Rule} {f : Flow} {i n k : ℕ} (h : R.Serves f i n) (hk : k < n) : R.kept f i k < R.bound := by
  have := h k hk
  unfold kept refused; rw [dif_pos this]; exact Nat.find_spec this
end Rule

/-- A rejection loop, from the two facts on its body. -/
theorem reject_loop (R : Rule) (f : Flow)
    (body : mldsa.keccak.Stream × U32 → Result (ControlFlow (mldsa.keccak.Stream × U32) (U32 × mldsa.keccak.Stream)))
    (more : ∀ s z j, Mldsa.Gives s f j → R.bound ≤ z.val →
      body (s, z) ⦃ r => ∃ s' z', r = cont (s', z') ∧ z'.val = R.value f j ∧ Mldsa.Gives s' f (j + R.width) ⦄)
    (stop : ∀ s z, z.val < R.bound → body (s, z) = ok (done (z, s))) (s : mldsa.keccak.Stream) (z : U32) (i : ℕ)
    (hs : Mldsa.Gives s f i) (hz : R.bound ≤ z.val) :
    if R.Finds f i then loop body (s, z) ⦃ z' s' => z'.val = R.kept f i 0 ∧ Mldsa.Gives s' f (R.place f i 1) ⦄
    else loop body (s, z) = div := by
  split
  · rename_i h
    have key : ∀ t j s z, Mldsa.Gives s f j → R.bound ≤ z.val → R.value f (j + R.width * t) < R.bound →
        (∀ u < t, ¬ R.value f (j + R.width * u) < R.bound) →
        loop body (s, z) ⦃ z' s' => z'.val = R.value f (j + R.width * t) ∧ Mldsa.Gives s' f (j + R.width * (t + 1)) ⦄ := by
      intro t
      induction t with
      | zero =>
        intro j s z hs hz h0 _
        obtain ⟨r, e, s', z', rfl, ez, g⟩ := spec_imp_exists (more s z j hs hz)
        rw [loop.eq_def, e]; simp only [bind_ok]
        rw [loop.eq_def, stop s' z' (by simpa [ez] using h0)]; simp only [bind_ok]
        exact (spec_ok _).2 ⟨by simpa using ez, by simpa using g⟩
      | succ t ih =>
        intro j s z hs hz h0 h1
        obtain ⟨r, e, s', z', rfl, ez, g⟩ := spec_imp_exists (more s z j hs hz)
        rw [loop.eq_def, e]; simp only [bind_ok]
        have a (u : ℕ) : j + R.width + R.width * u = j + R.width * (u + 1) := by ring
        have := ih (j + R.width) s' z' g (by have := h1 0 (by omega); simp at this; omega) (by rwa [a])
          fun u hu => by rw [a]; exact h1 _ (by omega)
        rwa [a, a] at this
    have e : R.refused f i = Nat.find h := dif_pos h
    have := key (Nat.find h) i s z hs hz (Nat.find_spec h) fun u hu => Nat.find_min h hu
    rw [← e] at this
    exact this
  · rename_i h
    refine loop_div body (fun x => R.bound ≤ x.2.val ∧ ∃ t, Mldsa.Gives x.1 f (i + R.width * t)) ?_ _ ⟨hz, 0, hs⟩
    rintro ⟨s, z⟩ ⟨hz, t, g⟩
    refine spec_mono (more s z _ g hz) ?_
    rintro _ ⟨s', z', rfl, ez, g'⟩
    exact ⟨_, rfl, ez ▸ Nat.le_of_not_lt fun l => h ⟨t, l⟩, t + 1, by rwa [Nat.mul_succ, ← Nat.add_assoc]⟩

/-- The bytes that a squeeze into an array gives. -/
theorem squeezed {N : Usize} {f : Flow} {j : ℕ} {y : Slice U8} (a : Std.Array U8 N) (hl : y.val.length = N.val)
    (hb : bytes y.val = read f j N.val) (k : ℕ) (hk : k < N.val) : ((a.from_slice y).val[k]!).val = (f (j + k)).val := by
  rw [Array.from_slice_val _ _ hl]
  have := congrArg (fun l : Bytes => (l.getD k 0).val) hb
  simp only [Mldsa.read, bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, hk, _root_.dite_true,
    Option.getD_some] at this
  rw [← this, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem below_q_more {f : Flow} (s : mldsa.keccak.Stream) (z : U32) (j : ℕ) (hs : Mldsa.Gives s f j) (hz : q ≤ z.val) :
    nunatak_hash.hash.below_q_loop.body s z ⦃ r => ∃ s' z', r = cont (s', z') ∧ z'.val = Rule.modq.value f j ∧
      Mldsa.Gives s' f (j + 3) ⦄ := by
  have hq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
  unfold nunatak_hash.hash.below_q_loop.body
  simp only [ct.open, bind_tc_ok]
  rw [if_pos (by simpa [hq] using hz)]
  step as ⟨s1, back, e1, eb⟩
  have l1 : s1.val.length = 3 := by rw [e1]; exact (Array.repeat 3#usize 0#u8).property
  step as ⟨t, y, ly, hy, g⟩
  rw [l1] at ly hy g
  have b := squeezed (N := 3#usize) (Array.repeat 3#usize 0#u8) ly hy
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide)
  rw [eb]
  step with read_spec as ⟨y0, e0⟩
  step as ⟨w0, c0⟩
  step with read_spec as ⟨y1, e1'⟩
  step as ⟨w1, c1⟩
  step as ⟨i4, h4, _⟩
  step as ⟨i5, h5, _⟩
  step with read_spec as ⟨y2, e2⟩
  step as ⟨i7, h7, _⟩
  step as ⟨i8, c8⟩
  step as ⟨i9, h9, _⟩
  step as ⟨z1, hz1, _⟩
  refine ⟨t, z1, rfl, ?_, g⟩
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : w0.val = (f j).val := by rw [c0]; have : y0.val = (f j).val := by rw [e0]; exact b0
                                     scalar_tac
  have v1 : w1.val = (f (j + 1)).val := by rw [c1]; have : y1.val = (f (j + 1)).val := by rw [e1']; exact b1
                                           scalar_tac
  have v2 : y2.val = (f (j + 2)).val := by rw [e2]; exact b2
  have l0 := (f j).isLt; have l1' := (f (j + 1)).isLt
  have v7 : i7.val = y2.val % 2 ^ 7 := h7.trans (Rust.Scalar.and_low (k := 7) rfl)
  have v8 : i8.val = i7.val := by rw [c8]; scalar_tac
  have v4 : i4.val = w1.val * 2 ^ 8 := by rw [h4, sz, Nat.shiftLeft_eq]; omega
  have v9 : i9.val = i8.val * 2 ^ 16 := by rw [h9, sz, Nat.shiftLeft_eq]; omega
  have v5 : i5.val = w0.val + w1.val * 2 ^ 8 := h5.trans (Rust.Scalar.or_high (by omega) v4)
  rw [hz1, Rust.Scalar.or_high (k := 16) (by omega) v9]
  show _ = (f j).val + 256 * (f (j + 1)).val + 65536 * ((f (j + 2)).val % 128)
  omega
theorem hash_below_q_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) :
    if Rule.modq.Finds f i then nunatak_hash.hash.below_q s ⦃ z s' =>
      z.val = Rule.modq.kept f i 0 ∧ Mldsa.Gives s' f (Rule.modq.place f i 1) ⦄
    else nunatak_hash.hash.below_q s = div := by
  have hq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
  refine reject_loop Rule.modq f _ (fun s z j => below_q_more s z j) (fun s z h => ?_) s _ i hs hq.ge
  show nunatak_hash.hash.below_q_loop.body s z = _
  unfold nunatak_hash.hash.below_q_loop.body
  simp only [ct.open, bind_tc_ok]
  rw [if_neg (by have : z.val < q := h; simpa [hq] using this)]

theorem below_more {f : Flow} (bound mask : U32) (s : mldsa.keccak.Stream) (z : U32) (j : ℕ) (hs : Mldsa.Gives s f j)
    (hz : bound.val ≤ z.val) : nunatak_hash.hash.below_loop.body bound mask s z ⦃ r => ∃ s' z', r = cont (s', z') ∧
      z'.val = (Rule.masked bound.val mask.val).value f j ∧ Mldsa.Gives s' f (j + 2) ⦄ := by
  unfold nunatak_hash.hash.below_loop.body
  simp only [ct.open, bind_tc_ok]
  rw [if_pos (by simpa using hz)]
  step as ⟨s1, back, e1, eb⟩
  have l1 : s1.val.length = 2 := by rw [e1]; exact (Array.repeat 2#usize 0#u8).property
  step as ⟨t, y, ly, hy, g⟩
  rw [l1] at ly hy g
  have b := squeezed (N := 2#usize) (Array.repeat 2#usize 0#u8) ly hy
  have b0 := b 0 (by decide); have b1 := b 1 (by decide)
  rw [eb]
  step with read_spec as ⟨y0, e0⟩
  step as ⟨w0, c0⟩
  step with read_spec as ⟨y1, e1'⟩
  step as ⟨w1, c1⟩
  step as ⟨i4, h4, _⟩
  step as ⟨i5, h5, _⟩
  step as ⟨z1, hz1, _⟩
  refine ⟨t, z1, rfl, ?_, g⟩
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : w0.val = (f j).val := by rw [c0]; have : y0.val = (f j).val := by rw [e0]; exact b0
                                     scalar_tac
  have v1 : w1.val = (f (j + 1)).val := by rw [c1]; have : y1.val = (f (j + 1)).val := by rw [e1']; exact b1
                                           scalar_tac
  have l0 := (f j).isLt; have l1' := (f (j + 1)).isLt
  have v4 : i4.val = w1.val * 2 ^ 8 := by rw [h4, sz, Nat.shiftLeft_eq]; omega
  have v5 : i5.val = w0.val + w1.val * 2 ^ 8 := h5.trans (Rust.Scalar.or_high (by omega) v4)
  rw [hz1, UScalar.val_and, v5, v0, v1]
  show _ = ((f j).val + 256 * (f (j + 1)).val) &&& mask.val
  congr 1; omega
theorem hash_below_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) (bound mask : U32) :
    let R := Rule.masked bound.val mask.val
    if R.Finds f i then nunatak_hash.hash.below s bound mask ⦃ z s' => z.val = R.kept f i 0 ∧ Mldsa.Gives s' f (R.place f i 1) ⦄
    else nunatak_hash.hash.below s bound mask = div := by
  refine reject_loop (Rule.masked bound.val mask.val) f _ (fun s z j => below_more bound mask s z j) (fun s z h => ?_) s _ i hs
    le_rfl
  show nunatak_hash.hash.below_loop.body bound mask s z = _
  unfold nunatak_hash.hash.below_loop.body
  simp only [ct.open, bind_tc_ok]
  rw [if_neg (by have : z.val < bound.val := h; simpa using this)]

end Refine.Nunatak
