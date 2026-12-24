import Refine.Nunatak.Proof.BodiesLoops
/-! # The samplers of src/hash.rs that fill a slice -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical

/-- A loop over the places of a slice, which writes place k from a stream at the place pos k of f. -/
theorem stream_fill {T σ : Type} [Inhabited T] {f : Flow} (pos : ℕ → ℕ) (P : ℕ → T → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) (mldsa.keccak.Stream × Slice T)))
    (get : σ → mldsa.keccak.Stream × Slice T) (out : Slice T) (x : σ) (ho : (get x).2 = out) (hs : Mldsa.Gives (get x).1 f (pos 0))
    (turn : ∀ (k : Usize) it it' y, k.val < out.val.length → nextOf it = ok (some k, it') →
      (get y).2.val.length = out.val.length → Mldsa.Gives (get y).1 f (pos k.val) → body (it, y) ⦃ r => ∃ y' v, r = cont (it', y') ∧
        P k.val v ∧ (get y').2.val = (get y).2.val.set k.val v ∧ Mldsa.Gives (get y').1 f (pos (k.val + 1)) ⦄)
    (last : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done (get y))) :
    loop body (⟨0#usize, out.len⟩, x) ⦃ s' v => v.val.length = out.val.length ∧ (∀ k < out.val.length, P k v.val[k]!) ∧
      Mldsa.Gives s' f (pos out.val.length) ⦄ := by
  refine index_loop body (fun k y => (get y).2.val.length = out.val.length ∧ (∀ j < k, P j (get y).2.val[j]!) ∧
    Mldsa.Gives (get y).1 f (pos k)) _ _ _ x (by simp) ⟨by rw [ho], fun j h => by simp at h, hs⟩ ?_ ?_
  · rintro k it it' y hk e ⟨l, a, g⟩
    have hk : k.val < out.val.length := by simpa using hk
    refine spec_mono (turn k it it' y hk e l g) ?_
    rintro _ ⟨y', v, rfl, hv, ey, g'⟩
    refine ⟨y', rfl, by rw [ey, List.length_set, l], fun j hj => ?_, g'⟩
    rw [ey, set_at _ _ _ _ (by omega)]
    split_ifs with c
    exacts [c ▸ hv, a j (by omega)]
  · rintro it it' y e ⟨l, a, g⟩
    rw [last it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, l, by simpa using a, by simpa using g⟩

variable {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i)
include hs
theorem hash_uniform_spec (out : Slice U32) (h : Rule.modq.Serves f i out.val.length) :
    nunatak_hash.hash.uniform s out ⦃ s' v => nats v.val = .ofFn (fun k : Fin out.val.length => Rule.modq.kept f i k) ∧
      Mldsa.Gives s' f (Rule.modq.place f i out.val.length) ⦄ := by
  unfold nunatak_hash.hash.uniform nunatak_hash.hash.uniform_loop
  refine spec_mono (stream_fill (Rule.modq.place f i) (fun k (v : U32) => v.val = Rule.modq.kept f i k) _ id out (s, out) rfl hs
    ?_ ?_) fun r ⟨l, a, g⟩ => ⟨nats_iff.2 ⟨l, fun k => a k k.isLt⟩, g⟩
  · rintro k it it' ⟨t, y⟩ hk e l g
    have l' : y.val.length = out.val.length := l
    simp only [nunatak_hash.hash.uniform_loop.body, e, bind_tc_ok]
    have := hash_below_q_spec t g
    rw [if_pos (h k hk), Rule.kept_add, Rule.place_add] at this
    step with this as ⟨z, t', ez, g'⟩
    step as ⟨y', ey⟩
    exact ⟨_, z, rfl, ez, by simp [ey], g'⟩
  · rintro it it' ⟨t, y⟩ e
    simp only [nunatak_hash.hash.uniform_loop.body, e, bind_tc_ok]; rfl
theorem hash_range_spec (low : I32) (count mask : U32) (out : Slice I32) (hl : low.val < 2 ^ 30)
    (h : (Rule.masked count.val mask.val).Serves f i out.val.length) :
    nunatak_hash.hash.range s low count mask out ⦃ s' v =>
      IntsAre v.val (fun k : Fin out.val.length => low.val + (Rule.masked count.val mask.val).kept f i k) ∧
      Mldsa.Gives s' f ((Rule.masked count.val mask.val).place f i out.val.length) ⦄ := by
  unfold nunatak_hash.hash.range nunatak_hash.hash.range_loop
  refine spec_mono (stream_fill ((Rule.masked count.val mask.val).place f i)
    (fun k (v : I32) => v.val = low.val + (Rule.masked count.val mask.val).kept f i k) _ id out (s, out) rfl hs
    ?_ ?_) fun r ⟨l, a, g⟩ => ⟨ints_iff.2 ⟨l, fun k => a k k.isLt⟩, g⟩
  · rintro k it it' ⟨t, y⟩ hk e l g
    have l' : y.val.length = out.val.length := l
    simp only [nunatak_hash.hash.range_loop.body, e, bind_tc_ok]
    have := hash_below_spec t g count mask
    simp only [if_pos (h k hk), Rule.kept_add, Rule.place_add] at this
    step with this as ⟨z, t', ez, g'⟩
    have small : z.val < 2 ^ 16 := by
      rw [ez]
      refine lt_of_le_of_lt Nat.and_le_left ?_
      generalize Rule.place _ f i _ + _ = j
      have := (f j).isLt; have := (f (j + 1)).isLt; omega
    step as ⟨w, ew⟩
    have vw : w.val = z.val := by
      rw [ew]; simp only [UScalar.hcast_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq]; split_ifs <;> omega
    step as ⟨u, eu⟩
    step as ⟨y', ey⟩
    exact ⟨_, u, rfl, by rw [eu, vw, ez]; rfl, by simp [ey], g'⟩
  · rintro it it' ⟨t, y⟩ e
    simp only [nunatak_hash.hash.range_loop.body, e, bind_tc_ok]; rfl
theorem hash_small_spec (bits : U32) (out : Slice U8) (hb : bits.val ≤ 8) :
    nunatak_hash.hash.small s bits out ⦃ s' v =>
      nats v.val = .ofFn (fun k : Fin out.val.length => (f (i + k)).val % 2 ^ bits.val) ∧
      Mldsa.Gives s' f (i + out.val.length) ⦄ := by
  unfold nunatak_hash.hash.small nunatak_hash.hash.small_loop
  have p : 2 ^ bits.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hb
  have p' : 0 < 2 ^ bits.val := Nat.two_pow_pos _
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  step as ⟨a, ea, _⟩
  have va : a.val = 2 ^ bits.val := by rw [ea, sz, Nat.shiftLeft_eq]; simp only [UScalar.ofNatCore_val_eq, one_mul]; omega
  step as ⟨b, eb⟩
  step as ⟨m, em⟩
  have vm : m.val = 2 ^ bits.val - 1 := by rw [em]; scalar_tac
  refine spec_mono (stream_fill (i + ·) (fun k (v : U8) => v.val = (f (i + k)).val % 2 ^ bits.val) _
    (fun x : _ × _ × Std.Array U8 1#usize => (x.1, x.2.1)) out (s, out, _) rfl hs ?_ ?_)
    fun r ⟨l, a, g⟩ => ⟨nats_iff.2 ⟨l, fun k => a k k.isLt⟩, g⟩
  · rintro k it it' ⟨t, y, c⟩ hk e l g
    simp only [nunatak_hash.hash.small_loop.body, e, bind_tc_ok]
    step as ⟨s1, back, e1, eback⟩
    have l1 : s1.val.length = 1 := by rw [e1]; exact c.property
    step as ⟨t', w, lw, hw, g'⟩
    rw [l1] at lw hw g'
    have b0 := squeezed (N := 1#usize) c lw hw 0 (by decide)
    rw [eback]
    step with read_spec as ⟨y0, e0⟩
    step as ⟨u, eu, _⟩
    step as ⟨y', ey⟩
    refine ⟨_, u, rfl, ?_, by simp [ey], g'⟩
    rw [eu, Rust.Scalar.and_low vm, e0]; exact congrArg (· % _) b0
  · rintro it it' ⟨t, y, c⟩ e
    simp only [nunatak_hash.hash.small_loop.body, e, bind_tc_ok]; rfl

end Refine.Nunatak
