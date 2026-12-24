import Sylvanite.Spec.Lemmas.Code.Shake
/-!
The SHAKE256 code: absorbing bytes, slices and words extends the message of `Absorbing`; finishing and squeezing keep
`Squeezing` and give the output of SHAKE256.
-/
open Aeneas Aeneas.Std sylvanite_core Shipped

namespace Sylvanite.Impl.Shake
open Fips202

/-- `h` has absorbed the message `m`. -/
def Absorbing (h : sponge.Shake256) (m : List Byte) : Prop :=
  wordsV h.s.val = mid 136 m ∧ h.n.val = m.length % 136

/-- `r` has handed out the first `i` bytes of SHAKE256 of `m`. -/
def Squeezing (r : sponge.Shake256Reader) (m : List Byte) (i : ℕ) : Prop :=
  r.n.val ≤ 136 ∧ ∃ k, i = 136 * k + r.n.val ∧ wordsV r.s.val = iter k (absorbed 136 0x1f#8 m)

@[step] theorem new_spec : sponge.Shake256.new ⦃ h => Absorbing h [] ⦄ := by
  unfold sponge.Shake256.new
  simp only [WP.spec_ok]
  exact ⟨by rw [mid_nil]; rfl, rfl⟩

theorem byte_spec (h : sponge.Shake256) (m : List Byte) (b : U8) (hh : Absorbing h m) :
    h.byte b ⦃ h' => Absorbing h' (m ++ [b.bv]) ⦄ := by
  obtain ⟨h1, h2⟩ := hh
  have hn : h.n.val < 136 := by omega
  unfold sponge.Shake256.byte
  step*
  all_goals
    have e : wordsV (index_mut_back i6).val = xorByte (mid 136 m) (m.length % 136) b.bv := by
      rw [index_mut_back_post, Array.set_val_eq, ← h1, ← h2]
      refine set_xorByte _ _ _ i4_post (by simp; omega) _ _ ?_
      rw [i_post, i2_post, i1_post] at i3_post1
      exact i6_post1.trans (congrArg₂ _ (congrArg _ i5_post) (i3_post1.trans (congrArg (· <<< _) (cast_up b))))
  · have : h.n.val + 1 = 136 := by scalar_tac
    refine ⟨?_, ?_⟩
    · rw [mid_snoc (by omega) (by omega), if_pos (by omega), a1_post, e]
    · simp; omega
  · have : h.n.val + 1 ≠ 136 := by scalar_tac
    refine ⟨?_, ?_⟩
    · rw [mid_snoc (by omega) (by omega), if_neg (by omega), e]
    · simp; omega

theorem absorb_spec (h : sponge.Shake256) (m : List Byte) (data : Slice U8) (hh : Absorbing h m) :
    h.absorb data ⦃ h' => Absorbing h' (m ++ bytesV data.val) ⦄ := by
  unfold sponge.Shake256.absorb sponge.Shake256.absorb_loop
  apply loop.spec_decr_nat (fun (p : sponge.Shake256 × Usize) => data.length - p.2.val)
    (fun p => p.2.val ≤ data.length ∧ Absorbing p.1 (m ++ bytesV (data.val.take p.2.val)))
  · rintro ⟨g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sponge.Shake256.absorb_loop.body
    dsimp only
    split
    · have hi : i.val < data.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step with byte_spec _ _ _ h2 as ⟨g1, hg⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, bytesV, List.map_append, ← List.append_assoc, ← hx]
      exact hg
    · have : i.val = data.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this, List.take_length] at h2
  · exact ⟨by simp, by simpa [bytesV] using hh⟩

theorem absorb_word_spec (h : sponge.Shake256) (m : List Byte) (w : U64) (hh : Absorbing h m) :
    h.absorb_word w ⦃ h' => Absorbing h' (m ++ bytesOfLane w.bv) ⦄ := by
  unfold sponge.Shake256.absorb_word sponge.Shake256.absorb_word_loop
  apply loop.spec_decr_nat (fun (p : sponge.Shake256 × I32) => 8 - p.2.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 8 ∧
      Absorbing p.1 (m ++ (List.range p.2.toNat).map fun k => (w.bv >>> (8 * k)).setWidth 8))
  · rintro ⟨g, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold sponge.Shake256.absorb_word_loop.body
    split
    · have hi : i.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx, hx'⟩
      step as ⟨b, hb⟩
      step with byte_spec _ _ _ h2 as ⟨g1, hg⟩
      step as ⟨j, hj⟩
      have e1 : j.toNat = i.toNat + 1 := by scalar_tac
      have e2 : i1.val.toNat = 8 * i.toNat := by scalar_tac
      refine ⟨by omega, by omega, ?_, by scalar_tac⟩
      rw [e1, List.range_succ, List.map_append, ← List.append_assoc]
      have eb : b.bv = (w.bv >>> (8 * i.toNat)).setWidth 8 := by
        rw [hb, ← e2]; exact (cast_down x).trans (congrArg _ hx')
      rw [eb] at hg
      exact hg
    · have : i.toNat = 8 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at h2
  · exact ⟨by simp, by simp, by simpa using hh⟩

theorem finish_state (h : sponge.Shake256) (m : List Byte) (hh : Absorbing h m) :
    h.finish ⦃ r => r.n.val = 0 ∧ wordsV r.s.val = absorbed 136 0x1f#8 m ⦄ := by
  obtain ⟨h1, h2⟩ := hh
  have hn : h.n.val < 136 := by omega
  unfold sponge.Shake256.finish
  step*
  have e : wordsV s.val = xorByte (mid 136 m) (m.length % 136) 0x1f#8 := by
    rw [s_post, Array.set_val_eq, ← h1, ← h2]
    refine set_xorByte _ _ _ i3_post (by simp; omega) _ _ ?_
    rw [i1_post, i_post] at i2_post1
    exact i5_post1.trans (congrArg₂ _ (congrArg _ i4_post) i2_post1)
  rw [absorbed_eq (by omega) (by omega) _ (by decide), s2_post, s1_post, Array.set_val_eq, ← e]
  refine ⟨rfl, congrArg _ ?_⟩
  refine set_xorByte _ 135 16 rfl (by rw [s.property]; decide) _ _ ?_
  exact i8_post1.trans (congrArg₂ _ (congrArg _ i7_post) i6_post1)

theorem finish_spec (h : sponge.Shake256) (m : List Byte) (hh : Absorbing h m) :
    h.finish ⦃ r => Squeezing r m 0 ⦄ := by
  apply WP.spec_mono (finish_state h m hh)
  rintro r ⟨h1, h2⟩
  exact ⟨by omega, 0, by omega, h2⟩

theorem read_spec (r : sponge.Shake256Reader) (m : List Byte) (i : ℕ) (hh : Squeezing r m i) :
    r.byte ⦃ b r' => Squeezing r' m (i + 1) ∧ b.bv = outByte m i ⦄ := by
  obtain ⟨h1, k, h2, h3⟩ := hh
  unfold sponge.Shake256Reader.byte
  split
  · have hn : r.n.val = 136 := by scalar_tac
    step*
    have hx : wordsV x.val = iter (k + 1) (absorbed 136 0x1f#8 m) := by rw [iter_succ, x_post, h3]
    refine ⟨⟨by simp; omega, k + 1, by simp; omega, hx⟩, ?_⟩
    rw [outByte, show i / 136 = k + 1 by omega, show i % 136 = 0 by omega, ← hx, getD_bytesOfState,
      wordsV_getD _ _ (by simp), b_post, cast_down]
    rw [i2_post, i4_post, i3_post] at i5_post1
    simp only [i1_post] at i5_post1
    exact congrArg _ i5_post1
  · have hn : r.n.val ≠ 136 := by scalar_tac
    step*
    refine ⟨⟨by simp; omega, k, by simp; omega, h3⟩, ?_⟩
    rw [outByte, show i / 136 = k by omega, show i % 136 = r.n.val by omega, ← h3, getD_bytesOfState,
      wordsV_getD _ _ (by simp; omega), b_post, cast_down]
    rw [i2_post, i4_post, i3_post] at i5_post1
    simp only [i1_post] at i5_post1
    exact congrArg _ i5_post1

/-- After `i` bytes, `squeeze` writes the next `out.len()` bytes of SHAKE256. -/
theorem squeeze_spec (r : sponge.Shake256Reader) (m : List Byte) (i : ℕ) (out : Slice U8)
    (hh : Squeezing r m i) :
    r.squeeze out ⦃ r' out' => Squeezing r' m (i + out.length) ∧
      bytesV out'.val = shake256Slice m i out.length ⦄ := by
  unfold sponge.Shake256Reader.squeeze sponge.Shake256Reader.squeeze_loop
  apply loop.spec_decr_nat (fun (p : sponge.Shake256Reader × Slice U8 × Usize) => out.length - p.2.2.val)
    (fun p => p.2.2.val ≤ out.length ∧ p.2.1.length = out.length ∧ Squeezing p.1 m (i + p.2.2.val) ∧
      ∀ j < p.2.2.val, (p.2.1.val[j]!).bv = outByte m (i + j))
  · rintro ⟨g, o, k⟩ ⟨h1, h0, h2, h3⟩
    dsimp only at h0 h1 h2 h3 ⊢
    unfold sponge.Shake256Reader.squeeze_loop.body
    dsimp only
    split
    · have hi : k.val < o.val.length := by scalar_tac
      step with read_spec _ _ _ h2 as ⟨b, g1, hg, hb⟩
      step as ⟨o1, ho⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, by simp [ho, h0], by rw [hj]; exact hg, fun t ht => ?_, by scalar_tac⟩
      rw [ho, Slice.set_val_eq]
      by_cases e : t = k.val
      · subst e; simp [hi, hb]
      · rw [← h3 t (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    · have : k.val = out.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨this ▸ h2, ?_⟩
      rw [slice_eq]
      apply List.ext_getElem (by simpa [bytesV] using h0)
      intro t ht1 ht2
      have ht : t < o.val.length := by simpa [bytesV] using ht1
      have := h3 t (by scalar_tac)
      rw [getElem!_pos o.val t ht] at this
      simpa [bytesV] using this
  · exact ⟨by simp, rfl, hh, by simp⟩

theorem block_spec (h : sponge.Shake256) (m : List Byte) (hh : Absorbing h m) :
    h.block ⦃ r => blockV r = Hash.shakeBlock m ⦄ := by
  unfold sponge.Shake256.block
  step with finish_state _ _ hh as ⟨r, _, hr⟩
  apply WP.spec_mono (rate_words _)
  intro b hb
  funext i
  rw [hb, hr, shakeBlock_state]

end Sylvanite.Impl.Shake
