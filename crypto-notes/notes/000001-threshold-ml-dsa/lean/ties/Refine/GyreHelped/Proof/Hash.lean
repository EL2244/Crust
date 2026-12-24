import Refine.GyreHelped.Proof.Base
import Refine.GyreHelped.Proof.Digits
import Refine.GyreHelped.Statement.Game
import Refine.Mldsa.Proof.Keccak
import Fips204.Proof.Forms
/-! # The oracles -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Fips204.Keccak (encodeString)
open Mldsa (Took accepted)

theorem absorb_from_spec [Wide] {r n d M} (x : mldsa.keccak.Xof) (p : Slice (Slice U8)) (i : Usize) (h : Took x r n d M)
    (hp : ∀ s ∈ p.val, Small s.val) : gyre_helped_hash.hash.absorb_from x p i ⦃ y =>
      Took y r n d (M ++ ((parts p.val).drop i.val).flatMap encodeString) ⦄ := by
  induction e : p.val.length - i.val generalizing x i M with
  | zero =>
    rw [gyre_helped_hash.hash.absorb_from]
    rw [if_neg (by scalar_tac), WP.spec_ok, List.drop_of_length_le (by simp [parts]; omega)]
    simpa using h
  | succ k ih =>
    have hi : i.val < p.val.length := by omega
    rw [gyre_helped_hash.hash.absorb_from]
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step as ⟨s', _⟩
    have small : Small s.val := hp s (hs ▸ List.getElem_mem _)
    step with Mldsa.absorb_string_spec x s h (by unfold Small at small; omega) as ⟨y, hy⟩
    step as ⟨j, hj⟩
    refine WP.spec_mono (ih y j hy (by omega)) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hi), List.flatMap_cons, ← List.append_assoc, ← hj]
    simpa [parts, hs] using hz
theorem stream_spec [Wide] (l p) (h : Input l p) :
    gyre_helped_hash.hash.stream l p ⦃ s => Mldsa.Gives s (stream (bytes l.val) (parts p.val)) 0 ⦄ := by
  unfold gyre_helped_hash.hash.stream
  step with Mldsa.labelled_spec l h.1.1 (by have := h.1.2; unfold Small at this; omega) as ⟨y, hy⟩
  step with absorb_from_spec y p 0#usize hy h.2 as ⟨z, hz⟩
  step with Mldsa.finish_spec z hz as ⟨s, hs⟩
  unfold stream
  rw [← Mldsa.labelled_eq _ _ fun t => h.1.1 (bytes_injective t)]
  simpa using hs

/-- The crate's stream is that of mldsa. -/
theorem squeeze_eq : @gyre_helped_hash.hash.Stream.squeeze = @mldsa.keccak.Stream.squeeze := by
  funext s o
  unfold gyre_helped_hash.hash.Stream.squeeze
  exact bind_pure (mldsa.keccak.Stream.squeeze s o)

theorem accepted_succ (x : ℕ → Fin 256) (t : ℕ) : accepted x (t + 1) =
    accepted x t ++ (Fips204.coeffFromThreeBytes (x (3 * t)) (x (3 * t + 1)) (x (3 * t + 2))).toList := by
  rw [accepted, List.range_succ, List.filterMap_append, ← accepted]
  refine congrArg _ ?_
  simp only [List.filterMap_cons, List.filterMap_nil]
  split <;> simp_all
theorem accepted_prefix (x : ℕ → Fin 256) {t u : ℕ} (h : t ≤ u) : accepted x t <+: accepted x u := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [accepted_succ]; exact ih.trans (List.prefix_append _ _)
/-- From the triple `t` on, the call returns the next value below `q`, if one comes before the triple `u`. -/
theorem uniform_spec {x : ℕ → Fin 256} {t u : ℕ} (s : mldsa.keccak.Stream) (h : Mldsa.Gives s x (3 * t))
    (more : (accepted x t).length < (accepted x u).length) : gyre_helped_hash.hash.uniform s ⦃ a s' =>
      ∃ t' y, Is a y ∧ Mldsa.Gives s' x (3 * t') ∧ accepted x t' = accepted x t ++ [y] ⦄ := by
  unfold gyre_helped_hash.hash.uniform gyre_helped_hash.hash.uniform_loop
  have main : ∀ k t' s, u - t' = k → Mldsa.Gives s x (3 * t') → accepted x t' = accepted x t →
      loop (fun s => gyre_helped_hash.hash.uniform_loop.body s) s ⦃ a s' =>
        ∃ t' y, Is a y ∧ Mldsa.Gives s' x (3 * t') ∧ accepted x t' = accepted x t ++ [y] ⦄ := by
    intro k
    induction k with
    | zero =>
      intro t' s e _ same
      have := (accepted_prefix x (show u ≤ t' by omega)).length_le
      rw [same] at this; omega
    | succ k ih =>
      intro t' s e g same
      rw [loop]
      refine WP.spec_bind (Pₘ := fun r => match r with
        | .cont s' => Mldsa.Gives s' x (3 * (t' + 1)) ∧ accepted x (t' + 1) = accepted x t'
        | .done (a, s') => ∃ y, Is a y ∧ Mldsa.Gives s' x (3 * (t' + 1)) ∧ accepted x (t' + 1) = accepted x t' ++ [y]) ?_ ?_
      · unfold gyre_helped_hash.hash.uniform_loop.body
        rw [squeeze_eq]
        step as ⟨b, back, hb, hback⟩
        step with Mldsa.squeeze_spec s b g as ⟨s', o, o1, o2, o3⟩
        have hl : b.val.length = 3 := by simp [hb]
        rw [hl] at o1 o2 o3
        have e0 : (back o).val = o.val := by rw [hback, Array.from_slice_val _ _ o1]
        have cell (i : ℕ) (hi : i < 3) : (back o).val[i]!.val = (x (3 * t' + i)).val := by
          have := congrArg (·.getD i 0) o2
          rw [e0, getElem!_pos _ i (by omega), ← bytes_getD, this, Mldsa.read, List.getD_eq_getElem _ _ (by simpa using hi),
            List.getElem_ofFn]
        simp only [Std.lift, ct.open, bind_tc_ok, decide_eq_true_eq]
        step with array_get as ⟨b0, h0⟩
        step with array_get as ⟨b1, h1⟩
        step as ⟨c1, e1, _⟩
        step with array_get as ⟨b2, h2⟩
        step as ⟨c2, e2, _⟩
        have v0 : b0.val = (x (3 * t')).val := h0 ▸ cell 0 (by norm_num)
        have v1 : b1.val = (x (3 * t' + 1)).val := h1 ▸ cell 1 (by norm_num)
        have v2 : b2.val = (x (3 * t' + 2)).val := h2 ▸ cell 2 (by norm_num)
        have l0 := (x (3 * t')).2
        have l1 := (x (3 * t' + 1)).2
        have l2 := (x (3 * t' + 2)).2
        have z : (UScalar.cast .U32 b0 ||| c1 ||| c2).val = 2 ^ 16 * (b2.val % 128) + 2 ^ 8 * b1.val + b0.val := by
          have s32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
          have a2 : (UScalar.cast .U32 (b2 &&& 127#u8)).val = b2.val % 128 := by
            rw [show (UScalar.cast .U32 (b2 &&& 127#u8)).val = (b2 &&& 127#u8).val by simp, UScalar.val_and]
            exact Nat.and_two_pow_sub_one_eq_mod _ 7
          rw [show (UScalar.cast .U32 b1).val = b1.val by simp, s32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at e1
          rw [a2, s32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at e2
          rw [UScalar.val_or, UScalar.val_or, show (UScalar.cast .U32 b0).val = b0.val by simp, e1, e2, or_shift (x := b0.val) (by omega),
            or_shift (by omega)]
          omega
        have hQ : mldsa.ring.Q.val = q := Mldsa.Q_val
        have c : Fips204.coeffFromThreeBytes (x (3 * t')) (x (3 * t' + 1)) (x (3 * t' + 2)) =
            if (UScalar.cast .U32 b0 ||| c1 ||| c2).val < q then some ((UScalar.cast .U32 b0 ||| c1 ||| c2).val : Fq) else none := by
          rw [z, v0, v1, v2, Fips204.coeffFromThreeBytes]
          rw [show (if (x (3 * t' + 2)).val > 127 then (x (3 * t' + 2)).val - 128 else (x (3 * t' + 2)).val) =
            (x (3 * t' + 2)).val % 128 by split_ifs <;> omega]
        generalize UScalar.cast .U32 b0 ||| c1 ||| c2 = w at c
        split
        · have lt : w.val < q := by scalar_tac
          exact (WP.spec_ok _).2 ⟨_, is_of_lt lt, o3, by rw [accepted_succ, c, if_pos lt]; rfl⟩
        · exact (WP.spec_ok _).2 ⟨o3, by rw [accepted_succ, c, if_neg (by scalar_tac)]; simp⟩
      · rintro (s' | ⟨a, s'⟩) h
        · exact ih (t' + 1) s' (by omega) h.1 (h.2.trans same)
        · obtain ⟨y, h1, h2, h3⟩ := h
          exact (WP.spec_ok _).2 ⟨t' + 1, y, h1, h2, same ▸ h3⟩
  exact main _ t s rfl h rfl

theorem hashes [Wide] : Hashes := by
  intro l p h
  refine ⟨?_, ?_, fun n t hn more => ?_⟩
  · show gyre_helped_hash.hash.digest l p ⦃ _ ⦄
    unfold gyre_helped_hash.hash.digest
    rw [squeeze_eq]
    step with stream_spec l p h as ⟨s, hs⟩
    step as ⟨b, back, hb, hback⟩
    step with Mldsa.squeeze_spec s b hs as ⟨s', o, o1, o2, o3⟩
    have hl : b.val.length = 64 := by simp [hb]
    rw [hback, Array.from_slice_val _ _ (by exact o1.trans hl), o2, hl]
    simp only [Mldsa.read, zero_add]
  · show gyre_helped_hash.hash.short l p ⦃ _ ⦄
    unfold gyre_helped_hash.hash.short
    rw [squeeze_eq]
    step with stream_spec l p h as ⟨s, hs⟩
    step as ⟨b, back, hb, hback⟩
    step with Mldsa.squeeze_spec s b hs as ⟨s', o, o1, o2, o3⟩
    have hl : b.val.length = 32 := by simp [hb]
    rw [hback, Array.from_slice_val _ _ (by exact o1.trans hl), o2, hl]
    simp only [Mldsa.read, zero_add]
  · show gyre_helped_hash.hash.values l p n ⦃ _ ⦄
    have := Wide.max
    unfold gyre_helped_hash.hash.values gyre_helped_hash.hash.uniforms gyre_helped_hash.hash.uniforms_loop
    step with stream_spec l p h as ⟨s, hs⟩
    generalize stream (bytes l.val) (parts p.val) = x at *
    have same {u : ℕ} (k : ℕ) (h1 : (accepted x u).length = k) (h2 : k ≤ (accepted x t).length) :
        accepted x u = (accepted x t).take k := by
      rcases le_total u t with c | c
      · exact h1 ▸ List.prefix_iff_eq_take.1 (accepted_prefix x c)
      · have := (accepted_prefix x c).eq_of_length_le (by omega)
        rw [← this, List.take_of_length_le (by rw [this]; omega)]
    refine WP.spec_bind (index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec U32) =>
      ∃ u, Mldsa.Gives r.1 x (3 * u) ∧ Holds r.2.val (accepted x u) ∧ (accepted x u).length = k)
      (fun r : alloc.vec.Vec U32 × mldsa.keccak.Stream => Holds r.1.val ((accepted x t).take n.val)) _ _ _ (by simp)
      ⟨0, hs, rfl, rfl⟩ ?_ ?_) fun ⟨_, _⟩ h => (WP.spec_ok _).2 h
    · rintro i it it' ⟨s, o⟩ hi e ⟨u, g1, g2, g3⟩
      have hl := g2.length
      dsimp only at g1 g2 hl
      simp only [gyre_helped_hash.hash.uniforms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with uniform_spec (u := t) s g1 (by omega) as ⟨a, s', u', y, f1, f2, f3⟩
      step with alloc.vec.Vec.push_spec o a (by omega) as ⟨o', ho⟩
      exact ⟨_, rfl, u', f2, by rw [ho, f3]; exact g2.push f1, by simp [f3, g3]⟩
    · rintro it it' ⟨s, o⟩ e ⟨u, g1, g2, g3⟩
      simp only [gyre_helped_hash.hash.uniforms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact ⟨_, rfl, same _ g3 more ▸ g2⟩
theorem realPlays [Wide] : RealPlays := by
  intro long
  choose t ht using long
  refine ⟨⟨fun l p i => stream l p i, fun l p i => stream l p i, fun l p c => (accepted (stream l p) (t l p (c + 1))).getD c 0⟩,
    fun l p h => (hashes l p h).1, fun l p h => (hashes l p h).2.1, fun l p n h hn => ?_⟩
  refine WP.spec_mono ((hashes l p h).2.2 n _ hn (ht _ _ _)) fun r hr => ?_
  convert hr using 1
  have h1 := ht (bytes l.val) (parts p.val) n.val
  apply List.ext_getElem (by simpa using h1)
  intro i i1 i2
  have i0 : i < n.val := by simpa using i1
  have h2 := ht (bytes l.val) (parts p.val) (i + 1)
  rw [List.getElem_map, List.getElem_range, List.getElem_take]
  dsimp only
  rw [List.getD_eq_getElem _ _ (by omega)]
  rcases le_total (t (bytes l.val) (parts p.val) (i + 1)) (t (bytes l.val) (parts p.val) n.val) with c | c
  · exact (accepted_prefix _ c).getElem _
  · exact ((accepted_prefix _ c).getElem _).symm
theorem plays_ext [Wide] (O : Oracles) : Plays O.ext O := by
  have := Wide.max
  refine ⟨fun l p _ => (WP.spec_ok _).2 (bytes_arr _ _), fun l p _ => (WP.spec_ok _).2 (bytes_arr _ _), fun l p n _ hn => ?_⟩
  refine WP.spec_mono (words_spec .U32 _ (by simp; omega) fun x hx => ?_) fun v hv => by rw [Holds, hv, List.map_map]; rfl
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact (ZMod.val_lt _).trans (by decide)
theorem anyPlays [Wide] : AnyPlays := fun O => ⟨_, plays_ext O⟩
end Refine.GyreHelped
