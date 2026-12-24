import Aggregate.Flat.Proof.Slot
import Aggregate.Half.Statement
open Aggregate.Circuit.Ring Fips204

/-! # Standard signatures meet the relaxed verifier -/

noncomputable section
namespace Aggregate.Half
open Fips204 Common

attribute [local irreducible] Fips204.sampleInBall in
theorem challenge_of {b : Bound} (hb : b.ball ≤ 1032) {ct c} (e : Fips204.sampleInBall ml65 real b ct = some c) :
    challenge ct = some c := by
  show Fips204.sampleInBall ml65 real ⟨1032, 0, 0, 0⟩ ct = some c
  refine sampleInBall_keeps ct ⟨b.ball, 0, 0, 0⟩ ⟨1032, 0, 0, 0⟩ ⟨hb, le_rfl, le_rfl, le_rfl⟩ c ?_
  simpa only [sampleInBall_fold] using e
theorem hint_near (h : Bool) (r : Fq) : (0 ≤ Fips204.useHint ml65 h r ∧ Fips204.useHint ml65 h r < 16) ∧
    ∃ e : ℤ, |e| ≤ 523777 ∧ ((523776 * Fips204.useHint ml65 h r + e : ℤ) : Fq) = r := by
  have lt : r.val < 8380417 := r.val_lt
  have key : (0 ≤ Fips204.useHint ml65 h r ∧ Fips204.useHint ml65 h r < 16) ∧ ∃ k : ℤ, |r.val + 8380417 * k - 523776 * Fips204.useHint ml65 h r| ≤ 523777 := by
    have d : ∃ k : ℤ, (k = 0 ∨ k = -1) ∧ r.val + 8380417 * k =
        523776 * (Fips204.decompose ml65 r).1 + (Fips204.decompose ml65 r).2 := by
      simp only [Fips204.decompose, modpm, q, ml65]
      generalize r.val = n at lt
      norm_num
      split_ifs <;> simp only <;> omega
    have g := decompose_range (p := ml65) (.inr (.inl rfl)) r
    simp only [Fips204.useHint, show ((q - 1) / (2 * ml65.gamma2) : ℕ) = 16 from rfl, show ml65.gamma2 = 261888 from rfl] at g ⊢
    generalize Fips204.decompose ml65 r = y at d g ⊢
    obtain ⟨r1, r0⟩ := y
    obtain ⟨k, -, hk⟩ := d
    replace g : 0 ≤ r1 ∧ r1 < 16 ∧ -261888 ≤ r0 ∧ r0 ≤ 261888 := g
    dsimp only at hk ⊢
    split_ifs
    · exact ⟨by omega, k - (r1 + 1) / 16, by rw [abs_le]; omega⟩
    · exact ⟨by omega, k - (r1 - 1) / 16, by rw [abs_le]; omega⟩
    · exact ⟨by omega, k, by rw [abs_le]; omega⟩
  obtain ⟨h1, k, hk⟩ := key
  refine ⟨h1, _, hk, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, show (8380417 : Fq) = 0 from rfl]
  ring

theorem Proof.relaxes : Relaxes := by
  intro b pk M sig hb hv
  unfold verifyInternal verifyMu at hv
  split at hv
  · cases hv
  rename_i hl
  replace hl : pk.length = 1952 := not_not.1 fun e => hl (.inl e)
  dsimp only
  generalize sigDecode ml65 sig = s at hv ⊢
  obtain ⟨ct, z, _ | h⟩ := s
  · cases hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, decide_eq_true_eq] at hv
  obtain ⟨A, hA, c, hc, hz, hct⟩ := hv
  have l9 := Built.Std.line9_eq A z c (pkDecode ml65 pk).2
  refine ⟨h, rfl, A, hA, c, hc, ?_⟩
  dsimp only
  generalize Vector.map Fips204.intt _ = W at l9 hct ⊢
  set w := Vector.zipWith (Vector.zipWith (Fips204.useHint ml65)) h W with hw
  have at' (k : Fin 6) (u : Fin 256) : w[k][u] = Fips204.useHint ml65 h[k][u] W[k][u] := by simp [hw]
  have len (v : R) : (simpleBitPack v 15).length = 128 := simpleBitPack_length v 15
  have hi (k : Fin 6) (u : Fin 256) : high (Fips204.w1Encode ml65 w) k u = w[k][u] := by
    have := part_flatMap w.toList (simpleBitPack · 15) 128 len [] k (by simp)
    rw [List.append_nil] at this
    rw [high, show ((Fips204.w1Encode ml65 w).drop (128 * k)).take 128 = _ from
      (congrArg (fun l => (l.drop (128 * k)).take 128) (w1Encode_form ml65 w)).trans this, simpleBitUnpack_pack _ _ fun i => by
      have := (hint_near h[k][i] W[k][i]).1
      rw [← at'] at this
      exact ⟨by simpa using this.1, show _ < 16 by simp at this ⊢; omega⟩]
    simp
  choose e he using fun (k : Fin 6) (u : Fin 256) => (hint_near h[k][u] W[k][u]).2
  have ex : ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := ⟨b, by rw [hA]; rfl⟩
  have hE : (expandA ml65 real ex.choose _).get ex.choose_spec = A := by
    let m : Bound := ⟨max b.ball ex.choose.ball, max b.bounded ex.choose.bounded, max b.ntt ex.choose.ntt,
      max b.tries ex.choose.tries⟩
    exact Option.some.inj ((expandA_keeps _ _ m ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ _
      (Option.some_get _).symm).symm.trans (expandA_keeps _ _ m ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _,
        le_max_left _ _⟩ _ hA))
  refine ⟨hl, (congrArg List.length (w1Encode_form ml65 w)).trans ((length_flatMap_const _ _ 128 len).trans (by simp [ml65])), fun m u => ?_, c,
    challenge_of hb (hct ▸ hc), fun k u => if h : u < 256 then e k ⟨u, h⟩ else 0, fun k u => ?_, fun k i => ?_⟩
  · have : z[m][u].natAbs < 524092 := (norm_lt z (by decide)).1 hz m u
    show |z[m][u]| < 2 ^ 19 - 196
    rw [abs_lt]; omega
  · beta_reduce
    split
    exacts [(he _ _).1, by norm_num]
  · rw [show (Shake.X : Xof) = real from rfl]
    simp only [expandAt, dif_pos ex, hE, Flat.transform_eq, Fin.is_lt, dif_pos, Fin.eta]
    have := fun u => congrArg (Int.cast : ℤ → Fq) (l9 k u)
    simp only [line9, rep, Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [show (red fun u : Fin 256 => 523776 * high (Fips204.w1Encode ml65 w) k u + e k u) = _ from
      (funext fun u => by rw [red, hi, at']; exact (he k u).2 : _ = fun u : Fin 256 => W[k][u]).trans (funext this),
      Circuit.Ring.ntt_intt, mul_comm (Circuit.Ring.ntt _ i)]
    congr 4 <;> funext u <;> simp [mul_comm, Circuit.d]

end Aggregate.Half
