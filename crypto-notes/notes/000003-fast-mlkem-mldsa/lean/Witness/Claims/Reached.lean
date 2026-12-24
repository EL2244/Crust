import Witness.Claims.DsaContracts
import Witness.Claims.Signer
/-! # Round functions under which the samplers of ML-DSA stay within the bounds of appendix C, and round functions under which they do not end -/
namespace PQ.Dsa.Tight
open Spec Spec.Keccak Spec.Dsa Math.Dsa Tells

theorem soon_key : ∀ P ∈ [mldsa44, mldsa65, mldsa87], ∀ ξ, @SoonKey nought P ξ := fun P hP _ =>
  ⟨fun _ _ _ _ => by unfold shake128; rw [sponge_nought]; decide +kernel, fun _ _ => by
    unfold shake256; rw [sponge_nought]
    exact (by decide +kernel : ∀ P ∈ [mldsa44, mldsa65, mldsa87], 256 ≤ (halves P.η (take (fun _ => 0) 481)).length) P hP⟩

theorem signs_soon [Perm] {p} (hp : p ∈ spots) (g : Gives p) : SignsSoon mldsa44 (key p) (zeros 64) (zeros 32) signature := by
  have e : H ((skDecode mldsa44 (key p)).K ++ zeros 32 ++ zeros 64) 64 = bytes55 64 := seed_fives g
  have r : (skDecode mldsa44 (key p)).ρ = zeros 32 := (parts p hp).1
  refine ⟨inRange hp, fun i hi j hj => ?_, nil, 0, by decide, (matrix_nil hp g).1, by rw [e]; exact accepted hp g, fun m hm => ?_⟩
  · rw [r, shake_blank (g.matrix i hi j hj)]; decide +kernel
  · rw [Nat.le_zero.1 hm, e, Nat.zero_mul, ← commitHash, (sampled hp g).1, SoonC, shake_fives (g.other _ (by simp))]; decide +kernel

theorem some_signer : ∃ (_ : Perm) (sk μ rnd σ : Bytes), SignsSoon mldsa44 sk μ rnd σ :=
  ⟨world 128, _, _, _, _, @signs_soon (world 128) _ (by decide) (gives (by decide))⟩

def ones : State := List.replicate 25 (-1)

/-- All bytes of all hashes are 255. -/
@[reducible] def full : Perm := rounds (fun _ => ones) fun _ => rfl

theorem blocks {rate} (h : rate = 136 ∨ rate = 168) (suffix m) : ∃ c, (pad rate suffix m).length / rate = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero (by
    simp only [pad]; split <;> simp only [List.length_append, List.length_replicate, List.length_singleton] <;> rcases h with rfl | rfl <;> omega)

theorem sponge_ones [Perm] (p : ∀ a, permute a = ones) {rate} (h : rate = 136 ∨ rate = 168) (suffix m) :
    sponge rate suffix m = fun _ => 255 := funext fun i => by
  have a : absorb rate (pad rate suffix m) = ones := by
    obtain ⟨c, e⟩ := blocks h suffix m
    rw [absorb, e, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock, p]
  have r : ∀ n, Nat.repeat permute n ones = ones := fun n => by
    cases n with
    | zero => rfl
    | succ n => exact p _
  rw [sponge, squeeze, a, r]
  exact (by decide +kernel : ∀ j < 168, byte ones j = 255) _ (by rcases h with rfl | rfl <;> omega)

theorem sponge_full {rate} (h : rate = 136 ∨ rate = 168) (suffix m) : @sponge full rate suffix m = fun _ => 255 :=
  @sponge_ones full (permute_rounds _ _) rate h suffix m

/-- Each reason that names a sampler can hold. -/
theorem short : ∀ P ∈ [mldsa44, mldsa65, mldsa87], ∀ x, ¬@FullA full P x ∧ ¬@FullS full P x ∧ ¬@FullC full P x ∧ @FallsShort full P x := by
  intro P hP x
  have k := (by decide +kernel : ∀ P ∈ [mldsa44, mldsa65, mldsa87], 0 < P.k ∧ 0 < P.l ∧ ¬256 ≤ (halves P.η (take (fun _ => 255) 544)).length ∧
    (ballWalk P.τ (take (fun _ => 255) 272)).1 ≠ 256) P hP
  have a (y) : ¬@FullA full P y := fun h => by
    have := h 0 k.1 0 k.2.1
    unfold shake128 at this; rw [sponge_full (.inr rfl)] at this; revert this; decide +kernel
  refine ⟨a x, fun h => ?_, fun h => ?_, fun h => a _ h.1⟩
  · have := h 0 (by omega)
    unfold shake256 at this; rw [sponge_full (.inl rfl)] at this; exact k.2.2.1 this
  · unfold FullC shake256 at h; rw [sponge_full (.inl rfl)] at h; exact k.2.2.2 h

/-- SHAKE128 of a short string gives zeros, SHAKE256 bytes 255. -/
@[reducible] def mixed : Perm := rounds (fun a => if a.getD 20 0 = 0x8000000000000000 ∨ a.getD 24 0 = 1 then blank else ones) fun a => by
  split <;> rfl

theorem shake_ones [Perm] (p : ∀ a, permute a = if a.getD 20 0 = 0x8000000000000000 ∨ a.getD 24 0 = 1 then blank else ones) (m n) :
    take (shake256 m) n = take (fun _ => 255) n := by
  have step {a} (h : a = zero ∨ a = ones) {b : Bytes} (l : b.length ≤ 136) : absorbBlock a b = ones := by
    have d (k) (hk : 136 ≤ k) : b.drop k = [] := List.drop_of_length_le (by omega)
    rw [absorbBlock, p, ite_eq_right]
    rcases h with rfl | rfl <;> simp [zero, ones, lanes, d, little]
  have all (q : Bytes) : ∀ c, (List.range (c + 1)).foldl (fun a i => absorbBlock a ((q.drop (136 * i)).take 136)) zero = ones := fun c => by
    induction c with
    | zero => rw [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil]; exact step (.inl rfl) (List.length_take_le ..)
    | succ c ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]; exact step (.inr rfl) (List.length_take_le ..)
  have a : absorb 136 (pad 136 0x1f m) = ones := by
    obtain ⟨c, e⟩ := blocks (.inl rfl) 0x1f m
    rw [absorb, e, all]
  have r : ∀ n, Nat.repeat permute n ones = ones := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, ih, p]; rfl
  refine congrArg (take · n) (funext fun i => ?_)
  rw [shake256, sponge, squeeze, a, r]
  exact (by decide +kernel : ∀ j < 136, byte ones j = 255) _ (Nat.mod_lt _ (by decide))

/-- Signing gives up if the matrix can be sampled and the challenge cannot. -/
theorem gives_up (μ rnd) : @GivesUp mixed mldsa44 (zeros 2560) μ rnd := by
  have r : ∀ n, Nat.repeat (@permute mixed) n blank = blank := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, ih, permute_rounds]; rfl
  have a := (by decide +kernel : ∀ i < 4, ∀ j < 4,
    @absorb mixed 168 (pad 168 0x1f (part (zeros 2560) 0 32 ++ integerToBytes j 1 ++ integerToBytes i 1)) = blank)
  refine ⟨upTo 4 fun _ => upTo 4 fun _ => .ofList (List.replicate 256 0), 0, mapM_range fun i hi => mapM_range fun j hj => ?_, nofun, .inr ?_⟩
  · have := @rejNTTPoly_eq mixed (part (zeros 2560) 0 32 ++ integerToBytes j 1 ++ integerToBytes i 1) 256
    rw [@shake_blank mixed _ (funext fun n => (congrArg _ (a i hi j hj)).trans (r n)), numbers.2.2.2.2.2.2.1] at this
    exact this List.length_replicate
  · unfold FullC; rw [@shake_ones mixed (permute_rounds _ _)]; decide +kernel

end PQ.Dsa.Tight
