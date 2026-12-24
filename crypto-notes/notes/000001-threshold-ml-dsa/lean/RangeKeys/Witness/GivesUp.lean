import RangeKeys.Witness.Steady
/-! # The signer of ML-DSA-65 can give up

The witnesses of whole runs ask that no run of the identity signer gives up. This premise fails for ML-DSA-65 with a bound on its passes,
under every hash function and at every key, since each pass can draw a nonce that is too long. -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function

/-- For each bound on the passes, each function for the hash, each key and each string, some run of the signer gives up. So `SignsWell`
and `Lists.SignsUnder` hold under no functions. -/
def GivesUp : Prop := ∀ L, let Γ := World.rom.mldsa false Stock.key L 55
  (∀ H : Bytes → Out, ∀ k ∈ (fixed H Γ.keygen).support, ∀ m, none ∈ (fixed H (Γ.sign k.2 m)).support) ∧
  ∀ G : Setting, G.Γ = Γ → (∀ g : Oracles G, ¬ SignsWell g) ∧ ∀ H, ¬ Lists.SignsUnder G H

theorem loop_none {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} (p : Prog Z V (Option α)) (h : none ∈ (fixed g p).support) (L : ℕ) :
    none ∈ (fixed g (firstSome p L)).support := by
  induction L with
  | zero => exact (PMF.mem_support_pure_iff ..).2 rfl
  | succ L ih =>
    rw [firstSome, fixed_bind, PMF.mem_support_bind_iff]
    exact ⟨none, h, ih⟩
theorem long_response {e : Vec 5 Fq} (h : size (centred e) ≤ 196) : ¬ size (centred (modq (fun _ => 524288) + e)) < 524288 - 196 := by
  have h0 := size_le_iff.1 h 0
  have v : centred (modq (fun _ => 524288) + e) 0 = 524288 + centred e 0 := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp [modq, centred], ?_⟩
    simp only [Set.mem_Ioc, q]
    omega
  intro l
  have := size_le_iff.1 (Nat.le_of_lt_succ (n := 524091) l) 0
  omega
theorem attempt_none (H : Bytes → Out) (A : Mat) {s : Pair} (hs : size s.1 ≤ 4) (mu : Bytes) :
    none ∈ (fixed H (Stock.attempt call 55 A s mu : Prog Bytes (fun _ => Out) _)).support := by
  have top : (fun _ => 524288) ∈ (boxInt 5 (-524287) 1048575).support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => Fin.last _, by simp [unif], funext fun _ => by simp⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, top, (PMF.mem_support_pure_iff _ _).2 (if_neg fun h => ?_).symm⟩
  exact long_response (size_scale_challenge _ ((size_centred_modq _).trans hs)) h.1

theorem givesUp : GivesUp := fun L => by
  have run (H : Bytes → Out) : ∀ k ∈ (fixed H (World.rom.mldsa false Stock.key L 55).keygen).support, ∀ m,
      none ∈ (fixed H ((World.rom.mldsa false Stock.key L 55).sign k.2 m)).support := by
    intro k hk m
    obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hk
    exact (fixed_sign H L a s m).symm ▸ loop_none _ (attempt_none H a.2 (short_key hs).1 _) L
  refine ⟨run, ?_⟩
  rintro ⟨N, U, L', B, Λ, ks, ny, b, R, C, sh, no, Γ, str⟩ rfl
  refine ⟨fun g well => ?_, fun H well => ?_⟩
  swap
  · obtain ⟨k, hk⟩ := PMF.support_nonempty (fixed H (World.rom.mldsa false Stock.key L 55).keygen)
    obtain ⟨σ, e, -⟩ := well k hk [] none (run H k hk [])
    exact nomatch e
  obtain ⟨k, hk⟩ := PMF.support_nonempty (fixed (fun x => g (.h x)) (World.rom.mldsa false Stock.key L 55).keygen)
  have := well k (by rwa [fixed_via g (u := fun x => g (.h x)) (fun _ => rfl)]) [] none
    (by rw [fixed_via g (u := fun x => g (.h x)) (fun _ => rfl)]; exact run _ k hk [])
  obtain ⟨σ, e, -⟩ := this
  exact nomatch e
end RangeKeys.Witness
