import Refine.GraupelFhe.Proof.Engine
/-! # The premises of the claims can be met -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.Graupel Result

/-- Each value of the model has words that hold it, and each table has a lock. -/
def Held : Prop :=
  (∀ y, ∃ v : alloc.vec.Vec U32, Slots v.val y) ∧ (∀ ct, ∃ v : alloc.vec.Vec U32, HoldsNonces v.val ct) ∧
  (∀ n ≤ 2 ^ 20, ∀ x, ∃ v : alloc.vec.Vec U32, Limbs n v.val x) ∧ ∀ T, ∃ l, IsLock l T
theorem held : Held := ⟨slots_of, nonces_of, limbs_of, fun T =>
  let ⟨rows, h⟩ := lockRows_of T; let ⟨l, e⟩ := Lock.from_rows_returns rows T h; ⟨l, rows, h, e⟩⟩

/-- The first constant of offset is half the mask whose twelve bits are all set. -/
theorem offset_mask : 2 * 349665143377 % P4 = mask 4095 % P4 := by decide +kernel

theorem reduced_zeros (count n : ℕ) : Reduced count n (List.replicate (count * (6 * n)) 0#u32) := by
  refine ⟨by simp, fun k hk => ?_⟩
  have := prime_range (k / n % 6) (by omega)
  rw [List.length_replicate] at hk
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hk, Option.getD_some]
  show 0 < _
  omega

/-- A circuit that returns: all its ciphertexts are zero. -/
theorem returns (σ : Reading) : ∃ (J : assembled.Circuit Unit Unit Unit), Nonempty (Returns J (fun _ => ()) σ) := by
  obtain ⟨v, hv⟩ := slots_of 0
  have big := @usize_big
  let w : Slice U32 := Slice.from (List.replicate (4 * (6 * 61440)) 0#u32) (by rw [List.length_replicate]; omega)
  let z : graupel_fhe.opening.Ciphertext := ⟨⟨v⟩, ⟨v⟩⟩
  refine ⟨⟨fun _ _ => ok (), fun _ _ => ok (alloc.vec.Vec.new _), fun _ _ => ok (Array.repeat _ 0#u8), fun _ _ => ok w,
    fun _ _ _ => ok ((), ()), fun _ _ _ _ => ok z, fun _ _ _ => ok z⟩, ⟨⟨fun _ _ => True, fun _ => True, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intros; simp
  · exact fun _ _ => ⟨_, fun _ => rfl⟩
  · exact fun _ _ => ⟨_, fun _ => rfl⟩
  · exact fun _ _ => ⟨w, by simpa only [w, Slice.from_val] using reduced_zeros 4 61440, fun _ => rfl⟩
  · intros; simp
  · intros; exact (spec_ok _).2 ⟨hv.reduced, hv.reduced⟩
  · intros; exact (spec_ok _).2 ⟨hv.reduced, hv.reduced⟩

end Refine.GraupelFhe
