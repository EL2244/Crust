import KeyMoves.Bytes.Witness.Met
import KeyMoves.Proof.SizesDesign

/-! # The premises hold together on the rings of Table 1

* `wide_met`: a frame on these rings passes the tests of set-ups and seats committees of all sizes up to 25 lines on seeds and 128 lines for large groups. Each short
  environment of at most `2 ^ 64` moves meets all premises of both claims. The terms that are no advantages sum to less than `2 ^ -51` at 256 bits and `2 ^ -79` at
  512 bits.

The suite is a toy, and nothing is said of the advantages. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common Classical
variable {T : Sorts}

/-- The same maps, over numbers for names. -/
def onRings (R : Rings T) : Rings (On T) := ⟨R.pt, R.room, R.inv, R.comb, R.weigh, R.joinCell, R.joinCoin, R.cut, R.glue⟩
/-- The rule passes the tests for the kind that the signer asks for on each set of `N - f` or more lines, and on seeds for own set-ups too. -/
def Passes (D : Design T) (large : Bool) : Prop :=
  (∀ (K : Com T) L, K.Ok D → L ⊆ K.all → K.N - K.f ≤ #L → let kind : Kind := if large then .pairs else .whole; (D.forest K kind L).Fits D L K kind) ∧
  ∀ (K : Com T) L, K.Ok D → large = false → L ⊆ K.all → 2 * K.f + 1 ≤ #L → (D.forest K .own L).Fits D L K .own
/-- An entry holds the bits of a string and the logarithm of the figure. -/
def WideMet : Prop := ∀ (large : Bool), ∀ n ∈ [17, 18], ∀ w l room, w ∣ l → 256 ≤ l → room < 2 ^ w → room ≤ (if large then 128 else 25) →
  ∀ (X : Type) [AddCommGroup X] [Fintype X], ∀ places ≤ 2 ^ 10, ∀ cap ≤ 2 ^ 50, ∀ y ∈ [(256, 51), (512, 79)],
  ∃ (c : Fin 3 → Check) (R : Rings (sorts c X Unit ℕ)) (F : Frame (sorts c X Unit ℕ)), (∀ i, (c i).Has (shapes large n w l i)) ∧ R.Reads ∧ R.room = room ∧
    (∀ π, F.rings π = onRings R ∧ F.large π = large) ∧ (F.n, F.cap, F.bits, F.suite) = (places, cap, y.1, toy false false) ∧ Passes F.design large ∧
    (∀ N epoch, 4 ≤ N → N ≤ room → (if large then N % 3 ≠ 0 else N % 3 = 1) → 128 * epoch + N ≤ places → Seats F N epoch) ∧
    ∀ m ≤ 2 ^ 64, let calls := m * cost room (2 ^ 23); let made := m * (2 * room + 1); let held := m * 2 ^ 19
      (∀ A : @Network (sorts c X Unit ℕ) Prop, (∀ P, Short room (A P) m) →
        Premises F (picks F) A (1 / 2 ^ 242) (1 / 2 ^ 251) (1 / 2 ^ 252) (1 / 2 ^ 256) calls made held m m m) ∧
      (∀ A : @Network (sorts c X Unit ℕ) Unit, (∀ P, Short room (A P) m) →
        F.suite.Spread (1 / 2 ^ 256) ∧ Counted (lostCode (F := F) (picks F) A) calls made ∧ ∀ P, Weighs Move.weight (A P) held) ∧
      rest F (1 / 2 ^ 256) calls made held + (m * 128 ^ 2 * (1 / 2 ^ 242) + m * (1 / 2 ^ 251) + m * (1 / 2 ^ 252)) < 1 / 2 ^ y.2

/-- Each 128 places share an epoch. Large groups have no family. -/
def wide (R : Rings T) (large : Bool) (σ : Setting (On T)) (n cap bits : ℕ) : Frame T := ⟨n, cap, bits, toy false false, fun _ => onRings R, fun _ => large,
  fun π K kind L => if large then tops K ∅ else (designOf (T := On T) (fun _ => 0) (onRings R) large σ).layout π K kind L, fun p => (σ, p / 128)⟩
theorem wide_passes (R : Rings T) (large σ n cap bits) : Passes (wide R large σ n cap bits).design large := by
  have := designOf_serves (T := On T) (fun _ => 0) (onRings R) large σ
  cases large
  exacts [⟨fun K L a b c => (this.first K L a b c).1, this.own⟩, ⟨fun K L a b c => (this.first K L a b c).1, fun _ _ _ => nofun⟩]
theorem wide_within (R : Rings T) (large σ n cap bits) (h : large = false → R.room ≤ 25) : Within (wide R large σ n cap bits) R.room (2 ^ 23) where
  room _ := le_rfl
  nodes π K kind L hK hL := by
    cases large
    · have choose (x : Finset ℕ) (g : #x ≤ R.room) : #(powersetCard K.f x) ≤ 2 ^ 23 := by
        rw [card_powersetCard]
        exact ((Nat.choose_le_choose _ (g.trans (h rfl))).trans (Nat.choose_le_middle _ 25)).trans (by decide +kernel)
      refine (length_toList _).trans_le ?_
      cases kind <;> dsimp only
      · split
        exacts [choose _ (K.card_all.trans_le hK), Nat.zero_le _]
      exacts [choose _ hL, Nat.zero_le _]
    · exact (length_toList _).trans_le (Nat.zero_le _)
  tops π K kind L W := by cases large <;> rfl

set_option exponentiation.threshold 600 in
theorem wide_met : WideMet := fun large n hn w l room hw hl h2 hr X _ _ places hp cap hc y hy => by
  have r128 : room ≤ 128 := by split at hr <;> omega
  obtain ⟨c, hc', -⟩ := ringsExist large n hn w l room hw hl h2 (r128.trans_lt (by norm_num [q]))
  obtain ⟨⟨R, reads, rfl⟩, sound⟩ := combSound _ c X Unit ℕ room fun i => (hc' i).2
  obtain ⟨a, b, d⟩ := sizeFigures.1 large n w l c (Nat.pos_of_dvd_of_pos hw (by omega)) hl fun i => (hc' i).1
  have r := (sound R reads rfl).mono a.le b.le d.le
  have W := wide_within R large ⟨0, ()⟩ places cap y.1 fun e => by simpa [e] using hr
  refine ⟨c, R, wide R large ⟨0, ()⟩ places cap y.1, fun i => (hc' i).1, reads, rfl, fun _ => ⟨rfl, rfl⟩, rfl, wide_passes .., fun N e h4 hN h3 hn => ?_,
    fun m hm => ⟨fun A h => premises W (toy_spread false false) (fun _ => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9⟩) h,
      fun A h => ⟨toy_spread false false, counted_lost W h, fun P => (h P).weighs⟩, ?_⟩⟩
  · refine seats_of _ ⟨0, ()⟩ (base := 128 * e) h4 (by split at h3 <;> omega) (by omega) hN (fun s => ?_) (le_trans (by omega) hn) fun i hi =>
      Prod.ext rfl (show (128 * e + i) / 128 = e by omega)
    obtain rfl : large = false := s
    simp at h3 hr; omega
  · have k : cost R.room (2 ^ 23) ≤ 2 ^ 35 := le_trans (by unfold cost work; gcongr) (by norm_num [cost, work] : cost 128 (2 ^ 23) ≤ _)
    have := toy_rest (F := wide R large ⟨0, ()⟩ places cap y.1) (γ := 1 / 2 ^ 256) rfl hp hc (by positivity) (Q := 2 ^ 100) (x := 2 ^ 74)
      (calls := m * cost R.room (2 ^ 23)) (made := m * (2 * R.room + 1)) (held := m * 2 ^ 19)
      (by have := Nat.mul_le_mul hm k; omega) (by have := Nat.mul_le_mul hm (show 2 * R.room + 1 ≤ 257 by omega); omega)
    have m' : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp only [wide, guesses, strings] at this ⊢ <;> push_cast at this ⊢ <;> linarith

end KeyMoves.Bytes.Witness
