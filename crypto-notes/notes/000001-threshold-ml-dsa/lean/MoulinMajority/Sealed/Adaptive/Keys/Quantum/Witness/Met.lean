import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Witness.Quiet
import MoulinMajority.Adaptive.OnBytes.Quantum.Witness.Met
/-! # The premises are met, and the sizes of the terms -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof Real
open _root_.Adaptive.Tables (Box)
open MoulinMajority.ByteMove.Wit (plainKem plain_fail)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk equalKeys unused places_nonneg equalKeys_nonneg)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (Only TreeOnly seven mass_both only_each plain_spread root_le)
open MoulinMajority.Adaptive.OnBytes.Witness (twice_fit twice_ok)
set_option exponentiation.threshold 600
variable {G : Setup} {α β Q : Type} {R : Q → Type} {W : Gear G}

/-! ## Sizes -/
theorem walk_mono {w : Walk} {k : OnBytes.Kit G} {c s : ℝ} {q d n n' : ℕ} (s0 : 0 < w.s) (b0 : 0 ≤ w.B') (c0 : 0 ≤ c) (l : n ≤ n')
    (small : (8 * d * q + n' : ℝ) * (2 / 2 ^ 256) < 1) : w.root k c q d n ≤ w.root k c q d n' ∧ w.rest k c s q d n ≤ w.rest k c s q d n' := by
  have l' : (n : ℝ) ≤ n' := Nat.cast_le.2 l
  have m0 := places_nonneg k
  have κ0 := equalKeys_nonneg k
  have r : w.rate k q d n ≤ w.rate k q d n' := by
    unfold Walk.rate Box.rate
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 small) (by gcongr)
  have r0 : 0 ≤ w.rate k q d n' := div_nonneg (by positivity) (sub_nonneg.2 small.le)
  have u : unused k c q n ≤ unused k c q n' := by unfold unused; gcongr
  have e : 0 ≤ √(d : ℝ) + exp (w.J * w.s) - 1 := by
    have := one_le_exp (x := w.J * w.s) (by positivity); have := sqrt_nonneg (d : ℝ); linarith
  constructor
  · unfold Walk.root Box.reach; gcongr
  · unfold Walk.rest; dsimp only
    have : (n : ℝ) * w.rate k q d n ≤ n' * w.rate k q d n' := (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right l' r0)
    gcongr
theorem sizes : Sizes := fun G M hn hM => by
  intro v n
  have o : own G M ≤ 2 ^ 104 := (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _) (Nat.add_le_add_right hM 2)).trans (by norm_num)
  have z : secrets G M ≤ 2 ^ 120 := (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hn 2) (Nat.mul_le_mul_left _ hn)) _)
    (Nat.add_le_add_right hM 1)).trans (by norm_num)
  refine ⟨?_, fun k B B' c s b0 b1 c0 hc hs hf => ?_⟩
  · have o' : (own G M : ℝ) ≤ 2 ^ 104 := by exact_mod_cast o
    have z' : (secrets G M : ℝ) ≤ 2 ^ 120 := by exact_mod_cast z
    have n' : (G.n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
    have M' : (M : ℝ) ≤ 2 ^ 59 := by exact_mod_cast hM
    simp only [rootTerm, addedTerm, v, Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
    have a0 : (0 : ℝ) ≤ own G M := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ secrets G M := Nat.cast_nonneg _
    generalize (own G M : ℝ) = a at *; generalize (secrets G M : ℝ) = b at *
    constructor
    · have h₁ : √(2 ^ 32 * 2 ^ 128 * (b / 2 ^ 512)) ≤ 1 / 2 ^ 116 :=
        root_le (by positivity) (le_trans (b := 2 ^ 32 * 2 ^ 128 * (2 ^ 120 / 2 ^ 512)) (by gcongr) (by norm_num))
      have h₂ : √((2 ^ 128 + (a + 2 ^ 128)) * M * (1 / 2 ^ 384)) ≤ 1.5 / 2 ^ 98 :=
        root_le (by positivity) (le_trans (b := (2 ^ 128 + (2 ^ 104 + 2 ^ 128)) * 2 ^ 59 * (1 / 2 ^ 384)) (by gcongr) (by norm_num))
      have h₃ : √(2 ^ 32 * 2 ^ 128 * (1 / 2 ^ 384) : ℝ) ≤ 1 / 2 ^ 112 := root_le (by positivity) (by norm_num)
      exact le_trans (b := 8 * (2 * (1 / 2 ^ 116)) + 1.5 / 2 ^ 98 + 2 * (1 / 2 ^ 112)) (by gcongr) (by norm_num)
    · have h₁ : √(2 * (2 ^ 32 + 2 ^ 128) * (2 ^ 128 + 2 ^ 128) : ℝ) ≤ 1.01 * 2 ^ 129 := root_le (by positivity) (by norm_num)
      exact le_trans (b := 8 * ((2 ^ 104 + 2 ^ 128) * (2 ^ 120 / 2 ^ 512)) + (2 ^ 128 + (2 ^ 104 + 2 ^ 128)) * 2 ^ 59 * (1 / 2 ^ 384) + (2 ^ 104 + 2 ^ 128) * (1 / 2 ^ 384) +
        8 * (2 ^ 120) ^ 2 / 2 ^ 513 + 2 * ((2 * (1.01 * 2 ^ 129) + 2 ^ 104) ^ 2 * ((2 ^ 128 + 2 ^ 128 + 2 ^ 104) * (1 / 2 ^ 512))) + 2 ^ 59 * 2 ^ 30 / 2 ^ 256)
        (by gcongr) (by norm_num)
  · have p := OnBytes.Superposed.Witness.sizes G k B B' c s b0 b1 c0 hc hs hf
    have m := walk_mono (w := seven B B') (k := k) (s := s) (q := 2 ^ 128) (d := 2 ^ 32) (n := n) (n' := 2 ^ 128 + calls (2 ^ 64))
      (div_pos (log_pos (by norm_num)) (by norm_num)) b0 c0 (Nat.add_le_add_left (o.trans (by unfold calls; norm_num)) _) (by unfold calls; norm_num)
    exact ⟨fun u => ⟨m.1.trans (p.1 u).1, m.2.trans (p.1 u).2.1, (p.1 u).2.2⟩, fun u => ⟨m.1.trans (p.2 u).1, m.2.trans (p.2 u).2.1, (p.2 u).2.2⟩⟩

/-! ## The premises -/
theorem calls_less {c c' : Q → Bool} (h : ∀ x, c x → c' x) {p : Prog Q R β} {n} (u : Law.Calls c' p n) : Law.Calls c p n :=
  Law.calls_iff.2 (OnBytes.Superposed.Lifting.spends_less h (Law.calls_iff.1 u) le_rfl fun _ _ _ _ _ => trivial)
theorem calls_never {c : Q → Bool} {p : Prog Q R β} (h : Only (c · = false) p) (n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b (h b) n
  | ask x k ih => exact ⟨by simp [h.1], fun r => ih r (h.2 r) _⟩
theorem allPaced : AllPaced := fun G α W A M h => by
  refine ⟨h, fun y => ⟨fun i => calls_less (fun x u => ?_) (h y), calls_less (c' := fun _ => false) (fun x u => ?_) (Common.calls_none _)⟩⟩
  · cases x <;> first | rfl | cases u
  · rcases x with _ | ⟨_, _, _ | _ | _ | _⟩ | _ | _ <;> simp [outside] at u
theorem falls_calm (o : α) : ∀ l : List (Party G), TreeOnly (Calm (W := W)) (fallsThen o l) | [] => trivial | _ :: l => ⟨trivial, fun _ => falls_calm o l⟩
theorem falls_caps (o : α) (ok q d h) : ∀ l : List (Party G), (fallsThen (W := W) o l).Caps Threshold.Move.isOracle ok q d h
  | [] => trivial | _ :: l => ⟨Nat.zero_le _, fun _ => falls_caps o ok q d h l⟩
theorem falls_sends (o : α) (ψ) : ∀ (l : List (Party G)) n, l.length ≤ n → Law.Calls (!Threshold.Move.isOracle ·) ((fallsThen (W := W) o l).shadow ψ) n
  | [], _, _ => trivial
  | _ :: l, n, h => ⟨show 1 ≤ n by simp at h; omega, fun _ => falls_sends o ψ l (n - 1) (by simp at h; omega)⟩
theorem falls_only (o : α) (ψ) {ok} (h : ∀ j, ok (.corrupt j)) : ∀ l : List (Party G), Only ok ((fallsThen (W := W) o l).shadow ψ)
  | [] => trivial | j :: l => ⟨h j, fun _ => falls_only o ψ h l⟩
theorem querier_caps (o : α) (l : List (Party G)) {P r q d h M} (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : l.length ≤ M) : Caps (querier W o l) P r q d h M := by
  have only {c : Threshold.Move (layered W) → Bool} (h₁ : ∀ z, c (.oracle z) = false) (h₂ : ∀ j, c (.corrupt j) = false) (y n) : Law.Calls c ((querier W o l).shadow y) n := by
    refine calls_never (Only.bind (Only.map _ (only_each _ _ fun _ => ?_)) fun _ => falls_only o _ h₂ l) n
    exact ⟨h₁ _, fun _ => trivial⟩
  exact ⟨⟨mass_both, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, ((card_le_univ _).trans (Fintype.card_fin 1).le).trans hq, hd, falls_caps o _ _ _ _ l⟩⟩,
    fun _ => OnBytes.Superposed.Witness.sends_after (Only.map _ (only_each _ _ fun _ => ⟨rfl, fun _ => trivial⟩)) fun _ => falls_sends o _ l M hM,
    fun y => ⟨fun _ => only (fun _ => rfl) (fun _ => rfl) y _, only (fun _ => rfl) (fun _ => rfl) y _⟩⟩
theorem some_gear (G : Setup) (K : MoulinMajority.Kem) : ∃ W : Gear G, W.K = K := by
  have : Countable KeyInfo := Function.Injective.countable (f := fun k : KeyInfo => (k.runNo, k.keyNo, k.committee, k.rho, k.t)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable Size := Function.Injective.countable (f := fun k : Size => (k.attempts, k.slots, k.signerCount)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable (Task G) := Function.Injective.countable (β := ℕ ⊕ (Finset (Party G) × KeyInfo × Size) ⊕ Finset (Party G) × KeyInfo × ℕ)
    (f := fun | .keygen ρ => .inl ρ | .batch S k K => .inr (.inl (S, k, K)) | .reshare S k ρ => .inr (.inr (S, k, ρ))) (by rintro (_ | _ | _) (_ | _ | _) ⟨⟩ <;> rfl)
  obtain ⟨f, i⟩ := exists_injective_nat (Task G × Party G × Party G)
  exact ⟨⟨⟨fun _ _ _ => 0, fun _ _ _ _ => Fin.elim0, fun _ _ _ => by norm_num⟩, K, fun x => List.replicate (f x) 0,
    fun x y e => i (by simpa using congrArg List.length e)⟩, rfl⟩
theorem metHere : MetHere := ⟨some_gear _ _, fun α W fin o l p hK hl => by
  intro c n
  have one : OnBytes.Superposed.places (kit W {p} 1) = 1 := by simp [OnBytes.Superposed.places, kit]
  have s := ((sizes OnBytes.Witness.twice (2 ^ 56) (by decide) (by norm_num)).2 (kit W {p} 1) 0 0 c c le_rfl zero_le_one (by positivity) (by norm_num [c]) (by norm_num [c])
    (by rw [show (kit W {p} 1).K = plainKem from hK, plain_fail]; positivity)).1 (one.trans_le (by norm_num))
  have κ : equalKeys (kit W {p} 1) = 0 := by rw [equalKeys, one]; simp
  have e : own OnBytes.Witness.twice (2 ^ 56) = (2 ^ 14 * 256 + 2 ^ 23) * (2 ^ 56 + 2) := rfl
  refine ⟨⟨⟨⟨twice_fit, by decide, by decide, by decide⟩, ⟨twice_fit, le_rfl, le_rfl, le_rfl, by decide⟩, by rw [e]; norm_num, by rw [hK]; exact twice_ok.2.2.2⟩,
    querier_caps o l Nat.one_le_two_pow Nat.one_le_two_pow hl, hK ▸ plain_spread,
    (walks OnBytes.Witness.twice α W fin _ _ _ _ 7 _ (div_pos (log_pos (by norm_num)) (by norm_num))).2 one.le fun _ => ⟨fun _ => ⟨trivial, fun _ => trivial⟩, falls_calm o l⟩,
    by rw [e]; norm_num⟩, s.1.trans ?_, s.2.1.trans_eq (zero_add _)⟩
  rw [κ]; norm_num⟩
end MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
