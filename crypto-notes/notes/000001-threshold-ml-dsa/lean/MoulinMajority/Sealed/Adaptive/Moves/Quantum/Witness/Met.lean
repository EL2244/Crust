import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Witness.Quiet
/-! # The premises are met, and the sizes of the terms -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof Real
open MoulinMajority.ByteMove.Wit (plainKem plain_fail plain_clash)
open MoulinMajority.Adaptive.OnBytes.Superposed (equalKeys)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (Only TreeOnly seven mass_both only_each plain_spread root_le keys_le)
open MoulinMajority.Adaptive.OnBytes.Witness (twice_fit twice_ok)
open MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness (walk_mono calls_less calls_never)
set_option exponentiation.threshold 2000
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-! ## Sizes -/
section
open MoulinMajority.Adaptive.OnBytes.Superposed (unused)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (rate_le)
open _root_.Adaptive.Tables (Box)
theorem parts_wide {k : Adaptive.OnBytes.Kit G} {B B' c s m u v : ℝ} (b0 : 0 ≤ B') (b1 : B' ≤ 1) (c0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 255) (hs : s ≤ 1 / 2 ^ 249) (hf : k.K.fail ≤ 1 / 2 ^ 174)
    (hm : Adaptive.OnBytes.Superposed.places k ≤ m) (m1 : m ≤ 2 ^ 75) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : 2.0001 * 2 ^ 128 * (3 * m * (1 / 2 ^ 255)) ≤ u ^ 2)
    (hv : 2 ^ 128 * (3 * m * (1 / 2 ^ 255)) ≤ v ^ 2) : let w := seven B B'; let n := 2 ^ 128 + calls (2 ^ 64)
    w.root k c (2 ^ 128) (2 ^ 32) n ≤ 22.52 * √(B + equalKeys k) + (28 / 2 ^ 48 + 2 ^ 17 * (u + v)) ∧
    w.rest k c s (2 ^ 128) (2 ^ 32) n ≤ B + (m ^ 2 / 2 ^ 256 + 1.0001 * 2 ^ 128 * (12.1 / 2 ^ 256) + (u + v) ^ 2 + m * (1 / 2 ^ 174) +
      m * (3 * m + 1.0001 * 2 ^ 128) * (1 / 2 ^ 255) + m ^ 2 * (1 / 2 ^ 249)) := by
  intro w n
  have p0 : 0 ≤ Adaptive.OnBytes.Superposed.places k := by unfold Adaptive.OnBytes.Superposed.places; positivity
  have m0 := p0.trans hm
  have κ := keys_le hm
  obtain ⟨r0, r1⟩ := rate_le (B := B) b0 b1 (κ.trans (le_trans (by gcongr) (show ((2 : ℝ) ^ 75) ^ 2 / 2 ^ 256 ≤ _ by norm_num)))
  have N : (n : ℝ) ≤ 1.0001 * 2 ^ 128 := Adaptive.OnBytes.Superposed.Witness.count_le
  have q : ((2 ^ 128 : ℕ) : ℝ) = 2 ^ 128 := by norm_num
  have t : √((((2 ^ 128 : ℕ) : ℝ) + n) * (3 * Adaptive.OnBytes.Superposed.places k * c)) + √(((2 ^ 128 : ℕ) : ℝ) * (3 * Adaptive.OnBytes.Superposed.places k * c)) ≤ u + v := by
    rw [q]
    refine add_le_add (root_le u0 (le_trans ?_ hu)) (root_le v0 (le_trans ?_ hv))
    · exact mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
    · gcongr
  have T : unused k c (2 ^ 128) n ≤ (u + v) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
  constructor
  · have f := Adaptive.OnBytes.Superposed.figure_holds (B + equalKeys k) (((2 ^ 128 : ℕ) : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n) (mul_nonneg (Nat.cast_nonneg _) r0)
    have a : √(2 ^ 32 * (((2 ^ 128 : ℕ) : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n)) ≤ 3.5 / 2 ^ 48 := by
      refine root_le (by positivity) (le_trans (b := 2 ^ 32 * (2 ^ 128 * (12.1 / 2 ^ 256))) ?_ (by norm_num))
      rw [q]; gcongr
    have b : √(((2 ^ 32 : ℕ) : ℝ) * unused k c (2 ^ 128) n) ≤ 2 ^ 16 * (u + v) := by
      refine root_le (by positivity) ?_
      rw [mul_pow, show ((2 ^ 32 : ℕ) : ℝ) = (2 ^ 16) ^ 2 by norm_num]; gcongr
    show 2 * Box.reach (log (2 ^ 32) / 14) 7 (2 ^ 32) (B + equalKeys k) _ + _ ≤ _
    have e : (28 : ℝ) / 2 ^ 48 = 8 * (3.5 / 2 ^ 48) := by norm_num
    rw [e, show (2 : ℝ) ^ 17 = 2 * 2 ^ 16 by norm_num]
    have key {x y z r a' b' : ℝ} (f : r ≤ 11.26 * x + 4 * a') (a : a' ≤ y) (b : b' ≤ 2 ^ 16 * z) : 2 * r + 2 * b' ≤ 22.52 * x + (8 * y + 2 * 2 ^ 16 * z) := by
      linarith
    exact key f a b
  · have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
    have a : (n : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n ≤ 1.0001 * 2 ^ 128 * (12.1 / 2 ^ 256) := mul_le_mul N r1 r0 (by positivity)
    have b : Adaptive.OnBytes.Superposed.places k * k.K.fail ≤ m * (1 / 2 ^ 174) := by gcongr
    have d : Adaptive.OnBytes.Superposed.places k * (3 * Adaptive.OnBytes.Superposed.places k + n) * c ≤ m * (3 * m + 1.0001 * 2 ^ 128) * (1 / 2 ^ 255) := by gcongr
    have e : Adaptive.OnBytes.Superposed.places k ^ 2 * s ≤ m ^ 2 * (1 / 2 ^ 249) := (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by gcongr)
    show B + equalKeys k + n * w.rate k (2 ^ 128) (2 ^ 32) n + unused k c (2 ^ 128) n + Adaptive.OnBytes.Superposed.places k * k.K.fail + Adaptive.OnBytes.Superposed.places k * (3 * Adaptive.OnBytes.Superposed.places k + n) * c + Adaptive.OnBytes.Superposed.places k ^ 2 * s ≤ _
    simp only [← add_assoc]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl κ) a) T) b) d) e
end
theorem sizes : Sizes := fun G M hn hM => by
  intro m v n
  have o : own G m ≤ 3 * 2 ^ 102 := (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _) (Nat.add_le_add_right hM 2)).trans (by norm_num)
  have z : secrets G m ≤ 2 ^ 120 := (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hn 2) (Nat.mul_le_mul_left _ hn)) _)
    (Nat.add_le_add_right hM 1)).trans (by norm_num)
  have y : 4 * M + G.n ≤ 2 ^ 61 := by omega
  have n' : (G.n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
  refine ⟨?_, fun K u => ?_, fun K r p u w => ?_, fun k B B' c s b0 b1 c0 hc hs hf => ?_⟩
  · have o' : ((own G m + 1 * (4 * M + G.n) : ℕ) : ℝ) ≤ 2 ^ 105 := by exact_mod_cast (show _ ≤ 2 ^ 105 by omega)
    have z' : (secrets G m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast z
    have M' : (m : ℝ) ≤ 2 ^ 59 := by exact_mod_cast hM
    simp only [rootTerm, addedTerm, v, Gains.under, Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, show 1 + 1 = 2 from rfl, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
    have a0 : (0 : ℝ) ≤ ((own G m + 1 * (4 * M + G.n) : ℕ) : ℝ) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ secrets G m := Nat.cast_nonneg _
    generalize ((own G m + 1 * (4 * M + G.n) : ℕ) : ℝ) = a at *; generalize (secrets G m : ℝ) = b at *
    constructor
    · have h₁ : √(2 * 2 ^ 32 * 2 ^ 128 * (b / 2 ^ 512)) ≤ 1 / 2 ^ 115 :=
        root_le (by positivity) (le_trans (b := 2 * 2 ^ 32 * 2 ^ 128 * (2 ^ 120 / 2 ^ 512)) (by gcongr) (by norm_num))
      have h₂ : √((2 * 2 ^ 128 + (a + 2 * 2 ^ 128)) * m * (1 / 2 ^ 384)) ≤ 1.5 / 2 ^ 98 :=
        root_le (by positivity) (le_trans (b := (2 * 2 ^ 128 + (2 ^ 105 + 2 * 2 ^ 128)) * 2 ^ 59 * (1 / 2 ^ 384)) (by gcongr) (by norm_num))
      have h₃ : √(2 * 2 ^ 32 * 2 ^ 128 * (1 / 2 ^ 384) : ℝ) ≤ 1 / 2 ^ 111 := root_le (by positivity) (by norm_num)
      exact le_trans (b := 9 * (2 * (1 / 2 ^ 115)) + 1.5 / 2 ^ 98 + 2 * (1 / 2 ^ 111)) (by gcongr) (by norm_num)
    · have h₁ : √(2 * (3 * 2 ^ 32 + 2 * 2 ^ 128) * (3 * 2 ^ 128 + 2 * 2 ^ 128) : ℝ) ≤ 4.48 * 2 ^ 128 := root_le (by positivity) (by norm_num)
      exact le_trans (b := 9 * ((2 ^ 105 + 2 * 2 ^ 128) * (2 ^ 120 / 2 ^ 512)) + (2 * 2 ^ 128 + (2 ^ 105 + 2 * 2 ^ 128)) * 2 ^ 59 * (1 / 2 ^ 384) + (2 ^ 105 + 2 * 2 ^ 128) * (1 / 2 ^ 384) +
        10 * (2 ^ 120) ^ 2 / 2 ^ 513 + 3 * ((2 * (4.48 * 2 ^ 128) + 2 ^ 105) ^ 2 * ((3 * 2 ^ 128 + 2 * 2 ^ 128 + 2 ^ 105) * (1 / 2 ^ 512))) + 2 ^ 59 * 2 ^ 30 / 2 ^ 256)
        (by gcongr) (by norm_num)
  · have k0 : 0 ≤ sameKey K := ENNReal.toReal_nonneg
    exact le_trans (b := (2 ^ 30) ^ 2 * (1 / 2 ^ 255 + 1 / 2 ^ 512) + 1 / 2 ^ 1900) (by unfold byteTerm; gcongr) (by norm_num)
  · have l : #(pairs G) * r ^ 2 ≤ p ^ 2 := le_trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _)) (Nat.pow_le_pow_left w 2)
    have l' : (#(pairs G) * r ^ 2 : ℝ) ≤ p ^ 2 := by exact_mod_cast l
    have k0 : 0 ≤ K.clash := ENNReal.toReal_nonneg
    exact le_trans (b := (p : ℝ) ^ 2 * (1 / 2 ^ 255)) (by gcongr) (mul_one_div ..).le
  · have e := walk_mono (w := seven B B') (k := k) (s := s) (q := 2 ^ 128) (d := 2 ^ 32) (n := n) (n' := 2 ^ 128 + calls (2 ^ 64))
      (div_pos (log_pos (by norm_num)) (by norm_num)) b0 c0 (Nat.add_le_add_left ((Nat.add_le_add y o).trans (by unfold calls; norm_num)) _) (by unfold calls; norm_num)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have p := parts_wide (B := B) (u := 2.45 / 2 ^ 55) (v := 1.733 / 2 ^ 55) b0 b1 c0 hc hs hf h (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
      exact ⟨e.1.trans (p.1.trans (add_le_add le_rfl (by norm_num))), e.2.trans (p.2.trans (add_le_add le_rfl (by norm_num))), (keys_le h).trans (by norm_num)⟩
    · have p := parts_wide (B := B) (u := 2.45 / 2 ^ 44) (v := 1.733 / 2 ^ 44) b0 b1 c0 hc hs hf h (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
      exact ⟨e.1.trans (p.1.trans (add_le_add le_rfl (by norm_num))), e.2.trans (p.2.trans (add_le_add le_rfl (by norm_num))), (keys_le h).trans (by norm_num)⟩
    · have p := parts_wide (B := B) (u := 2.45 / 2 ^ 26) (v := 1.733 / 2 ^ 26) b0 b1 c0 hc hs hf h le_rfl (by positivity) (by positivity) (by norm_num) (by norm_num)
      exact ⟨e.1.trans (p.1.trans (add_le_add le_rfl (by norm_num))), e.2.trans (p.2.trans (add_le_add le_rfl (by norm_num))), (keys_le h).trans (by norm_num)⟩

/-! ## The premises -/
theorem allPaced : AllPaced := fun G α T K A M h => ⟨h, fun y i => calls_less (fun x u => by cases x <;> first | rfl | cases u) (h y)⟩
theorem falls_calm (o : α) : ∀ l : List (Party G), TreeOnly (Calm (T := T) (K := K)) (fallsThen o l) | [] => trivial | _ :: l => ⟨trivial, fun _ => falls_calm o l⟩
theorem falls_caps (o : α) (ok q d h) : ∀ l : List (Party G), (fallsThen (T := T) (K := K) o l).Caps Threshold.Move.isOracle ok q d h
  | [] => trivial | _ :: l => ⟨Nat.zero_le _, fun _ => falls_caps o ok q d h l⟩
theorem falls_sends (o : α) (ψ) : ∀ (l : List (Party G)) n, l.length ≤ n → Law.Calls (!Threshold.Move.isOracle ·) ((fallsThen (T := T) (K := K) o l).shadow ψ) n
  | [], _, _ => trivial
  | _ :: l, n, h => ⟨show 1 ≤ n by simp at h; omega, fun _ => falls_sends o ψ l (n - 1) (by simp at h; omega)⟩
theorem falls_only (o : α) (ψ) {ok} (h : ∀ j, ok (.corrupt j)) : ∀ l : List (Party G), Only ok ((fallsThen (T := T) (K := K) o l).shadow ψ)
  | [] => trivial | j :: l => ⟨h j, fun _ => falls_only o ψ h l⟩
theorem querier_caps (o : α) (l : List (Party G)) {r q d h M} (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : l.length ≤ M) : Caps (querier T K o l) r q d h M := by
  refine ⟨⟨mass_both, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, ((card_le_univ _).trans (Fintype.card_fin 1).le).trans hq, hd, falls_caps o _ _ _ _ l⟩⟩,
    fun _ => Adaptive.OnBytes.Superposed.Witness.sends_after (Only.map _ (only_each _ _ fun _ => ⟨rfl, fun _ => trivial⟩)) fun _ => falls_sends o _ l M hM,
    fun y i => calls_never (Only.bind (Only.map _ (only_each _ _ fun _ => ?_)) fun _ => falls_only o _ (fun _ => rfl) l) r⟩
  exact ⟨rfl, fun _ => trivial⟩
theorem plain_same : sameKey plainKem ≤ 1 / 2 ^ 512 := by
  have hs : {x : Dig × Dig | (plainKem.gen x.1).1 = (plainKem.gen x.2).1} = {x | x.1 = x.2} := by
    ext x
    simp only [plainKem, Set.mem_ofPred_eq, List.append_cancel_right_eq, List.ofFn_inj]
  have hc : Fintype.card {x : Dig × Dig | x.1 = x.2} = Fintype.card Dig :=
    Fintype.card_congr ⟨fun x => x.1.1, fun a => ⟨(a, a), rfl⟩, fun x => Subtype.ext (Prod.ext rfl x.2), fun _ => rfl⟩
  have hk : (Fintype.card Dig : ℝ) = 2 ^ 512 := by simp [Dig, Fintype.card_fin]; norm_num
  rw [sameKey, hs, PMF.toOuterMeasure_uniformOfFintype_apply, hc, Fintype.card_prod, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul, hk]
  exact le_of_eq (by field_simp)
theorem metHere : MetHere := by
  unfold MetHere
  intro G α T fin o l r hT hl hr c n k root rest again
  have few : #(pairs G) ≤ 2 ^ 16 := (card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin, show G.n = 256 from rfl]; norm_num)
  have few' : (#(pairs G) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast few
  have hr' : (r : ℝ) ≤ 2 ^ 59 := by exact_mod_cast hr
  have s₀ := ((sizes G (2 ^ 55) (by decide) (by decide)).2.2.2 k 0 0 c c le_rfl zero_le_one (by positivity) (by norm_num [c]) (by norm_num [c])
    (by rw [show k.K = plainKem from rfl, plain_fail]; positivity)).2
  have s := s₀.2 (le_trans (b := 2 ^ 16 * 2 ^ 59) (mul_le_mul few' hr' (Nat.cast_nonneg _) (by positivity)) (by norm_num))
  have e : own G (2 ^ 55 + G.n) = (2 ^ 14 * 256 + 2 ^ 23) * (2 ^ 55 + 256 + 2) := rfl
  have k0 : 0 ≤ plainKem.clash := ENNReal.toReal_nonneg
  have k1 := plain_clash
  have k2 := plain_same
  refine ⟨⟨⟨hT, fun x => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])⟩, ⟨⟨twice_fit, by decide, by decide, by decide⟩, ⟨twice_fit, le_rfl, le_rfl, le_rfl, by decide⟩, by rw [e]; decide, twice_ok.2.2.2⟩,
    querier_caps o l Nat.one_le_two_pow Nat.one_le_two_pow hl, plain_spread,
    (walks G α T plainKem fin _ _ _ _ 7 _ (div_pos (log_pos (by norm_num)) (by norm_num))).2 (fun _ _ => rfl) fun _ => ⟨fun _ => ⟨fun _ _ => nofun, fun _ => trivial⟩, falls_calm o l⟩,
    by rw [reads, e, show G.n = 256 from rfl]; norm_num⟩, ⟨s.1.trans ?_, s.2.1.trans_eq (zero_add _), le_trans (b := 2 ^ 16 * (2 ^ 59) ^ 2 * (1 / 2 ^ 256)) (by unfold again; gcongr) (by norm_num)⟩,
    fun u => ?_, ?_⟩
  · have : √(0 + equalKeys k) ≤ 1 / 2 ^ 53 := root_le (by positivity) ((zero_add _).trans_le (s.2.2.trans (by norm_num)))
    exact le_trans (b := 22.52 * (1 / 2 ^ 53) + 1.1 / 2 ^ 7) (by gcongr) (by norm_num)
  · have u' : (r : ℝ) ≤ 2 ^ 23 := by exact_mod_cast u
    have s := s₀.1 (le_trans (b := 2 ^ 16 * 2 ^ 23) (mul_le_mul few' u' (Nat.cast_nonneg _) (by positivity)) (by norm_num))
    have : √(0 + equalKeys k) ≤ 1 / 2 ^ 89 := root_le (by positivity) ((zero_add _).trans_le (s.2.2.trans (by norm_num)))
    exact ⟨s.1.trans (le_trans (b := 22.52 * (1 / 2 ^ 89) + 1.1 / 2 ^ 25) (by gcongr) (by norm_num)), s.2.1.trans_eq (zero_add _),
      le_trans (b := 2 ^ 16 * (2 ^ 23) ^ 2 * (1 / 2 ^ 256)) (by unfold again; gcongr) (by norm_num)⟩
  · rw [byteTerm, show G.n = 256 from rfl]
    exact le_trans (b := ((256 : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 512 + 1 / 2 ^ 512) + 1 / 2 ^ 1900) (by gcongr) (by norm_num)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
