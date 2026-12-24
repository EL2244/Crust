import LowerBounds.Aggregate.Witness.Tight
import LowerBounds.Aggregate.Proof.Lensed
import LowerBounds.Aggregate.Uncapped.Proof
/-! # The premises past a cap can be met, whatever the rule

The scheme `pointsIn` sends each `w₁` and the sum of the hash values, as `points` does, beside any further coins. It meets the
premises of `Size65Uncapped` for every rule by which signers go on past 13,107 attempts, since a rule acts only where a signer
has failed so often. The scheme `blind` meets all premises but the one on framing, and the conclusion fails for it.
`Standard.lean` plays the rule of FIPS 204, and `Control.lean` shows that the term for the cap is needed. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
  (z : Coins A.Ω (D × W) C A.R Y F N L)

theorem on_of_succeeds {T Q QV len : ℕ} {σ : Fin N → Option S} (hσ : ∀ j, (A.sigs G z j).isSome → σ j = A.sigs G z j)
    (ha : A.AllSign G z) (h : A.Succeeds G T Q QV len z) : A.SucceedsOn T Q QV len σ z := by
  rw [show σ = A.sigs G z from funext fun j => hσ j (ha j)]; exact h

/-- A win against signers that go on past the cap is a win against the capped signers, unless one of them passed the cap. -/
theorem framed_of_on {j : Fin N} {s₀ : Option S} {σ : Fin N → Option S}
    (h0 : (A.sigOn G z j (A.digest z.ω j (pick z.f))).isSome → s₀ = A.sigOn G z j (A.digest z.ω j (pick z.f)))
    (hσ : ∀ i, i ≠ j → (A.sigs G z i).isSome → σ i = A.sigs G z i) (h : A.FramedOn G pick j s₀ σ z) :
    (∃ i, ¬ (A.sigOn G z i (update (A.mu z.ω) j (A.digest z.ω j (pick z.f)) i)).isSome) ∨ A.Framed G pick j z := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  have all := fun i => not_not.1 (not_exists.1 hn i)
  obtain ⟨s, h1, h2, h3⟩ := h
  have e : update σ j (some s) = update (A.sigs G z) j (some s) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp only [update_self]
    · have := all i
      rw [update_of_ne hi] at this
      rw [update_of_ne hi, update_of_ne hi, hσ i hi this]
  have := all j
  rw [update_self] at this
  rw [e] at h3
  exact ⟨s, (h0 this).symm.trans h1, h2, h3⟩
end Scheme

namespace MLDSA
open Common
set_option exponentiation.threshold 1000
variable {N L : ℕ} {M : Type} [Fintype M]

/-- The hash answers at the point under the listed digest as it did under the digest of the party's message. -/
def Same (A : Scheme Key W1 Seed Signature M Dig N) (pick : Rho → M) (j : Fin N)
    (z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L) : Prop :=
  ∃ s, A.sigOn signer z j (A.digest z.ω j (pick z.f)) = some s ∧ z.H (A.mu z.ω j, point (A.key z.ω j).pub s) = s.ct

namespace Holds
variable {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w)
include h

theorem Pr_fresh {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => A.digest z.ω j (pick z.f) = A.mu z.ω j) ≤ 1 / 2 ^ 255 :=
  (Coins.worldPick (X := Dig × W1) (C := Seed) (R := A.R) (Y := Nonce) (N := N) (L := L)).Pr_get
    (fun p : A.Ω × Rho => A.digest p.1 j (pick p.2) = A.mu p.1 j) |>.trans_le ((h.digests hp).fresh j fun ω => A.mu ω j)

theorem Pr_same {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    Pr (Same (L := L) A pick j) ≤ 1 / 2 ^ 255 + 1 / 2 ^ 384 := by
  let row : Lens (Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L) (W1 → Seed) := rowAt fun ω => A.mu ω j
  have h2 : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
      A.digest z.ω j (pick z.f) ≠ A.mu z.ω j ∧ Same A pick j z) ≤ 1 / Fintype.card Seed :=
    row.Pr_le fun z => by
      by_cases hne : A.digest z.ω j (pick z.f) = A.mu z.ω j
      · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
      have same : ∀ h, A.sigOn signer (row.set z h) j (A.digest z.ω j (pick z.f)) =
          A.sigOn signer z j (A.digest z.ω j (pick z.f)) := fun h => signer.sign_congr _ _ fun i => if_neg hne
      cases e : A.sigOn signer z j (A.digest z.ω j (pick z.f)) with
      | none =>
        refine (Pr_mono (F := fun _ => False) fun h ⟨_, s, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
        exact Option.some_ne_none s (hs.symm.trans ((same h).trans e))
      | some s =>
        refine (Pr_mono fun h ⟨_, s', hs, hh⟩ => ?_).trans (((Lens.at (point (A.key z.ω j).pub s)).Pr_get
          fun c => c = s.ct).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm))
        obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
        exact (if_pos rfl).symm.trans hh
  rw [card_Seed] at h2
  exact (Pr_mono fun z hz => (Classical.em _).imp_right fun hne => ⟨hne, hz⟩).trans
    ((Pr_or _ _).trans (add_le_add (h.Pr_fresh hp j) h2))

/-- With private nonces, some signer of the framing game passes the cap or the hash answers alike, with small probability. -/
theorem Pr_late_or_same {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N 13107 =>
      (∃ i, ¬ (A.sigOn signer z i (update (A.mu z.ω) j (A.digest z.ω j (pick z.f)) i)).isSome) ∨ Same A pick j z) ≤
    N * (3 / 2 ^ 55) + (1 / 2 ^ 255 + 1 / 2 ^ 384) :=
  (Pr_or _ _).trans (add_le_add ((Pr_exists_fin _).trans ((sum_le_sum fun i _ =>
    h.fails (fun ω f => update (A.mu ω) j (A.digest ω j (pick f)) i) i).trans (by simp))) (h.Pr_same hp j))
end Holds

omit [Fintype M] in
theorem small_enough (hN : N ≤ 2 ^ 20) (j : Fin N) {x y : ℝ} (a : x ≤ N * (3 / 2 ^ 55) + (1 / 2 ^ 255 + 1 / 2 ^ 384))
    (t : 1 - x ≤ 1 - y + N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512)) : y ≤ N / 2 ^ 53 := by
  have n0 : (1 : ℝ) ≤ N := by exact_mod_cast j.pos
  have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 200 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 (by positivity) (by positivity)) (by positivity)).trans (by norm_num)
  have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 55 := by norm_num
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = u at *
  generalize (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 = v at *
  generalize (1 : ℝ) / 2 ^ 200 = v' at *
  linarith

omit [Fintype M] in
theorem half_left (hN : N ≤ 2 ^ 20) : (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (81 / 82) ^ 13107 -
    N * (N / 2 ^ 53 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have a : (N : ℝ) * (N + 3) * (N + N + (0 : ℕ)) ≤ 2 ^ 20 * 2 ^ 21 * 2 ^ 21 := by
    rw [Nat.cast_zero]
    exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
      (by positivity)
  have b := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
  have d := div_le_div_of_nonneg_right n1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
  have c := mul_le_mul n1 (add_le_add_left d (1 / 2 ^ 54)) (by positivity) (by positivity)
  have d' := mul_le_mul n1 capTerm_holds.2 (by positivity) (by positivity)
  refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub_left d 1) d') c) b)
  norm_num

variable (msg : Fin N → M)

/-- The scheme `points` beside further coins `Ω₀`. -/
def pointsIn (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀] (L : ℕ) : Design M N L :=
  { points msg L with
    Ω := World N M × Ω₀, finΩ := inferInstance, neΩ := inferInstance, key := fun ω => ω.1.key, stored := fun _ _ => 0,
    digest := fun ω => ω.1.digest, msg := fun _ => msg, setup := fun ω => (points msg L).setup (ω.1, ()) }

variable (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀]
/-- The coins without the further ones. -/
def plain (z : Coins (pointsIn msg Ω₀ L).scheme.Ω (Dig × W1) Seed (pointsIn msg Ω₀ L).scheme.R Nonce Rho N L) :
    Coins (points msg L).scheme.Ω (Dig × W1) Seed (points msg L).scheme.R Nonce Rho N L :=
  ⟨((z.ω.1.1, ()), z.ω.2), z.H, z.r, z.ys, z.f⟩

/-- **Witness.** For `N ≤ 2^20`, any further coins and every rule `more`, the scheme `pointsIn` meets the premises of
`Size65Uncapped` at `L = 13107` with `p ≥ 1/2`, `Q = QV = N` and `6144 N + 384` bits. -/
theorem points_meets_uncapped (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) (more) :
    Stock (pointsIn msg Ω₀ 13107) (Equiv.refl _) ∧ (pointsIn msg Ω₀ 13107).Reads 0 ∧
      (pointsIn msg Ω₀ 13107).SoundUncapped signer pick more N N N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (81 / 82) ^ 13107 - N * (N / 2 ^ 53 + 1 / 2 ^ 54) -
        N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  have hN' : N ≤ 2 ^ 40 := hN.trans (by norm_num)
  let A := pointsIn msg Ω₀ 13107
  have hs : Stock A (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨hs, fun ω => (points_meets msg hN' hp).2.1 (ω.1, ()), ⟨(all_sign _ _ hs hN').trans (Pr_mono fun p hp =>
    A.scheme.on_of_succeeds signer _ (fun j hj => Option.or_of_isSome hj) hp
      ⟨points_accepts msg (plain msg Ω₀ _) hp, ?_, (receive_calls ..).2, send_length .., (card_fin N).ge⟩), fun j => ?_⟩,
    half_left hN⟩
  · exact (List.length_append.trans (zero_add _)).trans_le (receive_calls ..).2
  · have t := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => ¬ ((∃ i, ¬ (A.scheme.sigOn signer z i (update (A.scheme.mu z.ω) j
        (A.scheme.digest z.ω j (pick z.f)) i)).isSome) ∨ Same A.scheme pick j z)) (fun _ => []) (Q := 0) (fun _ => le_rfl)
      fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    refine (Pr_mono fun p hq => ?_).trans (small_enough hN j (hs.holds.Pr_late_or_same hp j) t)
    exact (A.scheme.framed_of_on signer pick _ (fun h => Option.or_of_isSome h)
      (fun i hi h => by simp only [Hedged.signU, update_of_ne hi]; exact Option.or_of_isSome h) hq).imp_right
        (alike_of_framed msg pick j (plain msg Ω₀ _))

/-- **Witness at any cap.** For each `L` and every rule past `L` attempts, such as a second call with a fresh `rnd`, the two games
have errors at most `N (2^-53 + (81/82)^L)`. At `L = 814` and `N ≤ 32` this leaves `p ≥ 1/2`. -/
theorem points_meets_at (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) (L : ℕ) (more) :
    (pointsIn msg Ω₀ L).SoundUncapped signer pick more N N N (6144 * N + 384) (N * (1 / 2 ^ 53 + (81 / 82) ^ L))
      (N * (1 / 2 ^ 53 + (81 / 82) ^ L)) ∧ (N ≤ 32 → (1 : ℝ) / 2 ≤ 1 - N * (1 / 2 ^ 53 + (81 / 82) ^ 814) -
        N * (81 / 82) ^ 814 - N * (N * (1 / 2 ^ 53 + (81 / 82) ^ 814) + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255) := by
  let A := pointsIn msg Ω₀ L
  have hs : Stock A (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (1 / 2 ^ 200) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)) n0
  have late : ∀ g : Fin N → A.scheme.Ω → Rho → Dig, (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L =>
      ∃ i, ¬ (A.scheme.sigOn signer z i (g i z.ω z.f)).isSome) ≤ N * (1 / 2 ^ 54 + (81 / 82) ^ L) := fun g =>
    (Pr_exists_fin _).trans ((sum_le_sum fun i _ => hs.holds.fails_at (g i) i).trans (by simp [mul_add]))
  refine ⟨⟨?_, fun j => ?_⟩, fun h32 => ?_⟩
  · have t := A.transfer (F := Rho) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl)
      (fun z => ¬ ∃ i, ¬ (A.scheme.sigs signer z i).isSome) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
    rw [Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := late fun i ω _ => A.scheme.mu ω i
    refine le_trans ?_ (Pr_mono fun p (hp : ¬ ∃ i, ¬ (A.scheme.sigs signer (A.derive p.1 p.2 (A.scheme.mu p.1.ω)) i).isSome) =>
      have all := fun i => not_not.1 (not_exists.1 hp i)
      A.scheme.on_of_succeeds signer _ (fun j hj => Option.or_of_isSome hj) all
        ⟨points_accepts msg (plain msg Ω₀ _) all, (List.length_append.trans (zero_add _)).trans_le (receive_calls ..).2,
          (receive_calls ..).2, send_length .., (card_fin N).ge⟩)
    have a' : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L =>
      ∃ i, ¬ (A.scheme.sigs signer z i).isSome) ≤ _ := a
    generalize ((81 : ℝ) / 82) ^ L = x at *
    generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = y at *
    nlinarith
  · have t := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => ¬ ((∃ i, ¬ (A.scheme.sigOn signer z i (update (A.scheme.mu z.ω) j
        (A.scheme.digest z.ω j (pick z.f)) i)).isSome) ∨ Same A.scheme pick j z)) (fun _ => []) (Q := 0) (fun _ => le_rfl)
      fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := (Pr_or _ _).trans (add_le_add (late fun i ω f => update (A.scheme.mu ω) j (A.scheme.digest ω j (pick f)) i)
      (hs.holds.Pr_same (L := L) hp j))
    refine (Pr_mono fun p hq => (A.scheme.framed_of_on signer pick _ (fun h => Option.or_of_isSome h)
      (fun i hi h => by simp only [Hedged.signU, update_of_ne hi]; exact Option.or_of_isSome h) hq).imp_right
        (alike_of_framed msg pick j (plain msg Ω₀ _))).trans (le_trans (sub_le_sub_iff_left 1 |>.1 ?_) le_rfl)
    have n2 : (1 : ℝ) ≤ N := by exact_mod_cast j.pos
    have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 ≤ 1 / 2 ^ 200 := by norm_num
    refine le_trans ?_ (sub_le_iff_le_add.2 t)
    generalize ((81 : ℝ) / 82) ^ L = x at *
    generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = y at *
    generalize (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 = y' at *
    nlinarith
  · have n2 : (N : ℝ) ≤ 32 := by exact_mod_cast h32
    have x1 := capTerm_holds.1
    have x0 : (0 : ℝ) ≤ (81 / 82) ^ 814 := by positivity
    have a : (N : ℝ) * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 ≤ 32 * 35 * 64 / 2 ^ 255 := by
      rw [Nat.cast_zero]
      exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul n2 (by linarith) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)) (by positivity)
    generalize ((81 : ℝ) / 82) ^ 814 = x at *
    have u : (N : ℝ) * (1 / 2 ^ 53 + x) ≤ 32 * (1 / 2 ^ 53 + 1 / 2 ^ 14) := mul_le_mul n2 (by linarith) (by positivity) (by norm_num)
    have v : (N : ℝ) * x ≤ 32 * (1 / 2 ^ 14) := mul_le_mul n2 x1 x0 (by norm_num)
    have w := mul_le_mul n2 (add_le_add_left u (1 / 2 ^ 54)) (by positivity) (by norm_num)
    refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub_left u 1) v) w) a)
    norm_num

omit [Fintype Ω₀] [Nonempty Ω₀] in
/-- **Control.** For every rule past 13,107 attempts that reads no further coins, and without the premise on framing, a complete scheme makes no call and sends no bit. -/
theorem blind_fails_uncapped (hN : N ≤ 2 ^ 40) (h0 : 0 < N) (p : ℝ) (more) :
    Stock (blind msg 13107) (Equiv.refl _) ∧ (blind msg 13107).Reads 0 ∧
      (1 - N / 2 ^ 53 ≤ Pr fun q : Coins (blind msg 13107).scheme.Ω (Dig × W1) Seed (blind msg 13107).scheme.R Nonce Rho
        N 13107 × (Fin N → Rho) => (blind msg 13107).scheme.SucceedsOn N 0 0 0
          (fun j => (blind msg 13107).signU signer more
            ((blind msg 13107).derive q.1 q.2 ((blind msg 13107).scheme.mu q.1.ω)) q.2 j
              ((blind msg 13107).scheme.mu q.1.ω j))
          ((blind msg 13107).derive q.1 q.2 ((blind msg 13107).scheme.mu q.1.ω))) ∧
      ¬ Long N 0 0 6140 p :=
  ⟨stock msg _ _, fun _ _ _ _ _ _ => le_rfl, (all_sign _ _ (stock msg _ _) hN).trans (Pr_mono fun _ hp =>
    (blind msg 13107).scheme.on_of_succeeds signer _ (fun _ hj => Option.or_of_isSome hj) hp
      ⟨⟨fun j _ => hp j, rfl⟩, le_rfl, le_rfl, le_rfl, (card_fin N).ge⟩), fun h => absurd h.1 (by omega)⟩
end MLDSA
end LowerBounds.Aggregate
