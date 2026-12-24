import LowerBounds.Aggregate.Seeded.Main
import LowerBounds.Aggregate.Uncapped.Witness
/-! # The premises with keys from seeds can be met

The scheme `pointsS` is `points` for deterministic signers whose keys come from seeds: it sends each `w₁` and the sum of the
hash values, and makes no call to the seed hashes. It meets the premises of `Size65Seeded`, and those of
`Size65SeededUncapped` for every rule by which signers go on past the cap. `Control.lean` shows that the calls to the hash of
key generation must be counted. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Alg3
variable {X C U B V Y O : Type}
/-- A program that calls the challenge hash alone. -/
def lift : Alg X C O → Alg3 X C U B V Y O
  | .ret o => .ret o
  | .ask _ x k => .hash x fun c => lift (k c)

theorem lift_spec (H : X → C) (T : (U → B) × (V → Y)) (p : Alg X C O) :
    (lift p).eval H T = p.run H ∧ (lift p).reads H T = [] ∧ asked H ((lift p).fix T id) = asked H p := by
  induction p with
  | ret o => exact ⟨rfl, rfl, rfl⟩
  | ask _ x k ih => exact ⟨(ih _).1, (ih _).2.1, congrArg (x :: ·) (ih _).2.2⟩
end Alg3

namespace MLDSA
open Common
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 1000
variable {N L : ℕ} {M : Type} [Fintype M] (msg : Fin N → M) (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀]

/-- The verifier of `points`, as a program on the challenge hash. -/
def receiveS (mu : Fin N → Dig) (a : List Bool) : Alg (Dig × W1) Seed Bool :=
  (receive (L := 0) mu a).fix (fun _ => 0, fun _ => 0) id

/-- Deterministic signers with keys from seeds, beside any further coins. Send each `w₁` and the sum of the `c~`. -/
def pointsS (L : ℕ) : SeededDesign M N L where
  Ω := Tables M × Ω₀
  St := (Fin N → Pub) × (Fin N → Dig)
  Pub := Fin N → Pub
  R := Unit
  key ω := (World.of ω.1 ω.2.1).key
  rnd _ _ := 0
  digest ω := (World.of ω.1 ω.2.1).digest
  msg _ := msg
  setup ω := .ret (fun j => ((World.of ω.1 ω.2.1).key j).pub, fun j => (World.of ω.1 ω.2.1).digest j (msg j))
  shown := Prod.fst
  agg p _ σ := .ret (send p σ)
  ver st a := .lift (receiveS st.2 a)
  named _ _ := univ

theorem stockS : StockSeeded (pointsS msg Ω₀ L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem verS (z : (pointsS msg Ω₀ L).Game Rho) (σ : Fin N → Option Signature) :
    ((pointsS msg Ω₀ L).scheme.ver ((pointsS msg Ω₀ L).scheme.st z) (send (fun j => ((pointsS msg Ω₀ L).scheme.key z.ω j).pub) σ)).run
      z.H = true ↔ ∃ s : Fin N → Signature, (σ = fun j => some (s j)) ∧
        ∑ j, z.H ((pointsS msg Ω₀ L).scheme.mu z.ω j, point ((pointsS msg Ω₀ L).scheme.key z.ω j).pub (s j)) = ∑ j, (s j).ct := by
  rw [← receive_send (L := 0) _ _ σ z.H (fun _ => 0, fun _ => 0)]
  exact Eq.congr_left ((Alg3.run_fix z.H z.ω.2 id _).trans ((Alg3.lift_spec ..).1.trans (Alg3.run_fix z.H _ id _)))

theorem succeedsS (z : (pointsS msg Ω₀ L).Game Rho) (h : (pointsS msg Ω₀ L).scheme.AllSign signer z) :
    (pointsS msg Ω₀ L).scheme.Succeeds signer N N N (6144 * N + 384) z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  have c : ((pointsS msg Ω₀ L).scheme.vq z ((pointsS msg Ω₀ L).scheme.sigs signer z)).length ≤ N :=
    (congrArg List.length (Alg3.lift_spec z.H z.ω.2 _).2.2).trans_le (receive_calls ..).2
  exact ⟨⟨fun j _ => h j, (verS msg Ω₀ z _).2 ⟨s, funext hs, sum_congr rfl fun j _ => hash_at (hs j)⟩⟩,
    (List.length_append.trans (zero_add _)).trans_le c, c, send_length .., (card_fin N).ge⟩

theorem sameS (pick : Rho → M) (j : Fin N) (z : (pointsS msg Ω₀ L).Game Rho)
    (h : (pointsS msg Ω₀ L).scheme.Framed signer pick j z) : Same (pointsS msg Ω₀ L).scheme pick j z := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  obtain ⟨s', e, hsum⟩ := (verS msg Ω₀ z _).1 h3
  have ej : s' j = s := by have := congrFun e j; rw [update_self] at this; exact (Option.some.inj this).symm
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun l hl => ?_, ej] at hsum
  · exact ⟨s, h1, add_right_cancel hsum⟩
  · have := congrFun e l
    rw [update_of_ne (ne_of_mem_erase hl)] at this
    exact hash_at this

/-- **Witness.** For `N ≤ 2^20` the scheme `pointsS` meets the premises of `Size65Seeded`, and for every rule `more` those of
`Size65SeededUncapped`, with `p ≥ 1/2`, `Q = QV = N`, `R = 0` and `6144 N + 384` bits. -/
theorem pointsS_meets (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    StockSeeded (pointsS msg Ω₀ 13107) (Equiv.refl _) ∧ (pointsS msg Ω₀ 13107).Reads 0 ∧
      (pointsS msg Ω₀ 13107).Sound signer pick N N N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53) ∧
      (∀ more, (pointsS msg Ω₀ 13107).SoundUncapped signer pick more N N N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53)) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (81 / 82) ^ 13107 - N * (N / 2 ^ 53 + 1 / 2 ^ 54) -
        N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  let A := pointsS msg Ω₀ 13107
  have all := all_sign_seeded A _ (stockS msg Ω₀) (hN.trans (by norm_num))
  rw [Pr_not, sub_le_comm] at all
  have late : ∀ j, (Pr fun p : A.Game Rho × (Fin N → Rho) => (∃ i, ¬ (A.scheme.sigOn signer (A.framing pick j p) i
      (update (A.scheme.mu (A.framing pick j p).ω) j (A.scheme.digest (A.framing pick j p).ω j
        (pick (A.framing pick j p).f)) i)).isSome) ∨ Same A.scheme pick j (A.framing pick j p)) ≤ N / 2 ^ 53 := fun j => by
    have t := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.scheme.digest z.ω j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => ¬ ((∃ i, ¬ (A.scheme.sigOn signer z i (update (A.scheme.mu z.ω) j
        (A.scheme.digest z.ω j (pick z.f)) i)).isSome) ∨ Same A.scheme pick j z)) (fun _ => []) (Q := 0) (fun _ => le_rfl)
      fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    exact small_enough hN j (((stockS msg Ω₀).holds A _).Pr_late_or_same hp j) t
  refine ⟨stockS msg Ω₀, fun ω T H H' r σ => (congrArg List.length (Alg3.lift_spec ..).2.1).le,
    ⟨all.trans (Pr_mono fun p h => succeedsS msg Ω₀ _ h), fun j => (Pr_mono fun p h => .inr (sameS msg Ω₀ pick j _ h)).trans (late j)⟩,
    fun more => ⟨all.trans (Pr_mono fun p h => A.scheme.on_of_succeeds signer _ (fun j hj => Option.or_of_isSome hj) h
      (succeedsS msg Ω₀ _ h)), fun j => (Pr_mono fun p h => ?_).trans (late j)⟩, half_left hN⟩
  exact (A.scheme.framed_of_on signer pick _ (fun h => Option.or_of_isSome h) (fun i _ h => Option.or_of_isSome h)
    h).imp_right (sameS msg Ω₀ pick j _)
end MLDSA
end LowerBounds.Aggregate
