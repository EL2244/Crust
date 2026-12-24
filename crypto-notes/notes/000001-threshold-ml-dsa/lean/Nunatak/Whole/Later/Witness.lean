import Nunatak.Whole.Later.Main
import Nunatak.Whole.Bound.Witness.Replay
import Nunatak.Whole.Bound.Witness.Late
import Nunatak.Engine.Keygen.Witness.Order
/-! # The wider game is won, is wider on written notes, and does not count an early opening -/
noncomputable section
namespace Nunatak.Whole.Later.Witness
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine Nunatak.Whole
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept pairs collides binding outside)
open Nunatak.Engine.Keygen.Bind (Note Paired Older Formed Silent Stale byOracle byFunction)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Bind.Digest G κ) (H : Bytes → Out) (C : Wire.Code F M L) [EarlyRule] (strong : Bool)

theorem reviver_starts (i : Party) (ρ : Roles) :
    Bound.Starts c (Bound.Witness.reviver (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H i ρ) 2 2 := by
  refine ⟨(Bound.Witness.revive_calls c D nm Mac prf expandA (l := 0) (b := 0) ?_ ?_ ?_ _ _ ρ).map,
    Bound.Witness.quiet_calls c (Bound.Witness.revive_calls c D nm Mac prf expandA (l := 0) (b := 0) ?_ ?_ ?_ _ _ ρ).map⟩
  all_goals intros; first | exact le_rfl | rfl
/-- Control: an opening before any message harms a later key. The forger forges under the unopened instance, and the wider game
does not count it. -/
theorem early {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Keygen.Bind.chance c D nm Mac prf expandA byOracle
      (fun y N => y.2 ∧ ∃ n, N[1]? = some n ∧ n.passed i = some 0 ∧ ¬ n.opened i)
      (outside c e e' Fw expandA H C strong (Bound.Witness.reviver (κ := κ) c D nm Mac prf expandA H i ρ)) ∧
    Later.chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ
      (Bound.Witness.reviver (κ := κ) c D nm Mac prf expandA H i ρ) ≤ 1 / 2 ^ 251 := by
  refine ⟨Bound.Witness.reviver_forges c e e' Fw D nm Mac prf expandA byOracle H C strong (.inl rfl) hi ρ, ?_⟩
  have a := Later.wider' H expandA G κ F M e e' L L' C D nm Mac Fw prf c byOracle strong _ Set.univ 2
    (reviver_starts c D nm Mac prf expandA H i ρ).2
  have b := Bound.Witness.reviver_uncounted (κ := κ) c e e' Fw D nm Mac prf expandA H C strong hi ρ
  have x : (1 : ℝ) / 2 ^ 252 + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 ≤ 1 / 2 ^ 251 := by norm_num
  linarith

/-- The wider game is won, on one run or on a pair across two. -/
theorem won (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    ∃ out, 1 - 3 * κ.fails ≤ Later.chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ
      (Bound.Witness.follower c D nm Mac prf expandA H a ρ out) :=
  let ⟨out, h⟩ := Bound.Witness.winnable c e e' Fw D nm Mac prf expandA dg H C strong hd a ρ
  ⟨out, h.trans (Later.narrower' H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong _ _)⟩
/-- The replay wins it under a constant digest. -/
theorem replay_const (δ : Keygen.Str64) {i : Party} (hi : i ≠ c) (lt : Keygen.third i c < i) (ρ : Roles) :
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ Later.chance c e e' Fw D nm Mac prf expandA (byFunction fun _ _ => δ) H C strong Set.univ
      (Bound.Witness.replayer (κ := κ) c D nm Mac prf expandA H i ρ) :=
  (Bound.Witness.replay_wins c e e' Fw D nm Mac prf expandA H C strong δ hi lt ρ).trans
    (Later.narrower' H expandA G κ F M e e' L L' C D nm Mac Fw prf c _ strong _ _)

/-- On written notes the wider win is strictly wider. -/
theorem strict (ρ : Roles) (hs : Party → Keygen.Hello κ) (g : Keygen.Str64) :
    let old := Keygen.Bind.Witness.noteOn ρ hs g {0} (fun _ => none) (· = 0)
    let N := [old, Keygen.Bind.Witness.noteOn ρ hs g {1} (fun i => if i = 1 then some 0 else none) fun _ => false]
    Later.Wins 2 (Nat.pair 0 1, True) [[old]] N ∧ ¬ Bound.Wins 2 (Nat.pair 0 1, True) N := by
  intro old N
  obtain ⟨⟨a, -, -⟩, ⟨-, -, -, n, en, pa, no, w⟩, -⟩ := Keygen.Bind.Witness.caught κ ρ hs g {0} (by simp)
  have t₁ : Keygen.third 1 2 = (0 : Party) := by decide
  have t₀ : Keygen.third 0 2 = (1 : Party) := by decide
  have r₀ : pairAt 2 (Nat.pair 0 1) 0 = 0 := by simp [pairAt, Keygen.Bind.pair]
  have r₁ : pairAt 2 (Nat.pair 0 1) 1 = 1 := by simp [pairAt, Keygen.Bind.pair]
  have r₂ : pairAt 2 (Nat.pair 0 1) 2 = 1 := by simp [pairAt, Keygen.Bind.pair]
  refine ⟨⟨trivial, 1, _, by rw [r₁]; rfl, by rw [t₁, r₀]; simp [Keygen.Bind.Witness.noteOn], by simp [Keygen.Bind.Witness.noteOn], ?_⟩, ?_⟩
  · rw [r₁]; exact w
  · rintro ⟨-, i, m, em, pm, nm', h⟩
    fin_cases i
    · simp only [Fin.zero_eta, r₀] at em pm nm'
      obtain rfl := Option.some.inj em
      simp [old, Keygen.Bind.Witness.noteOn] at nm'
    · refine a ⟨trivial, m, ?_, by simp_all, nm', ?_⟩
      · simpa only [Fin.mk_one, r₁] using em
      · simpa [r₁] using h
    · simp only [Fin.reduceFinMk, r₂] at em pm
      obtain rfl := Option.some.inj em
      simp [Keygen.Bind.Witness.noteOn] at pm
end Nunatak.Whole.Later.Witness
