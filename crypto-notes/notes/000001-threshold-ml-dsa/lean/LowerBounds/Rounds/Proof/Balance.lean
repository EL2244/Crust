import LowerBounds.Rounds.Statement.Balance
import LowerBounds.Rounds.Proof.BalanceNumbers
import LowerBounds.Rounds.Proof.Verifier
import Fips204.Proof.SamplersBall
import Fips204.Proof.SamplersRates
/-! # SampleInBall on a random stream table -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Real Common Fips204 LowerBounds.Oracle
attribute [local irreducible] challenges

/-- The hash functions that answer every input with the stream `s`. -/
def constX (s : ℕ → Fin 256) : Xof := ⟨fun _ => s, fun _ => s⟩

/-- SampleInBall reads the stream of its input alone. -/
theorem sib_const (p : Params) (X : Xof) (b : Bound) (rho : Bytes) :
    sampleInBall p X b rho = sampleInBall p (constX (X.H rho)) b [] := rfl

theorem withStream_H {n : ℕ} (X : Xof) (G : Str 48 → Fin n → Fin 256) (y : Str 48) :
    (withStream X G).H y.1 = stream (G y) := by
  funext i; simp only [withStream, y.2, dif_pos]; rfl

/-- What SampleInBall makes of a row of `n` bytes. -/
def ballOf (b : Bound) {n : ℕ} (o : Fin n → Fin 256) : Option R := sampleInBall ml65 (constX (stream o)) b []

theorem sib_withStream {n : ℕ} (X : Xof) (G : Str 48 → Fin n → Fin 256) (b : Bound) (y : Str 48) :
    sampleInBall ml65 (withStream X G) b y.1 = ballOf b (G y) := by
  rw [sib_const, withStream_H]; rfl

/-- SampleInBall gives a challenge or nothing. -/
theorem sib_mem (X : Xof) (b : Bound) (rho : Bytes) {a : R} (h : sampleInBall ml65 X b rho = some a) :
    a.get ∈ challenges 49 := by
  have e := Count.ball_run (p := ml65) (by decide) X b rho
  rw [h, Option.map_some] at e
  exact Count.run_mem (by norm_num) e.symm

theorem chalOf_of {X : Xof} {b : Bound} {c₀ : Chal} {y : Str 48} {a : R} (h : sampleInBall ml65 X b y.1 = some a) :
    (chalOf X b c₀ y).1 = a.get := by
  unfold chalOf
  split
  · rename_i c e
    rw [h, Option.some.injEq] at e
    subst e
    rw [dif_pos (sib_mem X b y.1 h)]
  · rename_i e; rw [h] at e; cases e

theorem chalOf_none {X : Xof} {b : Bound} {c₀ : Chal} {y : Str 48} (h : sampleInBall ml65 X b y.1 = none) :
    chalOf X b c₀ y = c₀ := by
  unfold chalOf
  split
  · rename_i c e; rw [h] at e; cases e
  · rfl

/-- A challenge comes from a stream that gives it, or from one that runs out. -/
theorem chalOf_cases {X : Xof} {b : Bound} {c₀ c : Chal} {y : Str 48} (h : chalOf X b c₀ y = c) :
    (sampleInBall ml65 X b y.1).map Vector.get = some c.1 ∨ sampleInBall ml65 X b y.1 = none := by
  cases e : sampleInBall ml65 X b y.1 with
  | none => exact Or.inr rfl
  | some a =>
    left
    rw [Option.map_some, ← chalOf_of (c₀ := c₀) e, h]

theorem chalOf_eq {X : Xof} {b : Bound} {c₀ c : Chal} {y : Str 48}
    (h : (sampleInBall ml65 X b y.1).map Vector.get = some c.1) : chalOf X b c₀ y = c := by
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  exact Subtype.ext ((chalOf_of ha).trans e)


theorem stock_none (X : Xof) (b : Bound) (pk rest : Bytes) : (stock ml65 X b pk).commit none rest = none := by
  unfold stock
  simp only [Option.bind_eq_bind, Option.pure_def]
  split_ifs <;> simp

/-- Where the stream gives a challenge, the two formats recompute the same commitment. -/
theorem commit_eq {X : Xof} {b : Bound} {c₀ : Chal} {pk : Bytes} {y : Str 48} {a : R}
    (h : sampleInBall ml65 X b y.1 = some a) (z : Bytes) :
    (ballFmt X b c₀ pk).commit ((ballFmt X b c₀ pk).chal y) z =
      (stockFin ml65 X b pk).commit ((stockFin ml65 X b pk).chal y) z := by
  have e : Vector.ofFn (chalOf X b c₀ y).1 = a := by rw [chalOf_of h]; exact Vector.ext fun i hi => by simp [Vector.get]
  simp only [ballFmt, stockFin, e, h]

/-- Where it runs out, the standard recomputes nothing. -/
theorem commit_none {X : Xof} {b : Bound} {pk : Bytes} {y : Str 48} (h : sampleInBall ml65 X b y.1 = none)
    (z : Bytes) : (stockFin ml65 X b pk).commit ((stockFin ml65 X b pk).chal y) z = none := by
  simp only [stockFin, h, stock_none, Option.bind_none]

theorem lands_ties_proof : LandsTies := by
  intro X b c₀ pk R o w
  constructor
  · rintro ⟨z, ho, hc⟩
    refine ⟨z, ho, ?_⟩
    cases e : sampleInBall ml65 X b (R w).1 with
    | none => rw [commit_none e] at hc; cases hc
    | some a => rw [commit_eq e]; exact hc
  · rintro ⟨z, ho, hc⟩ hs
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 hs
    exact ⟨z, ho, (commit_eq e z).symm.trans hc⟩

theorem w1Len65 : w1Len ml65 = 768 := by decide

theorem ball_ties_proof : BallTies := by
  intro X b n G c₀ pk rest H mu ct
  have hne : ml65.lambda / 4 ≠ 64 + w1Len ml65 := by rw [w1Len65]; decide
  have iff := has_finite_format_proof ml65 (withStream X G) b pk rest H mu ct hne
  constructor
  · intro h
    obtain ⟨w, hw⟩ := iff.1 h
    exact ⟨w, (lands_ties_proof (withStream X G) b c₀ pk (H mu) _ w).1 hw⟩
  · rintro ⟨w, z, ho, hc⟩ hs
    have hct : ct = H mu w := (Prod.mk.inj (Option.some.inj ho)).1
    exact iff.2 ⟨w, (lands_ties_proof (withStream X G) b c₀ pk (H mu) _ w).2 ⟨z, ho, hc⟩ (hct ▸ hs)⟩
end LowerBounds.Rounds
