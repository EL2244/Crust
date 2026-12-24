import Gyre.Band.Records.Main
import Gyre.Records.Witness.Ten
import Gyre.Standard.Witness
/-! # Controls: both games can be won with wide masks, and the limits in the header are real -/
noncomputable section
namespace Gyre.Band.Records.Witness
open Common Classical Gyre.Records Fips204 Fips204.Derived
open Finset hiding image
open Gyre.Engine (Setup Party Members Suite)
open Gyre.Band.Engine (band good)
open Gyre.Records.Witness (ten toy toy_wins)
open Gyre.Standard.Witness (X0 endsA endsC)
open scoped BigOperators
set_option maxRecDepth 100000
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- Control: on toy primitives, an adversary that meets the premises wins with a positive chance. -/
theorem winnable (ideal : Prop) (H E) : ∃ (enc : Text ten toy → Bytes) (𝒜 : Adversary ten toy) (a NG N : ℕ),
    Fair ten toy enc 𝒜 0 a ∧ 0 < chance ten.C ideal (client enc band H E NG N 𝒜) := toy_wins good ideal H E
/-- The adversary with its signature encoded. -/
def encoded (𝒜 : Adversary p π) : Attacker p π := fun k => (fun r => (r.1, r.2.1, encodeSig r.2.2)) <$> 𝒜 k
/-- Where both samplers always end, a win in the game is a win on bytes. -/
theorem back {X : Xof} {b : Bound} (hb : b.ball ≤ 256) (hA : ∀ rho, (expandA ml65 X b rho).isSome)
    (hc : ∀ ct, (Fips204.sampleInBall ml65 X b ct).isSome) (ideal : Prop) (enc : Text p π → Bytes) (NG N : ℕ) (𝒜 : Adversary p π) :
    chance p.C ideal (client enc Γ X.out (matrixOf X.G b) NG N 𝒜) ≤ chance p.C ideal (onBytes X b enc Γ NG N (encoded 𝒜)) := by
  let run (k : Public p.N π) := aside In.law ((𝒜 k).serve (Gyre.Records.answer enc Γ X.out (matrixOf X.G b)) ⟨[], [], [], []⟩)
  let rest (r : (Label p π × Bytes × Sig) × State p π) : Prop :=
    (∃ i, (r.2.stored i r.1.1).isSome) ∧ r.1.1.bare.Fit ∧ r.2.Protects r.1.1.root ∧ ¬ r.2.Excused r.1.1.root r.1.2.1 ∧
      r.2.born.length ≤ NG ∧ (r.2.first.map (·.2.2)).sum ≤ N
  have e1 : onBytes X b enc Γ NG N (encoded 𝒜) = fun k =>
      (fun r => verifyInternal ml65 X b (Gyre.Standard.publicKey X b r.1.1.bare) r.1.2.1 (encodeSig r.1.2.2) = some true ∧ rest r) <$> run k := by
    funext k
    simp only [Gyre.Records.onBytes, run, encoded, aside, serve_map, Functor.map_map, bind_map_left]
    rw [← bind_pure_comp]
  have e2 : client enc Γ X.out (matrixOf X.G b) NG N 𝒜 = fun k => (fun r => Fixed.accepted X
      (.of (r.1.1.bare.key.1, matrixOf X.G b r.1.1.bare.key.1) r.1.1.bare.key.2) r.1.2.1 r.1.2.2 ∧ rest r) <$> run k := by
    funext k; rw [← bind_pure_comp]; rfl
  rw [e1, e2]
  refine chance_mono _ _ run fun r w => ⟨?_, w.2⟩
  exact ((Gyre.Standard.bothWays p X b r.1.1.bare r.1.2.1 hb).2 r.1.2.2
    ((Fixed.accepts_eq _ _ _).trans (congrArg pure (eq_true w.1))) (hA _) (hc _)).1
/-- Control, for any good circuit: the game on bytes can be won at the least bounds of the standard, with functions that give zero bytes. -/
theorem bytes_winnable (G : Γ.Good) (ideal : Prop) : ∃ (enc : Text ten toy → Bytes) (𝒜 : Attacker ten toy) (a NG N : ℕ),
    Fair ten toy enc (decoded 𝒜) 0 a ∧ 0 < chance ten.C ideal (onBytes X0 Bound.least enc Γ NG N 𝒜) := by
  obtain ⟨enc, 𝒜, a, NG, N, f, h⟩ := toy_wins G ideal X0.out (matrixOf X0.G Bound.least)
  refine ⟨enc, encoded 𝒜, a, NG, N, ?_, h.trans_le (back (by decide) (endsA 481) (endsC 481) _ _ _ _ _)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := f
  exact ⟨h1, h2, h3, h4, h5, fun k => ⟨Prog.Calls.map (Prog.Calls.map (h6 k).1), Prog.Calls.map (Prog.Calls.map (h6 k).2)⟩, h7⟩

/-- Control: the newcomer of the game reads nothing from a committee beyond its bound, whatever it is sent. -/
theorem refuses (enc : Text p π → Bytes) (σ : Drawn p π) (j : Party p) (old : Label p π) (R : Record p π) (r : ℕ) (M : Members p)
    (V : Script p π) (links : Sigs p π) (gifts : Party p → Option (Parcels p π × π.sig.Sig)) (h : ¬ old.record.com.Fit) :
    ∃ c : Code p π Prop, arrive enc σ j (.reshare old R r, M) V links gifts = c >>= fun _ => pure none := by
  unfold arrive
  dsimp only
  cases σ.slot (· = (j, (some old, R.label, R.com), R.keys j)) with
  | none => exact ⟨pure True, rfl⟩
  | some b => exact ⟨checkRecord enc (some old, R.label, R.com) R links, by simp [h]⟩
/-- Control: the real service and the ideal one refuse to encapsulate to an honest link key that is not yet shown. -/
theorem wrap_refuses {n : ℕ} (C : Finset (Fin n)) (ideal : Prop) (z : Seeds n π) (a c : Slot π) (b : Book n π) (h : c ∉ b.shown) :
    (service C ideal ideal z (.wrap a (z.kem c).1) b : Prog Empty Keyed.Nil _) = pure (none, b) := if_pos ⟨c, h, rfl⟩
/-- Control: the caps count a key generation and attempts of any committee, within its bound or not. -/
theorem counts_all (R : Record p π) (name : Label p π) (r w B k M V) :
    let s : State p π := ⟨[], [], [((.keygen R r, M), V, 0), ((.sign name w B r, M), V, k)], []⟩
    s.born.length = 1 ∧ (s.first.map (·.2.2)).sum = k := by
  simp [State.born, List.eraseDups_cons]
/-- Witness: a uniform function meets the premise of `UniformExpand`, and so does one uniform matrix for all seeds. -/
theorem uniform_values (g : Mat → ℝ) (rho : Rho) :
    𝔼 E : Rho → Mat, g (E rho) = 𝔼 A : Mat, g A ∧ 𝔼 ω : Mat, g ((fun (A : Mat) (_ : Rho) => A) ω rho) = 𝔼 A : Mat, g A :=
  ⟨Online.expect_seed g rho, rfl⟩
/-- The term for a repeated `rnd` at `2 ^ 66` attempts is above `2 ^ -124`, and above the term on a random ExpandA. -/
theorem repeats : (1 : ℝ) / 2 ^ 124 < ((2 ^ 66 + 2 ^ 38 : ℕ) : ℝ) ^ 2 / 2 ^ 256 ∧
    ((2 ^ 66 : ℕ) : ℝ) / 2 ^ 199 < ((2 ^ 66 + 2 ^ 38 : ℕ) : ℝ) ^ 2 / 2 ^ 256 := by
  constructor <;> norm_num
/-- At `2 ^ 20` keys with `2 ^ 40` attempts each, the terms on a random ExpandA and on a repeated `rnd` against their sums by key. -/
theorem by_key : ((2 : ℝ) ^ 20 * (2 ^ 60 / 2 ^ 199) = 1 / 2 ^ 119 ∧ (2 : ℝ) ^ 20 * (2 ^ 40 / 2 ^ 199) = 1 / 2 ^ 139) ∧
    1 / 2 ^ 116 < (2 : ℝ) ^ 20 * ((2 ^ 60 + 2 ^ 38) ^ 2 / 2 ^ 256) ∧ (2 : ℝ) ^ 20 * ((2 ^ 40 + 2 ^ 38) ^ 2 / 2 ^ 256) < 1 / 2 ^ 155 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
/-- At `2 ^ 24` rows the luck of one call is above `2 ^ -164` at 200 members with bound 66, and above `2 ^ -112` at 256 with bound 85. -/
theorem luck_grows (hr : p.rows = 2 ^ 24) :
    (p.T = 200 → p.f = 66 → 1 / 2 ^ 164 < Reshare.luck p) ∧ (p.T = 256 → p.f = 85 → 1 / 2 ^ 112 < Reshare.luck p) := by
  have go (c k : ℕ) (h : q ^ 16 < c * 2 ^ 24 * 2 ^ k) : (1 : ℝ) / 2 ^ k < (c * ((2 ^ 24 : ℕ) : ℝ) + 16 ^ 6) / (q : ℝ) ^ 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, add_mul]
    exact lt_of_lt_of_le (by exact_mod_cast h) (le_add_of_nonneg_right (by positivity))
  constructor <;> intro hT hf <;> rw [Reshare.luck, hT, hf, hr] <;> refine go _ _ ?_ <;>
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
end Gyre.Band.Records.Witness
