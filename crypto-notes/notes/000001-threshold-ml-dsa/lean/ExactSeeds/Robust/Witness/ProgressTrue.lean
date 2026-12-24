import ExactSeeds.Robust.Proof.ProgressCaps
import ExactSeeds.Robust.Proof.ProgressCounts
/-! # The robust form on points: the premises of progress can be met

At the design's test slots and sizes, a coordinator that strikes each blamed party and faulty parties that stay silent meet all premises of
the claims on progress, with terms below `2^-119` for up to `2^64` attempts. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- Faulty parties that never answer. -/
def silent (G : Engine Γ) (ρ : Rule) : G.Cheaters ρ := ⟨Unit, (), fun _ _ => pure (fun _ => .refused, ())⟩
/-- Jobs on one message among all holders that no report blames. -/
def striking (z : ρ.Z) (msg : Bytes) (l : List G.Report) : G.Job ρ := ⟨strike l, msg, 0, Classical.arbitrary _, z, z, 0, 0, 0, 0⟩
theorem strike_large (V : Γ.Valid) (l : List G.Report) : 2 * Γ.f + 1 ≤ #(strike l) := by
  unfold strike
  dsimp only
  split_ifs with h
  · exact h
  · have := V.holders
    rw [card_univ, Fintype.card_fin]
    omega

/-- Witness: for each valid profile at the design's test slots with `f ≤ 12`, each admitted message, short key, set of at most `f` faulty holders and
number of attempts up to `2^64`, an engine at the design's sizes, some jobs under the rule that strikes and some program of the faulty parties meet the
premises, and the terms are below `2^-119`. The proof takes silent parties, so it shows no figure for parties that call the oracle. -/
theorem progress_met (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s : Pair) (msg : Bytes)
    (C : Finset (Fin Γ.N)) (runs : ℕ) (V : Γ.Valid) (slots : Γ.σ = design) (few : Γ.f ≤ 12) (admits : Γ.admits msg)
    (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hC : #C ≤ Γ.f) (many : runs ≤ 2 ^ 64) :
    ∃ (G : Engine Γ) (next : List G.Report → G.Job ρ) (A : G.Cheaters ρ) (n : Counts) (h k : ℕ), G.corrupt = C ∧ G.Sized ∧
      (∀ l, (next l).O = strike l) ∧ G.Able runs s next runs ∧
      (∀ known key, Counted (beside H E A (chair H E (a, image a.2 s) known key next runs)) n h k) ∧
      G.slack n (h + k * (Γ.N + G.depth + 4)) < 1 / 2 ^ 119 := by
  obtain ⟨G, sized, most, -, ⟨-, -, -, seven⟩, cuts, lv, all⟩ := Proof.capsMet Γ 1 V slots few one_pos (by norm_num)
  have deep : G.depth ≤ 64 := by omega
  obtain ⟨plus, fits, serves⟩ := all C hC
  let G' : Engine Γ := { G with corrupt := C, plus := plus }
  have sized' : G'.Sized := ⟨sized.two, sized.short, sized.long, sized.dg, sized.salt, sized.most⟩
  have N : Γ.N ≤ 37 := by have := V.holders; omega
  have hh : (1 + runs * (4 * Γ.N + 48)) * 0 + runs * (2 * Γ.N * G'.depth + 38 * Γ.N + 66) ≤ 2 ^ 80 := by
    rw [Nat.mul_zero, Nat.zero_add]
    exact (Nat.mul_le_mul many (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 N) deep)
      (Nat.mul_le_mul_left 38 N)) 66)).trans (by norm_num)
  have hk : 1 + runs * (Γ.N * (4 * Γ.N + 42) + 6) ≤ 2 ^ 80 :=
    (Nat.add_le_add_left (Nat.mul_le_mul many (Nat.add_le_add_right (Nat.mul_le_mul N (show 4 * Γ.N + 42 ≤ 190 by omega)) 6)) 1).trans (by norm_num)
  refine ⟨G', striking z msg, silent G' ρ, _, _, _, rfl, sized', fun _ => rfl,
    ⟨fits, most ▸ one_pos, serves, short, le_rfl, fun l => ⟨strike_large V l, admits, fun _ _ => ⟨le_rfl, by positivity⟩⟩⟩,
    fun known key => Proof.chairCounts H E Γ G' ρ _ known key _ runs (silent G' ρ) 0 V lv cuts fun _ _ => trivial, ?_⟩
  generalize (1 + runs * (4 * Γ.N + 48)) * 0 + runs * (2 * Γ.N * G'.depth + 38 * Γ.N + 66) = h at hh ⊢
  generalize 1 + runs * (Γ.N * (4 * Γ.N + 42) + 6) = k at hk ⊢
  have h' : h ≤ 2 ^ 128 := hh.trans (by norm_num)
  have k' : k ≤ 2 ^ 100 := hk.trans (by norm_num)
  refine Proof.slackSize Γ G' _ _ V sized' ⟨h', h', h', h', k', k'.trans (by norm_num), k', k', k', k'⟩ (by positivity) ?_
  have : h + k * (Γ.N + G'.depth + 4) ≤ 2 ^ 128 :=
    (Nat.add_le_add hh (Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.add_le_add N deep) 4))).trans (by norm_num)
  exact_mod_cast this
end ExactSeeds.Robust.Witness
