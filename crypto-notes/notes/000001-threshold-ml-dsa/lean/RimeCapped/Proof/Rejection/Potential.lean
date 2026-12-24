import RimeCapped.Proof.Rejection.Claims
import RimeCapped.Proof.Basics
/-! # Potentials that read the counts, the charge and one public record -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} (κ : Choice) (A : Mat) (g : Seed → Out) (x : Pair) (L : Reads ρ)

/-- The sum of G over the sets that the offsets offer to an attempt. -/
def choices (G : Places ρ.m → ℝ≥0∞) (base : Option ρ.Low) (keys : ρ.Keys) (l : ρ.Low) : ℝ≥0∞ :=
  base.elim 0 fun b => ∑ e, (places A (l + b) keys e).elim 0 G
theorem le_choices (G : Places ρ.m → ℝ≥0∞) {b l : ρ.Low} {keys : ρ.Keys} {e : Fin ρ.J} {I : Places ρ.m} (h : places A (l + b) keys e = some I) :
    G I ≤ choices A G (some b) keys l :=
  le_trans (by rw [h]; rfl) (single_le_sum (f := fun e => (places A (l + b) keys e).elim 0 G) (fun _ _ => zero_le) (mem_univ e))
theorem mean_choices (h : Offers) (G : Places ρ.m → ℝ≥0∞) (base : Option ρ.Low) :
    mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => choices A G base keys (low k)) ≤
      .ofReal (offers ρ) * ((∑ I, G I) / Fintype.card (Places ρ.m)) := by
  rcases base with _ | b
  · exact (mean_le _ fun _ _ => mean_le _ fun _ _ => le_rfl).trans zero_le
  · exact h ρ A b G

/-- A function of the flag long, the two counts, the charge and a record that no step raises in the mean. -/
structure Falls (Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞) : Prop where
  gone : ∀ b a r s v, Ψ b a r s none ≤ Ψ b a r s v
  dropped : ∀ b a r s ℓ base keys l I, Ψ b a r s (some ⟨ℓ, base, keys, l, .dropped I⟩) ≤ Ψ b a r s none
  draw : ∀ b a r s ℓ base, a < ρ.Qa → mean L.index (fun k => mean (unif ρ.Keys) fun keys =>
    Ψ b (a + 1) r (s + κ.a * (κ.e1 - 1)) (some ⟨ℓ, base, keys, low k, .drawn⟩)) ≤ Ψ b a r s none
  refine : ∀ b a r s ℓ base keys l e I, places A (l + base) keys e = some I →
    Ψ b a r (s + κ.a * (2 ^ 22 * (κ.e1 - 1))) (some ⟨ℓ, some base, keys, l, .kept e I⟩) ≤ Ψ b a r s (some ⟨ℓ, some base, keys, l, .drawn⟩)
  reveal : ∀ b a r s ℓ base keys l e I w y, mean (unif Out) (fun o => if ρ.Over x (ρ.level ρ.Z) (I, chal g o) then Ψ True a r s none else
    Ψ b a r s (some ⟨ℓ, base, keys, l, .aimed I w y (chal g o)⟩)) ≤ Ψ b a r s (some ⟨ℓ, base, keys, l, .kept e I⟩)
  flag : ∀ b a r s ℓ base keys l I w y c, ρ.admits I c → mean (L.flag I w c) (fun f => Ψ b a r (s + κ.flagCost ρ.M (nu I c (real x)))
    (if f then some ⟨ℓ, base, keys, l, .flagged I w c⟩ else none)) ≤ Ψ b a r s (some ⟨ℓ, base, keys, l, .aimed I w y c⟩)
  release : ∀ b a r s ℓ base keys l I w c, r < ρ.Q →
    Ψ b a (r + 1) (s + κ.releaseCost ρ.M (nu I c (real x))) none ≤ Ψ b a r s (some ⟨ℓ, base, keys, l, .flagged I w c⟩)
variable {κ A g x L} {Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞}
/-- The potential at a common state. -/
def atShared (Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞) (t : Shared ρ) (v : Option (Rec ρ)) : ℝ≥0∞ :=
  Ψ t.long t.books.att t.books.res t.spent v
theorem Falls.aim (F : Falls κ A g x L Ψ) (t : Shared ρ) (ℓ base keys l e I) (aim : Option (Core.Aim ρ)) (k : ρ.Index) (r : Vec 6 ℤ) :
    mean (unif Out) (fun o => atShared Ψ (aimAt A g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I k r o).1
      (aimAt A g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I k r o).2) ≤ atShared Ψ t (some ⟨ℓ, base, keys, l, .kept e I⟩) := by
  unfold aimAt
  generalize Option.filter _ aim = aim
  rcases aim with _ | aim
  · exact mean_le _ fun _ _ => F.gone ..
  · simp only [Option.elim]
    split_ifs
    · exact mean_le _ fun _ _ => F.gone ..
    · refine le_trans (le_of_eq (mean_congr _ fun o _ => ?_)) (F.reveal _ _ _ _ ℓ base keys l e I (point k + modq r)
        (aim.mu ++ w1Encode (highs A e I (k + aim.up) (steps I r + aim.fine))))
      split_ifs <;> rfl
theorem Falls.step (F : Falls κ A g x L Ψ) (c : Core.Call ρ) (t : Shared ρ) (u : Option (Rec ρ × L.engine.H)) :
    mean (step κ A g x L.engine c t u) (fun r => atShared Ψ r.2.1 (r.2.2.map Prod.fst)) ≤ atShared Ψ t (u.map Prod.fst) := by
  cases c with
  | hash y => exact (mean_map ..).le.trans (mean_le _ fun _ _ => le_rfl)
  | deal rest => refine (mean_pure ..).le.trans ?_; split_ifs <;> exact le_rfl
  | books => exact (mean_pure ..).le
  | slot => refine (mean_pure ..).le.trans ?_; dsimp only; split_ifs <;> exact le_rfl
  | close ℓ => exact (mean_pure ..).le
  | draw ℓ base =>
    simp only [Reject.step]
    split_ifs with h
    · simp only [Reads.engine, mean_bind, mean_map]
      exact (F.draw _ _ _ _ ℓ base h.2.1).trans (F.gone ..)
    · exact (mean_pure ..).le
  | refine j e =>
    rcases u with _ | ⟨⟨ℓ, _ | base, keys, l, st⟩, h⟩
    · exact (mean_pure ..).le
    · exact (mean_pure ..).le
    cases st with
    | drawn =>
      simp only [Reject.step]
      rcases hI : places A (l + base) keys e with _ | I
      · exact (mean_pure ..).le.trans ((F.dropped ..).trans (F.gone ..))
      · refine (mean_map ..).le.trans (mean_le _ fun r _ => le_trans ?_ (F.refine _ _ _ _ ℓ base keys l e I hI))
        dsimp only
        split_ifs
        · exact le_rfl
        · exact (F.dropped ..).trans (F.gone ..)
    | _ => exact (mean_pure ..).le
  | reveal j aim =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, st⟩, h⟩
    · exact (mean_pure ..).le
    cases st with
    | drawn => exact (mean_map ..).le.trans (mean_le _ fun _ _ => F.gone ..)
    | dropped I => exact (mean_map ..).le.trans (mean_le _ fun _ _ => F.gone ..)
    | kept e I =>
      simp only [Reject.step, Reads.engine, mean_map, Option.map_map, comp_def, Option.map_id_fun', id]
      exact F.aim t ℓ base keys l e I aim h.1 h.2
    | _ => exact (mean_pure ..).le
  | flag j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, st⟩, h⟩
    · exact (mean_pure ..).le
    cases st with
    | aimed I w y c =>
      simp only [Reject.step]
      split_ifs with a
      · simp only [Reads.engine, mean_map]
        refine le_trans (le_of_eq (mean_congr _ fun f _ => ?_)) (F.flag _ _ _ _ ℓ base keys l I w y c a)
        cases f <;> rfl
      · exact (mean_pure ..).le.trans (F.gone ..)
    | _ => exact (mean_pure ..).le
  | release j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, st⟩, h⟩
    · exact (mean_pure ..).le
    cases st with
    | flagged I w c =>
      simp only [Reject.step]
      split_ifs with a
      · exact (mean_map ..).le.trans (mean_le _ fun _ _ => F.release _ _ _ _ ℓ base keys l I w c a.1)
      · exact (mean_pure ..).le
    | _ => exact (mean_pure ..).le
end RimeCapped.Reject
