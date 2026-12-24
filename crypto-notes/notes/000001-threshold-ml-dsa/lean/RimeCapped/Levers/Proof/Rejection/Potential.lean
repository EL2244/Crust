import RimeCapped.Levers.Proof.Rejection.Claims
import RimeCapped.Proof.Basics
/-! # Potentials that read the counts, the charge and one public record -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} (κ : Choice) (g : Seed → Out) (x : Pair) (L : Reads ρ)

/-- The sum of G over the sets that the offsets offer to an attempt. -/
def choices (G : ρ.Places → ℝ≥0∞) (base : Option (Core.Base ρ)) (keys : ρ.Keys) (l : ρ.Low) : ℝ≥0∞ :=
  base.elim 0 fun b => ∑ e, (offer b.offsets (l + b.low) keys e).elim 0 fun v => G v.2
theorem le_choices (G : ρ.Places → ℝ≥0∞) {b : Core.Base ρ} {l : ρ.Low} {keys : ρ.Keys} {e : Fin ρ.J} {o I}
    (h : offer b.offsets (l + b.low) keys e = some (o, I)) : G I ≤ choices G (some b) keys l :=
  le_trans (by rw [h]; rfl) (single_le_sum (f := fun e => (offer b.offsets (l + b.low) keys e).elim 0 fun v => G v.2) (fun _ _ => zero_le) (mem_univ e))
theorem mean_choices (h : Offers) (G : ρ.Places → ℝ≥0∞) (base : Option (Core.Base ρ)) :
    mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => choices G base keys (low k)) ≤
      .ofReal (offers ρ) * ((∑ I, G I) / Fintype.card ρ.Places) := by
  rcases base with _ | b
  · exact (mean_le _ fun _ _ => mean_le _ fun _ _ => le_rfl).trans zero_le
  · exact h ρ b G
/-- **The pick.** For any score, the mean of ψ at the picked value is at most g/k times its mean at a fit value. -/
theorem mean_pick {ch : Out → Challenge} (h : ∃ o, ρ.Fits (ch o)) (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (ψ : Out → ℝ≥0∞) :
    mean (unif (Deal ρ)) (fun d => (pick (ch ∘ d.1) (s (ch ∘ d.1)) d.2).elim 0 fun n => ψ (d.1 n)) ≤
      .ofReal (ρ.g / ρ.k) * mean (fitLaw ρ ch) ψ := by
  have k0 : (0 : ℝ) < ρ.k := Nat.cast_pos.2 ρ.k.pos
  rw [mean_unif_prod, ENNReal.ofReal_div_of_pos k0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_right_comm]
  refine le_trans (mean_mono _ fun os _ => ?_) ((mean_mul_const ..).le.trans (mul_le_mul_left (mean_firsts ch h ψ) _))
  rw [mean_unif, Fintype.card_fin, div_eq_mul_inv]
  refine mul_le_mul_left ?_ _
  simp only [pick_eq]
  split_ifs with c
  · exact (numbers_rank.sum_among c ρ.k _).le.trans (sum_le_sum_of_subset (filter_subset ..))
  · simp only [among_none c, Option.elim_none, sum_const_zero, le_refl]

/-- A function of the flag long, the two counts, the charge and a record that no step raises in the mean. -/
structure Falls (Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞) : Prop where
  gone : ∀ b a r s v, Ψ b a r s none ≤ Ψ b a r s v
  dropped : ∀ b a r s ℓ base keys l I, Ψ b a r s (some ⟨ℓ, base, keys, l, .dropped I⟩) ≤ Ψ b a r s none
  draw : ∀ b a r s ℓ base, a < ρ.Qa → mean L.index (fun k => mean (unif ρ.Keys) fun keys =>
    Ψ b (a + 1) r (s + κ.a * (κ.e1 - 1)) (some ⟨ℓ, base, keys, low k, .drawn⟩)) ≤ Ψ b a r s none
  refine : ∀ b a r s ℓ (base : Core.Base ρ) keys l e o I, offer base.offsets (l + base.low) keys e = some (o, I) →
    Ψ b a r (s + κ.a * (2 ^ 22 * (κ.e1 - 1))) (some ⟨ℓ, some base, keys, l, .kept o I⟩) ≤ Ψ b a r s (some ⟨ℓ, some base, keys, l, .drawn⟩)
  reveal : ∀ b a r s ℓ base keys l o I w (y : Fin ρ.G → Bytes) (sc : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ), mean (unif (Deal ρ)) (fun d =>
    (pick (chal g ∘ d.1) (sc (chal g ∘ d.1)) d.2).elim (Ψ b a r s none) fun n => let c := chal g (d.1 n) - ρ.fixed
      if ρ.Over x (ρ.level ρ.Z) (I, c) then Ψ True a r s none else Ψ b a r s (some ⟨ℓ, base, keys, l, .aimed I w (y n) c⟩)) ≤
    Ψ b a r s (some ⟨ℓ, base, keys, l, .kept o I⟩)
  flag : ∀ b a r s ℓ base keys l I w y c, ρ.admits I c → mean (L.flag I w c) (fun f => Ψ b a r (s + κ.flagCost ρ.M (nu I c (real x)))
    (if f then some ⟨ℓ, base, keys, l, .flagged I w c⟩ else none)) ≤ Ψ b a r s (some ⟨ℓ, base, keys, l, .aimed I w y c⟩)
  release : ∀ b a r s ℓ base keys l I w c, r < ρ.Q →
    Ψ b a (r + 1) (s + κ.releaseCost ρ.M (nu I c (real x))) none ≤ Ψ b a r s (some ⟨ℓ, base, keys, l, .flagged I w c⟩)
variable {κ g x L} {A : Mat} {Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞}
/-- The potential at a common state. -/
def atShared (Ψ : Prop → ℕ → ℕ → ℝ → Option (Rec ρ) → ℝ≥0∞) (t : Shared ρ) (v : Option (Rec ρ)) : ℝ≥0∞ :=
  Ψ t.long t.books.att t.books.res t.spent v
theorem Falls.aim (F : Falls κ g x L Ψ) (t : Shared ρ) (ℓ base keys l e I) (aim : Option (Core.Aim ρ)) (k : ρ.Index) (r : Vec 6 ℤ) :
    mean (unif (Deal ρ)) (fun o => atShared Ψ (aimAt g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I k r o).1
      (aimAt g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I k r o).2) ≤ atShared Ψ t (some ⟨ℓ, base, keys, l, .kept e I⟩) := by
  unfold aimAt
  generalize Option.filter _ aim = aim
  rcases aim with _ | aim
  · exact mean_le _ fun _ _ => F.gone ..
  · simp only [Option.elim_some]
    split_ifs
    · exact mean_le _ fun _ _ => F.gone ..
    · refine le_trans (le_of_eq (mean_congr _ fun d _ => ?_)) (F.reveal _ _ _ _ ℓ base keys l e I (point k + modq r)
        (inputs aim.mu I (place aim e I k r)) (aim.rate I (place aim e I k r)))
      unfold picked
      generalize pick _ _ _ = z
      rcases z with _ | n
      · rfl
      · simp only [Option.map_some, Option.elim_some, comp_apply]; split_ifs <;> rfl
theorem Falls.step (F : Falls κ g x L Ψ) (c : Core.Call ρ) (t : Shared ρ) (u : Option (Rec ρ × L.engine.H)) :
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
      rcases hI : offer base.offsets (l + base.low) keys e with _ | ⟨o, I⟩
      · exact (mean_pure ..).le.trans ((F.dropped ..).trans (F.gone ..))
      · refine (mean_map ..).le.trans (mean_le _ fun r _ => le_trans ?_ (F.refine _ _ _ _ ℓ base keys l e o I hI))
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
end RimeCapped.Levers.Reject
