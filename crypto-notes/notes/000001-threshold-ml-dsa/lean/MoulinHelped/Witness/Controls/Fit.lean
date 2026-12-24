import MoulinHelped.Witness.Controls.Deal
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem checkF_true {G : Setup} (P : Plan) (t : Task G) (i : Party G) (l : List OpenedRelation) (n : ℕ) :
    checkF true P t i l n = P.check t i l n := rfl

theorem bare_fits_make {G : Setup} (ρ : ℕ) : bare.Fits (Task.keygen ρ : Task G) where
  sized := Plan.sized_of bare (by decide) (by decide)
  counts := by
    obtain ⟨-, -, -, hk⟩ := Plan.sized_of bare (by decide) (by decide)
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    show bare.signs + bare.masks + 32 + 16 * bare.k1 + 16 * bare.k2 ≤ 2 ^ 22
    have h1 : bare.signs = 0 := rfl
    have h2 : bare.masks = 0 := rfl
    omega
  parts := by simp [Task.attempts, bare]
  within := fun y r => by simp [bare, Program.Within, Below]
  plain := rfl

abbrev honest3 : Setup := ⟨3, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def makeH : Task honest3 := .keygen 0

theorem honest3_on (ρ : ℕ) : honest3.members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, honest3, h, eq_comm]
theorem oldH : makeH.parties = univ := by
  show honest3.members 0 = univ; rw [honest3_on]; rfl

theorem honest3_ok : honest3.Ok := by
  refine ⟨fun j => ⟨by simp, by simp; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, by simp, ?_⟩⟩
  rw [honest3_on]; split_ifs
  · exact .inr ⟨⟨le_rfl, by show (1 : ℕ) < 3; decide⟩, by show max 3 (2 * 1 + 1) ≤ #(univ : Finset (Fin 3)); decide, rfl⟩
  · exact .inl rfl

theorem makeH_ok : makeH.Ok := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · show honest3.members 0 ⊆ honest3.members 0; exact le_rfl
  · rw [oldH]; exact univ_nonempty
  · show honest3.minBatch 0 ≤ #(honest3.members 0); rw [honest3_on, if_pos rfl]; decide

def blindAt (j : Party honest3) : Fp := if j = 2 then 1 else 0
def keptAt (j : Party honest3) : Vals := Pi.single 0 ((blindAt j, 0) : Twin)

theorem curve_one (c : ℕ → Vals) (e : ℕ) : ((curve 1 c e) 0).1 = (c 0 0).1 + (e : Fp) * (c 1 0).1 := by
  simp [curve, Finset.sum_range_succ, Finset.sum_apply, smul_eq_mul, Prod.fst_mul]

theorem no_line (c : ℕ → Vals) (h : ∀ j : Party honest3, ((curve 1 c (j.val + 1)) 0).1 = blindAt j) : False := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [curve_one, blindAt] at h0 h1 h2
  rw [if_neg (by decide)] at h0 h1
  rw [if_pos trivial] at h2
  norm_num at h0 h1 h2
  have : (1 : Fp) = 0 := by linear_combination -h2 + 2 * h1 - h0
  exact one_ne_zero this

theorem sum_blind (r₀ : Check.Kp × Kq) (j : Party honest3) :
    ((cut (8, 16) (fitSum (bare.kept, bare.keptModQ) r₀ (keptAt j))) 0).1 = blindAt j := by
  simp [cut, fitSum, narrow, wide, skip, keptAt, bare, Engine.nth]

theorem noFit : NoFit := by
  refine ⟨fun G P t i l n => checkF_true P t i l n, honest3, makeH, bare, honest3_ok, makeH_ok, bare_fits_make 0,
    keptAt, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [show makeH.f = 1 from rfl] at hc
    refine no_line c fun j => ?_
    have := congrArg (fun v : Vals => (v 0).1) (hc j (by simp [oldH]))
    simpa [keptAt, Pi.single_apply] using this.symm
  · intro r₀ l hl
    unfold fit
    rw [dif_neg]
    rintro ⟨c, hc⟩
    refine no_line c fun j => ?_
    have e1 := hc j (by simp [oldH])
    have e2 := hl j (by simp [oldH])
    rw [e2] at e1
    have := congrArg (fun v : Vals => (v 0).1) e1
    simp only at this
    rw [sum_blind] at this
    exact this.symm
end MoulinHelped.Ablation
