import MoulinMajority.Adaptive.Counted.Proof.Code.AlgFit
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyPad
import MoulinMajority.Adaptive.Model.Moves
/-! # The code of a dealer's part of a move -/
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Shifts
attribute [local instance] Bad.none
open Classical Finset Moulin.Proof MoulinMajority Cost.Val Polynomial
open Cost.Data (code)
variable {ι : Type} {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ} {L : List ι} {K : Finset ι} {x : ι → ℕ}

/-- A polynomial, held by its first 128 coefficients. -/
def low : Cost.Rep Twin[X] := fun Q => short 128 (cut (128, 128) Q.coeff)
def timesRoot (q : Vals) (e : ℕ) : Vals := cut (128, 128) fun k => (if k = 0 then 0 else q (k - 1)) - (e : Twin) * q k
theorem low_mul (Q : Twin[X]) (e : ℕ) : timesRoot (cut (128, 128) Q.coeff) e = cut (128, 128) (Q * (X - C (e : Twin))).coeff := by
  funext k
  by_cases h : k < 128
  · have : k - 1 < 128 := by omega
    simp only [timesRoot, cut, h, this, if_true, Prod.mk.eta, mul_sub, coeff_sub, coeff_mul_C, mul_comm (e : Twin)]
    cases k <;> simp [coeff_mul_X]
  · simp [timesRoot, cut, h]
theorem timesRoot_made : Made 1500 fun g => ∀ E (z : Held (Cost.both (short 128) (sized 32))), Ev E z.w (timesRoot z.a.1 z.a.2) (short 128) g (2 ^ 22) :=
  ⟨_, fun _ z => Ev.le (by unfold timesRoot; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {Q : Twin[X]} [h : Ev E v Q low c m] [h' : Ev E v n (sized 32) c' m'] :
    Ev E v (Q * (X - C (n : Twin))) low (.comp timesRoot_made.code (.pair c c')) (m + m' + 1 + 2 ^ 22 + 1) :=
  (call2 (timesRoot_made.spec E) (h.as (r' := short 128) fun _ => id) h').as fun _ u => by rwa [low_mul] at u
def roots (l : List (ι × ℕ)) (a : ι) : Twin[X] := l.foldl (fun Q b => if b.1 = a then Q else Q * (X - C (b.2 : Twin))) 1
theorem coefW_eq (h : Lists L K) (a : ι) (r : ℕ) :
    coefW x K r a = (apart (L.map fun b => (b, x b)) a (x a))⁻¹ * (roots (L.map fun b => (b, x b)) a).coeff r := by
  have e : roots (L.map fun b => (b, x b)) a = ∏ b ∈ K.erase a, (X - C (x b : Twin)) := by
    rw [← filter_ne', prod_filter, ← h.prod, List.prod_eq_foldl, roots, List.foldl_map, List.foldl_map]
    congr; funext Q b; by_cases e : b = a <;> simp [e]
  rw [e, apart_eq h]
  ext
  · rw [Prod.fst_mul, ← RingHom.coe_fst, ← coeff_map (RingHom.fst Fp Common.Fq)]
    simp [coefW, Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod, Polynomial.map_prod, Prod.fst_prod]
  · rw [Prod.snd_mul, ← RingHom.coe_snd, ← coeff_map (RingHom.snd Fp Common.Fq)]
    simp [coefW, Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod, Polynomial.map_prod, Prod.snd_prod]
theorem basis_made : Made 5000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (z : Held (Cost.both (many node 128) node : Cost.Rep (List (ι × ℕ) × ι × ℕ))),
    Ev E z.w ((apart z.a.1 z.a.2.1 z.a.2.2)⁻¹ • cut (128, 128) (roots z.a.1 z.a.2.1).coeff) (short 128) g (2 ^ 30) :=
  ⟨_, fun ι _ _ E z => by
    have h0 : Ev E z.w (1 : Twin[X]) low _ _ := (ev_into (e := cut (1, 1) fun _ => (1 : Twin)) (r := short 128)).as fun _ u => by
      unfold low; convert u using 1; funext k; rcases k with _ | k <;> simp [cut, coeff_one]
    have h1 : Ev E z.w (cut (128, 128) (roots z.a.1 z.a.2.1).coeff) (short 128) _ _ :=
      (Ev.foldl low (Ev.want (r := many node 128)) h0 fun y => Ev.want).as fun _ => id
    have h2 : Ev E z.w (z.a.1, z.a.2.1, z.a.2.2) (Cost.both (many node 256) (Cost.both cnt (sized 32))) .id 1 :=
      ev_id ⟨z.ok.1.le (z.ok.1.1.trans (by decide)), z.ok.2⟩
    exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem spread_made : Made 1500 fun g => ∀ E (B δ : Vals) (w : ℕ) u₁ u₂ u₃, Has (short 128) B u₁ → Has (upto 128) w u₂ → Has vals δ u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (fun g => ∑ r ∈ range w, B r * δ (w * g + r)) vals g (2 ^ 41 - 2 ^ 31) :=
  ⟨_, fun E B δ w u₁ u₂ u₃ _ _ h => by
    have A := ev_below (E := E) (v := pair (pair u₁ u₂) u₃) (g := fun r => (B r, r)) (r := Cost.both twin (upto 128)) (n := w) (N := 128) Ev.want fun _ _ => Ev.want
    have H (z : Held (many (Cost.both twin (upto 128)) 128 : Cost.Rep (List (Twin × ℕ)))) (i : Held (upto long)) :=
      ev_dotT (E := E) (v := pair (pair (pair (pair u₁ u₂) u₃) z.w) i.w) (f := fun y : Twin × ℕ => y.1) (g := fun y => δ (w * i.a + y.2)) (l := z.a) (r := Cost.both twin (upto 128)) (k := 128)
        Ev.want (by decide) fun _ _ => Ev.want
    refine (A.keep fun u p => ev_vals (N := long) (ev_upto long_le) le_rfl (fun i _ => (H ⟨_, u, p⟩ i).as fun _ q => ?_)
      fun i e => sum_eq_zero fun r l => ?_).le (by decide +kernel)
    · rwa [List.map_reverse, List.sum_reverse, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at q
    · rw [h.out.2 _ (by have := Nat.mul_le_mul_right i (Nat.zero_lt_of_lt (mem_range.1 l)); omega), mul_zero],
  Sized.out.trans (by decide +kernel)⟩
/-- The part of dealer a in each dealing, from the list of the dealers with their points. -/
theorem lead_made : Made 7000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (L : List ι) K (x : ι → ℕ) a (w : ℕ) (δ : Vals) u₁ u₂ u₃ u₄, Lists L K →
    many node 128 (L.map fun b => (b, x b)) u₁ → node (a, x a) u₂ → upto 128 w u₃ → vals δ u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (lead K x w δ a) vals g (2 ^ 41) :=
  ⟨_, fun ι _ _ E L K x a w δ u₁ u₂ u₃ u₄ e h₁ h₂ h₃ h₄ => by
    refine (Early.use3 (basis_made.spec ι E ⟨(_, a, x a), pair u₁ u₂, h₁, h₂⟩).inRound.inRound (ev_snd h₃).inRound (ev_snd h₄) fun _ _ _ p₁ p₂ p₃ =>
      (spread_made.spec E _ δ w _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).as fun _ y => ?_).le (by decide)
    convert y using 1; funext g
    exact sum_congr rfl fun r l => by
      have : r < 128 := (mem_range.1 l).trans_le h₃.2
      simp [coefW_eq e, cut, this],
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Shifts
