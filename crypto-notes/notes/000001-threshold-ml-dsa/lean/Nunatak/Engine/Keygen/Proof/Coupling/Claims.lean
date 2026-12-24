import Nunatak.Engine.Keygen.Proof.Coupling.Good
/-! # The steps of the coupling

The simulator's game passes to the game over one table (`SimHop`), which is coupled to the ideal game over one table with the
key drawn early (`MainClaim`); the early draw is dropped (`EarlyClaim`), and that game passes to the ideal game
(`IdealHop`). The hops lose the chance of a call under a key of the honest pair, and the coupling that of a forged keyed hash
(`Counts`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat) (A : Adversary G κ Yb)

/-- The simulator's game: the guess, the runs and the oracles' table. -/
def simLaw : PMF ((Prop × List (Run G κ Yb)) × Tab (Call.Reply (G := G) (κ := κ))) :=
  lawWith (ro Call.law) (simRun F c expandA A) fun _ => none
/-- The ideal game: the guess and the oracles' table. -/
def idealLaw : PMF (Prop × Tab (Call.Reply (G := G) (κ := κ))) :=
  lawWith (ro Call.law) (idealGame F c expandA A) fun _ => none
/-- The simulator's game over one table. -/
def simTab : PMF ((Prop × List (Run G κ Yb)) × Table G κ Yb) :=
  lawWith table (A.serve (simHost F c expandA) []) fun _ => none
/-- The ideal game over one table. -/
def idealTab (early : Bool) : PMF ((Prop × List (SRun G κ Yb) × (ℕ → IRun Yb)) × Table G κ Yb) :=
  lawWith table (A.serve (idealHost' F c expandA early) ([], fun _ => .init)) fun _ => none

/-- From the simulator's game to the game over one table. -/
def SimHop : Prop :=
  mean (simLaw F c expandA A) (fun r => ind (r.1.1 ∧ ¬ ∃ x ∈ r.1.2, FalsePassed F c x)) ≤
    mean (simTab F c expandA A) (fun r => ind (r.1.1 ∧ ¬ FalseIn F c r.1.2 r.2)) +
      mean (simTab F c expandA A) fun r => ind (HitKey r.2)
/-- The coupling of the two games over one table. -/
def MainClaim : Prop :=
  mean (simTab F c expandA A) (fun r => ind (r.1.1 ∧ ¬ FalseIn F c r.1.2 r.2 ∧ ¬ Forged r.2)) ≤
    mean (idealTab F c expandA A true) fun r => ind r.1.1
/-- The early draw of the ideal key changes nothing. -/
def EarlyClaim : Prop :=
  mean (idealTab F c expandA A true) (fun r => ind r.1.1) = mean (idealTab F c expandA A false) fun r => ind r.1.1
/-- From the ideal game over one table to the ideal game. -/
def IdealHop : Prop :=
  mean (idealTab F c expandA A false) (fun r => ind r.1.1) ≤
    mean (idealLaw F c expandA A) (fun r => ind r.1) + mean (idealTab F c expandA A false) fun r => ind (HitKey r.2)
/-- The chances of the events, for `n` runs and `q` calls of the oracles. -/
def Counts (n q : ℕ) : Prop :=
  mean (simTab F c expandA A) (fun r => ind (HitKey r.2)) + mean (idealTab F c expandA A false) (fun r => ind (HitKey r.2)) +
    mean (simTab F c expandA A) (fun r => ind (Forged r.2)) ≤ (2 ^ 8 * n * (q + 2 ^ 12 * n) : ℕ) / 2 ^ 256

/-- One side of the claim from the steps. -/
theorem one_side {n q : ℕ} (h1 : SimHop F c expandA A) (h2 : MainClaim F c expandA A) (h3 : EarlyClaim F c expandA A)
    (h4 : IdealHop F c expandA A) (h5 : Counts F c expandA A n q) :
    mean (simLaw F c expandA A) (fun r => ind r.1.1) ≤ mean (idealLaw F c expandA A) (fun r => ind r.1) +
      mean (simLaw F c expandA A) (fun r => ind (∃ x ∈ r.1.2, FalsePassed F c x)) +
        (2 ^ 8 * n * (q + 2 ^ 12 * n) : ℕ) / 2 ^ 256 := by
  unfold SimHop MainClaim EarlyClaim IdealHop Counts at *
  have a1 : mean (simLaw F c expandA A) (fun r => ind r.1.1) ≤
      mean (simLaw F c expandA A) (fun r => ind (r.1.1 ∧ ¬ ∃ x ∈ r.1.2, FalsePassed F c x)) +
      mean (simLaw F c expandA A) (fun r => ind (∃ x ∈ r.1.2, FalsePassed F c x)) :=
    (mean_ind_mono _ fun r _ h => by by_cases e : ∃ x ∈ r.1.2, FalsePassed F c x; exacts [Or.inr e, Or.inl ⟨h, e⟩]).trans
      (mean_ind_or_le _ _ _)
  have a2 : mean (simTab F c expandA A) (fun r => ind (r.1.1 ∧ ¬ FalseIn F c r.1.2 r.2)) ≤
      mean (simTab F c expandA A) (fun r => ind (r.1.1 ∧ ¬ FalseIn F c r.1.2 r.2 ∧ ¬ Forged r.2)) +
      mean (simTab F c expandA A) (fun r => ind (Forged r.2)) :=
    (mean_ind_mono _ fun r _ h => by by_cases e : Forged r.2; exacts [Or.inr e, Or.inl ⟨h.1, h.2, e⟩]).trans
      (mean_ind_or_le _ _ _)
  rw [h3] at h2
  calc _ ≤ _ := a1
    _ ≤ ((mean (idealLaw F c expandA A) (fun r => ind r.1) + mean (idealTab F c expandA A false) (fun r => ind (HitKey r.2)) +
          mean (simTab F c expandA A) (fun r => ind (Forged r.2))) + mean (simTab F c expandA A) fun r => ind (HitKey r.2)) +
        mean (simLaw F c expandA A) (fun r => ind (∃ x ∈ r.1.2, FalsePassed F c x)) := by
        gcongr; exact h1.trans (by gcongr; exact a2.trans (by gcongr; exact h2.trans h4))
    _ = mean (idealLaw F c expandA A) (fun r => ind r.1) +
        mean (simLaw F c expandA A) (fun r => ind (∃ x ∈ r.1.2, FalsePassed F c x)) +
        (mean (simTab F c expandA A) (fun r => ind (HitKey r.2)) +
          mean (idealTab F c expandA A false) (fun r => ind (HitKey r.2)) +
          mean (simTab F c expandA A) (fun r => ind (Forged r.2))) := by ring
    _ ≤ _ := by gcongr

theorem pr_sim (p : Prog (Call G κ) Call.Reply Prop) :
    (Env.random Call.law).Pr p = (mean (lawWith (ro Call.law) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)

/-- The claim from the steps, for all adversaries. -/
theorem coupling_of
    (h : ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
      (expandA : Rho → Mat) (A : Adversary G κ Yb), 2 ^ 16 < Fintype.card G.E →
      SimHop F c expandA A ∧ MainClaim F c expandA A ∧ EarlyClaim F c expandA A ∧ IdealHop F c expandA A ∧
        ∀ n q, A.Calls (fun x => x matches .inr (.start _)) n → A.Calls Sum.isLeft q → Counts F c expandA A n q) :
    CouplingClaim := by
  intro G κ Yb _ _ F expandA c A n d q hE hn hd hq
  have side : ∀ B : Adversary G κ Yb, B.Calls (fun x => x matches .inr (.start _)) n → B.Calls Sum.isLeft q →
      simPr F c expandA B ≤ idealPr F c expandA B + falsePr F c expandA B + 2 ^ 8 * n * calls n d q / 2 ^ 256 := by
    intro B hn hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := h G κ Yb F c expandA B hE
    have := one_side F c expandA B h1 h2 h3 h4 (h5 n q hn hq)
    have e1 : simPr F c expandA B = (mean (simLaw F c expandA B) (fun r => ind r.1.1)).toReal := by
      rw [simPr, pr_sim, mean_lawWith_map]; rfl
    have e2 : idealPr F c expandA B = (mean (idealLaw F c expandA B) (fun r => ind r.1)).toReal := pr_sim _
    have e3 : falsePr F c expandA B =
        (mean (simLaw F c expandA B) (fun r => ind (∃ x ∈ r.1.2, FalsePassed F c x))).toReal := by
      rw [falsePr, pr_sim, mean_lawWith_map]; rfl
    have t1 := mean_ind_ne_top (idealLaw F c expandA B) fun r => r.1
    have t2 := mean_ind_ne_top (simLaw F c expandA B) fun r => ∃ x ∈ r.1.2, FalsePassed F c x
    have t3 : ((2 ^ 8 * n * (q + 2 ^ 12 * n) : ℕ) / 2 ^ 256 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t1, t2⟩, t3⟩) this
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t1, t2⟩) t3, ENNReal.toReal_add t1 t2, ← e1, ← e2, ← e3] at this
    refine this.trans (add_le_add le_rfl ?_)
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, calls]
    push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    gcongr
    all_goals first | linarith | norm_num
  have s1 := side A hn hq
  let A' : Prog _ (Two Call.Reply Ask.Reply) Prop := A
  let B : Prog _ (Two Call.Reply Ask.Reply) Prop := Not <$> A'
  have s2 := side B hn.map hq.map
  have n1 : simPr F c expandA B = 1 - simPr F c expandA A := by
    rw [simPr, simPr, ← Env.pr_not]; congr 1
    simp only [simRun, serve_map, via_map, Functor.map_map, A', B]
  have n2 : idealPr F c expandA B = 1 - idealPr F c expandA A := by
    rw [idealPr, idealPr, ← Env.pr_not]; congr 1
    simp only [idealGame, serve_map, Functor.map_map, A', B]
  have n3 : falsePr F c expandA B = falsePr F c expandA A := by
    rw [falsePr, falsePr]; congr 1
    simp only [simRun, serve_map, via_map, Functor.map_map, A', B]
  rw [n1, n2, n3] at s2
  have : (0 : ℝ) ≤ 4 * calls n d q ^ 2 / 2 ^ 512 := by positivity
  rw [abs_le]; constructor <;> linarith

end Nunatak.Engine.Keygen.Couple
