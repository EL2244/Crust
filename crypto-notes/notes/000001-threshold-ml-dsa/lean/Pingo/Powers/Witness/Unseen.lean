import Pingo.Powers.Witness.Ideal
/-! # What `Hides` gives, and a leak that it sees -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
variable {G : Setting}

/-- The reply to Verdict and the reads of points and pieces. -/
def opening : G.Call → Bool
  | .verdict .. | .result .. | .pieces .. | .plain .. => true
  | _ => false

/-- The state with other hidden pieces. -/
def swap (σ : G.Secrets) (t : Both G) : Both G := (t.1, { t.2.1 with hid := σ }, t.2.2)

theorem host_swap (σ : G.Secrets) (c : G.Call) (hc : opening c = false) (t : Both G) :
    (host c t).map (fun r => (r.1, swap σ r.2)) = host c (swap σ t) := by
  obtain ⟨s, φ, T⟩ := t
  change _ = host c (s, ⟨σ, φ.known, φ.runs, φ.pools⟩, T)
  cases c with
  | hash z => simp only [host, PMF.map_comp]; rfl
  | fix k => exact PMF.pure_map _ _
  | draw i =>
    simp only [host]
    by_cases h : i ∉ G.corrupt ∧ φ.known.isSome = true
    · rw [if_pos h, if_pos h, PMF.map_comp]; rfl
    · rw [if_neg h, if_neg h]; exact PMF.pure_map _ _
  | start i ν x =>
    simp only [host]
    by_cases h : φ.runs i ν = .drawn
    · rw [if_pos h, if_pos h]
      cases opens i ν x with
      | none => exact PMF.pure_map _ _
      | some y => simp only [PMF.map_bind, PMF.map_comp]; rfl
    · rw [if_neg h, if_neg h]; exact PMF.pure_map _ _
  | reply i ν e =>
    simp only [host]
    cases s.runs i ν with
    | live L j v =>
      simp only
      by_cases h : v.len < 31
      · rw [if_pos h, if_pos h, PMF.map_bind]; congr 1; funext r
        cases r.1 with
        | none => exact PMF.pure_map _ _
        | some v' => simp only [PMF.map_comp]; rfl
      · rw [if_neg h, if_neg h]; exact PMF.pure_map _ _
    | _ => exact PMF.pure_map _ _
  | _ => simp [opening] at hc

theorem law_swap (σ : G.Secrets) {α : Type} (A : Prog G.Call (Call.Ans G) α) (hA : A.Calls opening 0) (t : Both G) :
    (lawWith host A t).map (fun r => (r.1, swap σ r.2)) = lawWith host A (swap σ t) := by
  induction A using Prog.induction_do generalizing t with
  | hp a => exact PMF.pure_map _ _
  | hs β l k ih =>
    rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]; congr 1; funext b; exact ih b (hA b) t
  | hc x k ih =>
    have hx : opening x = false := by
      have := hA.1
      cases h : opening x
      · rfl
      · rw [h] at this; simp at this
    rw [lawWith_call_seq, lawWith_call_seq, PMF.map_bind, ← host_swap σ x hx, PMF.bind_map]
    congr 1; funext r
    have := hA.2 r.1
    rw [Nat.zero_sub] at this
    exact ih r.1 this r.2

theorem free_of (σ : G.Secrets) {α : Type} (A : Prog G.Call (Call.Ans G) α) (hA : A.Calls opening 0) (own : G.Table) (g : α → ℝ≥0∞) :
    mean (lawWith host A (Both.first own σ)) (fun r => g r.1) = mean (lawWith host A (Both.first own 0)) fun r => g r.1 := by
  rw [show Both.first own σ = swap σ (Both.first own 0) from rfl, ← law_swap σ A hA, mean_map]

theorem piece_le (pr : G.Printed) (ℓ : G.Label) (B : G.Group) (x : G.F) :
    mean G.streams (fun t => ind (t ℓ B = x)) ≤ 1 / 2 ^ 254 := by
  rw [streams, mean_map, ← mean_map _ (fun w : G.Label → G.Group → G.Word => w ℓ) fun u => ind (G.red (u B) = x),
    Engine.Proof.unif_coord, ← mean_map _ (fun u : G.Group → G.Word => u B) fun w => ind (G.red w = x), Engine.Proof.unif_coord]
  exact mass_le pr x

/-- **The ideal world is apart from the hidden pieces,** for an environment that makes none of these calls. -/
theorem apart {α : Type} (A : Prog G.Call (Call.Ans G) α) (hA : A.Calls opening 0) :
    beside G.ideal (·.2.1.hid) A = (G.ideal.law A).bind fun a => G.streams.map fun t => (a, t.secrets) := by
  refine ext_mean fun g => ?_
  rw [mean_bind, ← beside_fst G.ideal (·.2.1.hid) A, mean_map, ideal_beside, ideal_beside]
  refine mean_congr _ fun own _ => ?_
  refine (mean_congr G.streams fun t _ => free_of t.secrets A hA own fun a => g (a, t.secrets)).trans ((mean_comm _ _ _).trans ?_)
  refine Eq.trans ?_ ((mean_congr G.streams fun t _ => free_of t.secrets A hA own fun a =>
    mean (G.streams.map fun t => (a, t.secrets)) g).trans (mean_const _ _)).symm
  exact mean_congr _ fun r _ => (mean_map G.streams (fun t => (r.1, t.secrets)) g).symm

/-- **No guess of a piece.** In the real world such an environment sees all messages on any replies, those of Verdict included. It names
a pool, a secret and a group, and it guesses the hidden piece with chance at most `2⁻²⁵⁴` plus the bound. -/
theorem unseen (ok : G.Ok) (pr : G.Printed) (A : Prog G.Call (Call.Ans G) (G.Dg × G.Place × G.Group × G.F)) (Q N : ℕ)
    (hQ : A.Calls Call.hashes Q) (hN : A.Calls Call.draws N) (hA : A.Calls opening 0) :
    mean (beside G.real (·.1.hid.secrets) A) (fun r => ind (r.2 (r.1.1, r.1.2.1) r.1.2.2.1 = r.1.2.2.2)) ≤
      1 / 2 ^ 254 + .ofReal (bound Q N) := by
  have c := (Coupled.of_statDist (Powers.hides G ok pr _ A Q N hQ hN)).mean_le'
    (F := fun r => ind (r.2 (r.1.1, r.1.2.1) r.1.2.2.1 = r.1.2.2.2)) fun _ => ind_le_one _
  rw [one_mul] at c
  refine c.trans (add_le_add_left ?_ _)
  rw [apart A hA, mean_bind]
  exact mean_le _ fun a _ => (mean_map _ _ _).le.trans (piece_le pr (.secret a.1 a.2.1) a.2.2.1 a.2.2.2)

/-- The real world, where the read of pieces answers with no pass. -/
def leakReal (G : Setting) : Env G.Call (Call.Ans G) := ⟨G.real.σ, G.real.start, fun c s => match c with
  | .pieces B pid => .pure (some fun p => s.1.hid (.secret pid p) B, s)
  | c => G.real.answer c s⟩

/-- The ideal world, where the simulator answers that read from streams of its own. -/
def leakIdeal (G : Setting) : Env G.Call (Call.Ans G) := ⟨G.ideal.σ, G.ideal.start, fun c s => match c with
  | .pieces B pid => .pure (some fun p => s.1.own (.secret pid p) B, s)
  | c => G.ideal.answer c s⟩

theorem real_side (B : G.Group) (pid : G.Dg) (g : Option (G.Place → G.F) × G.Secrets → ℝ≥0∞) :
    mean (beside (leakReal G) (·.1.hid.secrets) (call (Call.pieces B pid))) g =
      mean G.streams fun t => g (some fun p => t (.secret pid p) B, t.secrets) := by
  rw [beside]
  refine (mean_bind _ _ _).trans ((mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans
    ((mean_pure _ _).trans ((mean_map _ _ _).trans ?_))))
  exact (congrArg (mean · _) (lawWith_call _ _ _)).trans (mean_pure _ _)

theorem ideal_side (B : G.Group) (pid : G.Dg) (g : Option (G.Place → G.F) × G.Secrets → ℝ≥0∞) :
    mean (beside (leakIdeal G) (·.2.1.hid) (call (Call.pieces B pid))) g =
      mean G.streams fun own => mean G.streams fun t => g (some fun p => own (.secret pid p) B, t.secrets) := by
  rw [beside]
  refine (mean_bind _ _ _).trans ((mean_bind _ _ _).trans (mean_congr _ fun own _ => (mean_map _ _ _).trans
    ((mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ((mean_map _ _ _).trans ?_))))))
  exact (congrArg (mean · _) (lawWith_call _ _ _)).trans (mean_pure _ _)

/-- **A leak.** Results alone do not see it, and the pair that `Hides` compares does. -/
theorem sees (pr : G.Printed) (B : G.Group) (pid : G.Dg) :
    (leakReal G).law (call (Call.pieces B pid)) = (leakIdeal G).law (call (Call.pieces B pid)) ∧
    mean (beside (leakReal G) (·.1.hid.secrets) (call (Call.pieces B pid)))
      (fun r => ind (r.1.map (· none) = some (r.2 (pid, none) B))) = 1 ∧
    mean (beside (leakIdeal G) (·.2.1.hid) (call (Call.pieces B pid)))
      (fun r => ind (r.1.map (· none) = some (r.2 (pid, none) B))) ≤ 1 / 2 ^ 254 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← beside_fst (leakReal G) (·.1.hid.secrets), ← beside_fst (leakIdeal G) (·.2.1.hid)]
    refine ext_mean fun g => ?_
    rw [mean_map, mean_map]
    refine (real_side B pid fun a => g a.1).trans (Eq.trans ?_ (ideal_side B pid fun a => g a.1).symm)
    simp only [mean_const]
  · exact (real_side B pid _).trans ((mean_congr _ fun t _ => ind_pos rfl).trans (mean_const _ _))
  · refine (ideal_side B pid _).le.trans (mean_le _ fun own _ => le_trans (mean_ind_mono _ fun t _ e => ?_)
      (piece_le pr (.secret pid none) B (own (.secret pid none) B)))
    exact (Option.some.inj e).symm

end Pingo.Powers.Witness
