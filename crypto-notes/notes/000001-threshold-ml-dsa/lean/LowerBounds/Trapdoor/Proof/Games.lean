import LowerBounds.Trapdoor.Proof.Run
/-! # The games as means

Each game of the statement is written as a nested mean over its draws. Part (ii) then follows point by point. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal
variable {α : Type} {Γ : Scheme} {u : ℕ}

/-- The chance that the stock verifier accepts. -/
def valid (pk : Γ.PK) (m : Bytes) (s : Γ.Sig) : ℝ≥0∞ := distr (Γ.verify pk m s) True
theorem valid_le_one (pk : Γ.PK) (m : Bytes) (s : Γ.Sig) : valid pk m s ≤ 1 := PMF.coe_le_one _ _
/-- A strong forger's win, from its output and the log. -/
def winF (pk : Γ.PK) (r : (Bytes × Γ.Sig) × Log Γ) : ℝ≥0∞ :=
  if (r.1.1, some r.1.2) ∉ r.2 then valid pk r.1.1 r.1.2 else 0
def sufE (B : Γ.Forger (Bytes × Γ.Sig)) : ℝ≥0∞ := ex (distr Γ.keygen) fun k => ex (runs k.2 (B k.1) []) (winF k.1)
theorem winF_le_one (pk : Γ.PK) (r : (Bytes × Γ.Sig) × Log Γ) : winF pk r ≤ 1 := by
  unfold winF; split_ifs; exacts [zero_le_one, valid_le_one ..]
theorem sufE_le_one (B : Γ.Forger (Bytes × Γ.Sig)) : sufE B ≤ 1 :=
  ex_le_one _ fun _ => ex_le_one _ (winF_le_one _)
theorem suf_eq (B : Γ.Forger (Bytes × Γ.Sig)) : Γ.suf Env.closed B = (sufE B).toReal := by
  have : Γ.suf Env.closed B = (distr (Γ.keygen.bind fun k => ((B k.1).serve (Γ.oracle k.2) []).bind fun r =>
      (Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ (r.1.1, some r.1.2) ∉ r.2)) True).toReal := rfl
  rw [this, distr_bind, bind_apply_ex]
  congr 2; funext k
  rw [distr_bind, bind_apply_ex]
  congr 1; funext r
  rw [distr_and]; unfold winF valid; congr

namespace Extractor
variable {S : Merge Γ u} {j : Fin u} (E : Extractor S j)
/-- The extractor's win, from its output and the log. -/
def winE (k : Fin u → Γ.PK × Γ.SK) (r : Γ.Sig × Log Γ) : ℝ≥0∞ :=
  if S.msg j ∉ r.2.map Prod.fst then valid (k j).1 (S.msg j) r.1 else 0
/-- What follows the set-up: the extractor serves a program that gives the attacker's output, and finishes. -/
def rest (p : Prog S.X S.A (Option S.Out)) (st : E.St) : Asks Γ Γ.Sig :=
  (p.serve E.answer st).bind fun o => E.finish o.2 o.1
/-- The set-up's run. -/
def first (k : Fin u → Γ.PK × Γ.SK) : PMF ((S.PP × E.St) × Log Γ) := runs (k j).2 (E.start (pub k) (others k j)) []
def extractE (B : S.Attacker) : ℝ≥0∞ := ex (keys Γ u) fun k => ex (E.first k) fun r =>
  ex (runs (k j).2 (E.rest (B (k, r.1.1)) r.1.2) r.2) (winE (S := S) (j := j) k)
theorem winE_le_one (k : Fin u → Γ.PK × Γ.SK) (r : Γ.Sig × Log Γ) : winE (S := S) (j := j) k r ≤ 1 := by
  unfold winE; split_ifs; exacts [zero_le_one, valid_le_one ..]
theorem extract_eq (B : S.Attacker) : E.extract B = (E.extractE B).toReal := by
  have : E.extract B = (distr (.draw (keys Γ u) fun k => (((E.start (pub k) (others k j)).bind fun a =>
      E.rest (B (k, a.1)) a.2).serve (Γ.oracle (k j).2) []).bind fun r =>
      (Γ.verify (k j).1 (S.msg j) r.1).bind fun v => .ret (v ∧ S.msg j ∉ r.2.map Prod.fst)) True).toReal := rfl
  rw [this, distr_draw, bind_apply_ex]
  congr 2; funext k
  rw [distr_bind, bind_apply_ex]
  change ex (runs _ _ _) _ = _
  rw [runs_bind, ex_bind]
  congr 1; funext a; congr 1; funext r
  rw [distr_and]; unfold winE valid; congr
theorem ex_planted (F : S.View × E.St → ℝ≥0∞) :
    ex E.planted F = ex (keys Γ u) fun k => ex (E.first k) fun r => F ((k, r.1.1), r.1.2) := by
  have : E.planted = distr (.draw (keys Γ u) fun k => ((E.start (pub k) (others k j)).serve (Γ.oracle (k j).2) []).bind
      fun r => .ret ((k, r.1.1), r.1.2)) := rfl
  rw [this, distr_draw, ex_bind]
  congr 1; funext k
  rw [distr_bind, ex_bind]; simp only [distr_ret, ex_pure]; rfl
theorem ex_view (F : S.View → ℝ≥0∞) : ex E.view F = ex (keys Γ u) fun k => ex (E.first k) fun r => F (k, r.1.1) := by
  rw [view, ex_map, ex_planted]

/-- The challenge key may stand at place `j` of the keys. -/
theorem ex_keys (F : (Fin u → Γ.PK × Γ.SK) → ℝ≥0∞) :
    ex (keys Γ u) F = ex (distr Γ.keygen) fun c => ex (keys Γ u) fun k => F (update k j c) := by
  rw [ex_comm]; exact ex_each_again u _ _ j (fun _ _ => rfl) F
theorem pub_update (k : Fin u → Γ.PK × Γ.SK) (c : Γ.PK × Γ.SK) : pub (update k j c) = update (pub k) j c.1 := by
  funext i; by_cases h : i = j
  · subst h; simp [pub]
  · simp [pub, update_of_ne h]
theorem others_update (k : Fin u → Γ.PK × Γ.SK) (c : Γ.PK × Γ.SK) : others (update k j c) j = others k j := by
  funext i h; simp [others, update_of_ne h]
theorem first_update (k : Fin u → Γ.PK × Γ.SK) (c : Γ.PK × Γ.SK) :
    E.first (update k j c) = runs c.2 (E.start (update (pub k) j c.1) (others k j)) [] := by
  rw [first, pub_update, others_update, update_self]
/-- A win of the extractor is a forgery, if the forger's log has no further answer `some s`. -/
theorem winE_le_winF (k : Fin u → Γ.PK × Γ.SK) (s : Γ.Sig) {l l' : Log Γ}
    (h : (S.msg j, some s) ∈ l' → (S.msg j, some s) ∈ l) :
    winE (S := S) (j := j) k (s, l) ≤ winF (k j).1 ((S.msg j, s), l') := by
  unfold winE winF
  by_cases a : S.msg j ∈ l.map Prod.fst
  · simp [a]
  · have : (S.msg j, some s) ∉ l' := fun m => a (List.mem_map.2 ⟨_, h m, rfl⟩)
    simp [a, this]

/-- Beside an attacker that sends nothing, the extractor's win is a forgery. -/
theorem silent_le : E.extractE (fun _ => .ret none) ≤ sufE E.quiet := by
  rw [extractE, ex_keys (j := j), sufE]
  refine ex_mono _ fun c => ?_
  have : E.quiet c.1 = .draw (keys Γ u) fun k => (E.start (update (pub k) j c.1) (others k j)).bind fun a =>
      (E.finish a.2 none).bind fun s => .ret (S.msg j, s) := rfl
  rw [this, runs_draw, ex_bind]
  refine ex_mono _ fun k => ?_
  rw [runs_bind, ex_bind, first_update]
  refine ex_mono _ fun r => ?_
  rw [runs_bind, ex_bind, update_self]
  refine ex_mono _ fun r' => ?_
  rw [runs_ret, ex_pure]
  have := winE_le_winF (S := S) (j := j) (update k j c) r'.1 (l := r'.2) (l' := r'.2) id
  rwa [update_self] at this

/-- Beside the attacker that tests first, the extractor wins only if the test passes or it wins beside silence. -/
theorem tested_le (χ : S.View → PMF Bool) :
    E.extractE (S.tested χ) ≤ E.view.bind χ true + E.extractE fun _ => .ret none := by
  rw [bind_apply_ex, ex_view, extractE, extractE, ← ex_add]
  refine ex_mono _ fun k => ?_
  rw [← ex_add]
  refine ex_mono _ fun r => ?_
  have : E.rest (S.tested χ (k, r.1.1)) r.1.2 = .draw (χ (k, r.1.1)) fun b =>
      E.rest (if b then S.honest (k, r.1.1) else .ret none) r.1.2 := rfl
  rw [this, runs_draw, ex_bind, ex_bool]
  refine add_le_add (mul_le_of_le_one_right' (ex_le_one _ (winE_le_one k))) ?_
  exact mul_le_of_le_one_left' (PMF.coe_le_one _ _)
end Extractor

namespace Merge
variable (S : Merge Γ u)
/-- The real game up to the set-up: the view and the oracle's state. -/
def begun : PMF (S.View × S.oracle.σ) := S.oracle.start.bind fun s => (keys Γ u).bind fun k =>
  (lawWith S.oracle.answer (S.setup (pub k)) s).map fun r => ((k, r.1), r.2)
/-- The chance that the verifier accepts what `p` gives, from a view and a state of the oracle. -/
def acceptFrom (w : S.View) (p : Prog S.X S.A (Option S.Out)) (s : S.oracle.σ) : ℝ≥0∞ :=
  (lawWith S.oracle.answer (p.bind (S.verify w.2 (pub w.1))) s).map Prod.fst True
def acceptE (B : S.Attacker) : ℝ≥0∞ := ex S.begun fun x => S.acceptFrom x.1 (B x.1) x.2
theorem acceptE_le_one (B : S.Attacker) : S.acceptE B ≤ 1 := ex_le_one _ fun _ => PMF.coe_le_one _ _
theorem accept_eq (B : S.Attacker) : S.accept B = (S.acceptE B).toReal := by
  have : S.accept B = ((S.oracle.start.bind fun s => ((keys Γ u).bind fun k => lawWith S.oracle.answer
      ((S.setup (pub k)).bind fun pp => (B (k, pp)).bind (S.verify pp (pub k))) s).map Prod.fst) True).toReal := rfl
  rw [this, acceptE, begun, ex_bind, bind_apply_ex]
  congr 2; funext s
  rw [PMF.map_bind, bind_apply_ex, ex_bind]
  congr 1; funext k
  rw [lawWith_bind, PMF.map_bind, bind_apply_ex, ex_map]; rfl
theorem real_eq : S.real = S.begun.map Prod.fst := by
  have : S.real = S.oracle.start.bind fun s => ((keys Γ u).bind fun k => lawWith S.oracle.answer
      ((S.setup (pub k)).bind fun pp => .ret (k, pp)) s).map Prod.fst := rfl
  rw [this, begun, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_bind, PMF.map_bind]
  congr 1; funext k
  rw [lawWith_bind, PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1; funext r; exact PMF.pure_map _ _
/-- In the real game the attacker that tests first is accepted when the test passes and the honest run is accepted. -/
theorem le_tested (χ : S.View → PMF Bool) : S.real.bind χ true + S.acceptE S.honest ≤ S.acceptE (S.tested χ) + 1 := by
  rw [bind_apply_ex, real_eq, ex_map, acceptE, acceptE, ← ex_add, ← ex_const S.begun 1, ← ex_add]
  refine ex_mono _ fun x => ?_
  have : S.acceptFrom x.1 (S.tested χ x.1) x.2 = ((χ x.1).bind fun b => lawWith S.oracle.answer
      ((if b then S.honest x.1 else .ret none).bind (S.verify x.1.2 (pub x.1.1))) x.2).map Prod.fst True := rfl
  rw [this, PMF.map_bind, bind_apply_ex, ex_bool]
  have h1 := true_add_false (χ x.1)
  have ha : S.acceptFrom x.1 (S.honest x.1) x.2 ≤ 1 := PMF.coe_le_one _ _
  calc χ x.1 true + S.acceptFrom x.1 (S.honest x.1) x.2
      = χ x.1 true + (χ x.1 true + χ x.1 false) * S.acceptFrom x.1 (S.honest x.1) x.2 := by rw [h1, one_mul]
    _ = χ x.1 true * S.acceptFrom x.1 (S.honest x.1) x.2 +
        (χ x.1 true + χ x.1 false * S.acceptFrom x.1 (S.honest x.1) x.2) := by ring
    _ ≤ χ x.1 true * S.acceptFrom x.1 (S.honest x.1) x.2 + (χ x.1 true + χ x.1 false) := by
        gcongr; exact mul_le_of_le_one_right' ha
    _ ≤ _ := by rw [h1]; exact add_le_add le_self_add le_rfl
/-- The keys in the real view are the signers' keys. -/
theorem ex_real_keys (G : (Fin u → Γ.PK × Γ.SK) → ℝ≥0∞) : (ex S.real fun w => G w.1) = ex (keys Γ u) G := by
  rw [real_eq, ex_map, begun, ex_bind]
  simp only [ex_bind, ex_map, ex_const]
end Merge

end LowerBounds.Trapdoor
