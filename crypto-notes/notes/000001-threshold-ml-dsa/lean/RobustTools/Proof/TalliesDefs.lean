import RobustTools.Proof.Entries
import SeedEngine.Proof.CheckRing
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! The hosts between the honest steps of tallies and their simulation, and couplings that hold until a foul. -/
noncomputable section
namespace RobustTools.Proof.Tallies
open Finset Function Classical Common Tallying Entries
open Committing (State Act Hash)
open scoped ENNReal
set_option linter.unusedSectionVars false

section General
variable {Q α β σ τ : Type} {R : Q → Type}
/-- Two hosts give equal answers and keep a relation, until the second one marks a foul. -/
theorem until_foul {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {bad : τ → Prop}
    (stay : ∀ x t, bad t → ∀ r ∈ (h' x t).support, bad r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => bad r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => bad r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun a b e => by subst e; exact ih a hs
    rwa [mul_one, add_zero] at this
  | ask x k ih =>
    have := (step x s t hs).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
      (Rel₂ := fun r r' => bad r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) fun r r' e => e.elim
        (fun b => .of_forall _ fun y hy _ => .inl (lawWith_inv stay _ b y hy)) fun e => by rw [← e.1]; exact ih r.1 e.2
    rwa [mul_one, add_zero] at this

/-- Both distributions are images of one distribution, and the images are related. -/
def Joint (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∃ (γ : Type) (μ : PMF γ) (f : γ → α) (g : γ → β), p = μ.map f ∧ p' = μ.map g ∧ ∀ z, Rel (f z) (g z)
theorem Joint.left {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (h : Joint Rel p p') : Coupled Rel 1 0 p p' := by
  obtain ⟨γ, μ, f, g, rfl, rfl, h⟩ := h
  exact .map ((Coupled.refl μ).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
theorem Joint.right {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (h : Joint Rel p p') : Coupled (fun b a => Rel a b) 1 0 p' p := by
  obtain ⟨γ, μ, f, g, rfl, rfl, h⟩ := h
  exact .map ((Coupled.refl μ).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
end General

variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f}
/-- The table of the oracle, and the oracle as a host. -/
abbrev Tb (G : Tallying H f) := Tab fun _ : G.commits.Hash => G.Dg
abbrev hash (G : Tallying H f) := ro (V := fun _ : G.commits.Hash => G.Dg) fun _ => unif G.Dg

/-! ## The steps as a caller of entries -/

/-- Code over the hash, run on the table. -/
def run {A : Type} (p : G.commits.Code (A × G.commits.State)) (T : Tb G) : Prog G.Ask Ask.Ans (A × G.commits.State × Tb G) :=
  sample ((lawWith (hash G) p T).map fun r => (r.1.1, r.1.2, r.2))
/-- The steps that are not strict, with calls for entries and blinds. -/
def outer : (x : G.commits.Act G.Own) → G.commits.State × Tb G → Prog G.Ask Ask.Ans (x.Ans G.Blinds × G.commits.State × Tb G)
  | .hash z, (s, T) => run ((·, s) <$> call z) T
  | .commit κ j a d, (s, T) => if s.Open κ j a then do
      let m ← call (R := Ask.Ans) (.enter κ j a d)
      run (State.commitTo { s with tight := update s.tight κ True } κ j a m) T
    else pure (none, s, T)
  | .root κ j ρ, (s, T) => pure ((s.reveal κ j ρ).1, (s.reveal κ j ρ).2, T)
  | .list κ j E, (s, T) => run (s.test κ False j E) T
  | .free b, (s, T) => (fun y => (y, { s with freed := update s.freed b True }, T)) <$> call (R := Ask.Ans) (.open b)
  | .give κ j, (s, T) => pure ((s.give κ j).1, (s.give κ j).2, T)

theorem outer_eq {τ : Type} (src : (x : G.Ask) → τ → PMF (x.Ans × τ)) (x : G.commits.Act G.Own) (u : (G.commits.State × τ) × Tb G) :
    (under (hash G) (steps src (fun _ _ _ _ _ => True) False) x u).map (fun r => (r.1, (r.2.1.1, r.2.2), r.2.1.2)) =
      under src outer x ((u.1.1, u.2), u.1.2) := by
  obtain ⟨⟨s, L⟩, T⟩ := u
  refine ext_mean fun g => ?_
  cases x <;> simp only [under, steps, outer, run, mean_map]
  case commit =>
    split_ifs
    · simp only [lawWith_call, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_sample, mean_map]
    · simp only [mean_lawWith_pure]
  all_goals simp only [mean_lawWith_map, mean_lawWith_pure, mean_lawWith_sample, lawWith_call, mean_map]

theorem mean_outer {τ α : Type} (src : (x : G.Ask) → τ → PMF (x.Ans × τ)) (A : G.Caller α) (s : G.commits.State) (L : τ) (T : Tb G)
    (φ : α → τ → ℝ≥0∞) : mean (lawWith src (A.serve outer (s, T)) L) (fun r => φ r.1.1 r.2) =
      mean (lawWith (under (hash G) (steps src (fun _ _ _ _ _ => True) False)) A ((s, L), T)) fun r => φ r.1 r.2.1.2 := by
  rw [mean_lawWith_serve, ← lawWith_abs (fun u : (G.commits.State × τ) × Tb G => ((u.1.1, u.2), u.1.2)) (outer_eq src) A ((s, L), T),
    mean_map]

/-! ## The simulation as a caller of the steps on drawn entries -/

/-- The log without its entries. -/
def blank (L : G.Log) : G.Log := { L with made := fun κ l => (L.made κ l).map fun y => (y.1, y.2.1, 0) }
/-- An opening, from the honest sums. -/
def opens (L : G.Log) (b : G.Blind) (sums : G.Key → Option G.Entry) : PMF (G.Blinds × G.Log) :=
  match L.shown b with
  | some β => .pure (β, L)
  | none => (given (unif G.Blinds) fun β => ∀ κ c, L.Done κ b c →
      ∑ i, β c i * L.total κ (·.1.e c i) = (sums κ).getD 0 c - L.total κ (·.1.t c)).map fun β =>
      (β, { L with shown := update L.shown b (some β) })
abbrev Below (G : Tallying H f) := Prog (G.commits.Act G.commits.Goal) (Act.Ans (G.Key → Option G.Entry))
def ask (x : G.commits.Act G.commits.Goal) : Below G (x.Ans (G.Key → Option G.Entry)) := call x
def wrap : (x : G.commits.Act G.Own) → G.Log → Below G (x.Ans G.Blinds × G.Log)
  | .hash z, L => (·, L) <$> ask (.hash z)
  | .commit κ j a d, L => if j ∈ a.P \ G.corrupt ∧ L.made κ j = none ∧ a.rings.Nonempty then
      (·, note L κ j a d 0) <$> ask (.commit κ j a (L.goal κ a d)) else pure (none, L)
  | .root κ j ρ, L => (·, L) <$> ask (.root κ j ρ)
  | .list κ j E, L => (·, L) <$> ask (.list κ j E)
  | .free b, L => do sample (opens L b (← ask (.free b)))
  | .give κ j, L => (·, L) <$> ask (.give κ j)

theorem wrap_bound {α : Type} {A : G.Caller α} {n : Committing.Counts} (h : n.Bound A) (L : G.Log) : n.Bound (A.serve wrap L) := by
  have one (o : G.commits.Act G.Own → Bool) (o' : G.commits.Act G.commits.Goal → Bool) (m : ℕ) (c : A.Calls o m)
      (e₁ : ∀ z, o' (.hash z) = o (.hash z)) (e₂ : ∀ κ j a d y, o' (.commit κ j a y) = o (.commit κ j a d))
      (e₃ : ∀ κ j ρ, o' (.root κ j ρ) = o (.root κ j ρ)) (e₄ : ∀ κ j E, o' (.list κ j E) = o (.list κ j E))
      (e₅ : ∀ b, o' (.free b) = o (.free b)) (e₆ : ∀ κ j, o' (.give κ j) = o (.give κ j)) : (A.serve wrap L).Calls o' m := by
    have := Prog.Calls.serve (h := wrap) (o' := o') (k := 1) (fun x s => ?_) c L
    · simpa using this
    cases x <;> simp only [wrap, one_mul]
    case commit κ j a d =>
      split_ifs
      · exact ⟨by rw [e₂ κ j a d], fun _ => trivial⟩
      · trivial
    case hash => exact ⟨by rw [e₁], fun _ => trivial⟩
    case root => exact ⟨by rw [e₃], fun _ => trivial⟩
    case list => exact ⟨by rw [e₄], fun _ => trivial⟩
    case free => exact ⟨by rw [e₅], fun _ _ => trivial⟩
    case give => exact ⟨by rw [e₆], fun _ => trivial⟩
  refine ⟨one _ _ _ h.1 ?_ ?_ ?_ ?_ ?_ ?_, one _ _ _ h.2.1 ?_ ?_ ?_ ?_ ?_ ?_, one _ _ _ h.2.2.1 ?_ ?_ ?_ ?_ ?_ ?_,
    one _ _ _ h.2.2.2.1 ?_ ?_ ?_ ?_ ?_ ?_, one _ _ _ h.2.2.2.2 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intros <;>
    first | rfl | (rename_i z; cases z <;> rfl)

/-! ## What the blank log keeps -/
variable {L : G.Log} {κ : G.Key} {j : H} {a : G.Frame} {d : G.Own}
theorem blank_none {l} : (blank L).made κ l = none ↔ L.made κ l = none := by simp [blank]
theorem blank_total {A : Type} [AddCommMonoid A] (φ : G.Own → A) : (blank L).total κ (fun y => φ y.1) = L.total κ fun y => φ y.1 :=
  sum_congr rfl fun l _ => by simp only [blank]; cases L.made κ l <;> rfl
theorem blank_others {P} : (blank L).Others κ P j ↔ L.Others κ P j := by simp only [Log.Others, ne_eq, blank_none]
theorem blank_frame {p : H → G.Frame → Prop} : (∃ l y, (blank L).made κ l = some y ∧ p l y.1) ↔ ∃ l y, L.made κ l = some y ∧ p l y.1 := by
  refine exists_congr fun l => ?_
  simp only [blank]
  cases L.made κ l <;> simp
theorem blank_done {b c} : (blank L).Done κ b c ↔ L.Done κ b c := by
  simp only [Log.Done, blank_others]
  exact blank_frame (p := fun l a => a.blind = b ∧ c ∈ a.rings ∧ L.Others κ a.P l)
theorem blank_goal : (blank L).goal κ a d = L.goal κ a d := by
  funext c
  simp only [Log.goal, blank_total (fun y => y.t c), blank_total (fun y => y.e c)]
  rfl
theorem blank_fouls : (blank L).Fouls κ j a ↔ L.Fouls κ j a := by
  simp only [Log.Fouls, ne_eq, blank_none, blank_others, blank_done, blank_frame (p := fun _ a' => ¬ a' = a)]
  rfl
theorem blank_note (m : G.Entry) : blank (note L κ j a d m) = note (blank L) κ j a d 0 := by
  simp only [blank, note]
  congr 1
  · funext κ' l
    by_cases e : κ' = κ
    · subst e
      by_cases e' : l = j
      · subst e'; simp
      · simp [e']
    · simp [e]
  · exact congrArg _ (propext blank_fouls.symm)

/-- Each subgroup of a goal is zero or large. -/
theorem goal_ok (ok : G.Ok) : Committing.Goal.Ok (S := G.commits) (L.goal κ a d) := fun c t I e => by
  rcases (L.shown a.blind).eq_none_or_eq_some with sh | ⟨β, sh⟩
  · rw [goal_none sh] at e
    split_ifs at e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine or_iff_not_imp_left.2 fun ne => (ok.2.1 c).trans (SeedEngine.Proof.idealSize _ (Ideal.span (Set.range (tested L κ d c))) ?_)
    exact fun z => ne (by rw [spanned, z]; rfl)
  · rw [goal_some sh] at e
    exact .inl (Prod.mk.inj (Option.some.inj e)).2.symm

end RobustTools.Proof.Tallies
