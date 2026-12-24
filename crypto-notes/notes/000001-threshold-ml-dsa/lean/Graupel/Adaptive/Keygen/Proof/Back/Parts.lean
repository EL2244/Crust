import Graupel.Adaptive.Keygen.Proof.Back.Upper
import Graupel.Adaptive.Keygen.Proof.Splits
import Graupel.Keygen.Whole.Proof.Laws.All
import Common.Ladder.Proof.Merge
/-! # The way back: the split by the party that never falls, on exact draws -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Part
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Draw Point honest lead)
open Graupel.Keygen.Whole.Mirror (with_left)
open Plays
open _root_.Graupel.Adaptive.Keygen.One (signing_corrupt fallen_corrupt)
open scoped ENNReal
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## The layer with its flag -/
variable (T N h loads D F) in
def flagged (z : Call T N F ⊕ Names) (k : Prop × Bool × Desk D) :
    Solo.Caller T N F (Tamper.Named (Call.Ans T N D F) Names z × Prop × Bool × Desk D) :=
  (fun r => (r.1, k.1 ∨ z = .inl (.fall h) ∧ #k.2.2.fallen + 1 < T, r.2)) <$> guessing T N h F loads D z k.2
variable (T N h loads D F c) in
def marked (x : Call T N F ⊕ Names) (u : (Prop × Bool × Desk D) × Bool × Plays.Lone T N F) :
    Code (Tamper.Named (Call.Ans T N D F) Names x × (Prop × Bool × Desk D) × Bool × Plays.Lone T N F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (flagged T N h loads D F x u.1).serve ((solo T N h F c).ideal N (others N h)) u.2
theorem marked_eq (x u) : marked T N h loads D F c x u = (fun r => (r.1, (u.1.1 ∨ x = .inl (.fall h) ∧ #u.1.2.2.fallen + 1 < T, r.2.1), r.2.2)) <$>
    Plays.both T N h loads D F c x (u.1.2, u.2) := by
  rw [marked, flagged, Plays.both]
  erw [serve_map]
  refine (Functor.map_map ..).trans (Eq.symm ((Functor.map_map ..).trans ?_))
  rfl
variable (h) in
def Clean (u : (Bool × Real T N D F) × Answers) (u' : ((Prop × Bool × Desk D) × Bool × Plays.Lone T N F) × Answers) : Prop :=
  ¬ u'.1.1.1 ∧ Linked h u ((u'.1.1.2, u'.1.2), u'.2)
/-- A fall of h that sets the flag is served in Game. -/
theorem served (lt : h.val < N) (u : (Bool × Real T N D F) × Answers) (safe : h ∉ fallen T N F u.1.2.2.2.1)
    (few : #(fallen T N F u.1.2.2.2.1) + 1 < T) :
    ∀ r ∈ (under (ro dist) (ideally T N loads D F c) (.inl (.fall h)) u).support, h ∈ fallen T N F r.2.1.2.2.2.1 := by
  obtain ⟨⟨n, ω, s, g, l⟩, t⟩ := u
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  change z ∈ (lawWith _ (ite _ _ (_ <$> signing T N F (.corrupt h) (g, l))) t).support at hz
  erw [if_neg (not_le.2 lt)] at hz
  rw [signing_corrupt, if_pos ⟨few, safe⟩] at hz
  obtain rfl := mem_lawWith_pure.1 hz
  exact (fallen_corrupt g h).symm ▸ mem_insert_self ..
theorem clean_step (fit : Plays.Fit T N h) (x : Call T N F ⊕ Names) (u u') (e : Clean h u u') :
    Coupled (fun r r' => h ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Clean h r.2 r'.2) 1 0
      (under (ro dist) (ideally T N loads D F c) x u) (under (ro dist) (marked T N h loads D F c) x u') := by
  have base := with_left (linked_step (loads := loads) (c := c) fit (keeps_all fit) x u _ e.2) (I := fun r => x = .inl (.fall h) ∧ #u'.1.1.2.2.fallen + 1 < T →
    h ∈ fallen T N F r.2.1.2.2.2.1) fun r hr a => by
      obtain ⟨rfl, a⟩ := a
      exact served (fit.2.2.trans_le fit.1) u e.2.2.2.2.1.safe (e.2.2.2.2.1.fallen ▸ a) r hr
  intro G G' h1 le
  refine (base G (fun r => G' (r.1, ((u'.1.1.1 ∨ x = .inl (.fall h) ∧ #u'.1.1.2.2.fallen + 1 < T, r.2.1.1), r.2.1.2), r.2.2)) h1
    fun r r' m => le _ _ ?_).trans_eq ?_
  · by_cases a : x = .inl (.fall h) ∧ #u'.1.1.2.2.fallen + 1 < T
    · exact .inl (m.1 a)
    · exact m.2.imp_right fun b => ⟨b.1, fun f => f.elim e.1 a, b.2⟩
  · simp only [under, marked_eq, lawWith_map, mean_map]

/-! ## One cell -/
variable (A : Adversary T N loads D F c)
variable (h) in
/-- The chance of the layer from its first state k and the first state b of the game. -/
def onward (k : Desk D) (b : Plays.Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (ro dist) (marked T N h loads D F c)) (A ()) (((False, false, k), false, b), fun _ => none)) fun r =>
    mean (lawWith (ro dist) ((solo T N h F c).last (if r.2.1.1.1 then { r.1 with sig := ⟨[], 0, fun _ => false⟩ }
      else kept N h r.2.1.1.2.2.fallen r.1) r.2.1.2.2 : Code Prop) r.2.2) fun r => ind r.1
theorem cell_from (fit : Plays.Fit T N h) {a k b} (tied : Tied T N h D F a k b) (waits : ∀ j, a.2.1.round j = 21) :
    cell h A a ≤ onward h A k b := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : (Bool × Real T N D F) × Answers => h ∈ fallen T N F u.1.2.2.2.1)
    (Rel := Clean h) (fun x u lost r hr => (ideally_moves x u r hr).1 lost) (clean_step (loads := loads) (c := c) fit) (A ())
    (s := ((false, a), fun _ => none)) (t := (((False, false, k), false, b), fun _ => none)) ⟨id, rfl, rfl, rfl, tied, fun _ => waits⟩
  unfold onward
  refine (run _ _ (fun _ => part_le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨n, a⟩, t⟩ ⟨f', ⟨⟨p, n₁, k⟩, n₂, b⟩, t'⟩ (e | ⟨e, no, e', -, -, tied, -⟩)
  · exact (mul_eq_zero_of_left (ind_neg fun m => (mem_honest.1 (m.2 ▸ (lead_mem fit.1 fit.2.1 m.1).1)).2 e) _).le.trans zero_le
  · dsimp only at e e' tied no ⊢
    subst e e'
    rw [if_neg no]
    exact cell_le fit (.inr tied) f t
variable (h) in
def seated (y : Party → Draw × D.Ω) (x : Party → Party → Point) : Desk D :=
  ⟨fun j => (y j).2, .start (update (fun j => (y j).1) h ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h 0) 0, ∅⟩
theorem chance_eq : .ofReal ((solo T N h F c).chance N (others N h) (guess T N loads D F c h A)) =
    mean (fitted D) fun y => mean (unif _) fun x => mean (Lone.law T N F) (onward h A (seated h y x)) := by
  rw [Keygen.Whole.Host.chance, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_solo ..).trans (Eq.trans (congrArg _ (funext fun b => ?_))
    ((mean_comm ..).trans (congrArg _ (funext fun y => mean_comm ..)))))
  refine (mean_lawWith_seq ..).trans ((mean_bind ..).trans (congrArg _ (funext fun y => (mean_bind ..).trans (congrArg _ (funext fun x => ?_)))))
  have e := serve_serve_pair (flagged T N h loads D F) ((solo T N h F c).ideal N (others N h)) (A ()) (False, false, seated h y x) (false, b)
  refine (congrArg (fun p => mean (lawWith (ro dist) p _) _) ((serve_map ..).trans (congrArg _ e))).trans ?_
  exact (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))

/-! ## Exact draws -/
omit A in
theorem fitted_le : RatioLe (.ofReal (Real.exp (2 ^ (-70 : ℝ)))) ((indep fun _ : Party => D.law).map fun ω j => (D.read (ω j), ω j)) (fitted D) := by
  have one : RatioLe (.ofReal (Real.exp (2 ^ (-78 : ℝ)))) (D.law.map fun ω => (D.read ω, ω))
      (exact.bind fun f => (given D.law (D.read · = f)).map (f, ·)) := by
    have e : (D.law.map fun ω => (D.read ω, ω)) = Draw.law.bind fun f => (given D.law (D.read · = f)).map (f, ·) := by
      rw [← D.fits]
      conv_lhs => rw [← Ladder.map_bind_given D.law D.read, PMF.map_bind]
      refine PMF.ext fun z => ?_
      rw [← mean_ind_eq, ← mean_ind_eq, mean_bind, mean_bind]
      refine mean_congr _ fun f hf => ?_
      rw [mean_map, mean_map]
      exact mean_congr _ fun ω m => by rw [Ladder.given_spec D.law D.read hf m]
    rw [e]
    exact RatioLe.bind_left (p' := Draw.exact) Keygen.Whole.chains.1 _
  rw [← Keygen.Whole.Tie.indep_map (fun _ : Party => D.law) fun _ ω => (D.read ω, ω), fitted, indep, indep]
  refine ((ratioLe_each_pow _ fun _ => one).map _).mono ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [show (-70 : ℝ) = 8 + -78 by norm_num, Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem cell_bound (fit : Plays.Fit T N h) : mean (Real.law T N D F) (cell h A) ≤
    .ofReal (Real.exp (2 ^ (-70 : ℝ))) * .ofReal ((solo T N h F c).chance N (others N h) (guess T N loads D F c h A)) := by
  rw [chance_eq]
  refine le_trans ?_ (fitted_le.mean_le _)
  refine (tied_start (h := h) _ (fun u => onward h A u.1 u.2) (fun _ => mean_le_one _ fun _ => part_le_one ..) fun a u e =>
    cell_from A fit e.1 e.2).trans_eq ?_
  rw [one_mul, add_zero, Desk.law]
  simp only [mean_bind', mean_pure', mean_bind, mean_map]
  rfl
end Graupel.Adaptive.Keygen.Back.Part
namespace Graupel.Adaptive.Keygen.Back
open Finset Common
theorem parts : Parts := fun T N loads D E F c A pos room most => by
  have nonneg (h : Party) : 0 ≤ (solo T N h F c).chance N (others N h) (guess T N loads D F c h A) := Env.pr_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun h _ => nonneg h)), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_sum_of_nonneg fun h _ => nonneg h, mul_sum]
  exact (Plays.forge_le A room most pos).trans (sum_le_sum fun h hh => Part.cell_bound A ⟨room, most, (mem_filter.1 hh).2⟩)
end Graupel.Adaptive.Keygen.Back
