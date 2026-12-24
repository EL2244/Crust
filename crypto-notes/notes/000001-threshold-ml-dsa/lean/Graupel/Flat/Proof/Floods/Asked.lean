import Common.Hops.Proof.On
import Graupel.Flat.Proof.Floods.Ask
/-! # Flat Graupel: the game on sums runs over the real smudging box -/
noncomputable section
namespace Graupel.Flat.Asks
open Classical Finset Function Common
open Graupel.Flat.Sums (Tries Ready Reads steerAt filled skipped)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (forgesOf)
open Graupel.Proof.Up (still fixed_still val_yields)
open Graupel.Proof.Up.Sums (val_draws)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T : ℕ) (C : Finset Party) (g : (z : Top) → z.Ans)

/-! ## The dealer's keys -/
theorem lazy_const {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (b : β) (U) :
    lazy ν (p >>= fun _ => pure b) U = .pure b := (lazy_map (fun _ => b) p U).trans (PMF.map_const ..)
/-- The dealer's keys have the distribution of the base's dealer. -/
theorem dealt_law : (lazy Top.dist (dealing F T call) fun _ => none).map (·.κ) = keyGenDist := by
  rw [← lazy_map]
  unfold keyGenDist Graupel.keyGen dealing keyGen
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, bind_map_left, LawfulApplicative.map_pure]
  rw [lazy_sample, lazy_sample]
  refine congrArg _ (funext fun ρ => ?_)
  rw [lazy_sample, lazy_sample]
  refine congrArg _ (funext fun seed => ?_)
  refine (lazy_three Top.dist (x := .inr (.expandA ρ)) (y := .inr (.halvesSk seed)) (z := .inr (.halvesOk seed)) _
    nofun nofun nofun).trans (Eq.trans ?_ (lazy_three Graupel.Oracle.dist (x := .expandA ρ) (y := .halvesSk seed)
      (z := .halvesOk seed) _ nofun nofun nofun).symm)
  simp only [lazy_sample, lazy_pure, ← LawfulMonad.bind_assoc, lazy_const]
  rfl

/-! ## The game on sums at a fixed table -/
def lone : (z : Empty ⊕ Top) → Two Nothing Top.Ans z | .inl e => e.elim | .inr z => g z
theorem fixed_raise {β : Type} (p : Prog (Empty ⊕ Top) (Two Nothing Top.Ans) β) : fixed g (Hop.raise p) = fixed (lone g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
def right (z : Top) : Prog (Empty ⊕ Top) (Two Nothing Top.Ans) z.Ans := call (Sum.inr z)
theorem reads_right : Reads g (still (lone g)) right := fun _ _ => PMF.pure_bind ..
variable (E) in
def fresh (d : Dealt) := added (R := Two Nothing Top.Ans) E C d fun c => sample c.2.dist
variable (E) in
def adding (d : Dealt) := summing E C d right (fresh E C d)
theorem sums_host (x d t G) : avg (((sums F T C).fix g).host x (d, t)) G =
    Hop.val (still (lone g)) (fun r _ => G (r.1, d, r.2)) ((adding E C d).serve E caps T C d.table x t) () :=
  (congrArg (avg · _) (fixed_raise ..)).trans ((fixed_still ..).trans (val_map ..))
theorem sums_first (G) : avg ((sums F T C).fix g).first G =
    avg (fixed g (dealing F T call)) fun d => G ((d.table, d.z), d, Tries.start) :=
  (congrArg (avg · _) (fixed_raise ..)).trans ((fixed_still ..).trans ((val_map ..).trans ((reads_right g).dealing ..)))
theorem sums_fin (a d t) : ((sums F T C).fix g).fin a (d, t) =
    PMF.pure (forgesOf (shakeAt g) d.table.pk a (freedOf d.κ t.closed)) true :=
  (congrArg (fun p : PMF Bool => p true) (fixed_raise ..)).trans ((Hyb.avg_ind _).symm.trans ((fixed_still ..).trans
    ((val_yields ((Sums.yields_forges ((reads_right g).yields _ _) _ _ _).map _)).trans (by
      simp only [decide_true, Bool.and_true]; exact (avg_pure _ Hop.indB).symm.trans (Hyb.avg_ind _)))))
theorem val_fresh {d x b m k v r} (fin) : Hop.val (still (lone g)) fin (fresh E C d x b m k v r) () =
    avg (answer E C Flood.real d x b m v r) (fin · ()) :=
  (val_map ..).trans ((val_draws ..).trans ((real_law (fin · ())).symm.trans (Hyb.avg_map _ _ (fin · ())).symm))
variable {T C}
theorem sums_le (fit : Fitted) (few : #C < T) {d : Dealt} (ok : Trusted E d) (p) :
    Hop.val ((sums F T C).fix g).host ((sums F T C).fix g).fin p (d, Tries.start) ≤
      Hop.val (flooded T C g Flood.real F).host (flooded T C g Flood.real F).fin p ((d, Tries.start), (0 : Masked → ℕ)) := by
  refine Hop.val_le_rel (fun s t => ∃ u c, s = (d, u) ∧ t = ((d, u), c) ∧ Tidy caps (Passed E T C d.table) u c) ?_ ?_ p _ _
    ⟨_, _, rfl, rfl, .start⟩
  · rintro a _ _ ⟨t, c, rfl, rfl, -⟩
    refine (sums_fin ..).trans_le (le_of_le_of_eq (le_of_eq ?_) (flooded_fin ..).symm)
    simp only [ok.1, decide_true, Bool.and_true]
  rintro x _ _ G G' ⟨t, c, rfl, rfl, s⟩ next
  have go {r u c} (h : Tidy caps (Passed E T C d.table) u c) : G (r, d, u) ≤ G' (r, (d, u), c) := next _ _ _ ⟨u, c, rfl, rfl, h⟩
  have rd : Reads g _ (asking E C d).up := reads_up g Flood.real
  have rd' : Reads g _ (adding E C d).up := reads_right g
  have cap : caps.tries ≤ 2 ^ 60 := le_rfl
  have shut {τ h μ W r o} (e : t.stage τ = .opened h μ W ∨ t.stage τ = .told h μ r o) (m : Mark) (agreed : Prop)
      (p : Passed E T C d.table h) (f : m.report.Formed) (good : GoodChallenge m.pick.2) {φ φ'}
      (le : ∀ y, Tidy caps (Passed E T C d.table) (t.shut τ m agreed) (last c agreed) → φ y () ≤ φ' y (last c agreed)) :
      Hop.val (still (lone g)) φ ((adding E C d).closed h m agreed) () ≤
        Hop.val (flooding g Flood.real) φ' ((asking E C d).closed h m agreed) c := by
    obtain ⟨l, u⟩ := s.closes e m agreed
    refine (val_closed g (reads_right g) ..).trans_le (le_of_le_of_eq ?_
      (asks_closed g _ fit few ok agreed p f good ⟨l.1.trans_le cap, l.2.trans_le cap⟩ _).symm)
    split_ifs
    · exact (val_fresh ..).trans_le (Hyb.avg_mono _ fun f => (val_fresh ..).trans_le (Hyb.avg_mono _ fun z => le _ u))
    · rw [avg_pure, val_pure]; exact (val_fresh ..).trans_le (Hyb.avg_mono _ fun z => le _ u)
  refine (sums_host ..).trans_le (le_of_le_of_eq ?_ (flooded_host ..).symm)
  rcases x with z | x | x | ⟨τ, k, msg, W⟩ | ⟨τ, k, r⟩ | ⟨τ, m, agreed⟩
  · rw [Sums.val_ora rd', Sums.val_ora rd]; exact go s
  · rw [Sums.val_more rd', Sums.val_more rd]
    split_ifs
    · refine (val_sample ..).trans_le (le_of_le_of_eq ?_ (val_sample ..).symm)
      exact Hyb.avg_mono _ fun u => go (s.grown g x u)
    · exact go s
  · by_cases a : ∃ b, Ready E caps T C d.table x t b
    · obtain ⟨b, a⟩ := a
      rw [Sums.val_fix () a, asks_fix g _ fit few ok cap s a]
      exact ((val_map ..).trans (val_fresh ..)).trans_le (Hyb.avg_mono _ fun y => go (s.after a (passed a _)).2)
    · rw [Sums.serve_unfixed (not_exists.1 a), Sums.serve_unfixed (not_exists.1 a), val_pure, val_pure]; exact go s
  · by_cases e : ∃ h, t.stage τ = .fixed h
    · obtain ⟨h, e⟩ := e
      rw [Sums.val_opens rd' () e, asks_opens g _ fit few ok cap s e]
      exact ((val_map ..).trans (val_fresh ..)).trans_le (Hyb.avg_mono _ fun y => go (s.opens e).2)
    · rw [Sums.serve_unopened (not_exists.1 e), Sums.serve_unopened (not_exists.1 e), val_pure, val_pure]; exact go s
  · by_cases e : ∃ h μ W o, t.stage τ = .opened h μ W ∧ r.Formed ∧ steerAt g d.table μ W r = some o
    · obtain ⟨h, μ, W, o, e, f, a⟩ := e
      rw [Sums.val_tell rd' () e f a, asks_tell g _ fit few ok cap s e f a]
      exact ((val_map ..).trans (val_fresh ..)).trans_le (Hyb.avg_mono _ fun y => go (s.tells e f (Sums.pickAt_good g a)).2)
    · have n h μ W o a b c := e ⟨h, μ, W, o, a, b, c⟩
      rw [Sums.val_untold rd' () n, Sums.val_untold rd c n]; exact go s
  · by_cases e : ∃ h μ r o, t.stage τ = .told h μ r o
    · obtain ⟨h, μ, r, o, e⟩ := e
      rw [Sums.val_close () e, Sums.val_close c e]
      exact shut (W := 0) (.inr e) (filled τ m h.α μ r o) agreed (s.told e).1.2 (s.told e).2.1 (s.told e).2.2 fun _ => go
    have n h μ r o a := e ⟨h, μ, r, o, a⟩
    by_cases e' : ∃ h μ W o, t.stage τ = .opened h μ W ∧ m.report.Formed ∧ ¬ agreed ∧ steerAt g d.table μ W m.report = some o
    · obtain ⟨h, μ, W, o, e', f, na, a⟩ := e'
      rw [Sums.val_skip rd' () e' f na a, Sums.val_skip rd c e' f na a]
      refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (val_pure ..).symm)
      exact shut (r := m.report) (o := o) (.inl e') (skipped m h.α μ o) agreed (s.opened e').2 f (Sums.pickAt_good (o := o) g a)
        fun _ => go
    · have n' h μ W o a b c d := e' ⟨h, μ, W, o, a, b, c, d⟩
      rw [Sums.val_unclosed rd' () n n', Sums.val_unclosed rd c n n']; exact go s
theorem holds : Asked := fun rare fit E F T C ε B few pos right => by
  have := top_countable
  refine (Proof.Up.compare (ν := Top.dist) (.self (sums F T C)) (floodedPart T C Flood.real F) B B
    ((fun d => decide (¬ Sound E d.κ)) <$> dealing F T call) fun g => ?_).trans (add_le_add (Hop.chance_comp ..).le ?_)
  · rw [flooded_eq, Hop.fixed_map, Hop.map_true]
    refine (sums_first ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (flooded_first ..).symm))
    rw [← Hyb.avg_add]
    refine Hop.avg_le_avg fun d hd => ?_
    by_cases ex : Sound E d.κ
    · exact (sums_le F g fit few ⟨ex, dealt_tied T g F hd⟩ _).trans le_self_add
    · refine (Hyb.val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _).trans ?_
      simp [ex, Hop.indB]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le ?_ (rare E ε pos right))
    rw [lazy_map, chance, ← dealt_law F T, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply]
    congr 1; ext d; simp
end Graupel.Flat.Asks
