import Graupel.Proof.Tamper.Late
open Common.Hop
/-! # Games that take a change by a move that makes no call: tools for the hops above the ideal signer -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Game Layer)
open Graupel.Proof.Up (Fix Part)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {I Q α I' Q' α' D D' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {no : (x : Q) → R x}

theorem chance_box (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (ends : Bool → Γ.σ → Bool)
    (quiet : ∀ a t, Γ.last a t = pure (ends a t)) (keeps : ∀ t, ends false t = false) (mv : D → L.σ → Bool × L.σ) (B) :
    Γ.chance ((late L o no false fun d s => pure (mv d s)).run B) =
      Game.chance (late (L.comp Γ) o no false fun d s => pure ((mv d s.1).1, (mv d s.1).2, s.2)) B :=
  congrArg odds (congrFun (run_late L Γ o no false false ends quiet keeps (fun d s => pure (mv d s)) B) ())
theorem chance_passing (L : Layer I R α I' R' α') (Γ : Game I' R' α') {o' : Q' → Bool} {no' c} (pr : L.Profile o o' c)
    (first : ∀ i, Only o' (L.first i)) (lost : α') (down : D → D') (mv : D → L.σ → L.σ) (mv' : D' → Γ.σ → Bool × Γ.σ) (A) :
    Game.chance (late Γ o' no' false fun d s => pure (mv' d s)) ((passing L o no lost down fun d s => pure (mv d s)).run A) =
      Game.chance (late (L.comp Γ) o no false fun d s => pure ((mv' (down d) s.2).1, mv d s.1, (mv' (down d) s.2).2)) A :=
  congrArg odds (congrFun (run_passing L Γ o o' no no' lost false pr first down (fun d s => pure (mv d s))
    (fun d s => pure (mv' d s)) A) ())
theorem late_congr {M M' : Fix I R α} (e : M = M') {mv : D → M.σ → Bool × M.σ} {mv' : D → M'.σ → Bool × M'.σ} (h : HEq mv mv') (A) :
    (M.late o no fun d s => .pure (mv d s)).worth A = (M'.late o no fun d s => .pure (mv' d s)).worth A := by
  subst e; cases h; rfl
/-- The value of a program from a state before the change. -/
def since (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → M.σ → Bool × M.σ) (p : Prog (Q ⊕ D) (Named R D) α)
    (s : M.σ) : ℝ≥0∞ := val (M.late o no fun d s => .pure (mv d s)).host (M.late o no fun d s => .pure (mv d s)).fin p (none, s)
theorem worth_moved {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv : D → Γ.σ → Bool × Γ.σ} (mu : D → M.σ → Bool × M.σ)
    (h : HEq mv mu) (A) : (Game.fix (late Γ o no false fun d s => pure (mv d s)) g).worth A =
      avg M.first fun y => since M o no mu (A y.1) y.2 :=
  (congrArg (Proof.Up.Fix.worth · A) (fix_late Γ o no _ g)).trans ((late_congr (mv := mv) e h A).trans (worth_late ..))
/-- A comparison at each fixed table, in the terms of any forms M and M' of the two games below. -/
theorem late_compare [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {Γ Γ' : Game I R α} (P : Part Γ ν) (P' : Part Γ' ν)
    {mv : D → Γ.σ → Bool × Γ.σ} {mv' : D → Γ'.σ → Bool × Γ'.σ} (A) (p : Prog Z V Bool) (M M' : ((z : Z) → V z) → Fix I R α)
    (e : ∀ g, Γ.fix (P.pull g) = M g) (e' : ∀ g, Γ'.fix (P'.pull g) = M' g) (mu : ∀ g, D → (M g).σ → Bool × (M g).σ)
    (mu' : ∀ g, D → (M' g).σ → Bool × (M' g).σ) (h : ∀ g, HEq mv (mu g)) (h' : ∀ g, HEq mv' (mu' g))
    (le : ∀ g, (avg (M g).first fun y => since (M g) o no (mu g) (A y.1) y.2) ≤
      (avg (M' g).first fun y => since (M' g) o no (mu' g) (A y.1) y.2) + fixed g p true) :
    Game.chance (late Γ o no false fun d s => pure (mv d s)) A ≤
      Game.chance (late Γ' o no false fun d s => pure (mv' d s)) A + (lazy ν p (fun _ => none) true).toReal :=
  Proof.Up.compare (P.late ..) (P'.late ..) A A p fun g => (worth_moved (e g) _ (h g) A).trans_le
    ((le g).trans_eq (congrArg (· + _) (worth_moved (e' g) _ (h' g) A).symm))
theorem late_compare' [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {Γ Γ' : Game I R α} (P : Part Γ ν) (P' : Part Γ' ν)
    {mv : D → Γ.σ → Bool × Γ.σ} {mv' : D → Γ'.σ → Bool × Γ'.σ} (A) (M M' : ((z : Z) → V z) → Fix I R α)
    (e : ∀ g, Γ.fix (P.pull g) = M g) (e' : ∀ g, Γ'.fix (P'.pull g) = M' g) (mu : ∀ g, D → (M g).σ → Bool × (M g).σ)
    (mu' : ∀ g, D → (M' g).σ → Bool × (M' g).σ) (h : ∀ g, HEq mv (mu g)) (h' : ∀ g, HEq mv' (mu' g))
    (le : ∀ g, (avg (M g).first fun y => since (M g) o no (mu g) (A y.1) y.2) ≤
      avg (M' g).first fun y => since (M' g) o no (mu' g) (A y.1) y.2) :
    Game.chance (late Γ o no false fun d s => pure (mv d s)) A ≤ Game.chance (late Γ' o no false fun d s => pure (mv' d s)) A := by
  simpa [lazy_pure] using late_compare P P' A (pure false) M M' e e' mu mu' h h' fun g => (le g).trans le_self_add
variable {M M' : Fix I R α} {mv : D → M.σ → Bool × M.σ} {mv' : D → M'.σ → Bool × M'.σ} {s : M.σ} {t : M'.σ}
/-- From two states before the change, for programs that meet P. -/
theorem early_at (P : Prog (Q ⊕ D) (Named R D) α → Prop) (draw : ∀ β q f, P (.draw (β := β) q f) → ∀ b ∈ q.support, P (f b))
    (ask : ∀ y f, P (.ask y f) → ∀ r, P (f r))
    (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, t)) → avg (M.host x s) F ≤ avg (M'.host x t) F')
    (moved : ∀ d q, P q → (mv d s).1 → (mv' d t).1 ∧
      val M.host M.fin (erase q) (mv d s).2 ≤ val M'.host M'.fin (erase q) (mv' d t).2) (p) (hp : P p) :
    since M o no mv p s ≤ since M' o no mv' p t := by
  unfold since
  induction p with
  | ret b => exact (val_ret ..).trans_le zero_le
  | draw q f ih => rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b (draw _ _ _ hp b hb)
  | ask y f ih =>
    rcases y with x | d
    · rw [val_ask, val_ask]
      by_cases hx : o x
      · refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_ (congrArg (avg · _) (if_pos (.inr hx)).symm))
        rw [Hyb.avg_map, Hyb.avg_map]
        exact ora x _ _ hx fun r => ih r (ask _ _ hp _)
      · refine (congrArg (avg · _) (if_neg (by simpa using hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (avg · _) (if_neg (by simpa using hx)).symm))
        rw [avg_pure, avg_pure]; exact ih _ (ask _ _ hp _)
    · rw [val_change, val_change, avg_pure, avg_pure, after, after]
      split_ifs with a b
      exacts [(moved d _ (ask _ _ hp ()) a).2, (b (moved d _ (ask _ _ hp ()) a).1).elim, zero_le, le_rfl]
/-- The same for all programs. -/
theorem early_all (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, t)) → avg (M.host x s) F ≤ avg (M'.host x t) F')
    (moved : ∀ d q, (mv d s).1 → (mv' d t).1 ∧ val M.host M.fin q (mv d s).2 ≤ val M'.host M'.fin q (mv' d t).2) (p) :
    since M o no mv p s ≤ since M' o no mv' p t :=
  early_at (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ora (fun d _ _ => moved d _) p trivial
theorem since_le_one (h : ∀ a s, M.fin a s ≤ 1) (p) : since M o no mv p s ≤ 1 :=
  Hyb.val_le_one _ _ (fun a s => by dsimp only; split_ifs; exacts [h .., zero_le]) _ _
end Graupel.Tamper
