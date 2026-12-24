import Ml87.Glaze.Centred.Game.Proof.Seeded.Same
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.Product
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Cells` at the constants of ML-DSA-87.
/-! # Loops that fill separate parts of a table, and the distribution of one deal -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Common.Subgaussian Classical Function
open Finset hiding image
open scoped ENNReal

section Loops
variable {Z β Y ι : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- The table that holds `c k` on the points of `P k`, and `T` on the other points. -/
def laid (P : ι → Z → Prop) (c : ι → Tab V) (T : Tab V) : Tab V := fun z => if h : ∃ k, P k z then c h.choose z else T z
/-- The table that holds `c` on the points of `P`, and `T` on the other points. -/
def atop (P : Z → Prop) (c T : Tab V) : Tab V := fun z => if P z then c z else T z
theorem laid_of {P : ι → Z → Prop} (apart : ∀ j k z, P j z → P k z → j = k) (c : ι → Tab V) (T : Tab V) {k z} (h : P k z) :
    laid P c T z = c k z := by
  have e : ∃ k, P k z := ⟨k, h⟩
  rw [laid, dif_pos e, apart _ _ z e.choose_spec h]
theorem law_each {n : ℕ} {f : Fin n → Prog Z V β} {P : Fin n → Z → Prop} (apart : ∀ j k z, P j z → P k z → j = k) {L : Fin n → PMF Y}
    {g : Fin n → Y → β} {c : Fin n → Y → Tab V}
    (h : ∀ k T, (∀ z, P k z → T z = none) → lawWith (ro ν) (f k) T = (L k).map fun y => (g k y, atop (P k) (c k y) T))
    (T : Tab V) (hT : ∀ k z, P k z → T z = none) :
    lawWith (ro ν) (each n f) T = (each n L).map fun y => (fun k => g k (y k), laid P (fun k => c k (y k)) T) := by
  induction n generalizing T with
  | zero =>
    refine .trans ?_ (PMF.pure_map _ _).symm
    exact congrArg PMF.pure (Prod.ext (funext fun k => k.elim0) (funext fun z => by simp [laid]))
  | succ n ih =>
    have apart' (j k : Fin n) (z) (a : P j.succ z) (b : P k.succ z) : j = k := Fin.succ_injective _ (apart _ _ z a b)
    refine ext_mean fun φ => ?_
    simp only [each_succ, mean_lawWith_seq, h 0 T (hT 0), mean_map, mean_bind', mean_pure', mean_lawWith_pure]
    refine congrArg _ (funext fun y => ?_)
    rw [ih apart' (fun k => h k.succ) _ fun k z a => by
      rw [atop, if_neg fun b => (Fin.succ_ne_zero k) (apart _ _ z a b), hT _ z a], mean_map]
    refine congrArg _ (funext fun v => congrArg φ (Prod.ext (funext fun k => by cases k using Fin.cases <;> rfl) (funext fun z => ?_)))
    by_cases a : ∃ k, P k z
    · obtain ⟨k, a⟩ := a
      simp only [laid_of apart _ _ a]
      cases k using Fin.cases with
      | zero => simp only [laid, atop, dif_neg fun b : ∃ k : Fin n, P k.succ z => (Fin.succ_ne_zero _) (apart _ _ z b.choose_spec a),
          if_pos a, Fin.cons_zero]
      | succ k => simp only [laid_of apart' _ _ a, Fin.cons_succ]
    · simp only [laid, atop, dif_neg a, dif_neg fun b : ∃ k : Fin n, P k.succ z => a ⟨_, b.choose_spec⟩, if_neg fun b => a ⟨0, b⟩]
theorem indep_pi [Fintype ι] (p : ι → PMF β) : indep p = pi p := PMF.ext (indep_apply p)
theorem pi_unif [Fintype ι] [Fintype β] [Nonempty β] [F : Fintype (ι → β)] : pi (fun _ : ι => Common.unif β) = Common.unif (ι → β) := by
  obtain rfl := Subsingleton.elim F Pi.instFintype
  ext y; simp [pi_apply, ENNReal.inv_pow]
/-- Independent pairs of a uniform value and another draw. -/
theorem mean_pairs [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (p : ι → PMF Y) (φ : (ι → β × Y) → ℝ≥0∞) :
    mean (indep fun i => (Common.unif β).bind fun k => (p i).map (k, ·)) φ =
      mean (indep p) fun y => mean (Common.unif (ι → β)) fun k => φ fun i => (k i, y i) := by
  simp only [indep_pi, pi_bind, pi_map, pi_unif, mean_bind, mean_map]
  exact mean_comm ..
end Loops

variable {ρ : Row} {ι β Y : Type}
theorem law_every [Fintype ι] {f : ι → Code₄ ρ β} (place : Ora₄ ρ → Option ι) {L : ι → PMF Y} {g : ι → Y → β} {c : ι → Y → Tab Ora₄.Ans}
    (h : ∀ i T, (∀ z, place z = some i → T z = none) → lawWith (ro Ora₄.law) (f i) T =
      (L i).map fun y => (g i y, atop (place · = some i) (c i y) T))
    (T : Tab Ora₄.Ans) (hT : ∀ z, place z ≠ none → T z = none) (φ) : mean (lawWith (ro Ora₄.law) (every f) T) φ =
      mean (indep L) fun y => φ (fun i => g i (y i), fun z => (place z).elim (T z) fun i => c i (y i) z) := by
  let e := Fintype.equivFin ι
  have apart (j k z) (a : place z = some (e.symm j)) (b : place z = some (e.symm k)) : j = k :=
    e.symm.injective (Option.some.inj (a.symm.trans b))
  rw [every, mean_lawWith_map, law_each (P := fun k z => place z = some (e.symm k)) apart (fun k => h _) T
    fun k z a => hT z (by simp [a]), indep, mean_map, mean_map]
  refine congrArg _ (funext fun y => congrArg φ (Prod.ext (funext fun i => by simp [e]) (funext fun z => ?_)))
  rcases a : place z with _ | i
  · simp [laid, a]
  · simp only [laid_of apart _ _ (show place z = some (e.symm (e i)) by simp [a]), Equiv.symm_apply_apply]
    rw [a]; rfl

/-- The seed of a deal, the seeds of the pieces, the dealer's own key and the noise keys. -/
abbrev Names (ρ : Row) := B32 × (PieceSet ρ → B32) × B32 × (Finset (Party ρ) → B32)
/-- The seed of the matrix and the pair keys. -/
abbrev Rest (ρ : Row) := Rho × (Party ρ → Party ρ → B32)
/-- The table after one deal. -/
def table (oneKey : Bool) (d : Deal ρ) (r : Rest ρ) (a : Names ρ) : Tab (Ora₄.Ans (ρ := ρ))
  | .stream x => if x = a.1 then some (a.2.1, a.2.2.1, r) else none
  | .whole x => if oneKey ∧ x = a.2.2.1 then some d else none
  | .piece x U => if ¬ oneKey ∧ x = a.2.1 U then some (d.piece U) else none
  | .noiseKey G l => if ¬ oneKey ∧ ρ.noise G ≠ none ∧ G ≠ ∅ ∧ l = common a.2.1 G then some (a.2.2.2 G) else none
  | .noise x G => if ¬ oneKey ∧ ρ.noise G ≠ none ∧ x = (if G = ∅ then a.2.2.1 else a.2.2.2 G) then
      some (d.estimate G - ∑ U with Disjoint U.1 G, d.piece U) else none
  | .matrix _ => none
theorem mean_new (z : Ora₄ ρ) {T : Tab Ora₄.Ans} (h : T z = none) (φ) :
    mean (lawWith (ro Ora₄.law) (ora₄ z) T) φ = mean z.law fun v => φ (v, update T z (some v)) := by
  rw [ora₄, lawWith_call, ro_none _ h, mean_map]
def piecePlace : Ora₄ ρ → Option (PieceSet ρ) | .piece _ U => some U | _ => none
def groupPlace : Ora₄ ρ → Option (Finset (Party ρ)) | .noiseKey G _ | .noise _ G => some G | _ => none
/-- The entry of piece `U`. -/
def pieceCell (d : PieceSet ρ → B32) (U : PieceSet ρ) (y : Pair) : Tab (Ora₄.Ans (ρ := ρ))
  | .piece a _ => if a = d U then some y else none
  | _ => none
theorem piece_cell (d : PieceSet ρ → B32) (U) (T : Tab Ora₄.Ans) (h : ∀ z, piecePlace z = some U → T z = none) :
    lawWith (ro Ora₄.law) (ora₄ (.piece (d U) U)) T = (wide ρ ρ.piece).map fun y : Pair => (y, atop (piecePlace · = some U) (pieceCell d U y) T) := by
  refine ext_mean fun φ => ?_
  rw [mean_new _ (h _ rfl), mean_map]
  refine congrArg _ (funext fun y => congrArg φ (Prod.ext rfl (funext fun z => ?_)))
  by_cases e : z = .piece (d U) U
  · subst e; simp [piecePlace, atop, pieceCell]
  · simp only [atop, update_of_ne e]; split
    · next a => cases z <;> cases a; exact (h _ rfl).trans (if_neg fun c => e (by rw [c])).symm
    · rfl
/-- The entries of group `G`, for the sum `t` of its pieces, its noise key and its estimate. -/
def groupCell (x : Expanded ρ) (t : Pair) (G : Finset (Party ρ)) (y : B32 × Pair) : Tab (Ora₄.Ans (ρ := ρ))
  | .noiseKey _ l => if ρ.noise G ≠ none ∧ G ≠ ∅ ∧ l = common x.1 G then some y.1 else none
  | .noise k _ => if ρ.noise G ≠ none ∧ k = (if G = ∅ then x.2.1 else y.1) then some (y.2 - t) else none
  | _ => none
theorem group_cell (x : Expanded ρ) (t : Pair) (G) (T : Tab Ora₄.Ans) (h : ∀ z, groupPlace z = some G → T z = none) :
    lawWith (ro Ora₄.law) (if ρ.noise G = none then pure 0 else do
      let key ← if G = ∅ then pure x.2.1 else ora₄ (.noiseKey G (common x.1 G))
      (t + ·) <$> ora₄ (.noise key G)) T =
    ((Common.unif B32).bind fun k => ((ρ.noise G).elim (pure 0) fun _ => (t + ·) <$> wide ρ (ρ.var G)).map (k, ·)).map fun y : B32 × Pair =>
      (y.2, atop (groupPlace · = some G) (groupCell x t G y) T) := by
  refine ext_mean fun φ => ?_
  have same (T' : Tab Ora₄.Ans) (y : B32 × Pair) (a : ∀ l, T' (.noiseKey G l) = groupCell x t G y (.noiseKey G l))
      (b : ∀ k, T' (.noise k G) = groupCell x t G y (.noise k G)) (c : ∀ z, groupPlace z ≠ some G → T' z = T z) :
      T' = atop (groupPlace · = some G) (groupCell x t G y) T := funext fun z => by
    rw [atop]; split
    · next e => cases z <;> cases e <;> simp only [a, b]
    · next e => exact c z e
  have other {z z' : Ora₄ ρ} (a : groupPlace z ≠ some G) (b : groupPlace z' = some G) : z ≠ z' := fun e => a (e ▸ b)
  rcases e : ρ.noise G with _ | a
  · simp only [if_true, mean_lawWith_pure, Option.elim_none, mean_map, mean_bind, mean_pure']
    refine (mean_const (Common.unif B32) _).symm.trans (congrArg _ (funext fun k => congrArg φ (Prod.ext rfl ?_)))
    exact same T (k, 0) (fun l => by simp [groupCell, e, h _ (show groupPlace (.noiseKey G l) = some G from rfl)])
      (fun k => by simp [groupCell, e, h _ (show groupPlace (.noise k G) = some G from rfl)]) fun _ _ => rfl
  · have law (k) : (Ora₄.noise k G).law = wide ρ (ρ.var G) := by simp only [Ora₄.law, e, Option.elim_some]
    simp only [reduceCtorEq, if_false, Option.elim_some, mean_map, mean_bind, mean_map']
    by_cases z : G = ∅
    · rw [if_pos z, LawfulMonad.pure_bind, mean_lawWith_map, mean_new _ (h _ rfl), law]
      refine (mean_const (Common.unif B32) _).symm.trans (congrArg _ (funext fun k => congrArg _ (funext fun v => congrArg φ (Prod.ext rfl ?_))))
      refine same _ (k, t + v) (fun l => ?_) (fun k => ?_) fun y c => update_of_ne (other c rfl) ..
      · exact ((update_of_ne (by simp) ..).trans (h _ rfl)).trans (if_neg fun c => c.2.1 z).symm
      · by_cases c : k = x.2.1
        · subst c; simp [groupCell, e, if_pos z]
        · simp [groupCell, if_pos z, c, update_of_ne, h _ (show groupPlace (.noise k G) = some G from rfl)]
    · rw [if_neg z, mean_lawWith_seq, mean_new _ (h _ rfl)]
      refine congrArg _ (funext fun k => ?_)
      rw [mean_lawWith_map, mean_new _ ((update_of_ne (by simp) ..).trans (h _ rfl)), law]
      refine congrArg _ (funext fun v => congrArg φ (Prod.ext rfl ?_))
      refine same _ (k, t + v) (fun l => ?_) (fun k' => ?_) fun y c => (update_of_ne (other c rfl) ..).trans (update_of_ne (other c rfl) ..)
      · by_cases c : l = common x.1 G
        · subst c; simp [groupCell, e, z, update_of_ne]
        · simp [groupCell, c, update_of_ne, h _ (show groupPlace (.noiseKey G l) = some G from rfl)]
      · by_cases c : k' = k
        · subst c; simp [groupCell, e, z]
        · simp [groupCell, z, c, update_of_ne, h _ (show groupPlace (.noise k' G) = some G from rfl)]


end Glaze.Game.Seeding
