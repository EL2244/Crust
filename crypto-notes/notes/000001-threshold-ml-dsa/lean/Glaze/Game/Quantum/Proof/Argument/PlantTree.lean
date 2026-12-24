import Glaze.Game.Quantum.Proof.Argument.PlantBox
/-! # A tree from the nodes on one path and their siblings -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
variable {Γ : Setting} (f : Pair → Dig)

/-- The tree over `x` by the table `f`. -/
def full : ℕ → (ℕ → Dig) → HashTree Dig
  | 0, x => .leaf (x 0)
  | d + 1, x => .fork (f ((full d x).top, (full d fun i => x (2 ^ d + i)).top)) (full d x) (full d fun i => x (2 ^ d + i))
abbrev Sides := ℕ → Bool × HashTree Dig
/-- The trees beside the way to leaf `p`, by height, each with the side of the way. -/
def sides : ℕ → (ℕ → Dig) → ℕ → Code₃ Γ Sides
  | 0, _, _ => pure fun _ => (true, .leaf 0)
  | d + 1, x, p => let grow := HashTree.grow (fun l r => ora₃ (.tree l r)) d
    if p < 2 ^ d then do let t ← grow fun i => x (2 ^ d + i); (update · d (true, t)) <$> sides d x p
    else do let t ← grow x; (update · d (false, t)) <$> sides d (fun i => x (2 ^ d + i)) (p - 2 ^ d)
def sided : ℕ → (ℕ → Dig) → ℕ → Sides
  | 0, _, _ => fun _ => (true, .leaf 0)
  | d + 1, x, p => if p < 2 ^ d then update (sided d x p) d (true, full f d fun i => x (2 ^ d + i))
    else update (sided d (fun i => x (2 ^ d + i)) (p - 2 ^ d)) d (false, full f d x)
def tops (b : Sides) (h : ℕ) : Bool × Dig := ((b h).1, (b h).2.top)
def build (b : Sides) (c : ℕ → Dig) : ℕ → HashTree Dig
  | 0 => .leaf (c 0)
  | d + 1 => if (b d).1 then .fork (c (d + 1)) (build b c d) (b d).2 else .fork (c (d + 1)) (b d).2 (build b c d)
def entries (b : Sides) (c : ℕ → Dig) : ℕ → List (ℕ × Pair × Dig)
  | 0 => []
  | d + 1 => (d + 1, point (tops b d) (c d), c (d + 1)) :: entries b c d
variable {f} {b b' : Sides} {c c' x x' : ℕ → Dig} {d p : ℕ}
theorem build_top : (build b c d).top = c d := by
  cases d with
  | zero => rfl
  | succ d => rw [build]; split_ifs <;> rfl
theorem build_congr (e : ∀ h < d, b h = b' h) (e' : ∀ h ≤ d, c h = c' h) : build b c d = build b' c' d ∧ entries b c d = entries b' c' d := by
  induction d with
  | zero => simp [build, entries, e' 0]
  | succ d ih =>
    have := ih (fun h l => e h (by omega)) fun h l => e' h (by omega)
    simp only [build, entries, tops, this, e d d.lt_succ_self, e' d d.le_succ, e' _ le_rfl, and_self]
theorem full_congr (e : ∀ i < 2 ^ d, x i = x' i) : full f d x = full f d x' := by
  induction d generalizing x x' with
  | zero => rw [full, full, e 0 (by simp)]
  | succ d ih => rw [full, full, ih fun i l => e i (by omega), ih (x := fun i => x (2 ^ d + i)) fun i l => e _ (by omega)]
theorem sided_congr (e : ∀ i ≠ p, x i = x' i) : sided f d x p = sided f d x' p := by
  induction d generalizing x x' p with
  | zero => rfl
  | succ d ih =>
    simp only [sided]
    split_ifs with l
    · rw [ih e, full_congr (x := fun i => x (2 ^ d + i)) fun i _ => e _ (by omega)]
    · rw [ih (x := fun i => x (2 ^ d + i)) fun i n => e _ (by omega), full_congr fun i _ => e _ (by omega)]
theorem build_full (l : p < 2 ^ d) (leaf : c 0 = x p) (up : ∀ h < d, c (h + 1) = f (point (tops (sided f d x p) h) (c h))) :
    build (sided f d x p) c d = full f d x := by
  induction d generalizing x p with
  | zero => rw [build, full, leaf, show p = 0 by omega]
  | succ d ih =>
    have top := up d d.lt_succ_self
    simp only [sided, tops] at up top ⊢
    split_ifs at up top ⊢ with a
    · have e := ih a leaf fun h l => by rw [up h (by omega), update_of_ne l.ne]; rfl
      rw [build, update_self, if_pos rfl, (build_congr (fun h l => update_of_ne l.ne ..) fun _ _ => rfl).1, e, top, full, ← e, build_top]
      simp [point]
    · have e := ih (x := fun i => x (2 ^ d + i)) (p := p - 2 ^ d) (by omega) (leaf.trans (congrArg x (by omega))) fun h l => by
        rw [up h (by omega), update_of_ne l.ne]; rfl
      rw [build, update_self, if_neg (by simp), (build_congr (fun h l => update_of_ne l.ne ..) fun _ _ => rfl).1, e, top, full, ← e, build_top]
      simp [point]
theorem risen_spec (s : ℕ → Bool × Dig) (n h : ℕ) (c : ℕ → Dig) : (∀ i ≤ h, risen s f n h c i = c i) ∧
    ∀ i, h ≤ i → i < h + n → risen s f n h c (i + 1) = f (point (s i) (risen s f n h c i)) := by
  induction n generalizing h c with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ n ih =>
    have := ih (h + 1) (update c (h + 1) (f (point (s h) (c h))))
    refine ⟨fun i l => (this.1 i (by omega)).trans (update_of_ne (by omega) ..), fun i l l' => ?_⟩
    obtain rfl | l := l.eq_or_lt
    · rw [risen, this.1 _ le_rfl, this.1 _ h.le_succ, update_self, update_of_ne h.succ_ne_self.symm]
    · exact this.2 i l (by omega)
theorem fold_entries (T : Lists) : (entries b c d).foldl (fun (T : Lists) x => update T x.1 (update (T x.1) x.2.1 (some x.2.2))) T =
    listed (tops b) c d T := by
  induction d generalizing T with
  | zero => funext h; exact (if_neg (by omega)).symm
  | succ d ih =>
    rw [entries, List.foldl_cons, ih]
    funext h
    simp only [listed]
    by_cases e : h = d + 1
    · subst e; simp
    · rw [update_of_ne e]; exact if_congr (by omega) rfl rfl

variable (Φ : (z : Ora₃ Γ) → z.Ans)
/-- The table of the tree. -/
def nodes (y : Pair) : Dig := Φ (.tree y.1 y.2)
theorem fixed_grow (d x) : fixed Φ (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) = .pure (full (nodes Φ) d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [HashTree.grow, Hop.fixed_bind, ih, PMF.pure_bind]; exact PMF.pure_bind ..
theorem fixed_sides (d x p) : fixed Φ (sides d x p) = .pure (sided (nodes Φ) d x p) := by
  induction d generalizing x p with
  | zero => rfl
  | succ d ih =>
    simp only [sides, sided]
    split_ifs <;> simp only [Hop.fixed_bind, Hop.fixed_map, ih, fixed_grow, PMF.pure_bind, PMF.pure_map]
/-- The tree with drawn nodes and its list. -/
def planting (d : ℕ) (x : ℕ → Dig) (p : ℕ) (c : ℕ → Dig) : HashTree Dig × List (ℕ × Pair × Dig) :=
  (build (sided (nodes Φ) d x p) (update c 0 (x p)) d, entries (sided (nodes Φ) d x p) (update c 0 (x p)) d)
theorem plant_step (l : d < 17) (ih : ∀ x p ψ, p < 2 ^ d → mean (Common.unif Dig) (fun top => mean (fixed Φ (plant d x p top)) ψ) =
      mean drawn fun c => ψ (planting Φ d x p c)) (lp : p < 2 ^ (d + 1)) (ψ : Dig → _ → ℝ≥0∞) :
    mean (Common.unif Dig) (fun top => mean (fixed Φ (plant (d + 1) x p top)) (ψ top)) =
      mean drawn fun c => ψ (c (d + 1)) (planting Φ (d + 1) x p c) := by
  rw [drawn_update (h := d + 1) (by omega), child, if_neg d.succ_ne_zero]
  refine congrArg _ (funext fun top => ?_)
  have low (c : ℕ → Dig) (a) (r : Sides) (y) := build_congr (d := d) (b := update r d y) (b' := r)
    (c := update (update c (d + 1) top) 0 a) (c' := update c 0 a) (fun h l => update_of_ne l.ne ..) fun h l => by
      simp [update_apply, show h ≠ d + 1 by omega]
  have mid (c : ℕ → Dig) (a) : update (update c (d + 1) top) 0 a d = update c 0 a d := by simp [update_apply]
  simp only [plant, Hop.fixed_bind, KeyOnly.fixed_sample, mean_bind, planting, sided]
  split_ifs with a
  · simp only [Hop.fixed_bind, mean_bind, fixed_grow, mean_pure, KeyOnly.fixed_pure]
    rw [ih x p _ a]
    simp [build, entries, low, mid, planting, build_top, tops, point]
  · simp only [Hop.fixed_bind, mean_bind, fixed_grow, mean_pure, KeyOnly.fixed_pure]
    rw [ih _ (p - 2 ^ d) _ (by omega)]
    simp [build, entries, low, mid, planting, build_top, tops, point, show 2 ^ d + (p - 2 ^ d) = p by omega]
theorem plant_law (l : d ≤ 17) (x p ψ) (lp : p < 2 ^ d) : mean (Common.unif Dig) (fun top => mean (fixed Φ (plant d x p top)) ψ) =
    mean drawn fun c => ψ (planting Φ d x p c) := by
  induction d generalizing x p ψ with
  | zero => simp [plant, KeyOnly.fixed_pure, planting, build, entries, show p = 0 by omega]
  | succ d ih => exact plant_step Φ l (ih (by omega)) lp fun _ => ψ

end Glaze.Game.Quantum.Argument.Plant
