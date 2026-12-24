import Common.Hops.Main
import Common.Hops.Proof.ExpandA.Plan
import Common.Tools.Prog
/-! # The host of the game of hiding

A uniform stream is drawn in two steps: a first stream, and a second one among those that do not run out. The first is
returned if it runs out, and the second otherwise. The hidden points are those whose first stream runs out. -/
noncomputable section
namespace Common.ExpandA.Short
open Classical Function
open Hop (tables)
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

theorem mix {S : Type} [Fintype S] [Nonempty S] (P : S → Prop) [Fintype {x // P x}] [Nonempty {x // P x}] :
    ((unif S).bind fun y => (unif {x // P x}).map (y, ·)).map (fun v => if P v.1 then v.2.1 else v.1) = unif S := by
  rw [PMF.map_bind]
  ext x
  have e (y : S) : (((unif {x // P x}).map (y, ·)).map fun v : S × {x // P x} => if P v.1 then v.2.1 else v.1) x =
      if P y then (if P x then (Fintype.card {x // P x} : ℝ≥0∞)⁻¹ else 0) else if x = y then 1 else 0 := by
    rw [PMF.map_comp]
    by_cases h : P y
    · simp only [h, if_true, Function.comp_def, PMF.map_apply, PMF.uniformOfFintype_apply]
      by_cases k : P x
      · rw [if_pos k, tsum_eq_single ⟨x, k⟩ fun b hb => if_neg fun c => hb (Subtype.ext c.symm), if_pos rfl]
      · rw [if_neg k]; exact ENNReal.tsum_eq_zero.2 fun b => if_neg fun c : x = b.1 => k (c ▸ b.2)
    · simp only [h, if_false, Function.comp_def]
      rw [show (fun _ : {x // P x} => y) = Function.const _ y from rfl, PMF.map_const, PMF.pure_apply]
  simp only [PMF.bind_apply, e, PMF.uniformOfFintype_apply, ENNReal.tsum_mul_left]
  refine (congrArg _ ?_).trans (mul_one _)
  by_cases k : P x
  · have : ∀ y, (if P y then (if P x then (Fintype.card {x // P x} : ℝ≥0∞)⁻¹ else 0) else if x = y then 1 else 0) =
        Set.indicator {y | P y} (fun _ => (Fintype.card {x // P x} : ℝ≥0∞)⁻¹) y := fun y => by
      by_cases h : P y
      · simp [h, k]
      · have : x ≠ y := fun c => h (c ▸ k)
        simp [h, this]
    simp only [this]
    rw [← tsum_subtype]
    change ∑' _ : {x // P x}, _ = _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  · rw [tsum_eq_single x fun y hy => by simp [k, hy.symm]]; simp [k]

def Lasts (x : Stream) : Prop := 256 ≤ (taken x).length
abbrev Cells (V : Z → Type) : Z ⊕ Spot ⊕ Spot → Type := Two V (Two (fun _ => Stream) fun _ => Full)
def reading : Bool → (z : Spot ⊕ Z) → Prog (Z ⊕ Spot ⊕ Spot) (Cells V) (With V z)
  | true, .inl p => .ask (.inr (.inl p)) fun y => .ask (.inr (.inr p)) fun u => .ret (if Lasts y then u.1 else y)
  | false, .inl p => .ask (.inr (.inr p)) fun u => .ret u.1
  | _, .inr z => .ask (.inl z) .ret
def hits : Spot ⊕ Z → Prog (Z ⊕ Spot ⊕ Spot) (Cells V) Bool
  | .inl p => .ask (.inr (.inl p)) fun y => .ret (decide (¬ Lasts y))
  | .inr _ => .ret false
variable (ν : (z : Z) → PMF (V z))
def cellLaw : (z : Z ⊕ Spot ⊕ Spot) → PMF (Cells V z) := laws ν (laws (fun _ => unif Stream) fun _ => unif Full)
abbrev host : Hide.Host V (With V) (Cells V) :=
  ⟨Unit, cellLaw ν, pure (), fun z s => .ask (.inl z) fun v => .ret (v, s), fun b _ => reading b, fun _ => hits⟩
theorem host_ok : (host ν).Ok := by
  refine ⟨fun b _ p => ?_, fun _ p => ?_, fun g _ p h => ?_⟩
  · cases b <;> cases p <;> simp [reading, NoDraw]
  · cases p <;> simp [hits, NoDraw]
  · rcases p with p | z
    · have : Lasts (g (.inr (.inl p))) := by
        by_contra n
        have e : PMF.pure (decide (¬ Lasts (g (.inr (.inl p))))) = PMF.pure false := h
        have := congrArg (fun q : PMF Bool => q true) e
        simp [n] at this
      show PMF.pure (if Lasts (g (.inr (.inl p))) then _ else _) = PMF.pure _
      rw [if_pos this]
    · rfl
def first : Z ⊕ Spot ⊕ Spot → Bool | .inr (.inl _) => true | _ => false
theorem fresh {ρ : ℝ≥0∞} (rare : (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ ρ)
    (q : Prog (Z ⊕ Spot ⊕ Spot) (Cells V) (Option (Spot ⊕ Z))) (h : Law.Calls first q 0) (T : Tab (Cells V))
    (e : ∀ p, T (.inr (.inl p)) = none) : lazy (cellLaw ν) (q >>= fun o => o.elim (pure false) hits) T true ≤ ρ := by
  have mean {γ : Type} (p : PMF γ) (f : γ → PMF Bool) (k : ∀ b ∈ p.support, f b true ≤ ρ) : p.bind f true ≤ ρ := by
    rw [PMF.bind_apply]
    refine (ENNReal.tsum_le_tsum fun b => (show p b * f b true ≤ p b * ρ from ?_)).trans (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
    by_cases z : p b = 0
    · simp [z]
    · exact mul_le_mul_right (k b z) _
  induction q generalizing T with
  | ret o =>
    rcases o with _ | p | z
    · show (PMF.pure false) true ≤ _; simp
    · show lazy _ (.ask (.inr (.inl p)) fun y => .ret (decide (¬ Lasts y))) T true ≤ _
      rw [lazy_ask_none _ (e p)]
      refine le_trans (le_of_eq ?_) rare
      change ((unif Stream).map fun y => decide (¬ Lasts y)) true = _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext y; simp [Lasts]
    · show (PMF.pure false) true ≤ _; simp
  | draw p k ih => exact mean p _ fun b hb => ih b (h b hb) T e
  | ask z k ih =>
    have nz : ∀ p, z ≠ .inr (.inl p) := fun p c => by subst c; exact absurd h.1 (by simp [first])
    have h' (r) : Law.Calls first (k r) 0 := Law.calls_mono (h.2 r) (Nat.sub_le ..)
    show lazy _ (.ask z fun r => k r >>= _) T true ≤ _
    cases c : T z with
    | some v => rw [lazy_ask_some _ c]; exact ih v (h' v) T e
    | none =>
      rw [lazy_ask_none _ c]
      exact mean _ _ fun v _ => ih v (h' v) _ fun p => (update_of_ne (nz p).symm ..).trans (e p)
def answers (b : Bool) : (c : Hide.Call Z (Spot ⊕ Z)) → Prog (Z ⊕ Spot ⊕ Spot) (Cells V) (c.Reply V (With V))
  | .send z => .ask (.inl z) .ret | .ask p | .look p => reading b p
theorem serve_host (b : Bool) (D : Hide.Player V (With V) α) :
    D.serve ((host ν).answer b) () = (·, ()) <$> D.via (answers b) := by
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    have e : (host ν).answer b x () = (·, ()) <$> answers b x := by cases x <;> rfl
    show ((host ν).answer b x () >>= fun y => (k y.1).serve _ y.2) = (·, ()) <$> (answers b x >>= fun y => (k y).via _)
    simp only [e, _root_.map_bind, bind_map_left, ih]
theorem chance_eq (b : Bool) (D : Hide.Player V (With V) α) (out : α → Prog _ (Cells V) Bool) :
    Hide.chance (host ν) b D (fun a _ => out a) = (lazy (cellLaw ν) (D.via (answers b) >>= out) (fun _ => none) true).toReal := by
  unfold Hide.chance
  show (lazy _ (D.serve ((host ν).answer b) () >>= fun r => out r.1) _ true).toReal = _
  rw [serve_host, bind_map_left]
theorem host_hidden {μ : ℝ} (m : 0 ≤ μ) (rare : (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal μ) :
    Hide.Hidden (host ν) μ := fun P => by
  refine (le_of_eq (chance_eq ν false P fun o => o.elim (pure false) hits)).trans (ENNReal.toReal_le_of_le_ofReal m (fresh ν rare _ ?_ _ fun _ => rfl))
  induction P with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with z | (p | z) | (p | z) <;> exact ⟨le_rfl, fun _ => ih _⟩
theorem law_true (p : Prog (Spot ⊕ Z) (With V) β) :
    lazy (cellLaw ν) (p.via (reading true)) (fun _ => none) = lazy (laws (fun _ => unif Stream) ν) p fun _ => none := by
  let m : (z : Spot ⊕ Z) → Two V (fun _ : Spot => Stream × Full) z.swap → With V z :=
    fun | .inl _ => fun v => if Lasts v.1 then v.2.1 else v.1 | .inr _ => id
  have a := tables.1 _ _ β (With V) (Two V fun _ : Spot => Stream × Full) (laws (fun _ => unif Stream) ν)
    (laws ν fun _ => (unif Stream).bind fun y => (unif Full).map (y, ·)) Sum.swap m p Sum.swap_leftInverse.injective
    fun | .inl _ => @mix Stream _ _ Lasts (inferInstance : Fintype Full) (inferInstance : Nonempty Full) | .inr _ => PMF.map_id _
  rw [← a, ← tables.2.2.1, via_via]
  congr 2; funext z; cases z <;> rfl
theorem law_false (p : Prog (Spot ⊕ Z) (With V) β) :
    lazy (cellLaw ν) (p.via (reading false)) (fun _ => none) = lazy (laws (fun _ => unif Full) ν)
      (p.via (R' := Kept V) fun | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret) fun _ => none := by
  let e : Spot ⊕ Z → Z ⊕ Spot ⊕ Spot := Sum.elim (.inr <| .inr ·) .inl
  let m : (z : Spot ⊕ Z) → Cells V (e z) → Kept V z := fun | .inl _ => id | .inr _ => id
  rw [← tables.1 _ _ β (Kept V) (Cells V) (laws (fun _ => unif Full) ν) (cellLaw ν) e m _
    (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _, via_via]
  congr 2; funext z; cases z <;> rfl
end Common.ExpandA.Short
