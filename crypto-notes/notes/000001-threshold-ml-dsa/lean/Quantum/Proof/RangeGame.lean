import Quantum.Proof.RangeGameCells
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The bound of the game SmallRange for a tree on its calls -/
noncomputable section
namespace Quantum.Range
open Classical Common
open scoped ENNReal
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P)

/-- The indicator of the output some true. -/
def won (a : Option Bool) : ℝ≥0∞ := @ite _ (a = some true) (propDecidable _) 1 0
instance cellFintype : (c : X ⊕ P × Y) → Fintype (SmallRange.Cell X Y Z c)
  | .inl _ => inferInstanceAs (Fintype Y) | .inr c => inferInstanceAs (Fintype (Z c.1))
instance cellNonempty : (c : X ⊕ P × Y) → Nonempty (SmallRange.Cell X Y Z c)
  | .inl _ => inferInstanceAs (Nonempty Y) | .inr c => inferInstanceAs (Nonempty (Z c.1))
theorem cellLaw_eq : (cellLaw : (c : X ⊕ P × Y) → PMF (SmallRange.Cell X Y Z c)) = fun c => unif _ := by
  funext c; cases c <;> rfl
variable (C : Finset X)
/-- The answers that a table on C gives. -/
def answers (u : (x : C) → Y × Z (s x)) (c : Probe X) : Y × Z (s c.point) :=
  if h : c.point ∈ C then u ⟨c.point, h⟩ else Classical.arbitrary _
/-- The chance of D on a table on C. -/
def value (D : Prog (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)) (u : (x : C) → Y × Z (s x)) : ℝ≥0∞ :=
  mean (table (answers s C u)) D () fun y => won y.1
theorem value_le (D : Prog (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)) (u) : value s C D u ≤ 1 :=
  mean_le_one _ _ _ _ fun y => by unfold won; split <;> simp
variable {s C} {F : Finset (Probe X)} {D : Prog (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)}
theorem fixed_value {W : Type} {V : W → Type} (hF : ∀ c ∈ F, c.point ∈ C) (hD : Within (fun _ => Set.univ) F D)
    (v : (z : W) → V z) (g : (c : Probe X) → Prog W V (Y × Z (s c.point))) (g' : (c : Probe X) → Y × Z (s c.point))
    (h : ∀ c, fixed v (g c) = .pure (g' c)) (u : (x : C) → Y × Z (s x)) (hu : ∀ c h, u ⟨c.point, h⟩ = g' c) :
    ∑' a, fixed v (through g D) a * won a = value s C D u := by
  rw [fixed_through v g g' h, tsum_map, value, mean, table_congr (g' := answers s C u) (fun c hc => ?_) hD]
  rw [answers, dif_pos (hF c hc), hu]
theorem world_false (hT : Tables) (hF : ∀ c ∈ F, c.point ∈ C) (hD : Within (fun _ => Set.univ) F D) :
    (mean (lazyHost (fun _ => unif _) (plainCall s)) D (fun _ => none) fun y => won y.1).toReal =
      avg fun u => (value s C D u).toReal := by
  rw [mean_lazyHost]
  exact tables_named hT (V := fun x => Y × Z (s x)) (fun x : C => x.1) Subtype.val_injective _
    (fun _ mem => within_through (g := plainCall s) (fun c hc => And.intro (mem ⟨c.point, hF c hc⟩) fun _ _ => trivial) hD)
    won (value s C D)
    (fun u => ne_top_of_le_ne_top ENNReal.one_ne_top (value_le s C D u))
    fun v => fixed_value hF hD v (plainCall s) (fun c => v c.point) (fun c => rfl) _ fun c h => rfl
variable (s C) in
/-- The stem of a point of C, among the stems of C. -/
def stemIn (x : C) : C.image s := ⟨s x, Finset.mem_image_of_mem s x.2⟩
variable (s C) in
/-- The cells that world true can read for points of C. -/
def cells : C ⊕ C.image s × Y → X ⊕ P × Y | .inl x => .inl x.1 | .inr c => .inr (c.1.1, c.2)
theorem cells_inj : Function.Injective (cells s C : C ⊕ C.image s × Y → _) := by
  rintro (x | ⟨p, y⟩) (x' | ⟨p', y'⟩) h <;> simp only [cells, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact congrArg _ (Subtype.ext h)
  · exact congrArg _ (Prod.ext (Subtype.ext h.1) h.2)
theorem world_true (hT : Tables) (hF : ∀ c ∈ F, c.point ∈ C) (hD : Within (fun _ => Set.univ) F D) :
    (mean (lazyHost cellLaw (factoredCall s)) D (fun _ => none) fun y => won y.1).toReal =
      avg fun w : (C → Y) × ((c : C.image s × Y) → Z c.1.1) =>
        (value s C D fun x => (w.1 x, w.2 (stemIn s C x, w.1 x))).toReal := by
  rw [mean_lazyHost, cellLaw_eq]
  refine (tables_named hT (V := SmallRange.Cell X Y Z) (cells s C) cells_inj _
    (fun _ mem => within_through (g := factoredCall s) (fun c hc => And.intro (mem (.inl ⟨c.point, hF c hc⟩)) fun y _ =>
      And.intro (mem (.inr (stemIn s C ⟨c.point, hF c hc⟩, y))) fun _ _ => trivial) hD) won
    (fun u => value s C D fun x => (u (.inl x), u (.inr (stemIn s C x, u (.inl x)))))
    (fun u => ne_top_of_le_ne_top ENNReal.one_ne_top (value_le s C D _))
    fun v => fixed_value hF hD v (factoredCall s) (fun c => (v (.inl c.point), v (.inr (s c.point, v (.inl c.point))))) (fun c => rfl) _
      fun c h => rfl).trans ?_
  exact avg_move (Equiv.sumPiEquivProdPi fun c => SmallRange.Cell X Y Z (cells s C c))
      fun w : (C → Y) × ((c : C.image s × Y) → Z c.1.1) =>
        (value s C D fun x => (w.1 x, w.2 (stemIn s C x, w.1 x))).toReal
theorem toReal_near {a b : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η) (ha : a ≤ 1) (h : b ≤ a ∧ a ≤ b + .ofReal η) :
    b.toReal ≤ a.toReal ∧ a.toReal ≤ b.toReal + η := by
  have a1 : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have b1 : b ≠ ⊤ := ne_top_of_le_ne_top a1 h.1
  refine ⟨ENNReal.toReal_mono a1 h.1, (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨b1, ENNReal.ofReal_ne_top⟩) h.2).trans_eq ?_⟩
  rw [ENNReal.toReal_add b1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη]
theorem plain_noDraw {Q β : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R β} {j : ℕ} (h : Law.Plain o f j) : NoDraw f := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2.2 r)
theorem game_of (hP : FinitePart) (hT : Tables) (hD : Degree) (hC : Core) : Game := by
  intro X P Y Z _ _ _ _ s S t a J q d N ψ ht hψ
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨t', F, hW, hcaps, -, hm⟩ := hP _ Bool _ S t (fun _ => Set.univ) (.ofReal η) ψ (fun _ => Set.toFinite _)
    (ENNReal.ofReal_pos.2 hη) ⟨_, _, q, d, N, ht, fun f hf => plain_noDraw hf⟩
  let C : Finset X := F.image Probe.point
  have hF : ∀ c ∈ F, c.point ∈ C := fun c hc => Finset.mem_image_of_mem _ hc
  have hw := within_shadow hW ψ
  have deg : Deg (2 * J * q + N) fun u => (value s C (t'.shadow ψ) u).toReal :=
    hD _ C (Option Bool) _ (fun x => Y × Z (s x)) S t' F a J q d N (answers s C) ψ (· = some true)
      (fun c hc => ⟨⟨c.point, hF c hc⟩, fun u u' e => by rw [answers, answers, dif_pos (hF c hc), dif_pos (hF c hc), e]⟩)
      hW (hcaps _ _ _ _ _ ht) hψ
  have core := hC C (C.image s) Y (fun p => Z p.1) (stemIn s C) _ _
    (fun u => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using value_le s C _ u)⟩) deg
  have cut {σ : Type} : (fun y : Option Bool × σ => y.1.elim 0 fun a => yes (a, y.2)) = fun y => won y.1 := by
    funext y; rcases y with ⟨_ | _ | _, _⟩ <;> simp [yes, won]
  have near {σ : Type} (host : (c : Probe X) → σ → PMF ((Y × Z (s c.point)) × σ)) (u : σ) :=
    toReal_near hη.le (mean_le_one host (t.shadow ψ) u yes yes_le)
      ((hm σ host u yes fun _ _ _ _ => trivial).imp id fun h => h yes_le)
  have n0 := near (lazyHost (fun _ => unif _) (plainCall s)) fun _ => none
  have n1 := near (lazyHost cellLaw (factoredCall s)) fun _ => none
  rw [cut, world_false hT hF hw] at n0
  rw [cut, world_true hT hF hw] at n1
  rw [SmallRange.gap, chance_true, chance_false]
  push_cast at core
  have core' : |(avg fun w : (C → Y) × ((c : C.image s × Y) → Z c.1.1) =>
      (value s C (t'.shadow ψ) fun x => (w.1 x, w.2 (stemIn s C x, w.1 x))).toReal) -
      avg fun u => (value s C (t'.shadow ψ) u).toReal| ≤ Real.pi ^ 2 * (2 * J * q + N) ^ 3 / (3 * Fintype.card Y) := by
    have e {Ω : Type} (i i' : Fintype Ω) (f : Ω → ℝ) : @avg Ω i f = @avg Ω i' f := by rw [Subsingleton.elim i i']
    exact (congrArg abs (congrArg₂ (· - ·) (e _ _ _) (e _ _ _))).trans_le core
  have := abs_le.1 core'
  exact abs_le.2 ⟨by linarith [this.1, n0.2, n1.1], by linarith [this.2, n0.1, n1.2]⟩
theorem game (_ : Formed) (hP : FinitePart) (hT : Tables) (hD : Degree) (hC : Core) : Game := game_of hP hT hD hC
end Quantum.Range
