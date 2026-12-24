import Ml87.Glaze.Centred.Proof.Plants.WritesPlain
-- A copy of `Glaze.Centred.Proof.Plants.WritesReads` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: reads of the table -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

section World
variable {E : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)} {V : Bool → ℝ≥0∞} {s : σ}
theorem val_read {y : Chan π Γ} (w : Low π Γ R₀) (f : w.Ans → y.Ans) (c : direct y = false) (o : b.Open C R₀ y) (e : code C 5 z u y b = (fun a => (f a, b)) <$> low w)
    (F : y.Ans × Safe π Γ R₀ × σ → ℝ≥0∞) : val (world C 5 z u H) V (call (R := Sub.Ans RE) (.safe y)) F ((b, T), s) =
      mean (ro Low.law w T) fun r => F (f r.1, (b, r.2), s) := by
  rw [val_call]
  simp only [world, if_pos o, mean_map, step_code y c, e, lawWith_map, low, lawWith_call]; rfl
theorem val_put {k w} (o : b.Open C R₀ (.put k w)) (F : Unit × Safe π Γ R₀ × σ → ℝ≥0∞) :
    val (world C 5 z u H) V (call (R := Sub.Ans RE) (.safe (.put k w))) F ((b, T), s) = F ((), (b, written w T), s) := by
  rw [val_call]; simp only [world, if_pos o, mean_map, step, mean_pure]; rfl
theorem val_peek (F : _ × Safe π Γ R₀ × σ → ℝ≥0∞) :
    val (world C 5 z u H) V (call (R := Sub.Ans RE) (.safe .peek)) F ((b, T), s) = F (shown T, (b, T), s) := by
  rw [val_call]; simp only [world, if_pos (show b.Open C R₀ .peek from trivial), mean_map, step, mean_pure]; rfl
end World
variable {s : Outer D R}
theorem val_stop {v} {F : α × _ → ℝ≥0∞} {t} : val (under test C n Qr 5 z u X) early₁ (stop v : Code π D R α) F t = early₁ v := by
  rw [stop, val_map, val_call]; simp [world]
theorem early_false : early₁ false = 0 := ind_neg (by simp)
variable (test C n Qr z u X) in
/-- The program reads the table as `p` does. -/
def Reads (b : Notes π Γ.ρ) (c : Code π D R α) (p : OnLow π Γ R₀ α) : Prop := ∀ T s F,
  val (under test C n Qr 5 z u X) early₁ c F ((b, T), s) = mean (lawWith (ro Low.law) p T) fun r => F (r.1, (b, r.2), s)
namespace Reads
variable {c : Code π D R α} {p : OnLow π Γ R₀ α}
theorem pure (a : α) : Reads (D := D) test C n Qr z u X b (pure a) (pure a) := fun _ _ _ => by rw [val_pure, mean_lawWith_pure]
theorem bind (h : Reads test C n Qr z u X b c p) {f : α → Code π D R β} {g} (h' : ∀ a, Reads test C n Qr z u X b (f a) (g a)) :
    Reads test C n Qr z u X b (c >>= f) (p >>= g) := fun T s F => by
  rw [val_seq, h, mean_lawWith_seq]; exact congrArg _ (funext fun r => h' r.1 r.2 s F)
theorem map (h : Reads test C n Qr z u X b c p) (f : α → β) : Reads test C n Qr z u X b (f <$> c) (f <$> p) :=
  h.bind (f := fun a => Pure.pure (f a)) (g := fun a => Pure.pure (f a)) fun _ => pure _
theorem each {k : ℕ} {f : Fin k → Code π D R α} {g} (h : ∀ j, Reads test C n Qr z u X b (f j) (g j)) : Reads test C n Qr z u X b (each k f) (each k g) := by
  induction k with
  | zero => exact pure _
  | succ k ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
theorem across [Fintype ι] {f : ι → Code π D R α} {g} (h : ∀ j, Reads test C n Qr z u X b (f j) (g j)) : Reads test C n Qr z u X b (across f) (across g) :=
  (each fun _ => h _).map _
theorem pub (y : Ora₅ π Γ.ρ) : Reads (D := D) test C n Qr z u X b (pub y) (low (.pub y)) := fun T s F => by
  rw [low, lawWith_call]; exact val_read (y := .pub y) (.pub y) id rfl trivial rfl F
theorem root {cm sid G} (h : i ∉ C) (e : (b.sec (i, cm)).sid = some sid) (g : ¬ Disjoint G C) :
    Reads (D := D) test C n Qr z u X b (safe (.root i cm G)) (low (.pub (.root sid G (among (b.sec (i, cm)).seeds G)))) := fun T s F => by
  have o : b.Open C R₀ (.root i cm G) := ⟨h, by simp [e], g⟩
  obtain rfl : (b.sec (i, cm)).sid.getD 0 = sid := by rw [e]; rfl
  rw [low, lawWith_call]; exact val_read (y := .root i cm G) (.pub (.root _ G _)) id rfl o rfl F
theorem use {cm sid y} (o : b.Open C R₀ (.use i cm y)) (e : (b.sec (i, cm)).sid = some sid) :
    Reads (D := D) test C n Qr z u X b (safe (.use i cm y)) (low (.cell sid y)) := fun T s F => by
  obtain rfl : (b.sec (i, cm)).sid.getD 0 = sid := by rw [e]; rfl
  rw [low, lawWith_call]; exact val_read (y := .use i cm y) (.cell _ y) id rfl o rfl F
end Reads
variable (test C n Qr z u X) in
/-- The program finds all its values in the table. -/
def Hit (b : Notes π Γ.ρ) (T : Cells π Γ R₀) (c : Code π D R α) (a : α) : Prop := ∀ s F, val (under test C n Qr 5 z u X) early₁ c F ((b, T), s) = F (a, (b, T), s)
namespace Hit
variable {c : Code π D R α} {a : α}
theorem pure (a : α) : Hit (D := D) test C n Qr z u X b T (pure a) a := fun _ _ => val_pure _
theorem bind (h : Hit test C n Qr z u X b T c a) {f : α → Code π D R β} {a'} (h' : Hit test C n Qr z u X b T (f a) a') : Hit test C n Qr z u X b T (c >>= f) a' :=
  fun s F => by rw [val_seq, h]; exact h' s F
theorem map (h : Hit test C n Qr z u X b T c a) (f : α → β) : Hit test C n Qr z u X b T (f <$> c) (f a) := h.bind (f := fun a => Pure.pure (f a)) (pure _)
theorem each {k : ℕ} {f : Fin k → Code π D R α} {v} (h : ∀ j, Hit test C n Qr z u X b T (f j) (v j)) : Hit test C n Qr z u X b T (each k f) v := by
  induction k with
  | zero => exact Subsingleton.elim v Fin.elim0 ▸ pure _
  | succ k ih => exact (h 0).bind ((ih fun j => h j.succ).bind (Fin.cons_self_tail v ▸ pure _))
theorem across [Fintype ι] {f : ι → Code π D R α} {v : ι → α} (h : ∀ j, Hit test C n Qr z u X b T (f j) (v j)) : Hit test C n Qr z u X b T (across f) v := by
  have := (each (v := fun k => v ((Fintype.equivFin ι).symm k)) fun k => h _).map (· ∘ Fintype.equivFin ι)
  rwa [show (fun k => v ((Fintype.equivFin ι).symm k)) ∘ Fintype.equivFin ι = v from funext fun k => by simp] at this
theorem of {w : Low π Γ R₀} {c : Code π D R w.Ans} (h : Reads test C n Qr z u X b c (low w)) {a} (e : T w = some a) : Hit test C n Qr z u X b T c a :=
  fun s F => by rw [h, low, lawWith_call, ro_some _ e, mean_pure]
end Hit

/-! ## Cells that are filled early -/
theorem fills_run {W : Cells π Γ R₀ → ℝ≥0∞} (hW : Fills W) {p : OnLow π Γ R₀ α} (hp : p.Calls (fun y => decide (¬ Lazy y)) 0) (T) :
    W T = mean (lawWith (ro Low.law) p T) fun r => W r.2 := by
  induction p generalizing T with
  | ret a => simp [lawWith]
  | draw d k ih => simp only [lawWith, mean_bind]; exact (mean_const d _).symm.trans (congrArg _ (funext fun a => ih a (hp a) T))
  | ask y k ih =>
    obtain ⟨j, hk⟩ := q_ask hp
    simp only [lawWith, mean_bind]
    rcases e : T y with _ | v
    · rw [ro_none _ e, mean_map, hW y T (by simpa using j) e]; exact congrArg _ (funext fun v => ih v (hk v) _)
    · rw [ro_some _ e, mean_pure]; exact ih v (hk v) T
theorem ro_stays {y w : Low π Γ R₀} {a} (e : T w = some a) : ∀ r ∈ (ro Low.law y T).support, r.2 w = some a := fun r hr => by
  by_cases c : w = y
  · subst c; rw [(mem_ro _ hr).1, update_self, (mem_ro _ hr).2 a e]
  · rw [(mem_ro _ hr).1, update_of_ne c, e]
theorem each_holds {k : ℕ} {f : Fin k → OnLow π Γ R₀ α} {P : Fin k → α → Cells π Γ R₀ → Prop} (h : ∀ j T, ∀ r ∈ (lawWith (ro Low.law) (f j) T).support, P j r.1 r.2)
    (mono : ∀ j a T T', P j a T → (∀ w v, T w = some v → T' w = some v) → P j a T') :
    ∀ r ∈ (lawWith (ro Low.law) (each k f) T).support, ∀ j, P j (r.1 j) r.2 := by
  induction k generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ k ih =>
    intro r hr j
    simp only [each_succ, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, ha, v, hv, rfl⟩ := hr
    cases j using Fin.cases with
    | zero => exact mono _ _ _ _ (h 0 T a ha) fun w x e => lawWith_inv (Inv := fun T => T w = some x) (fun _ _ => ro_stays) _ e v hv
    | succ j => exact ih (fun j => h j.succ) (fun j => mono j.succ) v hv j
/-- A family of empty cells, at most one for each index, may be drawn at once. -/
theorem fill_family [Fintype ι] {W : Cells π Γ R₀ → ℝ≥0∞} (hW : Fills W) (law : ι → PMF β) (place : Low π Γ R₀ → Option ι) (T : Cells π Γ R₀)
    (full : (ι → β) → Cells π Γ R₀) (off : ∀ b c, place c = none → full b c = T c)
    (one : ∀ i, (∀ b c, place c = some i → full b c = T c) ∨ ∃ (c₀ : Low π Γ R₀) (f : β → c₀.Ans), Lazy c₀ ∧ T c₀ = none ∧ place c₀ = some i ∧
      c₀.law = (law i).map f ∧ (∀ b, full b c₀ = some (f (b i))) ∧ ∀ b c, place c = some i → c ≠ c₀ → full b c = T c) :
    W T = mean (indep law) fun b => W (full b) := by
  let lay (A : Finset ι) (b : ι → β) : Cells π Γ R₀ := fun c => if ∃ i ∈ A, place c = some i then full b c else T c
  have loc (b j a c i) (h : place c = some i) (ne : i ≠ j) : full (update b j a) c = full b c := by
    rcases one i with e | ⟨c₀, f, -, -, -, -, e, e'⟩
    · rw [e _ c h, e _ c h]
    · by_cases x : c = c₀
      · subst x; rw [e, e, update_of_ne ne]
      · rw [e' _ c h x, e' _ c h x]
  have other (A : Finset ι) (j) (b a c) (h : place c ≠ some j) : lay (insert j A) (update b j a) c = lay A b c := by
    by_cases x : ∃ i ∈ A, place c = some i
    · obtain ⟨i, m, e⟩ := x
      simp only [lay, if_pos (⟨i, mem_insert_of_mem m, e⟩ : ∃ i ∈ insert j A, place c = some i), if_pos (⟨i, m, e⟩ : ∃ i ∈ A, place c = some i)]
      exact loc b j a c i e fun y => h (y ▸ e)
    · have : ¬ ∃ i ∈ insert j A, place c = some i := fun ⟨i, m, e⟩ => (mem_insert.1 m).elim (fun y => h (y ▸ e)) fun y => x ⟨i, y, e⟩
      simp only [lay, if_neg x, if_neg this]
  have all (A : Finset ι) : W T = mean (indep law) fun b => W (lay A b) := by
    induction A using Finset.induction_on with
    | empty => simp [lay]
    | insert j A hj ih =>
      rw [ih, anew_indep law j fun b => W (lay (insert j A) b), mean_comm (law j)]
      refine congrArg _ (funext fun b => ?_)
      have here (a c) (h : place c = some j) : lay (insert j A) (update b j a) c = full (update b j a) c := if_pos ⟨j, mem_insert_self .., h⟩
      have before (c) (h : place c = some j) : lay A b c = T c := if_neg fun ⟨i, m, e⟩ => hj (Option.some.inj (h.symm.trans e) ▸ m)
      rcases one j with e | ⟨c₀, f, lz, free, pl, lw, e, e'⟩
      · refine (mean_const (law j) _).symm.trans (congrArg _ (funext fun a => congrArg W (funext fun c => ?_)))
        by_cases h : place c = some j
        · rw [here a c h, before c h, e _ c h]
        · rw [other A j b a c h]
      · rw [hW c₀ _ lz ((before c₀ pl).trans free), lw, mean_map]
        refine congrArg _ (funext fun a => congrArg W (funext fun c => ?_))
        by_cases x : c = c₀
        · subst x; rw [update_self, here a _ pl, e, update_self]
        · rw [update_of_ne x]
          by_cases h : place c = some j
          · rw [here a c h, before c h, e' _ c h x]
          · rw [other A j b a c h]
  rw [all univ]
  refine congrArg _ (funext fun b => congrArg W (funext fun c => ?_))
  rcases h : place c with _ | i
  · simp only [lay, h, reduceCtorEq, and_false, exists_false, if_false, off b c h]
  · exact if_pos ⟨i, mem_univ _, h⟩

end Glaze.Game.Generated.Plants.Writing
