import Ml87.Glaze.Centred.Proof.Plants.Fine
import Ml87.Glaze.Centred.Proof.Plants.Early
-- A copy of `Glaze.Centred.Proof.Plants.ForgesTools` at the constants of ML-DSA-87.
/-! # Forged tags: redraws, loops and programs that follow each other -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Forging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β α' β' : Type}

/-! ## Draws -/
/-- Some places of a uniform value may be drawn anew. -/
theorem mean_redraw {Ω V : Type} [Fintype Ω] [Nonempty Ω] [Fintype V] [Nonempty V] (put : V → Ω → Ω) (back : Ω → V → V)
    (h : ∀ ω v, put (back ω v) (put v ω) = ω ∧ back (put v ω) (back ω v) = v) (F : Ω → ℝ≥0∞) :
    mean (Common.unif Ω) F = mean (Common.unif V) fun v => mean (Common.unif Ω) fun ω => F (put v ω) := by
  have inv : Involutive fun p : V × Ω => (back p.2 p.1, put p.1 p.2) := fun p => Prod.ext (h ..).2 (h ..).1
  have := mean_unif_equiv inv.toPerm fun p => F p.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (mean_const (Common.unif V) _).symm.trans this.symm
/-- The draws of a loop may come first. -/
theorem hoist {Q Y : Type} {V : Q → Type} [Fintype Y] [Nonempty Y] {n : ℕ} (f : Fin n → Y → Prog Q V α) :
    (each n fun j => sample (Common.unif Y) >>= f j).Same (sample (Common.unif (Fin n → Y)) >>= fun v => each n fun j => f j (v j)) := by
  rw [unif_pi]
  induction n with
  | zero => exact Prog.Same.symm (Prog.Same.sample_pure _ fun v : Fin 0 → Y => each 0 fun j => f j (v j))
  | succ n ih =>
    refine .trans ?_ (Prog.Same.symm (Prog.Same.sample_bind (Common.unif Y) _ _))
    rw [each_succ, bind_assoc]
    refine .right _ fun y => .trans ?_ (Prog.Same.symm (Prog.Same.sample_map (each n fun _ => Common.unif Y) (fun v : Fin n → Y => (Fin.cons y v : Fin (n + 1) → Y))
      fun v => each (n + 1) fun j => f j (v j)))
    refine .trans (.right _ fun a => (ih fun j => f j.succ).left _) ?_
    simp only [bind_assoc, each_succ, Fin.cons_zero, Fin.cons_succ]
    exact Prog.Same.symm (Prog.Same.sample_comm _ _ _)
theorem each_same {Q : Type} {V : Q → Type} {n : ℕ} {f f' : Fin n → Prog Q V α} (h : ∀ j, (f j).Same (f' j)) : (each n f).Same (each n f') := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).left _
theorem guess (v : B32) : mean (Common.unif B32) (fun b => ind (b = v)) = 1 / 2 ^ 256 := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 32 = 2 ^ 256 by norm_num,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-! ## The points under keys, all drawn -/
instance : Finite (Locked Γ R₀) := Finite.of_injective (fun c : Locked Γ R₀ => match c with
  | .pad i j cm x => ((0 : Fin 3), i, j, cm, x, (0 : Box Γ.ρ), (0 : Dig)) | .tag i j cm x b => (1, i, j, cm, x, b, 0) | .same s i j x r => (2, i, j, s, x, 0, r))
  fun a b e => by cases a <;> cases b <;> simp_all
instance (c : Locked Γ R₀) : Fintype c.Ans := by cases c <;> exact inferInstance
instance (c : Locked Γ R₀) : Nonempty c.Ans := by cases c <;> exact inferInstance
abbrev Cells (Γ : Setting) (R₀ : ℕ) := (c : Locked Γ R₀) → c.Ans
instance : Fintype (Cells Γ R₀) := Fintype.ofFinite _
abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
abbrev cells (Γ : Setting) (R₀ : ℕ) : PMF (Cells Γ R₀) := Common.unif _
theorem law_lock (c : Locked Γ R₀) : Low.law (π := π) (.lock c) = Common.unif c.Ans := by cases c <;> rfl
theorem mean_update (c : Locked Γ R₀) (F : Cells Γ R₀ → ℝ≥0∞) :
    mean (cells Γ R₀) F = mean (Common.unif c.Ans) fun v => mean (cells Γ R₀) fun ω => F (update ω c v) :=
  mean_redraw (fun v ω => update ω c v) (fun ω _ => ω c) (fun ω v => by simp) F
/-- The table with the values `g` at the points of `S`. -/
def lay (S : Finset (Locked Γ R₀)) (g : Cells Γ R₀) (T : Table π Γ R₀) : Table π Γ R₀ | .lock c => if c ∈ S then some (g c) else none | y => T y
def fill (g : Cells Γ R₀) (T : Table π Γ R₀) : Table π Γ R₀ | .lock c => some (g c) | y => T y
theorem early {V : Table π Γ R₀ → ℝ≥0∞} (h : ∀ c T, V T = mean (ro Low.law (.lock c) T) fun r => V r.2) :
    V (fun _ => none) = mean (cells Γ R₀) fun ω => V (fill ω fun _ => none) := by
  have := Fintype.ofFinite (Locked Γ R₀)
  have main (S : Finset (Locked Γ R₀)) : V (fun _ => none) = mean (cells Γ R₀) fun ω => V (lay S ω fun _ => none) := by
    induction S using Finset.induction_on with
    | empty => exact (mean_const ..).symm.trans (congrArg _ (funext fun ω => congrArg V (funext fun y => by cases y <;> rfl)))
    | insert c S hc ih =>
      rw [ih, mean_update c fun ω => V (lay (insert c S) ω _), mean_comm]
      refine congrArg _ (funext fun ω => ?_)
      rw [h c, ro_none _ (if_neg hc), mean_map, law_lock]
      refine congrArg _ (funext fun v => congrArg V (funext fun y => ?_))
      by_cases e : y = .lock c
      · subst e; simp [lay]
      · refine (update_of_ne e ..).trans ?_
        rcases y with _ | d | _ | _ <;> try rfl
        have : d ≠ c := fun e' => e (e' ▸ rfl)
        simp [lay, this]
  exact (main univ).trans (congrArg _ (funext fun ω => congrArg V (funext fun y => by cases y <;> simp [lay, fill])))
/-- The program with the points under keys read from `g`. -/
def fixedAt (g : Cells Γ R₀) (q : OnLow π Γ R₀ α) : OnLow π Γ R₀ α := q.via fun | .lock c => pure (g c) | y => low y
theorem mean_fill (g : Cells Γ R₀) (q : OnLow π Γ R₀ α) (T : Table π Γ R₀) (F : α × Table π Γ R₀ → ℝ≥0∞) :
    mean (lawWith (ro Low.law) q (fill g T)) F = mean (lawWith (ro Low.law) (fixedAt g q) T) fun r => F (r.1, fill g r.2) := by
  induction q generalizing T with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, T) fun r => F (r.1, fill g r.2)).symm
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b T)).trans (mean_bind ..).symm)
  | ask y k ih =>
    have other (y : Low π Γ R₀) (k : y.Ans → OnLow π Γ R₀ α) (ih : ∀ a T, mean (lawWith (ro Low.law) (k a) (fill g T)) F =
        mean (lawWith (ro Low.law) (fixedAt g (k a)) T) fun r => F (r.1, fill g r.2)) (e : fill g T y = T y) (ne : ∀ c, .lock c ≠ y) :
        mean (lawWith (ro Low.law) (.ask y k) (fill g T)) F = mean (lawWith (ro Low.law) (low y >>= fun a => fixedAt g (k a)) T) fun r => F (r.1, fill g r.2) := by
      rw [low, mean_lawWith_call_seq, Prog.ask_eq, mean_lawWith_call_seq]
      rcases t : T y with _ | v
      · rw [ro_none _ t, ro_none _ (e.trans t), mean_map, mean_map]
        refine congrArg _ (funext fun v => .trans ?_ (ih v _))
        congr 2; funext y'
        by_cases e' : y' = y
        · subst e'; cases y' <;> first | exact (ne _ rfl).elim | simp [fill]
        · refine (update_of_ne e' ..).trans ?_; cases y' <;> simp only [fill, update_of_ne e']
      · rw [ro_some _ t, ro_some _ (e.trans t), mean_pure, mean_pure]; exact ih v T
    cases y with
    | lock c => rw [Prog.ask_eq, mean_lawWith_call_seq, ro_some (z := Low.lock c) (T := fill g T) (v := g c) _ rfl, mean_pure]; exact ih _ T
    | _ => exact other _ k ih rfl fun _ => by simp

/-! ## Programs that follow each other -/
/-- The table keeps what `T₀` holds. -/
def Ext (T₀ T : Table π Γ R₀) : Prop := ∀ y v, T₀ y = some v → T y = some v
theorem Ext.run {T₀ T : Table π Γ R₀} (h : Ext T₀ T) (q : OnLow π Γ R₀ α) : ∀ r ∈ (lawWith (ro Low.law) q T).support, Ext T₀ r.2 :=
  lawWith_inv (Inv := Ext T₀) (fun y T h r hr y' v e => by
    obtain ⟨a, b⟩ := mem_ro _ hr
    rw [a]; by_cases e' : y' = y
    · subst e'; rw [update_self, b v (h _ _ e)]
    · rw [update_of_ne e', h _ _ e]) q h
/-- From each table that keeps `T₀`, the programs end with one table and with results in the relation `L`. -/
def Tracks (T₀ : Table π Γ R₀) (L : α → β → Prop) (c : OnLow π Γ R₀ α) (c' : OnLow π Γ R₀ β) : Prop :=
  ∀ T F G, Ext T₀ T → (∀ a b T', Ext T₀ T' → L a b → F (a, T') ≤ G (b, T')) → mean (lawWith (ro Low.law) c T) F ≤ mean (lawWith (ro Low.law) c' T) G
namespace Tracks
variable {T₀ : Table π Γ R₀} {L : α → β → Prop} {L' : α' → β' → Prop} {c : OnLow π Γ R₀ α} {c' : OnLow π Γ R₀ β}
theorem pure {a b} (h : L a b) : Tracks T₀ L (pure a) (pure b) := fun T _ _ e l => by simpa only [mean_lawWith_pure] using l _ _ T e h
theorem bind (h : Tracks T₀ L c c') {f : α → OnLow π Γ R₀ α'} {f' : β → OnLow π Γ R₀ β'} (h' : ∀ a b, L a b → Tracks T₀ L' (f a) (f' b)) :
    Tracks T₀ L' (c >>= f) (c' >>= f') := fun T F G e l => by
  simp only [mean_lawWith_seq]
  exact h T _ _ e fun a b T' e' x => h' a b x T' F G e' l
theorem refl (c : OnLow π Γ R₀ α) : Tracks T₀ Eq c c := fun _ _ _ e l => mean_mono _ fun r hr => l r.1 r.1 r.2 (e.run c r hr) rfl
theorem mono {L' : α → β → Prop} (h : Tracks T₀ L c c') (i : ∀ a b, L a b → L' a b) : Tracks T₀ L' c c' :=
  fun T F G e l => h T F G e fun a b T' e' x => l a b T' e' (i a b x)
theorem left {y v} (t : T₀ y = some v) {f : y.Ans → OnLow π Γ R₀ α} (h : Tracks T₀ L (f v) c') : Tracks T₀ L (low y >>= f) c' := fun T F G e l => by
  rw [low, mean_lawWith_call_seq, ro_some _ (e _ _ t), mean_pure]; exact h T F G e l
theorem right {y v} (t : T₀ y = some v) {f : y.Ans → OnLow π Γ R₀ β} (h : Tracks T₀ L c (f v)) : Tracks T₀ L c (low y >>= f) := fun T F G e l => by
  rw [low, mean_lawWith_call_seq, ro_some _ (e _ _ t), mean_pure]; exact h T F G e l
theorem each {n : ℕ} {L : Fin n → α → β → Prop} {f : Fin n → OnLow π Γ R₀ α} {f' : Fin n → OnLow π Γ R₀ β} (h : ∀ j, Tracks T₀ (L j) (f j) (f' j)) :
    Tracks T₀ (fun v v' => ∀ j, L j (v j) (v' j)) (each n f) (each n f') := by
  induction n with
  | zero => exact pure fun j => j.elim0
  | succ n ih => exact (h 0).bind fun _ _ l => (ih fun j => h j.succ).bind fun _ _ l' => pure fun j => by cases j using Fin.cases <;> [exact l; exact l' _]
end Tracks
/-- After a loop of reads the table holds what was read. -/
theorem each_read {n : ℕ} (y : Fin n → Dig × Finset (Party Γ.ρ) × SeedList Γ.ρ) (T : Table π Γ R₀) :
    ∀ r ∈ (lawWith (ro Low.law) (each n fun j => low (.pub (.root (y j).1 (y j).2.1 (y j).2.2))) T).support,
      ∀ j, r.2 (.pub (.root (y j).1 (y j).2.1 (y j).2.2)) = some (r.1 j) := by
  induction n generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ n ih =>
    intro r hr j
    rw [each_succ] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    cases j using Fin.cases with
    | zero => rw [low, lawWith_call] at ha; exact Ext.run (T₀ := a.2) (fun _ _ e => e) _ b hb _ _ (by rw [(mem_ro _ ha).1, update_self]; rfl)
    | succ j => exact ih (fun j => y j.succ) _ b hb j

end Glaze.Game.Generated.Plants.Forging
