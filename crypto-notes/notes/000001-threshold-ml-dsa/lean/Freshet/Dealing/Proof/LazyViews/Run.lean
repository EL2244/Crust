import Freshet.Dealing.Proof.Bare
import Common.Tools.OracleTable
import Common.Tools.Prog
/-! # Runs of the lazy game's programs and of the reduction's, side by side

A program of the lazy game runs on its state and the preparation's random oracles (`runL`). A program of the reduction
runs on its state, the views game's state and the views game's random oracles (`runR`). `Both a σ p q Q` says that from
the joint state `σ` the two runs can be coupled so that their results and last states meet `Q`. The rules below follow
the form of programs: binds, reads and writes of the state, draws and loops. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

/-! ## Exact couplings -/
section Cpl
variable {α β α' β' γ : Type}
/-- A coupling with factor 1 and no error. -/
abbrev Cpl (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q
namespace Cpl
variable {Rel : α → β → Prop} {p : PMF α} {q : PMF β}
theorem mono {Rel' : α → β → Prop} (c : Cpl Rel p q) (h : ∀ a b, Rel a b → Rel' a b) : Cpl Rel' p q :=
  Coupled.mono c h le_rfl le_rfl
theorem bind {f : α → PMF α'} {g : β → PMF β'} {S : α' → β' → Prop} (c : Cpl Rel p q)
    (h : ∀ a b, Rel a b → Cpl S (f a) (g b)) : Cpl S (p.bind f) (q.bind g) := by
  simpa using Coupled.bind c h
theorem pure {a : α} {b : β} (h : Rel a b) : Cpl Rel (PMF.pure a) (PMF.pure b) := Coupled.pure h
/-- A draw on the left alone. -/
theorem bind_left {f : γ → PMF α} (μ : PMF γ) (h : ∀ c ∈ μ.support, Cpl Rel (f c) q) : Cpl Rel (μ.bind f) q :=
  fun F F' h1 hF => by rw [mean_bind]; exact mean_le μ fun c hc => h c hc F F' h1 hF
/-- A draw on the right alone. -/
theorem bind_right {g : γ → PMF β} (μ : PMF γ) (h : ∀ c ∈ μ.support, Cpl Rel p (g c)) : Cpl Rel p (μ.bind g) :=
  fun F F' h1 hF => by
    rw [mean_bind, one_mul, add_zero]
    exact le_mean μ fun c hc => by simpa using h c hc F F' h1 hF
/-- The same draw on both sides. -/
theorem bind_same {f : γ → PMF α} {g : γ → PMF β} (μ : PMF γ) (h : ∀ c, Cpl Rel (f c) (g c)) :
    Cpl Rel (μ.bind f) (μ.bind g) := bind (Coupled.refl μ) fun _ c e => e ▸ h c
/-- The values lie in the supports. -/
theorem supp (c : Cpl Rel p q) : Cpl (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ q.support) p q := by
  intro F F' h1 hF
  have e1 : mean p F = mean p fun a => if a ∈ p.support then F a else 0 :=
    mean_congr p fun a ha => (if_pos ha).symm
  have e2 : mean q F' = mean q fun b => if b ∈ q.support then F' b else ⊤ :=
    mean_congr q fun b hb => (if_pos hb).symm
  rw [e1, e2]
  refine c _ _ (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with ha hb
  · exact hF a b ⟨r, ha, hb⟩
  · exact le_top
  · exact zero_le
  · exact le_top
/-- The left law is the image of the right one. -/
theorem of_map_right (q : PMF β) (f : β → α) : Cpl (fun a b => a = f b) (q.map f) q := fun F F' _ hF => by
  rw [mean_map, one_mul, add_zero]; exact mean_mono q fun b _ => hF _ b rfl
/-- The right law is the image of the left one. -/
theorem of_map_left (p : PMF α) (f : α → β) : Cpl (fun a b => b = f a) p (p.map f) := fun F F' _ hF => by
  rw [mean_map, one_mul, add_zero]; exact mean_mono p fun a _ => hF a _ rfl
theorem map {f : α → α'} {g : β → β'} {S : α' → β' → Prop} (c : Cpl (fun a b => S (f a) (g b)) p q) :
    Cpl S (p.map f) (q.map g) := Coupled.map c
theorem trans {r : PMF γ} {S : β → γ → Prop} (c : Cpl Rel p q) (c' : Cpl S q r) :
    Cpl (fun a z => ∃ b, Rel a b ∧ S b z) p r := by simpa using Coupled.trans c c'
end Cpl

/-- A draw that comes after a step, and whose law does not depend on the step, may be made before it. -/
theorem bind_draw_early (p : PMF α) (μ : PMF γ) (f : α → PMF β) (g : α → γ → PMF β)
    (h : ∀ r ∈ p.support, f r = μ.bind (g r)) : p.bind f = μ.bind fun m => p.bind fun r => g r m := by
  rw [← PMF.bind_comm]
  exact ext_mean fun φ => by simp only [mean_bind]; exact mean_congr p fun r hr => by rw [h r hr, mean_bind]

/-- A loop of steps on a state. -/
def loopP {ι σ : Type} (K : ι → σ → PMF σ) : List ι → σ → PMF σ
  | [], s => PMF.pure s
  | i :: l, s => (K i s).bind (loopP K l)
/-- **The draws of a loop may be made before it.** If each step of a loop over distinct indexes begins with a draw from
`μ i`, on the states of an invariant, then the loop is the family of draws followed by the loop of the rests. -/
theorem loopP_family {n : ℕ} {σ : Type} (μ : Fin n → PMF β) (K : Fin n → σ → PMF σ) (K' : Fin n → β → σ → PMF σ)
    (I : List (Fin n) → σ → Prop) (hK : ∀ i l s, I (i :: l) s → K i s = (μ i).bind fun b => K' i b s)
    (hI : ∀ i l s b, I (i :: l) s → ∀ s' ∈ (K' i b s).support, I l s') :
    ∀ l : List (Fin n), l.Nodup → ∀ s, I l s →
      loopP K l s = (each n μ).bind fun B => loopP (fun i => K' i (B i)) l s := by
  have off : ∀ (l : List (Fin n)) (i : Fin n), i ∉ l → ∀ (B : Fin n → β) b s,
      loopP (fun j => K' j (update B i b j)) l s = loopP (fun j => K' j (B j)) l s := by
    intro l i hi B b
    induction l with
    | nil => intro s; rfl
    | cons j l ih =>
      intro s
      have hj : j ≠ i := fun e => hi (e ▸ List.mem_cons_self)
      have hl : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
      simp only [loopP, update_of_ne hj]
      exact congrArg _ (funext (ih hl))
  intro l
  induction l with
  | nil => intro _ s _; simp [loopP]
  | cons i l ih =>
    intro hl s hs
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    refine ext_mean fun φ => ?_
    rw [mean_bind, mean_each_update μ i]
    simp only [loopP, mean_bind, update_self, hK i l s hs, off l i hi]
    refine congrArg _ (funext fun b => ?_)
    rw [mean_comm]
    refine mean_congr _ fun s' hs' => ?_
    rw [ih hl s' (hI i l s b hs s' hs'), mean_bind]
end Cpl

/-! ## The two runs -/
variable {G : Setting} {α β γ δ : Type}
/-- The preparation's random oracles, and the views game's. -/
abbrev TabL (G : Setting) := (z : Point G) → Option z.Ans
abbrev TabV (G : Setting) := (z : Views.Point G.views) → Option z.Ans
abbrev roL : (z : Point G) → TabL G → PMF (z.Ans × TabL G) := ro Point.law
abbrev roV : (z : Views.Point G.views) → TabV G → PMF (z.Ans × TabV G) := ro Views.Point.law
/-- The views game's state with its oracles. -/
abbrev World (G : Setting) := Views.State G.views × TabV G
/-- The views game's steps, with no name in the digests and with its random oracles inside. -/
def hV (a : Rho × Mat) : (m : Views.Move G.views) → World G → PMF (m.Reply × World G) :=
  under roV (bareStep a)
/-- A program of the lazy game, run on its state and the preparation's oracles. -/
def runL (p : LM G α) (L : LState G) (TL : TabL G) : PMF ((α × LState G) × TabL G) := lawWith roL (p.run L) TL
/-- A program of the reduction, run on its state and the views game. -/
def runR (a : Rho × Mat) (q : SM G β) (R : Sim G) (w : World G) : PMF ((β × Sim G) × World G) :=
  lawWith (hV a) (q.run R) w

section Run
variable (a : Rho × Mat) (L : LState G) (TL : TabL G) (R : Sim G) (w : World G)
@[simp] theorem runL_pure (x : α) : runL (pure x : LM G α) L TL = PMF.pure ((x, L), TL) := rfl
theorem runL_bind (p : LM G α) (f : α → LM G β) :
    runL (p >>= f) L TL = (runL p L TL).bind fun r => runL (f r.1.1) r.1.2 r.2 := lawWith_seq _ _ _ _
theorem runL_get : runL (get : LM G (LState G)) L TL = PMF.pure ((L, L), TL) := rfl
theorem runL_modify (f : LState G → LState G) : runL (modify f : LM G PUnit) L TL = PMF.pure ((⟨⟩, f L), TL) := rfl
theorem runL_sample (μ : PMF α) : runL (StateT.lift (sample μ) : LM G α) L TL = μ.map fun x => ((x, L), TL) := by
  show μ.bind _ = _; rfl
theorem runL_get_bind (f : LState G → LM G β) : runL (get >>= f) L TL = runL (f L) L TL := rfl
theorem runL_modify_bind (f : LState G → LState G) (k : PUnit → LM G β) :
    runL (modify f >>= k) L TL = runL (k ⟨⟩) (f L) TL := rfl
theorem runL_pure_bind (x : α) (k : α → LM G β) : runL (pure x >>= k) L TL = runL (k x) L TL := rfl
@[simp] theorem runR_pure (x : β) : runR a (pure x : SM G β) R w = PMF.pure ((x, R), w) := rfl
theorem runR_bind (q : SM G α) (g : α → SM G β) :
    runR a (q >>= g) R w = (runR a q R w).bind fun r => runR a (g r.1.1) r.1.2 r.2 := lawWith_seq _ _ _ _
theorem runR_get_bind (g : Sim G → SM G β) : runR a (get >>= g) R w = runR a (g R) R w := rfl
theorem runR_getL_bind (g : LState G → SM G β) : runR a (getL >>= g) R w = runR a (g R.l) R w := rfl
theorem runR_modify (f : Sim G → Sim G) : runR a (modify f : SM G PUnit) R w = PMF.pure ((⟨⟩, f R), w) := rfl
theorem runR_modifyL (f : LState G → LState G) :
    runR a (modifyL f) R w = PMF.pure ((⟨⟩, { R with l := f R.l }), w) := rfl
theorem runR_modify_bind (f : Sim G → Sim G) (k : PUnit → SM G β) :
    runR a (modify f >>= k) R w = runR a (k ⟨⟩) (f R) w := rfl
theorem runR_modifyL_bind (f : LState G → LState G) (k : Unit → SM G β) :
    runR a (modifyL f >>= k) R w = runR a (k ()) { R with l := f R.l } w := rfl
theorem runR_pure_bind (x : α) (k : α → SM G β) : runR a (pure x >>= k) R w = runR a (k x) R w := rfl
theorem runR_draw (μ : PMF α) : runR a (draw μ) R w = μ.map fun x => ((x, R), w) := by
  show μ.bind _ = _; rfl
theorem runR_liftV (m : VMove G) : runR a (liftV m) R w = (hV a m w).map fun r => ((r.1, R), r.2) := by
  show (hV a m w).bind _ = _; rfl
theorem hV_eq (m : VMove G) :
    hV a m w = (lawWith roV (bareStep a m w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- A loop of the lazy game, as a loop on the state and the oracles. -/
theorem runL_forM {ι : Type} (f : ι → LM G Unit) (l : List ι) :
    runL (l.forM f) L TL = (loopP (fun i (u : LState G × TabL G) => (runL (f i) u.1 u.2).map fun r => (r.1.2, r.2)) l
      (L, TL)).map fun u => (((), u.1), u.2) := by
  induction l generalizing L TL with
  | nil => simp [loopP, PMF.pure_map]
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM, runL_bind]
    simp only [loopP, ih, PMF.map_bind, PMF.bind_map, Function.comp_def]
/-- A loop of the reduction, as a loop on its state and the views game. -/
theorem runR_forM {ι : Type} (g : ι → SM G Unit) (l : List ι) :
    runR a (l.forM g) R w = (loopP (fun i (u : Sim G × World G) => (runR a (g i) u.1 u.2).map fun r => (r.1.2, r.2)) l
      (R, w)).map fun u => (((), u.1), u.2) := by
  induction l generalizing R w with
  | nil => simp [loopP, PMF.pure_map]
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM, runR_bind]
    simp only [loopP, ih, PMF.map_bind, PMF.bind_map, Function.comp_def]
end Run

/-! ## Both runs at once -/
/-- The joint state: the lazy game's state and oracles, the reduction's state, and the views game's state and oracles. -/
structure Joint (G : Setting) where
  (L : LState G) (TL : TabL G) (R : Sim G) (VS : Views.State G.views) (TV : TabV G)
/-- The joint state after two runs. -/
abbrev Joint.after (r : (α × LState G) × TabL G) (r' : (β × Sim G) × World G) : Joint G :=
  ⟨r.1.2, r.2, r'.1.2, r'.2.1, r'.2.2⟩
/-- **From the joint state `σ`, the runs of `p` and `q` are coupled so that results and last states meet `Q`.** -/
def Both (a : Rho × Mat) (σ : Joint G) (p : LM G α) (q : SM G β) (Q : α → β → Joint G → Prop) : Prop :=
  Cpl (fun r r' => Q r.1.1 r'.1.1 (Joint.after r r')) (runL p σ.L σ.TL) (runR a q σ.R (σ.VS, σ.TV))

namespace Both
variable {a : Rho × Mat} {σ : Joint G} {p : LM G α} {q : SM G β} {Q : α → β → Joint G → Prop}
  {S : γ → δ → Joint G → Prop}
theorem mono {Q' : α → β → Joint G → Prop} (c : Both a σ p q Q) (h : ∀ x y σ', Q x y σ' → Q' x y σ') :
    Both a σ p q Q' := Cpl.mono c fun _ _ r => h _ _ _ r
theorem pure {x : α} {y : β} (h : Q x y σ) : Both a σ (pure x) (pure y) Q := Cpl.pure h
theorem bind {f : α → LM G γ} {g : β → SM G δ} (c : Both a σ p q Q)
    (h : ∀ x y σ', Q x y σ' → Both a σ' (f x) (g y) S) : Both a σ (p >>= f) (q >>= g) S := by
  unfold Both; rw [runL_bind, runR_bind]; exact Cpl.bind c fun r r' e => h _ _ _ e
/-- A step on the left alone. -/
theorem left {f : α → LM G γ} {q : SM G δ} {Q : α → Unit → Joint G → Prop} (c : Both a σ p (Pure.pure ()) Q)
    (h : ∀ x σ', Q x () σ' → Both a σ' (f x) q S) : Both a σ (p >>= f) q S :=
  bind (g := fun _ => q) c fun x _ σ' e => h x σ' e
/-- A step on the right alone. -/
theorem right {p : LM G γ} {g : β → SM G δ} {Q : Unit → β → Joint G → Prop} (c : Both a σ (Pure.pure ()) q Q)
    (h : ∀ y σ', Q () y σ' → Both a σ' p (g y) S) : Both a σ p (q >>= g) S :=
  bind (f := fun _ => p) c fun _ y σ' e => h y σ' e
theorem get_left {f : LState G → LM G α} (h : Both a σ (f σ.L) q Q) : Both a σ (get >>= f) q Q := h
theorem get_right {g : Sim G → SM G β} (h : Both a σ p (g σ.R) Q) : Both a σ p (get >>= g) Q := h
theorem getL_right {g : LState G → SM G β} (h : Both a σ p (g σ.R.l) Q) : Both a σ p (getL >>= g) Q := h
theorem modify_left {f : LState G → LState G} {k : PUnit → LM G α} (h : Both a { σ with L := f σ.L } (k ⟨⟩) q Q) :
    Both a σ (modify f >>= k) q Q := h
theorem modify_right {f : Sim G → Sim G} {k : PUnit → SM G β} (h : Both a { σ with R := f σ.R } p (k ⟨⟩) Q) :
    Both a σ p (modify f >>= k) Q := h
theorem modifyL_right {f : LState G → LState G} {k : Unit → SM G β}
    (h : Both a { σ with R := { σ.R with l := f σ.R.l } } p (k ()) Q) : Both a σ p (modifyL f >>= k) Q := h
/-- Two writes of the state that end both programs. -/
theorem modify_modifyL {f f' : LState G → LState G} {Q : PUnit → Unit → Joint G → Prop}
    (h : Q ⟨⟩ () { σ with L := f σ.L, R := { σ.R with l := f' σ.R.l } }) : Both a σ (modify f) (modifyL f') Q :=
  Cpl.pure h
/-- The same draw on both sides. -/
theorem sample {μ : PMF α} {Q : α → α → Joint G → Prop} (h : ∀ x, Q x x σ) :
    Both a σ (StateT.lift (sample μ)) (draw μ) Q := by
  unfold Both; rw [runL_sample, runR_draw]; exact Cpl.map (Cpl.mono (Coupled.refl μ) fun x _ e => e ▸ h x)
/-- A draw on the right alone. -/
theorem draw_right {μ : PMF β} {Q : Unit → β → Joint G → Prop} (h : ∀ y, Q () y σ) :
    Both a σ (Pure.pure ()) (draw μ) Q := by
  unfold Both; rw [runR_draw, runL_pure, PMF.map]; exact Cpl.bind_right μ fun y _ => Cpl.pure (h y)
/-- Two loops over one list, with an invariant that names the rest of the list. -/
theorem forM {ι : Type} {f : ι → LM G Unit} {g : ι → SM G Unit} (I : List ι → Joint G → Prop)
    (step : ∀ i l σ, I (i :: l) σ → Both a σ (f i) (g i) fun _ _ σ' => I l σ') :
    ∀ l σ, I l σ → Both a σ (l.forM f) (l.forM g) fun _ _ σ' => I [] σ' := by
  intro l
  induction l with
  | nil => intro σ h; exact pure h
  | cons i l ih =>
    intro σ h
    exact bind (f := fun _ => l.forM f) (g := fun _ => l.forM g) (step i l σ h) fun _ _ σ' e => ih σ' e
/-- A loop on the left alone. -/
theorem forM_left {ι : Type} {f : ι → LM G Unit} (I : List ι → Joint G → Prop)
    (step : ∀ i l σ, I (i :: l) σ → Both a σ (f i) (Pure.pure ()) fun _ _ σ' => I l σ') :
    ∀ l σ, I l σ → Both a σ (l.forM f) (Pure.pure ()) fun _ (_ : Unit) σ' => I [] σ' := by
  intro l
  induction l with
  | nil => intro σ h; exact pure h
  | cons i l ih =>
    intro σ h
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact left (step i l σ h) fun _ σ' e => ih σ' e
/-- A loop on the right alone. -/
theorem forM_right {ι : Type} {g : ι → SM G Unit} (I : List ι → Joint G → Prop)
    (step : ∀ i l σ, I (i :: l) σ → Both a σ (Pure.pure ()) (g i) fun _ _ σ' => I l σ') :
    ∀ l σ, I l σ → Both a σ (Pure.pure ()) (l.forM g) fun (_ : Unit) _ σ' => I [] σ' := by
  intro l
  induction l with
  | nil => intro σ h; exact pure h
  | cons i l ih =>
    intro σ h
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact right (step i l σ h) fun _ σ' e => ih σ' e
/-- Two folds over one list, with an invariant on the rest of the list and both accumulators. -/
theorem foldlM {ι : Type} {f : α → ι → LM G α} {g : β → ι → SM G β} (I : List ι → α → β → Joint G → Prop)
    (step : ∀ i l x y σ, I (i :: l) x y σ → Both a σ (f x i) (g y i) (I l)) :
    ∀ l x y σ, I l x y σ → Both a σ (l.foldlM f x) (l.foldlM g y) (I []) := by
  intro l
  induction l with
  | nil => intro x y σ h; exact pure h
  | cons i l ih =>
    intro x y σ h
    rw [List.foldlM_cons, List.foldlM_cons]
    exact bind (step i l x y σ h) fun x' y' σ' e => ih x' y' σ' e
end Both
end Freshet.Dealing.LazyViews
