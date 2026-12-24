import Ml87.Glaze.Centred.Proof.Plants.Pays
import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.NamesTools` at the constants of ML-DSA-87.
/-! # The name of a key: programs that read no record and no pair key -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H H' : (x : Ext D R) → σ → PMF (x.Ans × σ)} {V : Bool → ℝ≥0∞}

abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
/-- The entries stay. -/
def Grows (T T' : Table π Γ R₀) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Grows.refl (T : Table π Γ R₀) : Grows T T := fun _ _ h => h
theorem Grows.trans {T T' T'' : Table π Γ R₀} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun _ _ h => b _ _ (a _ _ h)
theorem grows_update {T : Table π Γ R₀} {y v} (h : ∀ w, T y = some w → v = w) : Grows T (update T y (some v)) := fun x w c => by
  by_cases d : x = y
  · subst d; rw [update_self, h w c]
  · rwa [update_of_ne d]
theorem ends_leaves {Q : Type} {A : Q → Type} {W : Host A σ} {P : α → Prop} {p : Prog Q A α} (h : Leaves P p) {s r} (hr : .inr r ∈ (ends W p s).support) : P r.1 := by
  induction p generalizing s with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw l k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hr
  | ask y k ih => obtain ⟨a, -, hr⟩ := mem_ends_seq (p := call y) hr; exact ih a.1 (h _) hr

/-! ## Points of records and pair keys -/
def Hot : Low π Γ R₀ → Prop | .pub (.id _) | .pub (.pair ..) | .cell _ (.pair ..) => True | _ => False
/-- The table that holds `P` at these points. -/
def lay (P T : Table π Γ R₀) : Table π Γ R₀ := fun y => if Hot y then P y else T y
theorem lay_self (T : Table π Γ R₀) : lay T T = T := funext fun _ => ite_self _
def Warm (R₀ : ℕ) : Chan π Γ → Prop
  | .pub y => Hot (R₀ := R₀) (.pub y) | .use _ _ y => Hot (π := π) (R₀ := R₀) (.cell 0 y) | .put _ w => ∃ y, Hot (R₀ := R₀) (.pub y) ∧ w y ≠ none | _ => False
/-- Moves under keys cost one, and so do calls at these points if `s` holds. -/
def heat (R₀ : ℕ) (s : Prop) : Sub π Γ (Ext D R) → ℕ
  | .safe y => if s ∧ Warm R₀ y then 1 else 0
  | .ext x => if x matches .inl (.inl _) then 0 else 1
  | .stop _ => 0
theorem not_warm {y : Chan π Γ} (h : heat (D := D) (R := R) R₀ True (.safe y) ≤ 0) : ¬ Warm R₀ y := fun c => by simp [heat, c] at h
abbrev Calm (R₀ : ℕ) (s : Prop) (p : Code π D R α) : Prop := Paid (heat R₀ s) p 0
def warm (y : Low π Γ R₀) : ℕ := if Hot y then 1 else 0
theorem law_lay {p : OnLow π Γ R₀ α} (hp : Paid warm p 0) (P T : Table π Γ R₀) :
    lawWith (ro Low.law) p (lay P T) = (lawWith (ro Low.law) p T).map fun r => (r.1, lay P r.2) := by
  induction p generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact bind_congr_support _ fun b hb => ih b (hp b hb) T
  | ask y k ih =>
    have c : ¬ Hot y := fun c => by simpa [warm, c] using hp.1
    have e (v) : update (lay P T) y (some v) = lay P (update T y (some v)) := funext fun x => by
      by_cases d : x = y
      · subst d; simp [lay, c]
      · simp [lay, update_of_ne d]
    simp only [lawWith, PMF.map_bind]
    rcases h : T y with _ | v
    · rw [ro_none _ h, ro_none _ (show lay P T y = _ from (if_neg c).trans h), PMF.bind_map, PMF.bind_map]
      exact congrArg _ (funext fun v => by simpa only [comp, e] using ih v (by simpa using hp.2 v) _)
    · rw [ro_some _ h, ro_some _ (show lay P T y = _ from (if_neg c).trans h), PMF.pure_bind, PMF.pure_bind]
      exact ih v (by simpa using hp.2 v) T
theorem each_free {Q : Type} {A : Q → Type} {c : Q → ℕ} {k : ℕ} {f : Fin k → Prog Q A α} (h : ∀ i, Paid c (f i) 0) : Paid c (each k f) 0 := .each h
theorem cool {y : Low π Γ R₀} (h : ¬ Hot y) : Paid warm (low y) 0 := .call (by simp [warm, h])
theorem code_cool {y : Chan π Γ} (hy : ¬ Warm R₀ y) (b) : Paid warm (code C 5 z u y b) 0 := by
  have pad (i j cm e) : Paid warm (padAt C 5 z u i j cm e) 0 := .elim (cool (by exact id)) fun _ => .ite (cool (by exact id)) (cool (by exact id))
  have tag (i j cm e box) : Paid warm (tagAt C 5 z u i j cm e box) 0 := .elim (cool (by exact id)) fun _ => .ite (cool (by exact id)) (cool (by exact id))
  have same (sid i j e x) : Paid warm (sameAt C 5 z u sid i j e x) 0 := .elim (cool (by exact id)) fun _ => .ite (cool (by exact id)) (cool (by exact id))
  have root (s : Sec π Γ.ρ) (sid G) : Paid warm (rootAt (R₀ := R₀) 5 s sid G) 0 := .ite (.ite (cool (by exact id)) trivial) (cool (by exact id))
  cases y with
  | pub y => exact .map _ (cool (y := .pub y) hy)
  | peek | put => trivial
  | deal | take | greet | meet =>
    simp only [code, dealing, taking, greeting, meeting, beside]
    repeat' first
      | with_reducible first | exact .pure _ | exact .sample _ | exact .closed _ | exact pad .. | exact tag .. | exact same .. | exact root ..
      | with_reducible first | refine .next ?_ fun _ => ?_ | refine .map _ ?_ | refine .members 0 (fun _ => ?_) le_rfl | refine each_free fun _ => ?_
      | with_reducible refine .elim ?_ fun _ => ?_
      | split
  | root => exact .map _ (cool (by exact id))
  | use i cm y => exact .map _ (by rw [if_pos le_rfl]; exact cool (y := .cell _ y) fun c => hy (by cases y <;> exact c))
theorem step_lay {y : Chan π Γ} (hy : ¬ Warm R₀ y) (b) (P T : Table π Γ R₀) :
    step C 5 z u y (b, lay P T) = (step C 5 z u y (b, T)).map fun r => (r.1, r.2.1, lay P r.2.2) := by
  cases y with
  | peek =>
    simp only [step, PMF.pure_map]
    exact congrArg (fun t => PMF.pure (t, b, lay P T)) (funext fun x => by cases x <;> simp [shown, lay, Hot])
  | put n w =>
    simp only [step, PMF.pure_map]
    refine congrArg (fun t => PMF.pure ((), b, t)) (funext fun x => ?_)
    rcases x with x | x | x | _
    · by_cases c : Hot (R₀ := R₀) (.pub x)
      · simp only [written, lay, if_pos c, show w x = none from by_contra fun d => hy ⟨x, c, d⟩, Option.none_or]
      · simp only [written, lay, if_neg c]
    all_goals rfl
  | _ => simp only [step, law_lay (code_cool hy b), PMF.map_comp]; rfl
theorem val_lay {p : Code π D R α} (hp : Calm R₀ True p) (F) (b) (P T : Table π Γ R₀) (s : σ) : val (world C 5 z u H) V p F ((b, lay P T), s) =
    val (world C 5 z u H) V p (fun r => F (r.1, (r.2.1.1, lay P r.2.1.2), r.2.2)) ((b, T), s) := by
  induction p generalizing b T s with
  | ret a => simp only [val_ret]
  | draw l k ih => simp only [val_draw]; exact mean_congr _ fun a ha => ih a (hp a ha) ..
  | ask x k ih =>
    have ih (a) := ih a (by simpa using hp.2 a)
    simp only [val_ask]
    rcases x with y | x | v
    · simp only [world]; split
      · simp only [step_lay (not_warm hp.1), mean_map, Sum.elim_inr, ih]
      · simp only [mean_pure, Sum.elim_inl]
    · simp only [world, mean_map, Sum.elim_inr, ih]
    · simp only [world, mean_pure, Sum.elim_inl]
/-- With no moves under keys, only the oracles of the game count. -/
theorem ends_ext {k} {p : Code π D R α} (hp : Calm R₀ False p) (e : ∀ y s, H (.inl (.inl y)) s = H' (.inl (.inl y)) s) (s) :
    ends (world C k z u H) p s = ends (world C k z u H') p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun a ha => ih a (hp a ha) s
  | ask x f ih =>
    have : world C k z u H x s = world C k z u H' x s := by
      rcases x with y | ((y | y) | y) | v
      exacts [rfl, by simp only [world, e], (Nat.not_succ_le_zero 0 hp.1).elim, (Nat.not_succ_le_zero 0 hp.1).elim, rfl]
    simp only [ends, this, fun a => funext (ih a (by simpa using hp.2 a))]

/-! ## What a run keeps -/
theorem reach_paid {Q : Type} {A : Q → Type} {W : Host A σ} {c : Q → ℕ} {K : σ → σ → Prop} (refl : ∀ a, K a a) (trans : ∀ a b c, K a b → K b c → K a c)
    (hW : ∀ y s r, c y = 0 → .inr r ∈ (W y s).support → K s r.2) {p : Prog Q A α} (hp : Paid c p 0) (s : σ) : ∀ r, .inr r ∈ (ends W p s).support → K s r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact refl s
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b hb) s r hr
  | ask y k ih =>
    intro r hr; obtain ⟨a, ha, hr⟩ := mem_ends_seq (p := call y) hr
    exact trans _ _ _ (hW y s a (Nat.le_zero.1 hp.1) (mem_ends_call ha)) (ih a.1 (by simpa using hp.2 a.1) _ r hr)
theorem mem_world {k} {y : Sub π Γ (Ext D R)} {s r} (hr : .inr r ∈ (world C k z u H y s).support) :
    r.2.1 = s.1 ∨ ∃ x, y = .safe x ∧ s.1.1.Open C R₀ x ∧ ∃ a, (a, r.2.1) ∈ (step C k z u x s.1).support := by
  rcases y with y | x | v
  · simp only [world] at hr; split at hr
    · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact .inr ⟨y, rfl, ‹_›, a.1, ha⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr
  · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact .inl rfl
  · cases (PMF.mem_support_pure_iff ..).1 hr
theorem reach_cold {p : Code π D R α} (hp : Calm R₀ True p) (s) : ∀ r, .inr r ∈ (ends (world C 5 z u H) p s).support → ∀ y, Hot y → r.2.1.2 y = s.1.2 y := by
  refine reach_paid (K := fun s s' : Safe π Γ R₀ × σ => ∀ y, Hot y → s'.1.2 y = s.1.2 y) (fun _ _ _ => rfl) (fun _ _ _ a b y h => (b y h).trans (a y h)) (fun y s r c hr => ?_) hp s
  obtain e | ⟨x, rfl, -, a, ha⟩ := mem_world hr
  · simp [e]
  · rw [show s.1 = (s.1.1, lay s.1.2 s.1.2) by rw [lay_self], step_lay (not_warm c.le)] at ha
    obtain ⟨a', -, e⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact fun y h => by rw [← congrArg (·.2.2) e]; exact if_pos h
/-- Points that are never written. -/
def Firm : Low π Γ R₀ → Prop | .pub (.list ..) | .pub (.id _) | .pub (.root ..) | .cell .. => True | _ => False
variable (C) in
/-- Entries at these points stay, and so do the names and seeds of runs that have a name. -/
def Stays (s s' : Safe π Γ R₀) : Prop := s.1.Fine C 5 → s'.1.Fine C 5 ∧ (∀ y v, Firm y → s.2 y = some v → s'.2 y = some v) ∧
  ∀ x sid, (s.1.sec x).sid = some sid → (s'.1.sec x).sid = some sid ∧ (s'.1.sec x).seeds = (s.1.sec x).seeds
theorem Stays.refl (s : Safe π Γ R₀) : Stays C s s := fun f => ⟨f, fun _ _ _ h => h, fun _ _ h => ⟨h, rfl⟩⟩
theorem Stays.trans {a b c : Safe π Γ R₀} (h : Stays C a b) (h' : Stays C b c) : Stays C a c := fun f =>
  let ⟨f₁, p, q⟩ := h f; let ⟨f₂, p', q'⟩ := h' f₁
  ⟨f₂, fun y v e i => p' y v e (p y v e i), fun x sid i => ⟨(q' x sid (q x sid i).1).1, (q' x sid (q x sid i).1).2.trans (q x sid i).2⟩⟩
theorem step_stays {x : Chan π Γ} {s : Safe π Γ R₀} (o : s.1.Open C R₀ x) {r} (hr : r ∈ (step C 5 z u x s).support) : Stays C s r.2 := fun f => by
  refine ⟨f.step o r hr, ?_⟩
  have stay (y sid) (h : (s.1.sec y).sid = some sid) : Leaves (fun r => (r.2.sec y).sid = some sid ∧ (r.2.sec y).seeds = (s.1.sec y).seeds) (code C 5 z u x s.1) := by
    have late := (f.stage y.1 y.2).2.1 (by simp [h])
    have off {i cm} (t) (lt : (s.1.sec (i, cm)).stage < 3) : update s.1.sec (i, cm) t y = s.1.sec y := update_of_ne (fun e => by subst e; exact lt.not_ge late) ..
    cases x with
    | pub | root | use => exact lv_map (lv_all _ fun _ => ⟨h, rfl⟩)
    | peek | put => exact ⟨h, rfl⟩
    | deal => exact lv_seq _ fun _ => lv_seq _ fun _ => by simp only [Leaves, Pure.pure, off _ (o.2.1.trans_lt (by norm_num)), h, and_self]
    | take => exact lv_seq _ fun _ => by simp only [Leaves, Pure.pure, off _ (o.2.1.trans_lt (by norm_num)), h, and_self]
    | greet => exact lv_seq _ fun _ => lv_seq _ fun _ => by simp only [Leaves, Pure.pure, off _ (o.2.1.trans_lt (by norm_num)), h, and_self]
    | meet i cm =>
      refine lv_seq _ fun _ => ?_
      by_cases e : y = (i, cm)
      · subst e; simp only [Leaves, Pure.pure, update_self, h, and_self]
      · simp only [Leaves, Pure.pure, update_of_ne e, h, and_self]
  cases x with
  | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun _ _ _ h => h, fun _ _ h => ⟨h, rfl⟩⟩
  | put n w =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    refine ⟨fun y v e h => ?_, fun _ _ h => ⟨h, rfl⟩⟩
    rcases y with y | _ | _ | _
    · have : w y = none := by_contra fun c => by have := o.2 y c; cases y <;> simp_all [Firm]
      simp [written, this, h]
    all_goals exact h
  | _ =>
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun y v _ => lawWith_inv (h := ro Low.law) (Inv := Grows s.2) (fun x T i r hr => i.trans ((mem_ro _ hr).1 ▸ grows_update (mem_ro _ hr).2)) _ (.refl _) c hc y v,
      fun y sid h => lawWith_leaves (stay y sid h) _ c hc⟩
theorem reach_stays (p : Code π D R α) (s) : ∀ r, .inr r ∈ (ends (world C 5 z u H) p s).support → Stays C s.1 r.2.1 :=
  reach_paid (c := fun _ => 0) (K := fun s s' => Stays C s.1 s'.1) (fun _ => .refl _) (fun _ _ _ => .trans) (fun _ _ _ _ hr => by
    obtain e | ⟨x, -, o, a, ha⟩ := mem_world hr
    exacts [e ▸ .refl _, step_stays o ha]) (.free p) s

/-! ## Values that do not see early reads -/
def Blind (W : Safe π Γ R₀ × σ → ℝ≥0∞) : Prop := ∀ (y : Low π Γ R₀), ¬ (y matches .pub (.coin ..) | .pub (.commit ..)) → ∀ b T s,
  W ((b, T), s) = mean (ro Low.law y T) fun r => W ((b, r.2), s)
theorem Blind.val {F : α × Safe π Γ R₀ × σ → ℝ≥0∞} (h : ∀ a, Blind fun s => F (a, s)) (p : Code π D R α) : Blind (val (world C 5 z u H) V p F) := by
  intro y hy b T s
  induction p generalizing b T s with
  | ret a => simp only [val_ret]; exact h a y hy b T s
  | draw l f ih => simp only [val_draw]; rw [mean_comm]; exact congrArg _ (funext fun a => ih a b T s)
  | ask x f ih =>
    simp only [val_ask]
    rcases x with x | x | v
    · simp only [world]; split
      · simp only [mean_map, Sum.elim_inr]
        rw [← step_early y hy x b T fun a => Plants.val (world C 5 z u H) V (f a.1) F (a.2, s)]
        exact congrArg _ (funext fun a => ih a.1 a.2.1 a.2.2 s)
      · simp only [mean_const]
    · simp only [world, mean_map, Sum.elim_inr]
      rw [mean_comm]; exact congrArg _ (funext fun a => ih a.1 b T a.2)
    · simp only [world, mean_const]
theorem Blind.mean {ι : Type} (l : PMF ι) {W : ι → Safe π Γ R₀ × σ → ℝ≥0∞} (h : ∀ i, Blind (W i)) : Blind fun s => mean l (W · s) := fun y hy b T s => by
  rw [mean_comm]; exact congrArg _ (funext fun i => h i y hy b T s)
/-- One coordinate of a uniform function may be drawn anew. -/
theorem mean_redraw {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y] [Fintype (ι → Y)] (i : ι) (g : (ι → Y) → ℝ≥0∞) :
    mean (Common.unif (ι → Y)) g = mean (Common.unif Y) fun v => mean (Common.unif (ι → Y)) fun K => g (update K i v) := by
  have split (f : (ι → Y) → ℝ≥0∞) := mean_unif_congr (Equiv.funSplitAt i Y) fun x => f ((Equiv.funSplitAt i Y).symm x)
  simp only [Equiv.symm_apply_apply] at split
  have up (v a w) : update ((Equiv.funSplitAt i Y).symm (a, w)) i v = (Equiv.funSplitAt i Y).symm (v, w) := funext fun k => by
    by_cases e : k = i <;> simp [e, Equiv.funSplitAt, Equiv.piSplitAt, update_apply]
  simp only [split, mean_unif_prod, up, mean_const]
/-- Cells that are filled one by one hold a uniform function. -/
theorem fill {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype (ι → B32)] (W : τ → ℝ≥0∞) (tab : (ι → Option B32) → τ)
    (h : ∀ f x, f x = none → W (tab f) = mean (Common.unif B32) fun v => W (tab (update f x (some v)))) :
    W (tab fun _ => none) = mean (Common.unif (ι → B32)) fun K => W (tab fun x => some (K x)) := by
  have (S : Finset ι) : W (tab fun _ => none) = mean (Common.unif (ι → B32)) fun K => W (tab fun x => if x ∈ S then some (K x) else none) := by
    induction S using Finset.induction_on with
    | empty => simp only [notMem_empty, if_false, mean_const]
    | insert x S n ih =>
      rw [ih, mean_redraw x fun K => W (tab fun y => if y ∈ insert x S then some (K y) else none), mean_comm]
      refine congrArg _ (funext fun K => (h _ x (if_neg n)).trans (congrArg _ (funext fun v => congrArg (W ∘ tab) (funext fun y => ?_))))
      by_cases e : y = x <;> simp [e, update_apply]
  simpa using this univ

end Glaze.Game.Generated.Plants.Naming
