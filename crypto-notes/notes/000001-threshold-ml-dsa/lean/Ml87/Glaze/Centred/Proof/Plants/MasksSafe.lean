import Ml87.Glaze.Centred.Proof.Plants.Fine
import Ml87.Glaze.Centred.Proof.Plants.Early
-- A copy of `Glaze.Centred.Proof.Plants.MasksSafe` at the constants of ML-DSA-87.
/-! # Masks in the safe: calls that miss their cells, entries that stay, and reads -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β σ E : Type} {RE : E → Type} {C : Finset (Party Γ.ρ)}

/-! ## Programs that avoid some calls -/
section Free
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {P : Q → Prop}
/-- All calls on all paths meet `P`. -/
def Free {α : Type} (P : Q → Prop) : Prog Q A α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Free P (k b)
  | .ask x k => P x ∧ ∀ r, Free P (k r)
theorem Free.pure (a : α) : Free P (pure a : Prog Q A α) := trivial
theorem Free.sample (p : PMF α) : Free P (sample p : Prog Q A α) := fun _ => trivial
theorem Free.call {x : Q} (h : P x) : Free P (call (R := A) x) := ⟨h, fun _ => trivial⟩
theorem Free.bind {p : Prog Q A α} {f : α → Prog Q A β} (h : Free P p) (h' : ∀ a, Free P (f a)) : Free P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Free.map {p : Prog Q A α} (f : α → β) (h : Free P p) : Free P (f <$> p) := h.bind fun _ => trivial
theorem Free.each {n} {f : Fin n → Prog Q A α} (h : ∀ i, Free P (f i)) : Free P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Free.across {ι : Type} [Fintype ι] {f : ι → Prog Q A α} (h : ∀ i, Free P (f i)) : Free P (across f) := (Free.each fun _ => h _).map _
theorem Free.via {g : (x : Q') → Prog Q A (A' x)} (h : ∀ x, Free P (g x)) (p : Prog Q' A' α) : Free P (p.via g) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact (h x).bind ih
theorem Free.closed (c : Prog Empty Nil α) : Free P (closed c : Prog Q A α) := Free.via (fun x => x.elim) c
theorem Free.serve {g : (x : Q') → σ → Prog Q A (A' x × σ)} (h : ∀ x s, Free P (g x s)) (p : Prog Q' A' α) (s : σ) : Free P (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b s
  | ask x k ih => exact (h x s).bind fun r => ih r.1 r.2
theorem Free.ite {c : Prop} [Decidable c] {p p' : Prog Q A α} (h : c → Free P p) (h' : ¬ c → Free P p') : Free P (if c then p else p') := by
  split; exacts [h ‹_›, h' ‹_›]
theorem Free.elim {o : Option β} {p : Prog Q A α} {f : β → Prog Q A α} (h : Free P p) (h' : ∀ b, Free P (f b)) : Free P (o.elim p f) := by
  cases o; exacts [h, h' _]
end Free

/-! ## The cells of masks -/
abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
def Masked : Low π Γ R₀ → Prop | .cell _ (.mask ..) => True | _ => False
/-- The table `T` with the cells of masks of `W`. -/
def patch (W T : Table π Γ R₀) : Table π Γ R₀ := fun y => if Masked y then W y else T y
theorem law_patch (W : Table π Γ R₀) {p : OnLow π Γ R₀ α} (h : Free (¬ Masked ·) p) (T) :
    lawWith (ro Low.law) p (patch W T) = (lawWith (ro Low.law) p T).map fun r => (r.1, patch W r.2) := by
  induction p generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l f ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) T)
  | ask y f ih =>
    have e : patch W T y = T y := if_neg h.1
    simp only [lawWith, PMF.map_bind]
    rcases e' : T y with _ | v
    · rw [ro_none _ e', ro_none _ (e.trans e'), PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun v => .trans (congrArg (lawWith (ro Low.law) (f v)) (funext fun x => ?_)) (ih v (h.2 v) (update T y (some v))))
      by_cases c : x = y
      · subst c; simp [patch, h.1]
      · simp [patch, update_of_ne c]
    · rw [ro_some _ e', ro_some _ (e.trans e'), PMF.pure_bind, PMF.pure_bind]; exact ih v (h.2 v) T
/-- The call reads no cell of a mask. -/
def Plain : Sub π Γ E → Prop | .safe (.use _ _ (.mask ..)) => False | _ => True
variable {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : E) → σ → PMF (RE x × σ)} {V : Bool → ℝ≥0∞}
theorem code_free {y : Chan π Γ} (h : Plain (E := E) (.safe y)) (b) : Free (¬ Masked ·) (code C k z u y b) := by
  have pad (i j cm e) : Free (¬ Masked ·) (padAt C k z u i j cm e) := .elim (.call id) fun _ => .ite (fun _ => .call id) fun _ => .call id
  have tag (i j cm e x) : Free (¬ Masked ·) (tagAt C k z u i j cm e x) := .elim (.call id) fun _ => .ite (fun _ => .call id) fun _ => .call id
  have same (a i j e x) : Free (¬ Masked ·) (sameAt C k z u a i j e x) := .elim (.call id) fun _ => .ite (fun _ => .call id) fun _ => .call id
  have root (s a G) : Free (¬ Masked (R₀ := R₀) ·) (rootAt (π := π) (Γ := Γ) k s a G) := .ite (fun _ => .ite (fun _ => .call id) fun _ => trivial) fun _ => .call id
  cases y with
  | pub | root => exact .map _ (.call id)
  | peek | put => trivial
  | deal | take | greet | meet =>
    simp only [code, dealing, taking, greeting, meeting, beside, forMembers]
    repeat' first | exact trivial | exact pad .. | exact tag .. | exact same .. | exact root .. | exact .sample _ | exact .closed _ | split | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_
  | use i cm y => exact .map _ (.ite (fun _ => .call (by cases y <;> first | exact id | exact h.elim)) fun _ => .bind (root ..) fun _ => by cases y <;> exact .call id)
theorem val_safe (y : Chan π Γ) (F : y.Ans × Safe π Γ R₀ × σ → ℝ≥0∞) (b : Safe π Γ R₀) (s : σ) :
    val (world C k z u H) V (call (R := Sub.Ans RE) (.safe y)) F (b, s) = if b.1.Open C R₀ y then mean (step C k z u y b) fun r => F (r.1, r.2, s) else V false := by
  rw [val_call]; simp only [world]; split
  · rw [mean_map]; rfl
  · rw [mean_pure]; rfl
theorem step_patch (W : Table π Γ R₀) {y : Chan π Γ} (h : Plain (E := E) (.safe y)) (b T) :
    step C k z u y (b, patch W T) = (step C k z u y (b, T)).map fun r => (r.1, r.2.1, patch W r.2.2) := by
  cases y with
  | peek => simp only [step, PMF.pure_map]; exact congrArg (fun t => PMF.pure (t, b, patch W T)) (funext fun y => by simp [shown, patch, Masked])
  | put n w => simp only [step, PMF.pure_map]; exact congrArg (fun t => PMF.pure ((), b, t)) (funext fun y => by cases y <;> simp [written, patch, Masked])
  | _ => simp only [step, law_patch W (code_free h b), PMF.map_comp]; rfl
theorem val_patch (W : Table π Γ R₀) {p : Prog (Sub π Γ E) (Sub.Ans RE) α} (h : Free Plain p) (F : α × Safe π Γ R₀ × σ → ℝ≥0∞) (b T s) :
    val (world C k z u H) V p F ((b, patch W T), s) = val (world C k z u H) V p (fun r => F (r.1, (r.2.1.1, patch W r.2.1.2), r.2.2)) ((b, T), s) := by
  induction p generalizing b T s with
  | ret a => simp only [val_ret]
  | draw l f ih => simp only [val_draw]; exact congrArg _ (funext fun a => ih a (h a) b T s)
  | ask x f ih =>
    simp only [val_ask]
    rcases x with y | x | v
    · simp only [world]; split
      · simp only [step_patch W h.1, mean_map, Sum.elim_inr]
        exact congrArg _ (funext fun a => ih a.1 (h.2 _) ..)
      · simp only [mean_pure, Sum.elim_inl]
    · simp only [world, mean_map, Sum.elim_inr]
      exact congrArg _ (funext fun a => ih a.1 (h.2 _) ..)
    · simp only [world, mean_pure, Sum.elim_inl]

/-! ## Entries that stay -/
def Firm : Low π Γ R₀ → Prop | .pub (.root ..) | .pub (.mask ..) | .cell .. => True | _ => False
def Grows (T T' : Table π Γ R₀) : Prop := ∀ y v, Firm y → T y = some v → T' y = some v
theorem Grows.ro {y} {T : Table π Γ R₀} {r} (hr : r ∈ (ro Low.law y T).support) : Grows T r.2 := fun x v _ e => by
  rcases e' : T y with _ | w
  · rw [(mem_ro _ hr).1, update_of_ne (by rintro rfl; cases e.symm.trans e'), e]
  · rw [ro_some _ e'] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact e
/-- Roots, masks and cells stay, and so do name and seeds of a run that has a name. -/
def Stays (b b' : Safe π Γ R₀) : Prop := Grows b.2 b'.2 ∧ ∀ x, (b.1.sec x).sid ≠ none → (b'.1.sec x).sid = (b.1.sec x).sid ∧ (b'.1.sec x).seeds = (b.1.sec x).seeds
theorem Stays.step {b : Safe π Γ R₀} (h : b.1.Fine C k) {y} (o : b.1.Open C R₀ y) : ∀ r ∈ (step C k z u y b).support, Stays b r.2 := by
  intro r hr
  have tab {p : OnLow π Γ R₀ (y.Ans × Notes π Γ.ρ)} {x} (hx : x ∈ (lawWith (ro Low.law) p b.2).support) : Grows b.2 x.2 :=
    lawWith_inv (h := ro Low.law) (Inv := Grows b.2) (fun _ _ g _ hr y v f e => Grows.ro hr y v f (g y v f e)) p (fun _ _ _ => id) x hx
  have one {i cm s} {b' : Notes π Γ.ρ} (e : b'.sec = update b.1.sec (i, cm) s) (c : (b.1.sec (i, cm)).sid ≠ none → s.sid = (b.1.sec (i, cm)).sid ∧ s.seeds = (b.1.sec (i, cm)).seeds) (x)
      (n : (b.1.sec x).sid ≠ none) : (b'.sec x).sid = (b.1.sec x).sid ∧ (b'.sec x).seeds = (b.1.sec x).seeds := by
    rw [e]; by_cases d : x = (i, cm)
    · subst d; rw [update_self]; exact c n
    · rw [update_of_ne d]; exact ⟨rfl, rfl⟩
  have notes : Leaves (fun r => ∀ x, (b.1.sec x).sid ≠ none → (r.2.sec x).sid = (b.1.sec x).sid ∧ (r.2.sec x).seeds = (b.1.sec x).seeds) (code C k z u y b.1) := by
    cases y with
    | pub | root | use => exact lv_map (lv_all _ fun _ _ _ => ⟨rfl, rfl⟩)
    | peek | put => exact fun _ _ => ⟨rfl, rfl⟩
    | deal i cm => exact lv_seq _ fun _ => lv_seq _ fun _ => one rfl fun c => (c (h.early (by rw [o.2.1]; norm_num))).elim
    | take i cm => exact lv_seq _ fun _ => one rfl fun c => (c (h.early (by rw [o.2.1]; norm_num))).elim
    | greet i cm => exact lv_seq _ fun _ => lv_seq _ fun _ => one rfl fun c => (c (h.early (by rw [o.2.1]; norm_num))).elim
    | meet i cm => exact lv_seq _ fun _ => one rfl fun _ => ⟨rfl, rfl⟩
  cases y with
  | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun _ _ _ => id, fun _ _ => ⟨rfl, rfl⟩⟩
  | put n w =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    refine ⟨fun y v f e => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    rcases y with y | _ | _ | _
    · have : w y = none := by_contra fun c => by have := o.2 y c; cases y <;> first | exact f | cases this
      simp only [written, this, Option.none_or, e]
    all_goals exact e
  | _ => obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨tab hx, lawWith_leaves notes _ x hx⟩
theorem Stays.ends {b : Safe π Γ R₀} (h : b.1.Fine C k) (p : Prog (Sub π Γ E) (Sub.Ans RE) α) (s : σ) :
    ∀ r, .inr r ∈ (ends (world C k z u H) p (b, s)).support → Stays b r.2.1 := fun r hr => by
  refine (ends_inv (I := fun t : Safe π Γ R₀ × σ => t.1.1.Fine C k ∧ Stays b t.1) (fun x t r i hr => ?_) p ⟨h, fun _ _ _ => id, fun _ _ => ⟨rfl, rfl⟩⟩ r hr).2
  rcases x with y | x | v <;> simp only [world] at hr
  · split at hr
    · next o =>
      obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e
      have k := Stays.step i.1 o a ha
      exact ⟨i.1.step o a ha, fun y v f e => k.1 y v f (i.2.1 y v f e), fun x n => let ⟨c, d⟩ := i.2.2 x n; let ⟨c', d'⟩ := k.2 x (c ▸ n); ⟨c'.trans c, d'.trans d⟩⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr
  · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases e; exact i
  · cases (PMF.mem_support_pure_iff ..).1 hr

end Glaze.Game.Generated.Plants.Masking
