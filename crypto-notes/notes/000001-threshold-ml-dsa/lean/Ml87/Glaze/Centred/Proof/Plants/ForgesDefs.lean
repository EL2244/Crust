import Ml87.Glaze.Centred.Proof.Plants.ForgesTools
-- A copy of `Glaze.Centred.Proof.Plants.ForgesDefs` at the constants of ML-DSA-87.
/-! # Forged tags: the values under keys beside the notes of level 2 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Forging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)

/-- The link and the root that the run of `i` on a name holds toward `j`. -/
def linkAt (b : Notes π Γ.ρ) (sid : Dig) (i j : Party Γ.ρ) : Option (Link Γ R₀) :=
  (b.owner (sid, i)).bind fun cm => ((b.sec (i, cm)).got j).bind fun e => linkOf C z i e.1
def rootOf (b : Notes π Γ.ρ) (T : Table π Γ R₀) (sid : Dig) (i j : Party Γ.ρ) : Option Dig :=
  (b.owner (sid, i)).bind fun cm => T (.pub (.root sid {i, j} (among (b.sec (i, cm)).seeds {i, j})))
/-- The value at the point has entered a message. -/
def Sent (b : Notes π Γ.ρ) (T : Table π Γ R₀) : Locked Γ R₀ → Prop
  | .pad i _ cm _ => (b.sec (i, cm)).stage ≠ 0
  | .tag i j cm x bx => ∃ ct tag, b.mail (i, cm, j) = some (ct, bx, tag) ∧ linkOf C z j ct = some x
  | .same sid i j x root => b.said (sid, i, j) ≠ none ∧ linkAt C z b sid i j = some x ∧ rootOf b T sid i j = some root
/-- The values `g` fit the messages, and are those of `ω` elsewhere. -/
structure Fits (b : Notes π Γ.ρ) (T : Table π Γ R₀) (ω g : Cells Γ R₀) : Prop where
  free : ∀ c, ¬ Sent C z b T c → g c = ω c
  mail : ∀ i cm j ct box tag x, b.mail (i, cm, j) = some (ct, box, tag) → linkOf C z j ct = some x →
    g (.tag i j cm x box) = tag ∧ ∀ U, Deals i U → j ∉ U.1 → (b.sec (i, cm)).seeds U = some (box U - g (.pad i j cm x) U)
  said : ∀ sid i j v x root, b.said (sid, i, j) = some v → linkAt C z b sid i j = some x → rootOf b T sid i j = some root → g (.same sid i j x root) = v
structure Good (b : Notes π Γ.ρ) (T : Table π Γ R₀) : Prop where
  fine : b.Fine C 2
  sent : ∀ i cm l, (b.sec (i, cm)).stage ≠ 0 → l ∉ C → l ≠ i → ∃ e, (b.sec (i, cm)).sent l = some e ∧ linkOf C z l e.1 ≠ none
  roots : ∀ i cm sid j, (b.sec (i, cm)).sid = some sid → T (.pub (.root sid {i, j} (among (b.sec (i, cm)).seeds {i, j}))) ≠ none
  said : ∀ sid i j, b.said (sid, i, j) ≠ none → b.owner (sid, i) ≠ none
  mail : ∀ i cm j, b.mail (i, cm, j) ≠ none → (b.sec (i, cm)).stage ≠ 0
/-- The largest value at level 1. -/
def best (b : Notes π Γ.ρ) (T : Table π Γ R₀) (ω : Cells Γ R₀) (f : Cells Γ R₀ → ℝ≥0∞) : ℝ≥0∞ := ⨆ g, ⨆ _ : Fits C z b T ω g, f g
def Step (y : Chan π Γ) : Prop := ∀ b T (f : Cells Γ R₀ → (y.Ans × Notes π Γ.ρ) × Table π Γ R₀ → ℝ≥0∞), Good C z b T → b.Open C R₀ y → (∀ g r, f g r ≤ 1) →
  mean (cells Γ R₀) (fun ω => best C z b T ω fun g => mean (lawWith (ro Low.law) (fixedAt g (code C 1 z u y b)) T) (f g)) ≤
    mean (lawWith (ro Low.law) (code C 2 z u y b) T) (fun r => mean (cells Γ R₀) fun ω => best C z r.1.2 r.2 ω (f · r)) + y.cost / 2 ^ 256
/-- The roots stay. -/
def Keeps (T T' : Table π Γ R₀) : Prop := ∀ sid G s v, T (.pub (.root sid G s)) = some v → T' (.pub (.root sid G s)) = some v

variable {C z u} {b b' : Notes π Γ.ρ} {T T' : Table π Γ R₀} {ω g : Cells Γ R₀}
theorem Ext.keeps (h : Ext T T') : Keeps T T' := fun _ _ _ _ => h _ _
theorem le_best (h : Fits C z b T ω g) (f) : f g ≤ best C z b T ω f := le_iSup₂_of_le g h le_rfl
theorem best_le {f e} (h : ∀ g, Fits C z b T ω g → f g ≤ e) : best C z b T ω f ≤ e := iSup₂_le h
theorem linkOf_ct {l c x} (h : linkOf C z l c = some x) : (z.link x).1 = c := by
  unfold linkOf at h; split at h
  · cases h
  · have := List.find?_some h; exact (of_decide_eq_true this).2.2.2
theorem linkOf_bad {l} (h : l ∈ C) (c) : linkOf C z l c = none := if_pos h
theorem linkOf_link {i j} (hi : i ∉ C) (hj : j ∉ C) (ne : j ≠ i) (k) : linkOf C z j (z.link (k, i, j)).1 ≠ none := by
  rw [linkOf, if_neg hj, Ne, List.find?_eq_none]
  exact fun h => h (k, i, j) (by simp) (by simp [hi, ne.symm])
theorem Good.rootOf (h : Good C z b T) (k : Keeps T T') {sid i j} (s : b.owner (sid, i) ≠ none) : rootOf b T' sid i j = rootOf b T sid i j := by
  obtain ⟨cm, e⟩ := Option.ne_none_iff_exists'.1 s
  obtain ⟨v, t⟩ := Option.ne_none_iff_exists'.1 (h.roots i cm sid j ((h.fine.owner ..).1 e))
  simp only [Forging.rootOf, e, Option.bind_some, t, k _ _ _ _ t]
/-- A change that sends nothing. -/
theorem Fits.frame (h : Fits C z b T ω g) (good : Good C z b T) (k : Keeps T T') (hm : b'.mail = b.mail) (hs : b'.said = b.said) (ho : b'.owner = b.owner)
    (st : ∀ y, (b.sec y).stage ≠ 0 → (b'.sec y).stage ≠ 0) (sd : ∀ y U x, y.1 ∉ U.1 → (b.sec y).seeds U = some x → (b'.sec y).seeds U = some x)
    (kp : ∀ y, (b.sec y).sid ≠ none → (b'.sec y).seeds = (b.sec y).seeds ∧ (b'.sec y).got = (b.sec y).got) : Fits C z b' T' ω g := by
  have same (sid i j) (s : b.said (sid, i, j) ≠ none) : linkAt C z b' sid i j = linkAt C z b sid i j ∧ rootOf b' T' sid i j = rootOf b T sid i j := by
    rw [← good.rootOf k (good.said _ _ _ s)]
    obtain ⟨cm, e⟩ := Option.ne_none_iff_exists'.1 (good.said _ _ _ s)
    obtain ⟨e₁, e₂⟩ := kp (i, cm) (by rw [(good.fine.owner ..).1 e]; simp)
    simp only [linkAt, rootOf, ho, e, Option.bind_some, e₂, true_and]; rw [e₁]
  refine ⟨fun c n => h.free c fun s => n ?_, fun i cm j ct box tag x m l => ?_, fun sid i j v x root s l r => ?_⟩
  · cases c with
    | pad => exact st _ s
    | tag => simpa only [Sent, hm] using s
    | same => exact ⟨hs ▸ s.1, (same _ _ _ s.1).1 ▸ s.2.1, (same _ _ _ s.1).2 ▸ s.2.2⟩
  · obtain ⟨a, a'⟩ := h.mail i cm j ct box tag x (hm ▸ m) l
    exact ⟨a, fun U d n => sd (i, cm) U _ (Keys.deals_not_mem d) (a' U d n)⟩
  · rw [hs] at s
    have := same sid i j (by simp [s])
    exact h.said sid i j v x root s (this.1 ▸ l) (this.2 ▸ r)
theorem Fits.keeps (h : Fits C z b T ω g) (good : Good C z b T) (k : Keeps T T') : Fits C z b T' ω g :=
  h.frame good k rfl rfl rfl (fun _ s => s) (fun _ _ _ _ s => s) fun _ _ => ⟨rfl, rfl⟩
/-- A call that sends nothing, and that level 2 follows short of the event `Bad`. -/
theorem step_of {y : Chan π Γ} (Bad : Notes π Γ.ρ → Table π Γ R₀ → Cells Γ R₀ → Prop)
    (pay : ∀ b T, mean (cells Γ R₀) (fun ω => ind (Bad b T ω)) ≤ y.cost / 2 ^ 256)
    (track : ∀ b T ω g, Good C z b T → b.Open C R₀ y → Fits C z b T ω g → ¬ Bad b T ω →
      Tracks T (fun a a' => a = a' ∧ ∀ T', Keeps T T' → Fits C z a.2 T' ω g) (fixedAt g (code C 1 z u y b)) (code C 2 z u y b)) : Step C z u y := by
  intro b T f good o one
  rw [mean_comm]
  refine (mean_le_add_bad (B := Bad b T) _ (fun ω => best_le fun g _ => mean_le_one _ (one g)) fun ω _ n => best_le fun g fits => ?_).trans
    (add_le_add_right (pay b T) _)
  refine track b T ω g good o fits n T _ _ (fun _ _ e => e) ?_
  rintro a _ T' e ⟨rfl, l⟩
  exact le_best (l T' e.keeps) fun g => f g (a, T')
/-- One place of a uniform table of values meets a given string. -/
theorem hit (c : Locked Γ R₀) (P : c.Ans → Prop) (h : mean (Common.unif c.Ans) (fun v => ind (P v)) ≤ 1 / 2 ^ 256) :
    mean (cells Γ R₀) (fun ω => ind (P (ω c))) ≤ 1 / 2 ^ 256 := by
  rw [mean_update c]; simpa only [update_self, mean_const] using h
theorem hits {E : Party Γ.ρ → Cells Γ R₀ → Prop} (h : ∀ j, mean (cells Γ R₀) (fun ω => ind (E j ω)) ≤ 1 / 2 ^ 256) :
    mean (cells Γ R₀) (fun ω => ind (∃ j, E j ω)) ≤ (2 * Γ.ρ.N : ℕ) / 2 ^ 256 := by
  refine (le_of_eq (by simp)).trans ((mean_ind_exists_le univ _ E).trans ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans ?_))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  gcongr; omega
theorem fixedAt_pub (g : Cells Γ R₀) (y : Ora₅ π Γ.ρ) : fixedAt g (low (.pub y)) = low (.pub y) := via_call ..
theorem fixedAt_pad (g : Cells Γ R₀) (i j cm x) : fixedAt (π := π) (α := Box Γ.ρ) g (low (.lock (.pad i j cm x))) = pure (g (.pad i j cm x)) := rfl
theorem fixedAt_tag (g : Cells Γ R₀) (i j cm x y) : fixedAt (π := π) (α := B32) g (low (.lock (.tag i j cm x y))) = pure (g (.tag i j cm x y)) := rfl
theorem fixedAt_same (g : Cells Γ R₀) (s i j x y) : fixedAt (π := π) (α := B32) g (low (.lock (.same s i j x y))) = pure (g (.same s i j x y)) := rfl
theorem fixedAt_bind {β : Type} (g : Cells Γ R₀) (q : OnLow π Γ R₀ α) (f : α → OnLow π Γ R₀ β) : fixedAt g (q >>= f) = fixedAt g q >>= fun a => fixedAt g (f a) := via_bind ..
theorem fixedAt_pure (g : Cells Γ R₀) (a : α) : fixedAt (π := π) g (pure a) = pure a := rfl
theorem fixedAt_map {β : Type} (g : Cells Γ R₀) (q : OnLow π Γ R₀ α) (f : α → β) : fixedAt g (f <$> q) = f <$> fixedAt g q := via_map ..
theorem fixedAt_ite (g : Cells Γ R₀) (c : Prop) [Decidable c] (q q' : OnLow π Γ R₀ α) : fixedAt g (if c then q else q') = if c then fixedAt g q else fixedAt g q' :=
  via_ite ..
theorem fixedAt_sample (g : Cells Γ R₀) (l : PMF α) : fixedAt (π := π) g (sample l) = sample l := rfl
theorem fixedAt_each {n : ℕ} (g : Cells Γ R₀) (f : Fin n → OnLow π Γ R₀ α) : fixedAt g (each n f) = each n fun j => fixedAt g (f j) := via_each ..
theorem fixedAt_beside (g : Cells Γ R₀) (i : Party Γ.ρ) (d : α) (f : Party Γ.ρ → OnLow π Γ R₀ α) : fixedAt g (beside i d f) = beside i d fun j => fixedAt g (f j) := by
  simp only [beside, forMembers, fixedAt_each, fixedAt_ite, fixedAt_pure]
theorem rootAt_low {k} (h : k < 4) (s : Sec π Γ.ρ) (sid G) : rootAt (R₀ := R₀) k s sid G = low (.pub (.root sid G (among s.seeds G))) :=
  if_neg fun c => by omega

end Glaze.Game.Generated.Plants.Forging
