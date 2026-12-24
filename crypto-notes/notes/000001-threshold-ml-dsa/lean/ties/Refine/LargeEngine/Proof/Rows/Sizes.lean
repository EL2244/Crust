import Refine.LargeEngine.Proof.Rows.Places
import Refine.LargeEngine.Proof.Side.Facts
/-! # The numbers of groups and of entries of stars -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

variable {ρ : Ring} {P : Plan} {width : ℕ}
/-- The rows hold this many groups, each of this width, and sets with this many entries. -/
structure Counted (P : Plan) (width groups stars : ℕ) (B : Rowed ρ) : Prop where
  groups : B.groups.length = groups ∧ ∀ x ∈ B.groups, x.1.count = width ∧ x.2.1.count = x.1.count
  sets : (∀ x ∈ B.sets, SetOk P ρ x.1 x.2.1) ∧ (B.sets.map fun x => x.1.period.val * x.1.runs.val).sum = stars
theorem Counted.join {A B : Rowed ρ} {g g' s s' : ℕ} (h : Counted P width g s A) (h' : Counted P width g' s' B) :
    Counted P width (g + g') (s + s') (A ++ B) :=
  ⟨⟨by simp [h.groups.1, h'.groups.1], List.forall_mem_append.2 ⟨h.groups.2, h'.groups.2⟩⟩,
    List.forall_mem_append.2 ⟨h.sets.1, h'.sets.1⟩, by simp [h.sets.2, h'.sets.2]⟩
theorem Counted.of_eq {A : Rowed ρ} {g g' s s' : ℕ} (h : Counted P width g s A) (e : g = g') (e' : s = s') : Counted P width g' s' A :=
  e ▸ e' ▸ h
theorem counted_terms (t : List (Read × Ten ρ)) : Counted P width 0 0 { terms := t } := ⟨⟨rfl, by simp⟩, by simp, rfl⟩
theorem counted_all {α : Type} {l : List α} {m : List (Rowed ρ)} {g s : α → ℕ} (h : List.Forall₂ (fun a B => Counted P width (g a) (s a) B) l m) :
    Counted P width (l.map g).sum (l.map s).sum (.all m) := by
  induction h with
  | nil => exact counted_terms []
  | cons p _ ih => exact p.join ih
theorem counted_product (x y : Grid) (fam : List (Chk ρ)) : Counted P width fam.length 0 (productRows width x y fam) :=
  ⟨⟨by simp [productRows, runs_length], fun z hz => by
    simp only [productRows, runs, List.mem_flatMap, List.mem_singleton] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl⟩⟩, by simp [productRows], rfl⟩
theorem counted_form (pts : List Vector) (f : Form) (fam : List (Chk ρ)) (h : ∀ x ∈ f.star, ∀ g < fam.length, SetOk P ρ x g) :
    Counted P width (f.products.val.length * fam.length) ((f.star.map fun x => fam.length * (x.period.val * x.runs.val)).getD 0)
      (formRows pts width f fam) := by
  have a := counted_all (P := P) (width := width) (g := fun _ => fam.length) (s := fun _ => 0) (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun (x : Wire × Wire) (_ : x ∈ f.products.val) => counted_product (gridAt pts x.1.val) (gridAt pts x.2.val) fam))
  have b := counted_all (P := P) (width := width) (g := fun _ => 0) (s := fun _ => 0) (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun (w : Wire) (_ : w ∈ f.linear.toList) => counted_terms (linearRows .Out (gridAt pts w.val) fam).terms))
  have c : Counted P width 0 ((f.star.map fun x => fam.length * (x.period.val * x.runs.val)).getD 0)
      ({ sets := f.star.toList.flatMap fun x => fam.zipIdx.map fun y => (x, y.2, y.1) } : Rowed ρ) := by
    cases e : f.star with
    | none => exact counted_terms []
    | some x =>
      refine ⟨⟨rfl, by simp⟩, fun z hz => ?_, by simp [Function.comp_def]⟩
      simp only [Option.toList_some, List.flatMap_singleton, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact h x e _ (by simpa using (List.mem_zipIdx' hy).1)
  exact ((a.join b).join c).of_eq (by simp) (by simp)
theorem counted_place (pts : List Vector) (val : ℕ → Chk ρ) (slots : ℕ) {i : ℕ} {step : Step} (ok : StepOk P i) (e : stepAt P i = step)
    {B : Rowed ρ} {s s₁ : Source} (eB : placeRows ρ pts val slots width step s = some (B, s₁)) :
    Counted P width (productsIn ρ step * upTo step.count.val (degreeOf ρ))
      (if ρ = formRing step then (step.form.star.map fun x => step.count.val * x.runs.val).getD 0 else 0) B := by
  simp only [StepOk, e] at ok
  obtain ⟨-, -, -, -, ok⟩ := ok
  have plain : ∀ a : List (Chk ρ), step.form.star = none → Counted P width (step.form.products.val.length * a.length) 0
      (formRows pts width step.form a) := fun a e => (counted_form pts step.form a (by simp [e])).of_eq rfl (by simp [e])
  unfold placeRows at eB
  cases hk : step.kind <;> simp only [hk] at ok eB
  case Gate w =>
    have no : ¬ IsLift step := by simp [IsLift, hk]
    simp only [productsIn, formRing, no, if_false, false_and, ok.2.1]
    split at eB
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      exact ((plain a ok.2.1).join (counted_terms _)).of_eq (by simp [family_length ea, *]) (by simp)
    · obtain ⟨rfl, rfl⟩ := pure_some eB
      exact (counted_terms []).of_eq (by simp [*]) (by simp)
  case Lift n rho formed w z iota =>
    have lift : IsLift step := ⟨_, _, _, _, _, _, hk⟩
    have none : step.form.star = none := by
      have := ok.2.2.2.1
      split at this
      · exact this.2
      · rw [this]; rfl
    simp only [productsIn, formRing, lift, if_true, true_and, none]
    split at eB
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨b, s₃, eb, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      have : ρ ≠ .Bit := by rcases ok.1 with e | e <;> simp [*]
      exact (((counted_product _ _ a).join (counted_product _ _ b)).join (counted_terms _)).of_eq
        (by rw [family_length ea, family_length eb, if_neg this, if_pos ‹_›]; omega) (by simp)
    rw [if_neg ‹¬ ρ = step.ring›]
    split at eB
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      exact ((plain a none).join (counted_terms _)).of_eq (by rw [family_length ea, if_pos ‹_›]; simp) (by simp)
    · obtain ⟨rfl, rfl⟩ := pure_some eB
      exact (counted_terms []).of_eq (by simp [*]) (by simp)
  case Values t w =>
    have no : ¬ IsLift step := by simp [IsLift, hk]
    simp only [productsIn, formRing, no, if_false, false_and]
    split at eB
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      subst ρ
      have la := family_length ea
      have o4 := ok.2.2.2.2.2
      refine (Counted.join (g' := 0) (s' := 0) ?_ (by split <;> exact counted_terms _)).of_eq (add_zero _) (add_zero _)
      simp only [if_true, add_zero]
      split at o4
      · obtain ⟨p1, p2, u, p3, -⟩ := o4
        simp only [*, if_true, Option.map_some, Option.isSome_some]
        exact (counted_terms []).of_eq (by simp) (by simp)
      · simp only [*, if_false, Option.isSome_none, Bool.false_eq_true]
        cases es : step.form.star with
        | none => exact (plain a es).of_eq (by simp [la, es]) rfl
        | some x =>
          obtain ⟨p1, p2, p3, p4, p5, ⟨k, p6⟩, p7, p8⟩ := o4.star x es
          have pos : 0 < x.period.val := by omega
          have ec : step.count.val = x.period.val * k := Nat.eq_of_mul_eq_mul_right p5 (by rw [p8, p6]; ring)
          have lk : a.length = k := by
            rw [la, es, Option.map_some, Option.getD_some, ec, upTo, show x.period.val * k + x.period.val - 1 = x.period.val * k + (x.period.val - 1)
              by omega, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), add_zero]
          have has : ∀ u ∈ [x.x, x.s], ∃ s, Has P u step.ring (countAt P u) s := fun u hu =>
            let ⟨_, s, _, p⟩ := o4.wires u (by simp only [formWires, es]; exact List.mem_append_right _ (by simpa using hu)); ⟨s, p⟩
          refine (counted_form pts step.form a fun y hy g hg => ?_).of_eq (by simp [p1]) (by simp only [es, Option.map_some, Option.getD_some, lk, ec]; ring)
          obtain rfl : x = y := by simpa [es] using hy
          exact ⟨p3, p4, p5, has _ (by simp), has _ (by simp), p6 ▸ Nat.mul_le_mul_left _ (lk ▸ hg), p7⟩
    · obtain ⟨rfl, rfl⟩ := pure_some eB
      exact (counted_terms []).of_eq (by simp [*]) (by simp [*])

theorem layout_width (l : List Step) (ρ : Ring) : (layout l ρ).width = widthIn ρ l := by unfold layout; dsimp only; split <;> rfl
theorem layout_stars (l : List Step) (ρ : Ring) : (layout l ρ).stars = starsIn ρ l := by unfold layout; dsimp only; split <;> rfl
/-- The three parts of the rows. -/
theorem rows_parts {pts : List Vector} {s s' : Source} {val : List (Chk ρ)} {B : Rowed ρ} (e : rowsOf ρ P pts s = some ((val, B), s')) :
    ∃ a b s₁ s₂, draws ρ (P.terms.slots.val * coords ρ) s = some (val, s₁) ∧
      P.steps.val.mapM (placeRows ρ pts (val.getD · 0) P.terms.slots.val (layout P.steps.val ρ).width) s₁ = some (a, s₂) ∧
      (List.range P.nodes.val.length).mapM (domainRows ρ P pts) s₂ = some (b, s') ∧ B = .all a ++ .all b := by
  obtain ⟨v, s₁, e₁, e⟩ := bind_some e
  obtain ⟨a, s₂, e₂, e⟩ := bind_some e
  obtain ⟨b, s₃, e₃, e⟩ := bind_some e
  obtain ⟨p, rfl⟩ := pure_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
  exact ⟨a, b, s₁, s₂, e₁, e₂, e₃, all_append ..⟩
theorem counted_rows (hP : Shaped P) {pts : List Vector} {s s' : Source} {val : List (Chk ρ)} {B : Rowed ρ}
    (e : rowsOf ρ P pts s = some ((val, B), s')) : val.length = P.terms.slots.val * coords ρ ∧
      Counted P (layout P.steps.val ρ).width (groupsIn ρ P.steps.val) (layout P.steps.val ρ).stars B := by
  obtain ⟨a, b, s₁, s₂, e₁, e₂, e₃, rfl⟩ := rows_parts e
  have ha := counted_all ((List.forall₂_and_left _ _).2 ⟨fun _ h => h, each_some e₂⟩ |>.imp fun step B ⟨m, _, _, p⟩ =>
    let ⟨i, hi, e⟩ := List.getElem_of_mem m; counted_place pts _ _ (hP.steps i hi) ((step_at hi).trans e) p)
  have hb := counted_all (P := P) (width := (layout P.steps.val ρ).width) (g := fun _ => 0) (s := fun _ => 0)
    ((each_some e₃).imp fun i B ⟨_, _, p⟩ => by
      unfold domainRows at p
      split at p
      · obtain ⟨_, _, rfl⟩ := map_some p; exact counted_terms _
      · obtain ⟨rfl, _⟩ := pure_some p; exact counted_terms _)
  exact ⟨draws_length e₁, (ha.join hb).of_eq (by simp [groupsIn]) (by simp [layout_stars, starsIn])⟩
theorem Counted.few {B : Rowed ρ} {g s : ℕ} (h : Counted P width g s B) (hg : g < 2 ^ 62) (hs : s < 2 ^ 62) : Few B := by
  refine ⟨h.groups.1 ▸ hg, lt_of_le_of_lt ?_ (h.sets.2 ▸ hs)⟩
  simpa using List.card_nsmul_le_sum (B.sets.map fun x => x.1.period.val * x.1.runs.val) 1 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, p, q, -⟩ := h.sets.1 x hx
    exact Nat.mul_pos (by omega) q

end Refine.LargeEngine.Sides
