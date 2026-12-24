import Ml87.Glaze.Groups.Proof.Engine.IdealGate
import Ml87.Glaze.Groups.Proof.Engine.Real
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Ideal` for keys on small groups.
/-! # The simulator below the written draw is the simulator below the late session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor honest hybrid)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {id : Sid} {c : ℕ} {a : Lane (setup Γ C)}

theorem enrol_strip (y : Seat Γ C) (l : Pools Γ) : enrol y (stripped l) = stripped (enrol y l) := by
  have admit (l : Pools Γ) : update (stripped l) y.1 ((stripped l y.1).map fun p => { p with admitted := p.admitted ∪ {y.2.1} }) =
      stripped (update l y.1 ((l y.1).map fun p => { p with admitted := p.admitted ∪ {y.2.1} })) := by
    rw [stripped_update, stripped, Option.map_map, Option.map_map]; rfl
  unfold enrol
  cases (honest y.2.2.2.old).head? with
  | none => exact admit l
  | some i₀ =>
    simp only [Option.elim_some, show stripped l y.1 = none ↔ l y.1 = none from Option.map_eq_none_iff]
    split
    · refine Eq.trans ?_ (admit _); rw [stripped_update]; rfl
    · exact admit l
/-- A seat, with the simulator's names. -/
theorem named_seat (ok : Γ.OnLines) (h : Seated r s z fed w l tab) (d : Due z l tab) (ha : w.runs[c]? = some a) (st : Seats z id c a) :
    let y : Seat Γ C := (id, a.party, c, a.dg.1); let u := naming r s y w (tab, enrol y l)
    Seated r s (z.sit id c a) fed w u.2 u.1 ∧ enrol y (stripped l) = stripped u.2 ∧ Due (z.sit id c a) u.2 u.1 := by
  intro y u
  have sat := h.sit ok ha st
  obtain ⟨p, _, e, rfl, -, set, -, hd, tidy, ad⟩ := h.enrol ok ha st
  have u₁ : u.1 = update tab (id, a.party) (shares a, truth r s a) := by simp only [u, y, naming, ha, Option.elim_some]
  refine ⟨u₁ ▸ sat.follows (Follows.update fun p t => ?_), ?_, fun id' t ht p' e' all => ?_⟩
  · split
    · exact ⟨⟨t.1, t.2, t.3, t.4, t.5⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩
    · exact ⟨t, .refl _, rfl⟩
  · rw [enrol_strip]
    simp only [u, naming, stripped_update, Option.map_map]
    refine (update_eq_self y.1 _).symm.trans (congrArg _ (congrArg (Option.map · _) (funext fun p => ?_)))
    simp only [comp]; split <;> rfl
  · by_cases n : id' = id
    · subst n
      obtain rfl : a.dg.1 = t := by simpa [Desk.sit] using ht
      have fresh : ∃ j ∈ p.set, ¬ j ∈ C ∧ j ∉ p.sealed := by
        have m := mem_sdiff.1 (h.world.member (List.mem_of_getElem? ha))
        exact ⟨a.party, set ▸ m.1, m.2, fun q => (ad _).1 (tidy.taken (tidy.sealed q)) st.2.1⟩
      simp only [u, y, naming, e, update_self, Option.map_some, if_pos fresh, hd, Option.elim_some, Option.mem_def, Option.some.injEq] at e'
      subst e'; rfl
    · have other (j) : u.1 (id', j) = tab (id', j) := by rw [u₁, update_of_ne (by simp [n])]
      simp only [other]
      refine d id' t ((update_of_ne n ..).symm.trans ht) p' ?_ fun i hi => ?_
      · simpa only [u, y, naming, e, update_of_ne n] using e'
      · have : update z.seat (id, a.party) (some c) (id', i) ≠ none := all i hi
        rwa [update_of_ne (by simp [n])] at this
theorem hear_undue (i : Party Γ.ρ) (x : Run Γ) (p : Late Γ) : Late.hear i x (undue p) = undue (Late.hear i x p) ∧ (Late.hear i x p).due = p.due ∧ (Late.hear i x p).last = p.last := by
  cases x <;> dsimp only [Late.hear, undue] <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
theorem say_undue (i : Party Γ.ρ) (x : Run Γ) (p : Option (Late Γ)) : Late.say i x (p.map undue) = Late.say i x p := by cases x <;> cases p <;> rfl

variable (r s) in
/-- Desk, feeds and runs agree, and the two late sessions differ in the named part alone. -/
def Twinned (u : Coupled Γ C × (World (setup Γ C) × Unit) × Pools Γ) (u' : Coupled Γ C × (World (setup Γ C) × Table Γ) × Pools Γ) : Prop :=
  u.1 = u'.1 ∧ u.2.1.1 = u'.2.1.1 ∧ Seated r s u'.1.1 u'.1.2 u'.2.1.1 u'.2.2 u'.2.1.2 ∧ u.2.2 = stripped u'.2.2 ∧ Due u'.1.1 u'.2.2 u'.2.1.2
theorem twinned_net (ok : Γ.OnLines) (π : Trapdoor (setup Γ C)) (x u u') (h : Twinned r s u u') :
    Tied (fun a b => a.1 = b.1 ∧ Twinned r s a.2 b.2) ((idealBelow r s π).net x u) ((simBelow r s π).net x u') := by
  obtain ⟨_, ⟨_, ⟨⟩⟩, _⟩ := u
  obtain ⟨⟨z, fed⟩, ⟨w, tab⟩, l⟩ := u'
  obtain ⟨e₁, e₂, h, e₃, d⟩ := h
  dsimp only at e₁ e₂ h e₃ d
  subst e₁ e₂ e₃
  have plain : Plain (hybrid (rules r) s π r) := fun _ => rfl
  refine .map ?_
  rcases x with x | y
  · refine .map ((carried_tied plain (I := fun z w l l' => Seated r s z fed w l'.2 l'.1 ∧ l.2 = stripped l'.2 ∧ Due z l'.2 l'.1) ?_ ?_ ?_ x ⟨h, rfl, d⟩).mono
      fun a _ b _ t => ⟨t.1, by rw [t.2.1], t.2.2.1, t.2.1 ▸ t.2.2.1 ▸ t.2.2.2⟩)
    · exact fun z z' w w' l l' q m e₁ e₂ => ⟨m _ _ _ q.1, q.2.1, by unfold Due; rw [e₁, e₂]; exact q.2.2⟩
    · rintro z w ⟨⟨⟩, _⟩ ⟨tab, l⟩ c a ⟨q, rfl, d⟩ g
      exact closing_tied q d g
    · rintro z w ⟨⟨⟩, _⟩ ⟨tab, l⟩ id c a ⟨q, rfl, d⟩ ha st
      exact named_seat ok q d ha st
  · simp only [joint, stripped]
    rcases e : l y.1 with _ | p
    · exact .pure ⟨rfl, rfl, rfl, h, rfl, d⟩
    rcases q : z.seat y with _ | c
    · exact .pure ⟨rfl, rfl, rfl, h, rfl, d⟩
    obtain ⟨_, a, e', -, -, sat⟩ := h.seat y c q
    cases e.symm.trans e'
    exact .both _ fun u hu => ⟨rfl, rfl, rfl, Seated.feeding plain q e _ h (Nat.add_sub_cancel' sat.count) u hu, rfl, d⟩
theorem twinned_own (π : Trapdoor (setup Γ C)) (i x u u') (h : Twinned r s u u') :
    Tied (fun a b => a.1 = b.1 ∧ Twinned r s a.2 b.2) ((idealBelow r s π).own i x u) ((simBelow r s π).own i x u') := by
  obtain ⟨_, ⟨_, ⟨⟩⟩, _⟩ := u
  obtain ⟨⟨z, fed⟩, ⟨w, tab⟩, l⟩ := u'
  obtain ⟨e₁, e₂, h, e₃, d⟩ := h
  dsimp only at e₁ e₂ h e₃ d
  subst e₁ e₂ e₃
  show Tied _ (if i ∈ C then _ else PMF.map _ ((late Γ).own (· ∈ C) i x _)) (if i ∈ C then _ else PMF.map _ ((late Γ).own (· ∈ C) i x _))
  rw [late_own, late_own]
  split
  · exact .pure ⟨rfl, rfl, rfl, h, rfl, d⟩
  refine .map (.pure ⟨say_undue .., rfl, rfl, h.follows (Follows.update fun p t => hear_keeps x t), ?_, d.update fun p => (hear_undue i x p).2⟩)
  dsimp only
  rw [stripped_update, stripped, Option.map_map, Option.map_map]
  rw [show Late.hear i x ∘ undue = undue ∘ Late.hear i x from funext fun p => (hear_undue i x p).1]
attribute [local irreducible] Prog.Same in
/-- **The written draw gives what the late session gives.** -/
theorem ideal_tie {τ : Testing} {n : Numbers} {B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))} (ok : Γ.OnLines) : IdealTie r n B := by
  refine Prog.Same.pr (Prog.Same.right _ fun x => Prog.Same.right _ fun y => ?_) _
  have start : Twinned r y.1 (({}, fun _ => (0, none)), (⟨[], [], [], []⟩, ()), fun _ => none) (({}, fun _ => (0, none)), (⟨[], [], [], []⟩, 0), fun _ => none) :=
    ⟨rfl, rfl, seated_start, rfl, fun _ _ q => nomatch q⟩
  exact (Prog.Same.sample_pure _ ((idealBelow r y.1 y.2).from τ C n.Qa n.Qs B x)).trans <|
    (Machine.tied τ C n.Qa n.Qs B (m := idealBelow r y.1 y.2) (m' := simBelow r y.1 y.2) (twinned_net ok y.2) (twinned_own y.2) x start).trans
      (Prog.Same.sample_pure _ ((simBelow r y.1 y.2).from τ C n.Qa n.Qs B x)).symm

end Glaze.Game.Joined.OnEngine
