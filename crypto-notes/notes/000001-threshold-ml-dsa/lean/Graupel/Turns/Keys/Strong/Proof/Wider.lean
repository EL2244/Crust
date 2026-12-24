import Graupel.Turns.Keys.Proof.Clear
open Common.Hop
/-! # After key generation: a longer record makes a goal no easier -/
noncomputable section
namespace Graupel.Turns.Keys.Dealt
open Classical Function Common Common.Threshold
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Test Opens)
open Graupel.IdealKeygen (bodies)
open Graupel.Release (Made)
open Graupel.Turns.Crew (mem_fixed)
open scoped ENNReal
attribute [local irreducible] Short
variable {Aux Mark O D N α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {K : Dealt S D} {o : Origin} {C : Finset Party}
  {M : Model S}

/-- At each fixed table, a longer record gives the goal no more chance. -/
def Falls (win : List N → Goal S α) : Prop := ∀ t l l' a g, l ⊆ l' →
  fixed t ((fun b => decide b) <$> win l' a g) true ≤ fixed t ((fun b => decide b) <$> win l a g) true
/-- Let the dealt keys be bad with chance at most ε. For other keys, let I₀, I₁ and I hold before the choice, before the change
and after a change that passes. If note' adds all entries of note where I holds, it adds no more than ε to the chance of a goal that falls. -/
theorem goal_le [∀ z, Countable (RO z)] {note note' : Noting S N} {win : List N → Goal S α}
    (bad : Keys → Prop) (I₀ I₁ I : Keys → Config S → Prop)
    (start : Leaves (fun y => ¬ bad y.2.1 → I₀ y.2.1 y.2.2) (K.opening C))
    (draw : ∀ c κ g, ∀ κ' ∈ (o.draw c κ).support, I₀ κ g → I₁ κ' (K.filled (bodies κ') g))
    (change : ∀ d κ g, I₁ κ g → Short ((K.base d).moved κ) → I ((K.base d).moved κ) (K.changed d κ g))
    (stay : ∀ κ x g, I κ g → Leaves (fun r => I κ r.2) (M.answer x g))
    (quiet : ∀ κ g z r, note κ g (.oracle z) r = [])
    (sub : ∀ κ g x r, I κ g → note κ g x r ⊆ note' κ g x r)
    (fewer : Falls win) {ε : ℝ} (pos : 0 ≤ ε)
    (few : (lazy K.dist (Prod.fst <$> K.deal) fun _ => none).toOuterMeasure {κ | bad κ} ≤ .ofReal ε) (A) :
    K.chance o C M note' win A ≤ K.chance o C M note win A + ε := by
  have rare : lazy K.dist ((fun κ => decide (bad κ)) <$> Prod.fst <$> K.deal) (fun _ => none) true ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) few
    rw [lazy_map, map_true, PMF.toOuterMeasure_apply]
    refine tsum_congr fun κ => ?_
    by_cases u : bad κ <;> simp [Set.indicator, indB, u]
  have ora (J : Keys → Config S → Prop) (t) (x : Move S) (s s' : Held S Unit N) (G G' : _ → ℝ≥0∞) (hx : x.isOracle)
      (u : s.1 = s'.1 ∧ s'.2 ⊆ s.2 ∧ J s.1.1 s.1.2.1)
      (le : ∀ r (t t' : Held S Unit N), t.1 = t'.1 ∧ t'.2 ⊆ t.2 ∧ J t.1.1 t.1.2.1 → G (r, t) ≤ G' (r, t')) :
      avg (fixed t (kept (fun x g => (fun r => (r.1, r.2, ())) <$> M.answer x g.1) note' x s)) G ≤
        avg (fixed t (kept (fun x g => (fun r => (r.1, r.2, ())) <$> M.answer x g.1) note x s')) G' := by
    obtain ⟨s, l⟩ := s; obtain ⟨_, l'⟩ := s'
    obtain ⟨rfl, m, u⟩ : s = _ ∧ l' ⊆ l ∧ J s.1 s.2.1 := u
    rcases x with z | _ | _ | _ <;> cases hx
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    refine le _ _ _ ⟨rfl, ?_, u⟩
    dsimp only; rw [quiet]; exact List.subset_append_of_subset_right _ m
  have at' (t) : fixed t (K.run o C M note' win A) true ≤ 1 * fixed t (K.run o C M note win A) true +
      fixed t ((fun κ => decide (bad κ)) <$> Prod.fst <$> K.deal) true + 0 := by
    have e : fixed t ((fun κ => decide (bad κ)) <$> Prod.fst <$> K.deal) true = avg (fixed t (K.opening C)) fun y => indB (decide (bad y.2.1)) := by
      rw [fixed_map, fixed_map, map_true, opening, fixed_map, avg_map, avg_map]; rfl
    rw [one_mul, add_zero, e, run, run, play, play, fixed_bind, fixed_bind, bind_true, bind_true, begun, via_self, fixed_map, avg_map, avg_map,
      ← Key.avg_add]
    refine avg_le_avg fun y m => ?_
    by_cases b : bad y.2.1
    · exact (PMF.coe_le_one ..).trans (le_add_left (by simp [indB, b]))
    refine le_add_right ?_
    simp only [Function.comp]
    rw [fixed_run, fixed_run, funext₂ (fixed_ended t _)]
    refine staged_le (fun s s' => s.1 = s'.1 ∧ s'.2 ⊆ s.2 ∧ I₀ s.1.1 s.1.2.1) (fun s s' => s.1 = s'.1 ∧ s'.2 ⊆ s.2 ∧ I₁ s.1.1 s.1.2.1)
      (ora I₀ t) ?_ (ora I₁ t) ?_ _ _ _ ⟨rfl, List.Subset.refl _, mem_fixed start t y m b⟩
    · rintro c ⟨s, l⟩ ⟨_, l'⟩ ⟨(rfl : s = _), m, u⟩
      exact ⟨rfl, fun κ k => ⟨rfl, rfl, m, draw c _ _ κ k u⟩⟩
    rintro d ⟨s, l⟩ ⟨_, l'⟩ q ⟨(rfl : s = _), m, u⟩ ok
    refine ⟨ok, val_le_rel (fun s s' => s.1 = s'.1 ∧ s'.2 ⊆ s.2 ∧ I s.1.1 s.1.2.1) ?_ ?_ q _ _
      ⟨rfl, m, change d _ _ u (of_decide_eq_true ok)⟩⟩
    · rintro a ⟨s, l⟩ ⟨_, l'⟩ ⟨(rfl : s = _), m, -⟩
      exact fewer t _ _ a _ m
    · rintro x ⟨s, l⟩ ⟨_, l'⟩ G G' ⟨(rfl : s = _), m, u⟩ le
      simp only [kept, fixed_map, avg_map]
      refine avg_le_avg fun r k => le _ _ _ ⟨rfl, ?_, mem_fixed (stay _ x _ u) t r k⟩
      exact List.append_subset.2 ⟨List.subset_append_of_subset_left _ (sub _ _ _ _ u), List.subset_append_of_subset_right _ m⟩
  have := lazy_le K.dist _ _ _ 1 0 at'
  rw [one_mul, add_zero] at this
  rw [chance_run, chance_run, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (this.trans (add_le_add le_rfl rare))
/-- With no bad keys and no invariant. -/
theorem goal_wider [∀ z, Countable (RO z)] {note note' : Noting S N} {win : List N → Goal S α}
    (quiet : ∀ κ g z r, note κ g (.oracle z) r = []) (sub : ∀ κ g x r, note κ g x r ⊆ note' κ g x r)
    (fewer : Falls win) (A) :
    K.chance o C M note' win A ≤ K.chance o C M note win A :=
  (goal_le (fun _ => False) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (Leaves.of_forall (fun _ _ => trivial) _)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) quiet
    (fun _ _ _ _ _ => sub ..) fewer le_rfl (by simp) A).trans_eq (add_zero _)
/-- The three counts for such a goal, for a scheme whose states Start at the deal and Reach from the change on have the secrets p. Told says
which attempts wait for the step that the record reads. -/
theorem goal_counts {E : Evaluator} [∀ z, Countable (RO z)] {note : Test E → Noting S N} {win : List N → Goal S α}
    (Start Reach : Secrets → S.State → Prop) (Told : S.State → Secrets → Attempt → Kept E × Pick → Prop)
    (law : lazy K.dist (Prod.fst <$> K.deal) (fun _ => none) = keyGenDist)
    (start : Leaves (fun y => ∀ i, ∃ p, p.table = y.1.table ∧ Start p (y.2.1 i)) K.deal)
    (seat : ∀ f p s, Start p s → Start (f p) (K.secrets f s))
    (turn : ∀ d κ i p s, Start p s → ∃ p', p'.table = (K.base d).table p.table ∧ Reach p' (K.change d κ i s))
    (stay : ∀ (p : Party → Secrets) x g, (∀ i, Reach (p i) (g.state i)) → Leaves (fun r => ∀ i, Reach (p i) (r.2.state i)) (M.answer x g))
    (sound : ∀ p s q a k, Reach p s → Told s q a k → q = p ∧ Made p k.1 ∧ GoodChallenge k.2.2)
    (quiet : ∀ t κ g z r, note t κ g (.oracle z) r = [])
    (sub : ∀ (t t' : Test E) κ g x r, (∀ i p a k v, Told (g.state i) p a k → t κ p a k v → t' κ p a k v) →
      note t κ g x r ⊆ note t' κ g x r)
    (fewer : Falls win) (o : Origin) (C) (c : Count) (ε : ℝ) (A) (pos : 0 ≤ ε) (right : o.Correct E ε) :
    K.chance o C M (note c.test) win A ≤
      K.chance o C M (note Opens) win A + (c.error ε - ε) := by
  cases c
  · exact (goal_wider (quiet Opens) (fun _ _ _ _ => sub _ _ _ _ _ _ fun _ _ _ _ _ _ _ => trivial) fewer A).trans_eq (by simp [Count.error])
  · simp [Count.error, Count.test]
  refine (goal_le (o.Bad E) (fun κ g => ¬ o.Bad E κ ∧ ∀ i, ∃ p, p.table = κ.table ∧ Start p (g.state i))
    (fun κ g => (∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)) ∧ ∀ i, ∃ p, p.table = κ.table ∧ Start p (g.state i))
    (fun κ g => E.Right κ ∧ ∃ p : Party → Secrets, (∀ i, (p i).table = κ.table) ∧ ∀ i, Reach (p i) (g.state i))
    (Leaves.map _ (start.mono fun _ u b => ⟨b, u⟩)) (fun c κ g κ' m u => ⟨fun d ok => by_contra fun w => u.1 ⟨c, κ', m, d, ok, w⟩, fun i => ?_⟩)
    (fun d κ g u ok => ⟨u.1 _ ok, ?_⟩) (fun κ x g ⟨a, p, b, u⟩ => (stay p x g u).mono fun _ w => ⟨a, p, b, w⟩) (quiet Opens)
    (fun κ g x r ⟨a, p, b, u⟩ => sub _ _ _ _ _ _ fun i q _ _ _ t => ?_) fewer pos (law ▸ Origin.few_bad right) A).trans_eq ?_
  · obtain ⟨p, e, w⟩ := u.2 i
    obtain ⟨b, Γ, v, rfl⟩ := Origin.of_draw m
    exact ⟨_, congrArg (IdealKeygen.fill b) e, seat _ _ _ w⟩
  · choose q e w using u.2
    choose p e' w' using fun i => turn d κ i (q i) _ (w i)
    exact ⟨p, fun i => (e' i).trans (congrArg _ (e i)), w'⟩
  · obtain ⟨rfl, w⟩ := sound _ _ _ _ _ (u i) t
    exact clear_of_opens a (b i) w
  · simp only [Count.error]; ring
end Graupel.Turns.Keys.Dealt
