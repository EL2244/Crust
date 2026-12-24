import Graupel.Proof.Release.Clear
import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Turns.Keys.Proof.Stages
open Common.Hop
/-! # After key generation: a longer record excuses more messages -/
noncomputable section
namespace Graupel.Turns.Keys.Dealt
open Classical Function Common Common.Threshold
open Graupel.Tamper (Short)
open Graupel.IdealKeygen (bodies)
open Graupel.Turns.Crew (mem_fixed)
open scoped ENNReal
variable {Aux Mark O D N α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin) (C : Finset Party)
  (M : Model S)

/-- The game as one run on the oracles. -/
def run (note : Noting S N) (win : List N → Goal S α) (A : Player o S D α) : Prog O RO Bool :=
  play (K.begun C call ()) (K.hosted o (fun x g => (fun r => (r.1, r.2, ())) <$> M.answer x g.1) note fun _ u => u)
    (ended false fun a s => (fun b => decide b) <$> win s.2 a s.1.2.1) A
theorem chance_run (note : Noting S N) (win : List N → Goal S α) (A) :
    K.chance o C M note win A = (lazy K.dist (K.run o C M note win A) (fun _ => none) true).toReal := by
  refine Eq.trans ?_ (K.chance_playing o C K.dist () note (fun _ u => u) call _ (fun a l g => (fun b => decide b) <$> win l a g.1) A)
  unfold chance
  simp only [lower, Hop.via_map]
  rfl
variable {K o C M}
/-- Let the dealt keys be bad with chance at most ε. For other keys, let I₀, I₁ and I hold before the choice, before the change
and after a change that passes. If note' adds all entries of note where I holds, it leaves a forger no more than ε more. -/
theorem chance_le [∀ z, Countable (RO z)] {note note' : Noting S N} {P : List N → Log S → Forgery (terms Aux Mark) → Prop}
    (bad : Keys → Prop) (I₀ I₁ I : Keys → Config S → Prop)
    (start : Leaves (fun y => ¬ bad y.2.1 → I₀ y.2.1 y.2.2) (K.opening C))
    (draw : ∀ c κ g, ∀ κ' ∈ (o.draw c κ).support, I₀ κ g → I₁ κ' (K.filled (bodies κ') g))
    (change : ∀ d κ g, I₁ κ g → Short ((K.base d).moved κ) → I ((K.base d).moved κ) (K.changed d κ g))
    (stay : ∀ κ x g, I κ g → Leaves (fun r => I κ r.2) (M.answer x g))
    (quiet : ∀ κ g z r, note κ g (.oracle z) r = [])
    (sub : ∀ κ g x r, I κ g → note κ g x r ⊆ note' κ g x r)
    (fewer : ∀ l l' w f, l ⊆ l' → P l' w f → P l w f) {ε : ℝ} (pos : 0 ≤ ε)
    (few : (lazy K.dist (Prod.fst <$> K.deal) fun _ => none).toOuterMeasure {κ | bad κ} ≤ .ofReal ε) (A) :
    K.chance o C M note' (fun l => M.forged 4 (P l)) A ≤ K.chance o C M note (fun l => M.forged 4 (P l)) A + ε := by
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
  have at' (t) : fixed t (K.run o C M note' (fun l => M.forged 4 (P l)) A) true ≤ 1 * fixed t (K.run o C M note (fun l => M.forged 4 (P l)) A) true +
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
      have e (l) : fixed t ((fun b => decide b) <$> M.forged 4 (P l) a s.2.1) true =
          avg (fixed t (M.valid s.2.1.log 4 a)) fun v => indB (@decide (v ∧ P l s.2.1.log a) (propDecidable _)) :=
        (congrArg (fixed t · true) (Tamper.mm ..)).trans (by rw [fixed_map, map_true])
      refine (e l).trans_le (le_of_le_of_eq (avg_le_avg fun v _ => ?_) (e l').symm)
      by_cases w : v ∧ P l s.2.1.log a
      · simp [w, fewer _ _ _ _ m w.2]
      · simp [w, indB]
    · rintro x ⟨s, l⟩ ⟨_, l'⟩ G G' ⟨(rfl : s = _), m, u⟩ le
      simp only [kept, fixed_map, avg_map]
      refine avg_le_avg fun r k => le _ _ _ ⟨rfl, ?_, mem_fixed (stay _ x _ u) t r k⟩
      exact List.append_subset.2 ⟨List.subset_append_of_subset_left _ (sub _ _ _ _ u), List.subset_append_of_subset_right _ m⟩
  have := lazy_le K.dist _ _ _ 1 0 at'
  rw [one_mul, add_zero] at this
  rw [chance_run, chance_run, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (this.trans (add_le_add le_rfl rare))
/-- With no bad keys and no invariant. -/
theorem wider [∀ z, Countable (RO z)] {note note' : Noting S N} {P : List N → Log S → Forgery (terms Aux Mark) → Prop}
    (quiet : ∀ κ g z r, note κ g (.oracle z) r = []) (sub : ∀ κ g x r, note κ g x r ⊆ note' κ g x r)
    (fewer : ∀ l l' w f, l ⊆ l' → P l' w f → P l w f) (A) :
    K.chance o C M note' (fun l => M.forged 4 (P l)) A ≤ K.chance o C M note (fun l => M.forged 4 (P l)) A :=
  (chance_le (fun _ => False) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (Leaves.of_forall (fun _ _ => trivial) _)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) quiet
    (fun _ _ _ _ _ => sub ..) fewer le_rfl (by simp) A).trans_eq (add_zero _)
end Graupel.Turns.Keys.Dealt
