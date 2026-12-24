import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.GuardTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
/-! # The step to the guarded game, for other laws of ciphertexts -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Guard.Wider
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} {W : Wire G}
set_option linter.unusedSectionVars false
variable [RealKem.Data]
omit [RealKem.Data] in
/-- Two hosts that agree on states that meet Inv until the left one loses, with a last test that the right one passes as often on such states. -/
theorem val_until {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞} (Inv bad : σ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0) (ends : ∀ a s, Inv s → fin a s ≤ fin' a s)
    (same : ∀ x s, Inv s → ∃ r, h x s = .pure r ∧ Inv r.2 ∧ (¬ bad r.2 → h' x s = .pure r)) (p : Prog Q R α) (s : σ) (i : Inv s) :
    val h fin p s ≤ val h' fin' p s := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]; exact ends a s i
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s i
  | ask x k ih =>
    obtain ⟨r, e, i', u⟩ := same x s i
    rw [val_ask, val_ask, e, avg_pure]
    by_cases b : bad r.2
    · rw [zero _ _ b]; exact zero_le
    · rw [u b, avg_pure]; exact ih _ _ i'
theorem on_until {I Q σ : Type} {R : Q → Type} {f : Low G (I × σ)} {h h' : (x : Q) → σ → Low G (R x × σ)} {l l' : α → σ → Low G Bool} (Inv : Tbl G → σ → Prop)
    (bad : σ → Prop) (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (ends : ∀ g a s, Inv g s → fixed g (l a s) true ≤ fixed g (l' a s) true)
    (same : ∀ g x s, Inv g s → ∃ r, fixed g (h x s) = .pure r ∧ Inv g r.2 ∧ (¬ bad r.2 → fixed g (h' x s) = .pure r)) (first : ∀ g, Leaves (fun y => Inv g y.2) f)
    (A : I → Prog Q R α) : (Game.on (RealKem.belowLaw G) f h l).chance A ≤ (Game.on (RealKem.belowLaw G) f h' l').chance A := by
  have := countable_below (G := G)
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le (RealKem.belowLaw G) (play f h l A) (play f h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (avg_le_avg fun y m => val_until (Inv g) bad (stay g) (lost g) (ends g) (same g) _ _ (leaves_fixed (first g) y m)).trans le_self_add
  simpa [lazy_pure] using this
theorem guarded_by {fin : α → Seats W → X Bool} (hG : G.Ok) (A) : (RealKem.logged G).chance ((worldBy W fin).run A) ≤ (RealKem.careful G).chance ((worldBy W fin).run A) := by
  rw [RealKem.logged, RealKem.careful, RealKem.staged, world_on', world_on']
  simp only [(mute_opening.serve _).1, ((mute_aside _).serve _).1]
  refine on_until (Inv · hG) (fun s => ¬ RawApart s.2.seen) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g f s i => ?_) (fun g x s i => ?_) (fun g => ?_) A
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (RawApart.mono u ?_)
    rcases x with ((_ | _) | _) | _ | _ | ⟨c, x⟩
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [Guard.replied]; split
      exacts [runs_seen .., List.Subset.refl _]
    · exact List.Subset.refl _
    · rw [Guard.replied]; split
      exacts [(kem_keeps g s.2 c x).1 ▸ List.Subset.refl _, List.Subset.refl _]
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    have : ¬ s.2.Apart := fun u => b u.1
    simp [leaves_fixed ((mute_aside _).serve _).2 r m, this]
  · rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_le_avg fun r m => le_of_eq ?_
    have : (True → s.2.Apart) ↔ s.2.Apart ∧ ¬ s.2.Clash := ⟨fun u => ⟨u trivial, i.1.unclashed (u trivial).1⟩, fun u _ => u.1⟩
    simp only [leaves_fixed ((mute_aside _).serve _).2 r m, this]
  · refine ⟨_, nest_eq .., ?_⟩
    rw [nest_eq]
    rcases x with ((_ | _) | _) | ⟨j, run, x⟩ | _ | ⟨c, x⟩
    · exact ⟨i, fun _ => rfl⟩
    · exact ⟨i, fun _ => rfl⟩
    · exact ⟨i, fun _ => rfl⟩
    rotate_left
    · exact ⟨i, fun _ => rfl⟩
    · simp only [Guard.replied]
      split
      swap; · exact ⟨i, fun _ => trivial⟩
      have k := kem_keeps g s.2 c x
      have e : Ext g (⟨fun j => (s.1.desk j).named, hG⟩ : Kept W) s.2 (eval g (s.2.kem c x)).2 := .same (k.1 ▸ List.Subset.refl _) k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2
      exact ⟨⟨e.fair i.1, fun k q a m => Placed.mono (i.2 k q a m) e⟩, fun _ => trivial⟩
    simp only [Guard.replied]
    split
    swap; · exact ⟨i, fun _ => rfl⟩
    obtain ⟨e, ⟨p, l, grown⟩, u⟩ := fine_desk (g := g) (W := W) i.1 rfl (i.2 j) x
    have more (k) : ∃ x', (update s.1.desk j (runs g false false false false j ((s.1.desk j).step j W x) s.2).1.2 k).named = (s.1.desk k).named ++ x' := by
      by_cases c : k = j
      · subst c; exact ⟨l, by rw [update_self]; exact grown⟩
      · exact ⟨[], by rw [update_of_ne c]; simp⟩
    refine ⟨⟨⟨fun y m => ((e.fair i.1).1 y m).grow more, (e.fair i.1).2, (e.fair i.1).3, (e.fair i.1).4⟩, fun k q a m => Placed.grow (R := ⟨fun j => (s.1.desk j).named, hG⟩) ?_ more⟩, fun c => by rw [u (not_not.1 c)]⟩
    by_cases c : k = j
    · subst c; exact p q a (by simpa only [update_self] using m)
    · exact Placed.mono (i.2 k q a (by simpa only [update_of_ne c] using m)) e
  · refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = [] ∧ y.2.kinds = [] ∧ y.2.roles = [] ∧ y.2.uses = []) (fun _ => by exact ⟨rfl, rfl, rfl, rfl⟩) fun y e => Rule.leaves_bind
      (P := fun r => r.2 = y.2 ∧ r.1.2.desk = fun _ => {}) ?_ fun r u => ⟨⟨fun _ m => (by rw [show _ = y.2 from u.1, e.1] at m; cases m),
        fun _ m => (by rw [show _ = y.2 from u.1, e.2.1] at m; cases m), fun _ m => (by rw [show _ = y.2 from u.1, e.2.2.1] at m; cases m),
        fun _ m => (by rw [show _ = y.2 from u.1, e.2.2.2] at m; cases m)⟩, fun i => by show AllSeated _ _ (r.1.2.desk i) _ _; rw [u.2]; exact nofun⟩
    exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start W × Seats W => r.2.desk = fun _ => {})
      (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _ _)
theorem toGuarded : RealKem.ToGuarded := fun _ _ _ _ A hG => guarded_by hG A
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Guard.Wider
