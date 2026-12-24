import Graupel.Proof.SignCoreAim
open Common.Hop Graupel.Proof.Hops
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (shot : E.Shot) (k : Holder) (g : (z : Inner) → z.Ans)

theorem joined_step (x s u F F') (h : Joined E s u) (e : ∀ r s' u', Joined E s' u' → F (r, s') = F' (r, u')) :
    avg (fixed g ((shooting C E shot k).serve C k.pk x s)) F =
      avg ((under C E shot g u.2 ((aiming C k).serve C k.pk x u.1)).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  obtain ⟨t, set⟩ := s; obtain ⟨⟨t', _⟩, w⟩ := u; obtain ⟨hb, hc, hu, hs, hm, rfl, sub⟩ := h
  dsimp only at hb hc hu hs hm sub
  have same : Joined E (t, set) ((t', set), w) := ⟨hb, hc, hu, hs, hm, rfl, sub⟩
  rw [Core.avg_map]
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, under_map, Core.avg_map, Core.avg_map]
    refine Eq.trans ?_ (congrArg (fun p => avg (under C E shot g w p) _) (via_reading _ set z))
    rw [under_via, Core.avg_map]
    exact congrArg _ (funext fun r => e _ _ _ same)
  · rw [serve_more, serve_more, fixed_map, under_map, Core.avg_map, Core.avg_map, hc, hb]
    simp only [shooting, aiming, soon, fresh]
    split_ifs with room
    · refine (Core.avg_map ..).trans (Eq.trans ?_ (avg_bind' ..).symm)
      rw [answers_new, if_pos room, Core.avg_map]
      refine congrArg _ (funext fun b => Eq.trans ?_ (avg_pure ..).symm)
      exact e _ _ _ ⟨congrArg (· ++ _) hb, by simp [Tries.grown, hc], hu, hs, hm, rfl, sub⟩
    · refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm); exact e _ _ _ same
  · by_cases ready : ∃ b, Ready C x t b
    · obtain ⟨b, r⟩ := ready
      have inside : x.no < t'.blocks.length := by rw [hc, ← hb]; exact (List.getElem?_eq_some_iff.1 r.1).1
      have r' : Ready C x t' () := ⟨List.getElem?_eq_getElem inside, hs ▸ r.2.1, hu ▸ r.2.2⟩
      cases m : x.m with
      | none =>
        rw [serve_split _ _ _ _ r m, serve_split _ _ _ _ r' m, fixed_map, under_map, Core.avg_map, Core.avg_map]
        refine Eq.trans ?_ (congrArg (avg · _) (under_via C E shot g w (sample (unif _)))).symm
        rw [Core.avg_map]
        exact congrArg _ (funext fun v => e _ _ _ ⟨hb, hc, congrArg (_ :: ·) hu, congrArg (update · _ _) hs, hm, rfl, sub.cons _⟩)
      | some m' =>
        have y {δ : Type} := yields_read (ev := (fixed g : Prog Inner Inner.Ans δ → _)) (Yields.call g) set
        rw [serve_opens _ _ _ _ r m, serve_opens _ _ _ _ r' m]
        refine (congrArg (avg · F) ((yields_digest y _ _ _).trans (fixed_map ..))).trans (Eq.trans ?_ (congrArg (avg · _)
          ((yields_digest (under_read C E shot g w set) _ _ _).trans (under_map ..))).symm)
        rw [Core.avg_map, Core.avg_map]
        refine under_opens C E shot k g (hb ▸ r.1) (fun c => r.2.2.1 (sub.subset c)) (sub.length_le.trans_lt r.2.2.2) _ _ _ _
          fun v => ⟨e _ _ _ ?_, e _ _ _ ?_⟩
        · exact ⟨hb, hc, congrArg (_ :: ·) hu, congrArg (update · _ _) hs, congrArg (_ :: ·) hm, rfl, sub.cons _⟩
        · exact ⟨hb, hc, congrArg (_ :: ·) hu, congrArg (update · _ _) hs, congrArg (_ :: ·) hm, rfl, sub.cons_cons _⟩
    · have no : ∀ b, ¬ Ready C x t' b := fun b r => by
        have inside : x.no < t.blocks.length := by rw [hb, ← hc]; exact (List.getElem?_eq_some_iff.1 r.1).1
        exact ready ⟨_, List.getElem?_eq_getElem inside, hs ▸ r.2.1, hu ▸ r.2.2⟩
      rw [serve_refused _ _ _ _ (not_exists.1 ready), serve_refused _ _ _ _ no]
      refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm); exact e _ _ _ same
  · by_cases ready : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := ready
      rw [serve_lock _ _ _ _ r, serve_lock _ _ _ _ (hs ▸ r), fixed_map, under_map, Core.avg_map, Core.avg_map]
      refine Eq.trans ?_ (congrArg (fun p => avg (under C E shot g w p) _) (via_unlocked C _ true x (n, a, z)))
      rw [under_via, Core.avg_map]
      exact congrArg _ (funext fun v => e _ _ _ ⟨hb, hc, hu, congrArg (update · _ _) hs, hm, rfl, sub⟩)
    · rw [serve_locked _ _ _ _ fun n a z r => ready ⟨n, a, z, r⟩, serve_locked _ _ _ _ fun n a z r => ready ⟨n, a, z, hs ▸ r⟩]
      refine (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm); exact e _ _ _ same
theorem fired_eq (p) : fired C E shot k p = val (answers C E shot) (fun b _ => indB b) (environment C k p) ([], []) := by
  rw [environment, val_aside]
  refine lazy_same _ fun g => ?_
  rw [run, run, fixed_run, fixed_nest]
  refine val_eq_rel (Joined E) (fun o s u h => ?_) (joined_step C E shot k g) _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩
  have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.2
  rw [(yields_forges _ _ o s y).fixed, fixed_map, h.set, h.mus]
  have := yields_forges (aiming C k) k.pk o u.1 (under_read (δ := Bool) C E shot g u.2 u.1.2) pure
  rw [bind_pure] at this
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm
theorem fired_real (p) : (completes C E shot).chance (fun _ => environment C k p) = (fired C E shot k p).toReal := by
  rw [completes_eq, fired_eq]
theorem lift_bound {a b : ℝ≥0∞} {c e θ : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : 0 ≤ c) (he : 0 ≤ e) (hθ : 0 ≤ θ) :
    a.toReal ≤ c * b.toReal ^ θ + e ↔ a ≤ .ofReal c * b ^ θ + .ofReal e := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal ha, ENNReal.ofReal_add (by positivity) he,
    ENNReal.ofReal_mul hc, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ, ENNReal.ofReal_toReal hb]
end Graupel.Proof.Sign
