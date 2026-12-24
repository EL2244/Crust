import MoulinUnaided.Carries.Proof.Shared.RunAlone
import MoulinUnaided.Carries.Proof.Shared.RunWatchWipe
import MoulinUnaided.Carries.Proof.Shared.RunWhole
import MoulinUnaided.Proof.Shared.RunLost
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G}
  {π : Moulin.Engine.Task G → Trapdoor G}
theorem hides_watchedC : (watchedC (F := F) ρ S π).Hides :=
  have h := hides_hybridC (F := F) (ρ := ρ) (S := S) π 0 none false
  ⟨h.read, h.read_own, h.points, h.gate, h.gate_own, fun _ _ _ _ => Iff.rfl⟩
theorem watched_atC (i : ℕ) : (watchedC (F := F) ρ S π).at i (fun D => D.partyC) = watchedC ρ S π := by
  unfold Mode.at
  congr 1
  funext c
  exact ite_self _
theorem unsound_of_lostC {w : World G} {i : ℕ} (hπ : Planted S π)
    (h : ReachC ρ S (watchedC (F := F) ρ S π) w) (hl : w.LostOn ρ S i) :
    w.UnsoundOn ρ S i := by
  obtain ⟨a, ha, hl, kept, hk, hs⟩ := hl
  have hm := List.mem_of_getElem? ha
  have ho : ∀ s, (watchedC (F := F) ρ S π).Opening ρ s := fun _ _ _ j x => opens_memberC _ j x
  obtain ⟨k, hr⟩ := Option.isSome_iff_exists.1 (h.whole ho rfl hm hl (h.kept_late ho hm (Option.isSome_of_mem hk)))
  obtain ⟨h1, h2⟩ := hπ _ (h.sane.seat a hm).1
  exact ⟨a, ha, hl, kept, hk, k, hr, h.reads rfl hm h1 h2 hr, hs⟩
theorem ending_leC {i : ℕ} {D j} {y : Paused U α} (hy : y.Fit ρ i S (watchedC ρ S π) D j) (kept : Kept G) :
    endingC H U ρ i (fun _ w _ => if w.UnsoundOn ρ S i then 1 else 0) kept (some y) ≤
      if y.a.Unsound ρ (S y.a.dg.1) kept then 1 else 0 := by
  obtain ⟨b, hb, -⟩ := hy.there
  have h0 : ¬ (watchedC (F := F) ρ S π).stops y.a kept := id
  simp only [endingC, hy.str, hy.mode]
  refine earns_leC (I := fun w => w.runs[i]? = some { y.a with wait := none, kept := kept }) (fun x w w' hw hm => ?_)
    (fun _ w _ hw => ?_) _ ?_ _
  · obtain ⟨b, hb, hab⟩ := hm.grows.runs i _ hw
    rw [hb, hab.done rfl]
  · split_ifs with h h'
    · exact le_rfl
    · obtain ⟨a, ha, -, kept', hk, hu⟩ := h
      rw [Option.mem_def, hw] at ha
      cases ha; cases hk
      exact absurd hu h'
    · exact zero_le
    · exact le_rfl
  · simp only [World.after, if_neg h0]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1
theorem lost_leC (hS : SoundnessC) (hG : G.Ok) (hρ : ρ.Ok) (hs : ∀ t, (S t).Rings) (hb : ∀ t, (S t).Binding)
    (hπ : Planted S π) {e : ℝ≥0∞} (he : ∀ t, long false (S t) ≤ e) (i : ℕ) (A : Att F α) (u : U.σ) :
    earnsC H U ρ S (watchedC ρ S π) (fun _ w _ => if w.LostOn ρ S i then 1 else 0) A .empty u ≤ pow2 (-130.74) + e := by
  refine (earns_monoC (φ' := fun _ w _ => if w.UnsoundOn ρ S i then 1 else 0) (I := ReachC ρ _ _)
    (fun _ _ _ h hm => h.step hm) (fun _ w _ hw => ?_) A (.empty hρ) u).trans ?_
  · split_ifs with h h'
    exacts [le_rfl, absurd (unsound_of_lostC hπ hw h) h', zero_le, le_rfl]
  let φ : Payoff U α := fun _ w _ => if w.UnsoundOn ρ S i then 1 else 0
  have h := isolateC (H := H) (ρ := ρ) (i := i) (S := S) (φ := φ) (hides_watchedC (ρ := ρ) (S := S) (π := π))
    (fun c _ D j x m k hn => by obtain ⟨_, h⟩ := first_memberC D j x hn; cases h; rfl)
    (fun _ w _ _ hw => if_neg fun ⟨a, ha, hl, _, hk, _⟩ => by rw [hw a ha hl] at hk; cases hk)
    (fun _ w _ x k => by simp only [φ, unsound_swap])
    (fun D j r => r.1.1.elim 0 fun kept => r.2.elim 0 fun y =>
      if y.Fit ρ i S (watchedC ρ S π) D j ∧ r.1.2 = y.a.log then endingC H U ρ i φ kept (some y) else 0)
    (fun _ _ _ _ => rfl) (fun _ _ o => by cases o.1 <;> rfl) (fun _ _ _ _ hy => if_pos ⟨hy, rfl⟩) (fun D => D.partyC) A u
  rw [watched_atC, watched_exactC] at h
  refine h.le.trans (mean_le _ ?_)
  rintro (_ | ⟨D, j, y⟩) hy
  · exact zero_le
  obtain ⟨t, ht, hj, rfl⟩ := before_supportC hy
  refine le_trans (mean_mono _ ?_) ((hS G (scene ρ (S t) t) j _ (hubAtC H U ρ i) y
    ⟨hG, ht, hρ t ht, hj, rfl, hs t⟩ (hb t)).trans (add_le_add le_rfl (he t)))
  rintro ⟨⟨_ | kept, l⟩, _ | y⟩ -
  · exact zero_le
  · exact zero_le
  · exact zero_le
  dsimp only [Option.elim]
  by_cases hf : y.Fit ρ i S (watchedC ρ S π) (scene ρ (S t) t) j ∧ l = y.a.log
  swap
  · rw [if_neg hf]; exact zero_le
  rw [if_pos hf]
  refine (ending_leC hf.1 kept).trans ?_
  split_ifs with h h'
  · exact le_rfl
  · refine absurd ?_ h'
    obtain ⟨k, hk, hu⟩ := h
    have hd : y.a.dg.2 ≠ [] := fun e => by rw [hf.1.rest e] at hk; cases hk
    refine ⟨kept, rfl, (y.a.sums, y.a.first, y.a.rest), by rw [hf.2, Run.log, if_neg hd]; rfl, k, hk, ?_⟩
    rwa [hf.1.scene, ← hf.1.seat]
  · exact zero_le
  · exact le_rfl
end MoulinUnaided.Engine.Shared
