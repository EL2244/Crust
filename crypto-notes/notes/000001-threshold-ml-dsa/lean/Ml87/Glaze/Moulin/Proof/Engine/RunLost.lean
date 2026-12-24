import Ml87.Glaze.Moulin.Proof.Engine.RunAlone
import Ml87.Glaze.Moulin.Proof.Engine.RunWatch
import Ml87.Glaze.Moulin.Proof.Engine.RunWhole
-- A copy of `Moulin.Proof.Engine.RunLost`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G}
theorem hides_watched : (watched (F := F) ρ s π).Hides :=
  have h := hides_hybrid (F := F) (ρ := ρ) (s := s) π 0 none false
  ⟨h.read, h.read_own, h.points, h.gate, h.gate_own, fun _ _ _ _ => Iff.rfl⟩
theorem watched_at (i : ℕ) : (watched (F := F) ρ s π).at i (fun D => D.party) = watched ρ s π := by
  unfold Mode.at
  congr 1
  funext c
  exact ite_self _
theorem Trapdoor.Short.mono {P P' : Finset (Party G)} (h : π.Short P') (hP : P ⊆ P') : π.Short P := by
  have h0 {ι : Type} [Fintype ι] (v : ι → O) : 0 ≤ len2 v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨h.1, fun g => (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right hP)
    fun _ _ _ => add_nonneg (h0 _) (h0 _)).trans (h.2 g)⟩
theorem Task.Ok.old {t : Task G} (h : t.Ok) : ∃ r, t.old ⊆ G.on r := by
  obtain ⟨_ | _ | _⟩ := t
  exacts [⟨_, Subset.rfl⟩, ⟨_, h.2.1⟩, ⟨_, h.2.1⟩]
variable (ρ s) in
def Run.Unsound (a : Run G) (kept : Kept G) : Prop := ∃ k ∈ a.rest, (scene ρ s a.dg.1).Reads a.party a.sums a.first k ∧
  ¬ (scene ρ s a.dg.1).Sound a.sums a.first a.rest kept
variable (ρ s) in
def World.Unsound (w : World G) (i : ℕ) : Prop := ∃ a ∈ w.runs[i]?, a.Leads ∧ ∃ kept ∈ a.kept, a.Unsound ρ s kept
theorem unsound_of_lost {w : World G} {i : ℕ} (hπ : ∀ r, π.Short (G.on r))
    (h : Reach ρ (s.withTrapdoor π) (watched (F := F) ρ (s.withTrapdoor π) π) w) (hl : w.Lost ρ (s.withTrapdoor π) i) :
    w.Unsound ρ (s.withTrapdoor π) i := by
  obtain ⟨a, ha, hl, kept, hk, hs⟩ := hl
  have hm := List.mem_of_getElem? ha
  have ho : (watched (F := F) ρ (s.withTrapdoor π) π).Opening ρ (s.withTrapdoor π) := fun _ _ j x => opens_member _ j x
  obtain ⟨k, hr⟩ := Option.isSome_iff_exists.1 (h.whole ho rfl hm hl (h.kept_late ho hm (Option.isSome_of_mem hk)))
  obtain ⟨r, hP⟩ := (h.sane.seat a hm).1.old
  exact ⟨a, ha, hl, kept, hk, k, hr, h.reads rfl hm ((hπ r).mono hP) hr, hs⟩
theorem unsound_swap {w : World G} {i : ℕ} {x k} : (w.swap i x k).Unsound ρ s i ↔ w.Unsound ρ s i := by
  unfold World.Unsound
  cases h : w.runs[i]? with
  | none => simp [World.swap, h]
  | some a => rw [swap_get h]; simp only [Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
theorem ending_le {i : ℕ} {D j} {y : Paused U α} (hy : y.Fit ρ i s (watched ρ s π) D j) (kept : Kept G) :
    ending H U ρ i (fun _ w _ => if w.Unsound ρ s i then 1 else 0) kept (some y) ≤ if y.a.Unsound ρ s kept then 1 else 0 := by
  obtain ⟨b, hb, -⟩ := hy.there
  have h0 : ¬ (watched (F := F) ρ s π).stops y.a kept := id
  simp only [ending, hy.str, hy.mode]
  refine earns_le (I := fun w => w.runs[i]? = some { y.a with wait := none, kept := kept }) (fun x w w' hw hm => ?_)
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
theorem lost_le (hS : Soundness) (hG : G.Ok) (hρ : ρ.Ok) (hs : (s.withTrapdoor π).Rings) (hb : (s.withTrapdoor π).Binding)
    (hπ : ∀ r, π.Short (G.on r)) (i : ℕ) (A : Att F α) (u : U.σ) :
    earns H U ρ (s.withTrapdoor π) (watched ρ (s.withTrapdoor π) π) (fun _ w _ => if w.Lost ρ (s.withTrapdoor π) i then 1 else 0)
      A .empty u ≤ pow2 (-130.74) + long false (s.withTrapdoor π) := by
  refine (earns_mono (φ' := fun _ w _ => if w.Unsound ρ (s.withTrapdoor π) i then 1 else 0) (I := Reach ρ _ _)
    (fun _ _ _ h hm => h.step hm) (fun _ w _ hw => ?_) A (.empty hρ) u).trans ?_
  · split_ifs with h h'
    exacts [le_rfl, absurd (unsound_of_lost hπ hw h) h', zero_le, le_rfl]
  generalize s.withTrapdoor π = s at hs hb
  let φ : Payoff U α := fun _ w _ => if w.Unsound ρ s i then 1 else 0
  have h := isolate (H := H) (ρ := ρ) (i := i) (s := s) (φ := φ) (hides_watched (ρ := ρ) (s := s) (π := π))
    (fun c _ D j x m k hn => by obtain ⟨_, h⟩ := first_member D j x hn; cases h; rfl)
    (fun _ w _ _ hw => if_neg fun ⟨a, ha, hl, _, hk, _⟩ => by rw [hw a ha hl] at hk; cases hk)
    (fun _ w _ x k => by simp only [φ, unsound_swap])
    (fun D j r => r.1.1.elim 0 fun kept => r.2.elim 0 fun y =>
      if y.Fit ρ i s (watched ρ s π) D j ∧ r.1.2 = y.a.log then ending H U ρ i φ kept (some y) else 0)
    (fun _ _ _ _ => rfl) (fun _ _ o => by cases o.1 <;> rfl) (fun _ _ _ _ hy => if_pos ⟨hy, rfl⟩) (fun D => D.party) A u
  rw [watched_at, watched_exact] at h
  refine h.le.trans (mean_le _ ?_)
  rintro (_ | ⟨D, j, y⟩) hy
  · exact zero_le
  obtain ⟨t, ht, hj, rfl⟩ := before_support hy
  refine le_trans (mean_mono _ ?_) (hS G (scene ρ s t) j _ (hubAt H U ρ i) y ⟨hG, ht, hρ t ht, hj, rfl, hs⟩ hb)
  rintro ⟨⟨_ | kept, l⟩, _ | y⟩ -
  · exact zero_le
  · exact zero_le
  · exact zero_le
  dsimp only [Option.elim]
  by_cases hf : y.Fit ρ i s (watched ρ s π) (scene ρ s t) j ∧ l = y.a.log
  swap
  · rw [if_neg hf]; exact zero_le
  rw [if_pos hf]
  refine (ending_le hf.1 kept).trans ?_
  split_ifs with h h'
  · exact le_rfl
  · refine absurd ?_ h'
    obtain ⟨k, hk, hu⟩ := h
    have hd : y.a.dg.2 ≠ [] := fun e => by rw [hf.1.rest e] at hk; cases hk
    refine ⟨kept, rfl, (y.a.sums, y.a.first, y.a.rest), by rw [hf.2, Run.log, if_neg hd]; rfl, k, hk, ?_⟩
    rwa [hf.1.scene, ← hf.1.seat]
  · exact zero_le
  · exact le_rfl
end Moulin.Engine
