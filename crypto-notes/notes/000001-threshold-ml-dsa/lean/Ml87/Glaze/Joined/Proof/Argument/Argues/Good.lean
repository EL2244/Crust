import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Joined.Proof.Argument.Argues.Steps
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Good` at the constants of ML-DSA-87.
/-! # The invariant of a run -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {run : ℕ} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {w : Play S}
  {n : Noted Γ} {x : Input Γ} {f : S.State → Sid → Option (Order Γ)}
attribute [local irreducible] owed

theorem Good.room (h : Good C (Γ.ρ.N * Qa) f k w n) (may : May C Qa Qs w.log i run x) : Room (Γ.ρ.N * Qa) i x.bare (w.state i) n := by
  refine ⟨fun id T B e new => ?_, ?_⟩
  swap
  · have := h.debt; have := h.capped
    have : owed (w.state i).2 ≤ ∑ l, owed (w.state l).2 := single_le_sum (f := fun l => owed (w.state l).2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  obtain ⟨os, rfl⟩ : ∃ os, x = .inr (.list id T B, os) := by
    rcases x with t | ⟨y, os⟩ <;> cases e; exact ⟨os, rfl⟩
  obtain ⟨J, e, hJ⟩ := h.count
  have cap : ∑ p ∈ insert (id, B) (joins₂ (plainLog w.log)).toFinset, p.2.size ≤ Qa := may.2.1.1
  calc n.count + B.size ≤ ∑ l, (∑ p ∈ J l, p.2.size + if l = i then B.size else 0) := by simpa [sum_add_distrib] using e
    _ ≤ ∑ _ : Party Γ.ρ, Qa := sum_le_sum fun l _ => le_trans ?_ cap
    _ = _ := by simp
  split
  · subst l
    rw [add_comm, ← sum_insert (f := fun p : Sid × Order Γ => p.2.size) (a := (id, B)) fun m => new ((hJ i).2 _ m)]
    exact sum_le_sum_of_subset (insert_subset_insert _ (hJ i).1)
  · exact sum_le_sum_of_subset ((hJ l).1.trans (subset_insert ..))
theorem joins_add (w : Log (scheme₃ Γ S)) (e) : (joins₂ (plainLog w)).toFinset ⊆ (joins₂ (plainLog (w.add e))).toFinset := fun p => by
  simp only [joins₂, plainLog, Log.add, List.map_cons, List.mem_toFinset, List.mem_filterMap, List.mem_cons]
  exact fun ⟨a, h, e⟩ => ⟨a, .inr h, e⟩
theorem Good.step {cap r z o π n'} (h : Good C cap f k w n) (a : After g cap i f k run x.bare (w.state i) n r (z, o, n')) :
    Good C cap f k (w.stepped g i run x r (z, o, π)) n' := by
  refine ⟨fun l => ?_, fun l hl => ?_, a.sized, ?_, a.adds.elim (fun e => e.trans_le h.capped) fun ⟨_, _, _, e⟩ => e.2.2.2.2, ?_⟩
  · rw [← h.corrupt]; simp [Play.stepped, Log.Corrupt, Log.add]
  · by_cases e : l = i
    · subst e; simpa only [Play.stepped, update_self] using a.sound
    · simpa only [Play.stepped, update_of_ne e] using (h.sound l hl).other a.grows e
  swap
  · have := sum_update (fun s : State₂ Γ => owed s.2) w.state i r.2
    have := h.debt; have := a.pays
    simp only [Play.stepped] at *; omega
  obtain ⟨J, e, hJ⟩ := h.count
  have old (l) : J l ⊆ (joins₂ (plainLog (w.stepped g i run x r (z, o, π)).log)).toFinset ∧ ∀ p ∈ J l, (p.1, l) ∈ n'.committed :=
    ⟨(hJ l).1.trans (joins_add ..), fun p m => a.grows.committed ((hJ l).2 p m)⟩
  obtain e' | ⟨id, T, B, ex, new, now, e', -⟩ := a.adds
  · exact ⟨J, e'.trans_le e, old⟩
  refine ⟨update J i (insert (id, B) (J i)), ?_, fun l => ?_⟩
  · have := sum_update (fun s : Finset (Sid × Order Γ) => ∑ p ∈ s, p.2.size) J i (insert (id, B) (J i))
    rw [sum_insert fun m => new ((hJ i).2 _ m)] at this
    dsimp only at e' this; omega
  · by_cases e : l = i
    · subst e; rw [update_self]
      refine ⟨insert_subset ?_ (old l).1, fun p m => (mem_insert.1 m).elim (fun e => e ▸ now) ((old l).2 p)⟩
      simp only [Play.stepped, joins₂, plainLog, Log.add, List.map_cons, List.mem_toFinset, List.mem_filterMap, List.mem_cons]
      exact ⟨_, .inl rfl, by rw [show x.map _root_.id (·.1) = _ from ex]⟩
    · rw [update_of_ne e]; exact old l
theorem Good.moved {cap c} {x : S.Net ⊕ Run Γ} {r} (h : Good C cap f k w n) (o : Orders C f) (hr : r ∈ (ideal₃ S (· ∈ C) c x w.z).support) :
    Good C cap f k { w with z := r.2 } n := by
  refine ⟨h.corrupt, h.sound, h.sized.move ?_, h.count, h.capped, h.debt⟩
  rcases x with x | x
  · exact o.net x _ r hr
  · cases c
    · rewrite [(PMF.mem_support_pure_iff ..).1 hr]; exact fun _ _ h => h
    · exact o.own _ x _ r hr
theorem Good.start {R cap u} (sound : Γ.Sound R) (hu : u ∈ (first S).support) : Good C cap f u.1.1.1 (.start C u) {} := by
  obtain ⟨a, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨d, hd, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨K, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨z, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
  have pass : Γ.Δ.pass d := given_passes (fun e => by simpa [e] using sound.rate) hd
  have rest (T l) : Γ.Δ.rest (d.heldBy l) T l = Γ.Δ.rest d T l := by
    have : (d.heldBy l).heldBy l = d.heldBy l := by simp +contextual [Deal.heldBy]
    simp only [Dealer.rest, this]
  refine ⟨fun l => by simp [Play.start, Log.Corrupt], fun l _ => ⟨rfl, fun T r a b c => ?_, nofun, nofun, nofun, nofun, nofun⟩, nofun,
    ⟨fun _ => ∅, by simp, fun _ => ⟨empty_subset _, nofun⟩⟩, Nat.zero_le _, ?_⟩
  · exact (rest T l).symm ▸ (sound.check d pass T r a b l c).1
  · have : owed (Γ := Γ) (fun _ => none) = 0 := by unfold owed; exact sum_eq_zero fun _ _ => rfl
    simp [Play.start, this]
theorem Good.bad {cap} (h : Good C cap f k w n) : w.log.Corrupt = (· ∈ C) := funext fun l => propext (h.corrupt l)

end Glaze.Game.Joined.Arguing
