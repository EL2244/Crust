import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Steps
/-! # The invariant of a run -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed blocks first joins₂)
end Glaze.Game.At228.Argument.Host
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {run : ℕ} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {w : Run Γ}
  {n n' : Noted Γ} {x : Input Γ}

theorem Good.room (h : Good C k w n) (may : May C Qa Qs Qr w.log i run x) (ne : ¬ Empty₃ x) : Room (Γ.ρ.N * Qa) i x.bare n := by
  intro id S B e
  obtain ⟨os, rfl⟩ : ∃ os, x = .inr (.pool1 id S B, os) := by
    rcases x with t | ⟨y, os⟩ <;> cases e; exact ⟨os, rfl⟩
  refine ⟨Nat.pos_of_ne_zero fun e => ne (by subst e; rfl), fun new => ?_⟩
  obtain ⟨J, e, hJ⟩ := h.count
  have cap : ∑ p ∈ insert (id, B) (joins₂ (plainLog w.log)).toFinset, p.2 * Γ.ρ.K ≤ Qa := may.2.1.1
  calc n.count + B * Γ.ρ.K = ∑ l, (∑ p ∈ J l, p.2 * Γ.ρ.K + if l = i then B * Γ.ρ.K else 0) := by simp [e, sum_add_distrib]
    _ ≤ ∑ _ : Party Γ.ρ, Qa := sum_le_sum fun l _ => le_trans ?_ cap
    _ = _ := by simp
  split
  · subst l
    rw [add_comm, ← sum_insert (f := fun p : B32 × ℕ => p.2 * Γ.ρ.K) (a := (id, B)) fun m => new ((hJ i).2 _ m)]
    exact sum_le_sum_of_subset (insert_subset_insert _ (hJ i).1)
  · exact sum_le_sum_of_subset ((hJ l).1.trans (subset_insert ..))
theorem joins_add (w : Log (scheme₃ Γ)) (e) : (joins₂ (plainLog w)).toFinset ⊆ (joins₂ (plainLog (w.add e))).toFinset := fun p => by
  simp only [joins₂, plainLog, Log.add, List.map_cons, List.mem_toFinset, List.mem_filterMap, List.mem_cons]
  exact fun ⟨a, h, e⟩ => ⟨a, .inr h, e⟩
theorem Good.step {y o s z} (h : Good C k w n) (a : After g i k run x.bare (w.state i) (w.coins, n) (y, s) (z, n')) :
    Good C k (w.stepped i run x (y, o) s z) n' := by
  refine ⟨fun l => ?_, fun l hl => ?_, a.sized, ?_⟩
  · rw [← h.corrupt]; simp [Run.stepped, Log.Corrupt, Log.add]
  · by_cases e : l = i
    · subst e; simpa only [Run.stepped, update_self] using a.sound
    · simpa only [Run.stepped, update_of_ne e] using (h.sound l hl).other a.grows fun e' => e (Option.some_inj.1 e').symm
  obtain ⟨J, e, hJ⟩ := h.count
  have old (l) : J l ⊆ (joins₂ (plainLog (w.log.add (.step i run x (y, o) [])))).toFinset ∧ ∀ p ∈ J l, (p.1, l) ∈ n'.committed :=
    ⟨(hJ l).1.trans (joins_add ..), fun p m => a.grows.committed ((hJ l).2 p m)⟩
  obtain e' | ⟨id, S, B, ex, new, now, e'⟩ := a.adds
  · exact ⟨J, e'.trans e, old⟩
  refine ⟨update J i (insert (id, B) (J i)), ?_, fun l => ?_⟩
  · have (l : Party Γ.ρ) : ∑ p ∈ update J i (insert (id, B) (J i)) l, p.2 * Γ.ρ.K = ∑ p ∈ J l, p.2 * Γ.ρ.K + if l = i then B * Γ.ρ.K else 0 := by
      split
      · subst l; rw [update_self, sum_insert fun m => new ((hJ i).2 _ m), add_comm]
      · rw [update_of_ne ‹_›, add_zero]
    rw [show n'.count = n.count + B * Γ.ρ.K from e', e]; simp [this, sum_add_distrib]
  · by_cases e : l = i
    · subst e; rw [update_self]
      refine ⟨insert_subset ?_ (old l).1, fun p m => (mem_insert.1 m).elim (fun e => e ▸ now) ((old l).2 p)⟩
      simp only [Run.stepped, joins₂, plainLog, Log.add, List.map_cons, List.mem_toFinset, List.mem_filterMap, List.mem_cons]
      exact ⟨_, .inl rfl, by rw [show x.map _root_.id (·.1) = _ from ex]⟩
    · rw [update_of_ne e]; exact old l
theorem Good.skip {y} (h : Good C k w n) : Good C k (w.stepped i run x y (w.state i) w.coins) n := by
  refine ⟨fun l => ?_, by simpa only [Run.stepped, update_eq_self] using h.sound, h.sized, ?_⟩
  · rw [← h.corrupt]; simp [Run.stepped, Log.Corrupt, Log.add]
  · obtain ⟨J, e, hJ⟩ := h.count; exact ⟨J, e, fun l => ⟨(hJ l).1.trans (joins_add ..), (hJ l).2⟩⟩
theorem Good.coins {c} {x : Ask₃ Γ} {r : x.1.Ans × Ideal Γ} (h : Good C k w n) (hc : ∀ l ∈ c, l ∈ C) (hr : r ∈ (ideal₂ (· ∈ C) c x.1 w.coins).support) :
    Good C k { w with coins := r.2 } n :=
  let ⟨a, b⟩ := coins_grow hr h.sized
  ⟨h.corrupt, fun l hl => (h.sound l hl).other a fun e => hl (hc l e), b, h.count⟩
theorem Good.start {u} (hu : u ∈ (first Γ).support) : Good C u.1.1 (.start C u) {} := by
  obtain ⟨a, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨d, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨K, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
  exact ⟨fun l => by simp [Run.start, Log.Corrupt], fun l _ => ⟨rfl, nofun, nofun, nofun, nofun⟩,
    ⟨fun _ => by simp [Run.start, blocks], nofun⟩, fun _ => ∅, by simp, fun _ => ⟨empty_subset _, nofun⟩⟩
theorem Good.bad (h : Good C k w n) : w.log.Corrupt = (· ∈ C) := funext fun l => propext (h.corrupt l)

end Glaze.Game.At228.Argument.Host
