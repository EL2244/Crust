import Aggregate.Unregistered.Proof.Key.Loop
import Aggregate.Unregistered.Proof.Key.ShakeUnits

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Jn

open Aggregate.Circuit.Rounds.Circ

attribute [local irreducible] draw

theorem refs_eq {f : ℕ → Option ℕ} {v : Var → Bool}
    (h : ∀ a < 280, f a = if ref v a then none else some (num v 0 a)) :
    refs (fun a => (f a).isNone) 280 = refs (ref v) 280 := by
  unfold refs
  rw [List.filter_congr fun a ha => ?_]
  rw [h a (List.mem_range.1 ha)]
  cases ref v a <;> rfl

theorem filterMap_eq (f : ℕ → Option ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) : ∀ l : List ℕ,
    (∀ a ∈ l, f a = if p a then none else some (g a)) → l.filterMap f = (l.filter fun a => !p a).map g
  | [], _ => rfl
  | a :: l, h => by
      have ih := filterMap_eq f p g l fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ha := h a List.mem_cons_self
      cases hp : p a <;> simp [List.filterMap_cons, List.filter_cons, ha, hp, ih]

theorem coef_eq (z : ℕ → W) : coef z = num (bitOf z) 5 := rfl

theorem state_written {j : ℕ} (h : StateWord j) : Written j := by
  unfold StateWord word at h; unfold Written word; omega

end Aggregate.Circuit.Unregistered.Jn

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Unregistered.Jn

theorem block_of_parts (hr : RowsIff) (hc : CountSound) (hm : MoveSound) (hs : SysComplete) (hp : Placed) :
    BlockStmt := by
  obtain ⟨one, loopOf, loopTo⟩ := loop_facts
  refine ⟨one, fun z r s hn h => ?_, fun z₀ r s a n hn h hcap => ?_⟩
  · have sys := (hr z).1 h.2
    have cnt := hc _ sys
    have hd := units_sound z r s hn h.1
    obtain ⟨n, hn24, hrej⟩ := loopOf _ ((refs_eq hd).trans_le cnt.2)
    refine ⟨n, hn24, ?_⟩
    rw [filterMap_eq _ _ _ _ fun a ha => hd a (List.mem_range.1 ha)] at hrej
    rw [coef_eq, hm _ sys cnt]
    exact hrej
  · obtain ⟨z₁, h1, hu1⟩ := units_complete.1 z₀
    have hin : ∀ i < 5, z₁ (word 30 (120 + i)) = z₀ (word 30 (120 + i)) := fun i _ =>
      h1 _ (by unfold StateWord word; omega)
    have hrho : rhoB z₁ = rhoB z₀ := Rounds.Shake.lanesBytes_congr fun l hl => hin l (by omega)
    have hn1 : Names z₁ r s := ⟨hn.1, hn.2.1, by rw [hin 4 (by omega)]; exact hn.2.2⟩
    have hd := units_sound z₁ r s hn1 hu1
    rw [hrho] at hd
    obtain ⟨v, hv, sys⟩ := hs (bitOf z₁) ((refs_eq hd).symm.trans_le (loopTo _ a n h hcap))
    obtain ⟨z, hz, sysz⟩ := hp z₁ v hv sys
    refine ⟨z, fun j hj => ?_, units_complete.2 z z₁ hz hu1, (hr z).2 sysz⟩
    rw [hz j fun g => hj (Un.work_apart g).2.2, h1 j fun g => hj (state_written g)]

end Aggregate.Circuit.Unregistered
