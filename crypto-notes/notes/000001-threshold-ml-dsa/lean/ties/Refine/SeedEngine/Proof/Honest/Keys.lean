import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Proof.Setup.Base
import Refine.SeedEngine.Proof.Setup.Honest
/-! # The dealer and an honest set-up give keys that agree -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open Common (Bytes)

namespace Proof
theorem agree_dealt {t : keys.Terms} {k : ℕ → keys.Keys} {d} {s : Bytes} (h : ∀ j < t.n.val, Dealt t d s j (k j)) :
    ∃ setup seed, Agree t setup seed k := by
  refine ⟨_, _, fun j hj => ⟨(h j hj).1, (h j hj).2.2.1, (h j hj).2.2.2.1, (h j hj).2.2.2.2.1⟩, fun j hj l hl ne => ?_,
    fun j hj => (h j hj).2.2.2.2.2.2.1, _, fun j hj => (h j hj).2.2.2.2.2.2.2.1⟩
  rw [(h j hj).2.2.2.2.2.1 l hl ne, (h l hl).2.2.2.2.2.1 j hj ne.symm, Nat.add_comm]

theorem agree_stocked {t : keys.Terms} {k : ℕ → keys.Keys} {sid : Bytes} {g : ℕ → Stock} (S : ∀ j < t.n.val, Stocked (k j) (g j))
    (H : ∀ j < t.n.val, (g j).terms = t ∧ (g j).me = j ∧ (g j).sid = sid ∧
      ∀ l ∈ others t.n.val j, (g j).pair l = (g l).pair j ∧ ∀ u ∈ heldBy t j, u ∈ heldBy t l → (g j).key u = (g l).key u) :
    ∃ setup seed, Agree t setup seed k := by
  have one (u : Entry) : ∃ y : Bytes, ∀ j < t.n.val, u ∈ heldBy t j → (g j).key u = y := by
    by_cases c : ∃ l < t.n.val, u ∈ heldBy t l
    · obtain ⟨l, hl, hu⟩ := c
      refine ⟨(g l).key u, fun j hj hu' => ?_⟩
      by_cases e : l = j
      · rw [e]
      · exact ((H j hj).2.2.2 l (Setup.mem_others.2 ⟨hl, e⟩)).2 u hu' hu
    · exact ⟨[], fun j hj hu => (c ⟨j, hj, hu⟩).elim⟩
  choose key hkey using one
  have both (j : ℕ) (hj : j < t.n.val) : keyList (k j).seeds = (nats (k j).sets.val).map (fun U => key ⟨false, U⟩) ∧
      keyList (k j).covers = (nats (k j).crews.val).map fun B => key ⟨true, 2 ^ t.n.val - 1 - B⟩ := by
    have e := (S j hj).keys
    rw [List.map_congr_left (g := key) fun u hu => hkey u j hj (by rwa [(H j hj).1, (H j hj).2.1] at hu), (S j hj).held, List.map_append,
      List.map_map, List.map_map, Stock.n, (H j hj).1] at e
    exact List.append_inj e (by simp [keyList, (S j hj).fit.seeds])
  have pair (j : ℕ) (hj : j < t.n.val) (l : ℕ) (hl : l < t.n.val) : (keyList (k j).pairs)[l]! = (g j).pair l := by
    rw [(S j hj).pairs, Stock.n, (H j hj).1, Setup.getElem!_range _ hl]
  refine ⟨sid, _, fun j hj => ⟨(Store.fit_iff _).2 (by have := (S j hj).fit; rwa [(H j hj).1] at this),
    (S j hj).terms.trans (congrArg (·.toTerms) (H j hj).1), (S j hj).me.trans (H j hj).2.1,
    (S j hj).sid.trans (H j hj).2.2.1⟩, fun j hj l hl ne => ?_, fun j hj => (both j hj).1, _, fun j hj => (both j hj).2⟩
  rw [pair j hj l hl, pair l hl j hj]
  exact ((H j hj).2.2.2 l (Setup.mem_others.2 ⟨hl, ne⟩)).1

theorem agrees_holds : Agrees := fun t k => ⟨fun _ _ => agree_dealt, fun κ d s l sized sound e S => by
  obtain ⟨sid, g, e', H⟩ := Setup.honest_holds κ t d s sized sound
  obtain rfl : l = (List.range t.n.val).map g := Except.ok.inj (e.symm.trans e')
  exact agree_stocked (fun j hj => by
    have := S j (by simpa using hj)
    rwa [List.getElem_map, List.getElem_range] at this) H⟩
end Proof

end Refine.SeedEngine.Batch
