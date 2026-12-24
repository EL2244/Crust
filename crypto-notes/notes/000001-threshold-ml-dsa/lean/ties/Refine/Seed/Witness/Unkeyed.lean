import Refine.Seed.Proof.Lock
/-! # A view that is not keyed -/
namespace Refine.Seed.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result varve_keys Refine.Seed Refine.Seed.Proof

/-- The top that the keys give reads a view with no rank as one with no key. Under a setup of another name it does so only if the two names
give one root. -/
theorem unkeyed [varve_keys.Ext] {L} {H} (hL : LocksAre L) (hH : DigestsAre H) (st : varve.setup.Setup) (hs : SetupOk st) (ks : key.Keys)
    (h2 : 2 ≤ ks.tree.length) (view : U64) (no : rankOf st.plan view.val = none) :
    ∃ root top, key.Keys.root ks = ok root ∧ key.Keys.top ks = ok top ∧ ∀ (b : Slice U8) (p : Slice (Array U8 48#usize)), b.val = [] →
      p.val = [top] → (key.from_path st root ks.run view b p = ok (some none) ↔
        L.keysRoot (dig st.sid) (dig ks.run) (dig top) = L.keysRoot (dig ks.sid) (dig ks.run) (dig top)) := by
  obtain ⟨-, t2, -, t4⟩ := key_tree L H hL hH
  obtain ⟨root, e1, h1⟩ := spec_imp_exists (t2 ks h2).1
  obtain ⟨top, e2, h3⟩ := spec_imp_exists (t2 ks h2).2
  refine ⟨root, top, e1, e2, fun b p hb hp => ?_⟩
  obtain ⟨r, e, hr⟩ := spec_imp_exists (t4 st root ks.run view b p hs)
  simp only [keyOf, no, ite_self, hb, hp, true_and, List.map_singleton, List.cons.injEq, and_true, exists_eq_left', h1, ← h3] at hr
  rw [e]
  split at hr
  · refine iff_of_true ?_ ‹_›
    rcases r with _ | _ | _ <;> first | rfl | cases hr
  · refine iff_of_false (fun a => ?_) ‹_›
    obtain rfl : r = some none := (spec_ok (p := (r = ·)) _).1 (a ▸ (spec_ok _).2 rfl)
    cases hr

end Refine.Seed.Witness
