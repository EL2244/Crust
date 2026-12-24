import Ogive.Proof.Circuit.Views
/-! # What the network sees, with no cheater in the set -/
noncomputable section
namespace Ogive.Wires.Circuit.Relayed
open Classical Finset Function Common
variable {J : ℕ} {C : Circuit} {lie : (Fin 3 → C.Strings J) → Fin 3 → C.Strings J} {s : Fin 3 → C.Streams J} {pad : Fin 3 → C.Strings J} {x : Places J}
  (h : C.Relayed lie s pad x)
include h
theorem changed (i : Fin 3) : (x (i + 1)).2.z = (x i).1.z + ext (lie (C.wire pad x) i + C.wire pad x i) := (h i).2.trans ((h i).1.changed _ _)
theorem arrived_iff : Arrived x ↔ lie (C.wire pad x) = C.wire pad x := by
  simp only [Arrived, h.changed, add_eq_left, ext_sum_zero, funext_iff (f := lie _)]
theorem faithful (ord : C.Ordered) (a : Arrived x) : (fun g => (x g).1) = fun g => (C.run faithful s g).1 := by
  refine Circuit.On.faithful ord (fun g => ⟨(h g).1.1, (h g).1.2.1, fun t ht => ((h g).1.2.2.2.2 t).trans (if_neg ht)⟩) fun i => ?_
  have := a (i + 2)
  rw [(three i).2.2.2.2.2.2] at this
  rw [← Store.ext' ((h i).1.2.2.1.trans (h _).1.1.symm) ((h i).1.2.2.2.1.trans (h _).1.2.1.symm) this]
  exact (h i).1.meets
/-- The streams and the view fix the pads. -/
theorem fixes (ord : C.Ordered) {pad' x'} (h' : C.Relayed lie s pad' x') (e : C.wire pad x = C.wire pad' x') : pad = pad' := by
  have key (t) : t < C.size → ∀ i, (x i).1.z t = (x' i).1.z t := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht i
      have a := h.changed (i + 2); have a' := h'.changed (i + 2)
      rw [(three i).2.2.2.2.2.2] at a a'
      rw [(h i).1.meets t ht, (h' i).1.meets t ht, Circuit.term_eq, Circuit.term_eq, (h i).1.2.1, (h' i).1.2.1, (h i).1.2.2.2.1, (h' i).1.2.2.2.1,
        Circuit.cross_congr ((h i).1.1.trans (h' i).1.1.symm) ((h i).1.2.2.1.trans (h' i).1.2.2.1.symm) (ord.reads ht fun u hu =>
          ⟨ih u hu (hu.trans ht) i, by rw [a, a', e, Pi.add_apply, Pi.add_apply, ih u hu (hu.trans ht)]⟩)]
  exact funext fun i => funext fun t => by simpa only [Circuit.wire, key t t.2, add_right_inj] using congrFun (congrFun e i) t
end Ogive.Wires.Circuit.Relayed
