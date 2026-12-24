import Pins.Views
import Pins.LeakyX64
import Pins.LeakyA64
import Pins.OtherX64
import Pins.OtherA64
/-! What the models show and refuse. -/
namespace MlDsa.Pins
open Processor Probe

theorem viewed {i R} [DecidableRel R] {l : List Probe} (h : l.all (test i R) = true) {X} (hX : Plays (binary i) proc X) :
    ∀ p ∈ l, p.Views i X R := fun p m => by
  obtain ⟨u, v, a, b, r⟩ := test_true (List.all_eq_true.1 h p m)
  exact ⟨fun | false => (events_run a).1 | true => (events_run b).1, u, v, hX (p, _) () _ _ _ (events_run a).2,
    hX (p, _) () _ _ _ (events_run b).2, r⟩
theorem probes : ∀ i X, Plays (Probe.binary i) Probe.proc X →
    (∀ p ∈ Probe.leaky i, p.Views i X fun u v => u ≠ v ∧ .fault ∉ u ++ v) ∧
    (∀ p ∈ Probe.quiet i, p.Views i X fun u v => u = v ∧ .fault ∉ u) ∧
    ∀ p ∈ Probe.wild i, p.Views i X fun u v => .fault ∈ u ∧ .fault ∈ v
  | false, _, h => ⟨viewed leakyX64 h, viewed quietX64 h, viewed wildX64 h⟩
  | true, _, h => ⟨viewed leakyA64 h, viewed quietA64 h, viewed wildA64 h⟩
end MlDsa.Pins
