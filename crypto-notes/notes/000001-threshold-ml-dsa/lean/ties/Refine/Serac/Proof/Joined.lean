import Refine.Serac.Proof.Joined.Attempts
import Refine.Serac.Proof.Joined.Nonces
import Refine.Serac.Proof.Joined.Kits
import Refine.Serac.Proof.Joined.Keygen
import Refine.Serac.Proof.Joined.Holder
import Refine.Serac.Proof.Joined.Leader
/-! # All public calls return along each run -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
variable [X : serac.Ext]

theorem programs_holds : Programs := fun W p t ht => by
  refine ⟨?_, fun hp S A => ⟨fun count => ⟨(nonces_plan W hp ht).imp fun _ h => ⟨h.1, fun a e =>
    ⟨(h.2 a e).1, (h.2 a e).2.1, (h.2 a e).2.2.2.2.2.2, trivial⟩⟩, (kits_plan W S A count hp ht).imp fun _ h => ⟨h.1, fun a e =>
    ⟨(h.2 a e).1, (h.2 a e).2.1, (h.2 a e).2.2.2.2.1.2, trivial⟩⟩⟩, fun τ names hn => ?_⟩⟩
  · obtain ⟨r, e, g⟩ := spec_imp_exists (keygen_plan W p ht)
    exact ⟨r, e, by rintro a rfl; exact ⟨g.2.1, g.2.2.1, g.2.2.2.2, trivial⟩⟩
  obtain ⟨r, e, g⟩ := spec_imp_exists (attempts_plan W S A τ hp ht hn)
  refine ⟨r, e, ?_⟩
  rintro a rfl
  obtain ⟨-, R, F, ⟨-, gd⟩, _, lay⟩ := g
  refine ⟨R, F, gd, fun x m w mw => ?_⟩
  obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  exact ((lay.slots _ lt).carried w (ex ▸ mw)).1.1
theorem joined_holds : Joined :=
  ⟨programs_holds, runsOn_of attemptsKind noncesKind kitsKind, leadsOn_of plansAttempts plansNonces plansKits, makesOn_holds⟩

end Refine.Serac.Proof.Joined
