import Rime.Estimates.Repair.Proof.Bound.Route
import Rime.Estimates.Repair.Proof.Bound.SmallIdleKey
import Rime.Estimates.Repair.Proof.Bound.SmallKey
import Rime.Estimates.Repair.Proof.Statement.Cd
import Rime.Witness.Live.KeyEval
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
theorem digested_holds (key : Keygen.Bound digested.S) (grows : Grows digested.S) (shape : Cd.Profiled) (flat : Cd.Flat)
    (sorts : Cd.Sorts) : Route.Holds digested := by
  refine ⟨key, grows, fun _ => le_rfl, fun G T C' ld w r f => ?_,
    fun G T _ _ _ h => flat_laws flat_spot (flat_laws (flat_none _) (flat_laws (flat G T) (flat_low h)))⟩
  obtain ⟨a, Inv, b, c, d, e⟩ := shape G T C' ld w r f
  exact ⟨⟨(⟨fun _ => none, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩,
    ⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩, (0, none),
    Still.Keygen.Data.box T ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (G.W.identity.gen 0).1)⟩, _, Inv, a, b, c, d, e,
    fun Γ _ code x => sorts G T ld 2 le_rfl Γ code x⟩
theorem cheap_digested : Cheap digested.S := fun G v M n B f hi L hM hn => by
  have k := width_le f
  have m : width G * ((G.n + 1) * (M + 2)) ≤ 8 * (11 * (2 ^ 119 + 2)) :=
    Nat.mul_le_mul k (Nat.mul_le_mul (by have := f.n; omega) (by omega))
  have u := L.factor 1 (by norm_num) n (by omega) (2 ^ 512)
  have u' := L.factor (max (width G) 2) (max_le k (by norm_num)) (n + width G * ((G.n + 1) * (M + 2))) (by omega) (2 ^ 512)
  have a := (over_le (show G.W.qRun * M + 1 ≤ 2 ^ 144 by have := Nat.mul_le_mul hi hM; omega) (s := 2 ^ 256) (c := 1 / 2 ^ 112)
    (by norm_num) (by norm_num)).2
  exact (add_le_add (add_le_add u u') a).trans (by norm_num)
open Rime.Estimates.Repair.Bound.Idle Rime.Estimates.Bound.Idle in
theorem quiet_digested : Quiet digested := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun G T C' ld B b i => ?_⟩
  show Only _ _ (((Cd.digest T).comp (bottom T C' ld)).run B i)
  rw [Hop.composes]
  refine bottom_only C' ld (fun j => run_only (Cd.digest T) Any j trivial b ?_ fun a s e _ => e) i
  rintro _ s ⟨j, rfl⟩ -
  exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
end Rime.Estimates.Repair.Bound
