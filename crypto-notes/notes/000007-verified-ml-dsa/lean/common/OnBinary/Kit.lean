import Small.BinKit
import Lanes.WideDef
/-! Data.Ok from facts that the kernel evaluates, for the lowering with lanes and wide accesses. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

def Data.laid (D : Data) (S : Source) : Proc → Option (Fn × (Dyn → K Unit)) := ((D.cfg fun _ => none).wide (S.L.map (·.1))).vec
theorem Data.ok_on (D : Data) (vec : Proc → Option (Fn × (Dyn → K Unit))) (S : Source) (two : D.T = X64.target ∨ D.T = A64.target) (keys : List (List Nat))
    (fns : ∀ l ∈ keys, l.all (D.fnOk vec S) = true) (hfns : S.H.all (fun x => D.hfnOk S x.1) = true)
    (rest : D.restOk S keys.flatten = true)
    (hashers : D.hooks.map (fun x => S.H.lookup x.1) = D.hooks.map fun x => some (hasher x.2.2.1 x.2.2.2))
    (tabs : (S.E ++ S.L ++ S.H).all (fun x => x.2.tables.all D.tabOk) = true) (gates : S.E.all (fun x => D.gateOk x.2) = true) :
    D.Ok vec S := by
  simp only [Data.restOk, Bool.and_eq_true, List.all_eq_true] at rest
  obtain ⟨⟨r1, r2⟩, r3⟩ := rest
  refine ⟨two, fun x hx => ?_, List.all_eq_true.1 hfns, r2, r3, fun x hx h hh => ?_, List.map_inj_left.1 hashers,
    fun x hx => List.all_eq_true.1 (List.all_eq_true.1 tabs x hx), List.all_eq_true.1 gates⟩
  · obtain ⟨⟨⟨a, b⟩, c⟩, -⟩ := r1 x hx
    obtain ⟨l, hl, hk⟩ := List.mem_flatten.1 (List.contains_iff_mem.1 a)
    exact ⟨List.all_eq_true.1 (fns l hl) _ hk, by simpa using b, by simpa using c⟩
  · obtain ⟨y, hy, e⟩ := List.any_eq_true.1 ((r1 x hx).2 h hh)
    have k := List.all_eq_true.1 r3 y hy
    simp only [Bool.and_eq_true, beq_iff_eq] at k e
    subst e
    exact ⟨y.2.1, k.1.1.1.1.1.1 ▸ k.1.1.1.1.1.2⟩

end Small
