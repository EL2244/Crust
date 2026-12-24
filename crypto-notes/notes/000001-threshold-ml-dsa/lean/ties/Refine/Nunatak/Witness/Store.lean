import Refine.Nunatak.Proof.Store.Main
/-! # A share is stored and loads, and so does its swapped form under a digest of its own -/
noncomputable section
namespace Refine.Nunatak.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Classical
open nunatak
open nunatak.keygen (Share)

def flat (n : ℕ) (h : n ≤ 1536) (v : U32) : alloc.vec.Vec U32 := .from (.replicate n v) (by have := usize_big; simp; omega)
theorem flat_val (n h v) : (flat n h v).val = .replicate n v := alloc.vec.Vec.from_val _ _
theorem flat_values (n h) {v : U32} (hv : v.val < q) : Values n (flat n h v).val :=
  ⟨by simp [flat_val], fun u m => by rw [flat_val] at m; rwa [(List.mem_replicate.1 m).2]⟩
/-- The entries of three places: nothing at p, u at the first other place and v at the second. -/
def three (p n : ℕ) (h : n ≤ 1536) (u v : U32) : Std.Array (alloc.vec.Vec U32) 3#usize :=
  .from (List.ofFn fun i : Fin 3 => if i.val = p then .new U32 else if i.val = other p 0 then flat n h u else flat n h v) (by simp)
def share (p : Usize) (u v : U32) : Share :=
  ⟨p, .repeat _ (.repeat _ 0#u8), three p.val 1280 (by omega) u v, three p.val 1536 le_rfl u v,
    .from (.replicate 1952 0#u8) (by have := usize_big; rw [List.length_replicate]; omega), flat 1536 le_rfl 0#u32,
    .repeat _ (.repeat _ 0#u8), .repeat _ 0#u8⟩
theorem three_at {p : ℕ} (hp : p ≤ 2) (n h u v) : ((three p n h u v).val[p]!).val = [] ∧ (three p n h u v).val[other p 0]! = flat n h u ∧
    (three p n h u v).val[other p 1]! = flat n h v := by
  interval_cases p <;> simp [three, other, List.ofFn_succ]
theorem share_ok {p : Usize} (hp : p.val ≤ 2) {u v : U32} (hu : u.val < q) (hv : v.val < q) : Fit (share p u v) ∧ Clean (share p u v) := by
  refine ⟨⟨hp, by simp only [share, alloc.vec.Vec.from_val, List.length_replicate], flat_values _ le_rfl (by decide), two.2 ?_⟩, ?_⟩
  · simp only [share, three_at hp]
    exact ⟨⟨flat_values _ _ hu, flat_values _ _ hu⟩, flat_values _ _ hv, flat_values _ _ hv⟩
  · simp only [Clean, share, three_at hp, and_true]
    generalize p.val = k at hp
    interval_cases k <;> exact ⟨rfl, rfl⟩
theorem kept {y : Share} (h : Fit y ∧ Clean y) : ∃ s, store.Share.encode y = ok (some s) ∧ bytes s.val.deref.val = stored y ∧
    store.Share.decode s.val.deref = ok (some y) := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (writes y)
  rw [if_pos h.1] at hr
  obtain ⟨s, rfl, hs⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨s, e, by rw [deref_val, hs], returns y _ h.1 h.2 (by rw [deref_val, hs])⟩
theorem rewrites : Rewrites := fun p hp => by
  obtain ⟨n, rfl⟩ : ∃ n : Usize, n.val = p := by
    interval_cases p
    exacts [⟨0#usize, rfl⟩, ⟨1#usize, rfl⟩, ⟨2#usize, rfl⟩]
  have a := share_ok hp (u := 0#u32) (v := 1#u32) (by decide) (by decide)
  have b := share_ok hp (u := 1#u32) (v := 0#u32) (by decide) (by decide)
  obtain ⟨s, e, -, d⟩ := kept a
  obtain ⟨s', -, e', d'⟩ := kept b
  refine ⟨_, _, s, s'.val.deref, rfl, ?_, fun c => ?_, e, d, by rw [e', stored, List.take_left' (body_length b.1.sized)], d'⟩
  · simp only [Swapped, share, three_at hp, and_self]
  · have := congrArg (fun y : Share => (y.s1.val[other n.val 0]!).val[0]?) c
    simp only [share, three_at hp, flat_val, List.getElem?_replicate, Nat.ofNat_pos, if_true, Option.some.injEq] at this
    cases this
end Refine.Nunatak.Store
