import Refine.NunatakCores.Proof.Pool.Steps
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

/-- out and good hold what f gives on the list l. -/
def Got {α : Type} (f : α → Option ℕ) (l : List α) (out : alloc.vec.Vec Usize) (good : Bool) : Prop :=
  out.val.length ≤ l.length ∧ (good = true → l.mapM f = some (nats out.val)) ∧ (good = false → l.mapM f = none)
theorem Got.miss {α : Type} {f : α → Option ℕ} {l out good x} (h : Got f l out good) (hx : f x = none) (w : alloc.vec.Vec Usize)
    (hw : w.val.length ≤ out.val.length + 1) : Got f (l ++ [x]) w false := by
  refine ⟨by have := h.1; simp; omega, by simp, fun _ => ?_⟩
  rw [List.mapM_append]
  cases l.mapM f <;> simp [hx]
theorem Got.hit {α : Type} {f : α → Option ℕ} {l out good x} {i : Usize} (h : Got f l out good) (hx : f x = some i.val) (w : alloc.vec.Vec Usize)
    (hw : w.val = out.val ++ [i]) : Got f (l ++ [x]) w good := by
  refine ⟨by have := h.1; simp [hw]; omega, fun c => ?_, fun c => ?_⟩
  · rw [List.mapM_append, h.2.1 c, hw]; simp [hx, nats]
  · rw [List.mapM_append, h.2.2 c]; simp

theorem ite_ok (c : Prop) [Decidable c] (d : Decidable (¬ True)) : (if c then ok true else ok (@decide _ d) : Result Bool) = ok (decide c) := by
  by_cases h : c <;> simp [h]

/-- The test on one carried item, and the carried items of one attempt with their parts. -/
def test (m : Memory φ) (signers : U32) (preparers : ℕ) (x : Ident × ℕ) : Option ℕ := (m.find x.1).filter fun i =>
  ∃ h ∈ m.items[i]?, h.item.part.val = x.2 ∧ h.item.signers = signers ∧ h.item.preparers.val = preparers ∧ h.state ≠ .locked
def withParts (a : List (Option Ident)) : List (Ident × ℕ) := a.zipIdx.filterMap fun x => x.1.map (·, x.2)
theorem withParts_length (a : List (Option Ident)) : (withParts a).length ≤ a.length := by
  simpa [withParts] using List.length_filterMap_le (fun x : Option Ident × ℕ => x.1.map (·, x.2)) a.zipIdx
theorem withParts_succ (a : List (Option Ident)) (j : ℕ) (h : j < a.length) :
    withParts (a.take (j + 1)) = withParts (a.take j) ++ (a[j].map (·, j)).toList := by
  rw [List.take_succ_eq_append_getElem h, withParts, List.zipIdx_append, List.filterMap_append, ← withParts]
  have : (a.take j).length = j := by simp; omega
  cases e : a[j] <;> simp [this]

theorem admits_inner (p : pool.Pool) (L : view.Limits) (signers preparers : U32) (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
    (k : Usize) (hk : k.val < v.val.length) (l : List (Ident × ℕ)) (hl : l.length + v.val[k.val].val.length < 2 ^ 30) (out good)
    (h : Got (test (memory ρ p) signers preparers.val) l out good) :
    pool.Pool.admits_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len v.val[k.val]⟩ p L signers v preparers out good k ⦃ r => r.1 = p ∧
      Got (test (memory ρ p) signers preparers.val) (l ++ withParts (v.val[k.val].val.map (·.map nameId))) r.2.1 r.2.2 ⦄ := by
  unfold pool.Pool.admits_loop0_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec Usize × Bool) =>
    Got (test (memory ρ p) signers preparers.val) (l ++ withParts ((v.val[k.val].val.map (·.map nameId)).take j)) s.1 s.2) _ _ _ _ (by simp)
    (by simpa [withParts] using h) ?_ ?_
  · rintro j it it' ⟨out, good⟩ hj e h
    have hj : j.val < v.val[k.val].val.length := by simpa using hj
    rw [withParts_succ _ _ (by simpa using hj), List.getElem_map]
    simp only [pool.Pool.admits_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk, index_eq _ _ hj]
    cases v.val[k.val].val[j.val] with
    | none => exact ⟨_, rfl, by simpa using h⟩
    | some x =>
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p x)
      simp only [eo, bind_tc_ok, Option.map_some, Option.toList_some, ← List.append_assoc]
      cases o with
      | none => exact ⟨_, rfl, h.miss (by simp [test, ← ho]) _ (by simp)⟩
      | some i =>
        have hi : i.val < p.items.val.length := by simpa using find_lt ho.symm
        obtain ⟨r1, e1⟩ := part_ok
        obtain ⟨r2, e2⟩ := sets_ok
        have hlen : out.val.length < Usize.max := by
          have a := h.1; have b := withParts_length ((v.val[k.val].val.map (·.map nameId)).take j.val); have := usize_big
          simp at a b; omega
        obtain ⟨w, ew, hw⟩ := push_eq out i hlen
        have ep : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqU32
            (p.items.val[i.val].item.signers, p.items.val[i.val].item.preparers) (signers, preparers) =
            ok (decide (p.items.val[i.val].item.signers = signers ∧ p.items.val[i.val].item.preparers = preparers)) := by
          by_cases c : p.items.val[i.val].item.signers = signers <;>
            simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq, c]
        simp only [index_eq _ _ hi, bind_tc_ok, e1, e2, holds_eq, ep, state_ne, ew, ite_ok, spec_ok]
        refine ⟨_, rfl, ?_⟩
        have et : test (memory ρ p) signers preparers.val (nameId x, j.val) = if p.items.val[i.val].item.part = j ∧
            (p.items.val[i.val].item.signers = signers ∧ p.items.val[i.val].item.preparers = preparers) ∧
            ¬ stand p.items.val[i.val].state = stand .Locked then some i.val else none := by
          simp only [test, ← ho, Option.map_some, Option.filter_some, item_at ρ p hi, decide_eq_true_eq]
          refine if_congr (Iff.intro ?_ fun c => ⟨kept p.items.val[i.val], rfl, congrArg _ c.1, c.2.1.1, congrArg _ c.2.1.2, c.2.2⟩) rfl rfl
          rintro ⟨_, ⟨⟩, a, b, d, f⟩
          exact ⟨UScalar.eq_of_val_eq a, ⟨b, UScalar.eq_of_val_eq d⟩, f⟩
        split at et <;> rename_i c
        · have := h.hit et w hw
          simpa [c] using this
        · have := h.miss et w (by simp [hw])
          convert this using 1
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
          tauto
  · rintro it it' ⟨out, good⟩ e h
    simp only [pool.Pool.admits_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem admits_spec (p : pool.Pool) (L : view.Limits) (o : items.Order) (h1 : (named o).length ≤ 64) (h2 : ∀ a ∈ named o, a.length ≤ 7)
    (preparers : U32) : pool.Pool.admits p L o preparers ⦃ r =>
      Matches (fun v l => nats v.val = l) r (orElse .Used ((memory ρ p).admits o preparers.val)) ⦄ := by
  unfold pool.Pool.admits pool.Pool.admits_loop0
  have key : loop (fun (x : Span × pool.Pool × alloc.vec.Vec Usize × Bool) => pool.Pool.admits_loop0.body L o.signers o.attempts preparers
      x.1 x.2.1 x.2.2.1 x.2.2.2) (⟨0#usize, alloc.vec.Vec.len o.attempts⟩, p, alloc.vec.Vec.new Usize, true) ⦃ r =>
      Got (test (memory ρ p) o.signers preparers.val) ((named o).flatMap withParts) r.1 r.2 ⦄ := by
    refine index_loop _ (fun k (s : pool.Pool × alloc.vec.Vec Usize × Bool) => s.1 = p ∧ (((named o).take k).flatMap withParts).length ≤ 7 * k ∧
      Got (test (memory ρ p) o.signers preparers.val) (((named o).take k).flatMap withParts) s.2.1 s.2.2) _ _ _ _ (by simp)
      ⟨rfl, by simp, by simp [Got, nats]⟩ ?_ ?_
    · rintro k it it' ⟨q, out, good⟩ hk e ⟨rfl, hl, h⟩
      have hk : k.val < o.attempts.val.length := by simpa using hk
      have hk' : k.val < (named o).length := by simpa [named] using hk
      have en : (named o)[k.val] = o.attempts.val[k.val].val.map (·.map nameId) := by simp [named]
      have h7 := h2 _ (List.getElem_mem hk')
      rw [en] at h7
      obtain ⟨⟨q', out', good'⟩, e', rfl, h'⟩ := spec_imp_exists
        (admits_inner ρ q L o.signers preparers o.attempts k hk _ (by simp only [List.length_map] at h7; omega) out good h)
      simp only [pool.Pool.admits_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk, e', spec_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk', List.flatMap_append, List.flatMap_singleton, en]
      exact ⟨by have := withParts_length (o.attempts.val[k.val].val.map (·.map nameId)); rw [List.length_append]; omega, h'⟩
    · rintro it it' ⟨q, out, good⟩ e ⟨-, -, h⟩
      simp only [pool.Pool.admits_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [named])] at h⟩
  refine spec_bind key ?_
  rintro ⟨out, good⟩ ⟨-, ha, hb⟩
  have e : (memory ρ p).admits o preparers.val = ((named o).flatMap withParts).mapM (test (memory ρ p) o.signers preparers.val) := rfl
  cases good
  · simp [e, hb rfl, orElse, Matches]
  · simp [e, ha rfl, orElse, Matches]
end Pool

end Refine.NunatakCores
