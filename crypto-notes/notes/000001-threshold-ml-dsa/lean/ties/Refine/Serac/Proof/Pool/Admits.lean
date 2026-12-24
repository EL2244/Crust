import Refine.Serac.Proof.Pool.Steps
import Refine.NunatakCores.Proof.Pool.Admits
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out)
open Refine.NunatakCores.Pool (index_eq index_mut_eq slice_index_eq swap_eq push_eq out_map out_length succ_eq bytes_eq)

namespace Pool
open Refine.NunatakCores.Pool (Got)
variable {φ : Type} (ρ : pool.Flight → φ)

/-- The test on one named item, and the items of one attempt that a holder owes. -/
def test (m : Memory φ) (S : ℕ) (x : Ident × ℕ) : Option ℕ := (m.find x.1).filter fun i =>
  ∃ h ∈ m.items[i]?, partOf h.item = x.2 ∧ signersOf h.item = S ∧ h.state ≠ .locked
def owes (skip : Prop) (a : List (Option Ident)) : List (Ident × ℕ) :=
  a.zipIdx.filterMap fun x => if x.2 = 0 ∧ skip then none else x.1.map (·, x.2)
theorem owes_length (skip : Prop) (a : List (Option Ident)) : (owes skip a).length ≤ a.length := by
  simpa [owes] using List.length_filterMap_le (fun x : Option Ident × ℕ => if x.2 = 0 ∧ skip then none else x.1.map (·, x.2)) a.zipIdx
theorem owes_succ (skip : Prop) (a : List (Option Ident)) (j : ℕ) (h : j < a.length) :
    owes skip (a.take (j + 1)) = owes skip (a.take j) ++ if j = 0 ∧ skip then [] else (a[j].map (·, j)).toList := by
  rw [List.take_succ_eq_append_getElem h, owes, List.zipIdx_append, List.filterMap_append, ← owes]
  have : (a.take j).length = j := by simp; omega
  by_cases c : j = 0 ∧ skip
  · simp [c]
  · cases e : a[j] <;> simp [this, c]

theorem serves_eq (p : pool.Pool) (L : view.Limits) (i part : Usize) (S : U32) (hi : i.val < p.items.val.length)
    (h3 : partOf p.items.val[i.val].item ≤ 3) : pool.Pool.serves p L i part S = ok (decide (partOf p.items.val[i.val].item = part.val ∧
      signersOf p.items.val[i.val].item = S.val ∧ ¬ stand p.items.val[i.val].state = stand .Locked)) := by
  obtain ⟨r1, e1⟩ := stage_ok
  obtain ⟨r2, e2⟩ := sets_ok
  have fin : ∀ (sets : U32) (own : Usize) (s : pool.State) (t : Decidable (¬ True)), (do
      let fits : Bool ← if part = own then ok true else if part > 0#usize then if own > 0#usize then ok (@decide _ t) else ok false
        else ok false
      if fits then if sets = S then ok (!decide (stand s = stand .Locked)) else ok false else ok false : Result Bool) =
      ok (decide (own.val = part.val ∧ sets.val = S.val ∧ ¬ stand s = stand .Locked)) := fun sets own s t => by
    by_cases c : part = own
    · by_cases d : sets = S
      · simp [c, d]
      · simp [c, d, mt UScalar.eq_of_val_eq d]
    · have : ¬ own.val = part.val := fun h => c (UScalar.eq_of_val_eq h.symm)
      simp only [c, this, if_false, false_and, decide_false]
      split
      · split <;> simp
      · simp
  unfold pool.Pool.serves
  simp only [index_eq _ _ hi, bind_tc_ok, e1, e2, holds_eq, state_ne, if_true]
  generalize p.items.val[i.val] = y at h3 ⊢
  obtain ⟨n, x, s⟩ := y
  cases x with
  | Block b =>
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := b.stage) (by simp only [partOf] at h3; scalar_tac))
    simp only [ea, bind_tc_ok, uncurry_apply_pair, partOf, signersOf]
    exact (fin _ _ _ _).trans (congrArg ok (decide_eq_decide.2 (by rw [ha]; rfl)))
  | Nonce y g =>
    simp only [bind_tc_ok, uncurry_apply_pair, partOf, signersOf]
    exact (fin _ _ _ _).trans (congrArg ok (decide_eq_decide.2 Iff.rfl))

theorem admits_inner (p : pool.Pool) (L : view.Limits) (S : U32) (v : Slice (alloc.vec.Vec (Option order.Name))) (k a : Usize) (skip : Prop)
    (ha : a.val = if skip then 1 else 0) (hk : k.val < v.val.length) (h1 : 1 ≤ v.val[k.val].val.length)
    (h3 : ∀ h ∈ (memory ρ p).items, partOf h.item ≤ 3) (l : List (Ident × ℕ)) (hl : l.length + v.val[k.val].val.length < 2 ^ 30) (out good)
    (h : Got (test (memory ρ p) S.val) l out good) :
    pool.Pool.admits_loop0_loop0 ⟨a, alloc.vec.Vec.len v.val[k.val]⟩ p L v S out good k ⦃ r =>
      Got (test (memory ρ p) S.val) (l ++ owes skip (v.val[k.val].val.map (·.map nameId))) r.1 r.2 ⦄ := by
  unfold pool.Pool.admits_loop0_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec Usize × Bool) => a.val ≤ j ∧
    Got (test (memory ρ p) S.val) (l ++ owes skip ((v.val[k.val].val.map (·.map nameId)).take j)) s.1 s.2) _ _ _ _
    (by simp only [vec_len_val]; split at ha <;> omega) ⟨le_rfl, ?_⟩ ?_ ?_
  · rw [ha]
    split <;> rename_i c
    · rw [owes_succ _ _ 0 (by rw [List.length_map]; exact h1), if_pos ⟨rfl, c⟩]; simpa [owes] using h
    · simpa [owes] using h
  · rintro j it it' ⟨out, good⟩ hj e ⟨ja, h⟩
    have hj : j.val < v.val[k.val].val.length := by simpa using hj
    rw [owes_succ _ _ _ (by simpa using hj), List.getElem_map, if_neg (by rintro ⟨c, d⟩; rw [if_pos d] at ha; omega)]
    simp only [pool.Pool.admits_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk, index_eq _ _ hj]
    cases v.val[k.val].val[j.val] with
    | none => exact ⟨_, rfl, by omega, by simpa using h⟩
    | some x =>
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p x)
      simp only [eo, bind_tc_ok, Option.map_some, Option.toList_some, ← List.append_assoc]
      cases o with
      | none => exact ⟨_, rfl, by omega, h.miss (by simp [test, ← ho]) _ (by simp)⟩
      | some i =>
        have hi : i.val < p.items.val.length := by simpa using find_lt ho.symm
        have hlen : out.val.length < Usize.max := by
          have a := h.1; have b := owes_length skip ((v.val[k.val].val.map (·.map nameId)).take j.val); have := usize_big
          simp at a b; omega
        obtain ⟨w, ew, hw⟩ := push_eq out i hlen
        simp only [serves_eq p L i j S hi (h3 _ (List.mem_of_getElem? (item_at ρ p hi))), bind_tc_ok, ew, spec_ok]
        refine ⟨_, rfl, by omega, ?_⟩
        have et : test (memory ρ p) S.val (nameId x, j.val) = if partOf p.items.val[i.val].item = j.val ∧
            signersOf p.items.val[i.val].item = S.val ∧ ¬ stand p.items.val[i.val].state = stand .Locked then some i.val else none := by
          simp only [test, ← ho, Option.map_some, Option.filter_some, item_at ρ p hi, decide_eq_true_eq]
          exact if_congr (Iff.intro (by rintro ⟨_, ⟨⟩, c⟩; exact c) fun c => ⟨keptOf p.items.val[i.val], rfl, c⟩) rfl rfl
        split at et <;> rename_i c
        · rw [decide_eq_true c, Bool.and_true]; exact h.hit et w hw
        · rw [decide_eq_false c, Bool.and_false]; exact h.miss et w (by simp [hw])
  · rintro it it' ⟨out, good⟩ e ⟨-, h⟩
    simp only [pool.Pool.admits_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem admits_spec (p : pool.Pool) (L : view.Limits) (names : Slice (alloc.vec.Vec (Option order.Name))) (S : U32)
    (h1 : names.val.length ≤ 128) (h2 : ∀ a ∈ names.val, 1 ≤ a.val.length ∧ a.val.length ≤ 4) (j : Usize) (hj : j.val < 32)
    (h3 : ∀ h ∈ (memory ρ p).items, partOf h.item ≤ 3) : pool.Pool.admits p L names S j ⦃ r =>
      Matches (fun v l => nats v.val = l) r (orElse .Used ((memory ρ p).admits (partsOf names.val) S.val j.val)) ⦄ := by
  unfold pool.Pool.admits pool.Pool.admits_loop0
  have key : loop (fun (x : Span × alloc.vec.Vec Usize × Bool) => pool.Pool.admits_loop0.body p L names S j x.1 x.2.1 x.2.2)
      (⟨0#usize, Slice.len names⟩, alloc.vec.Vec.new Usize, true) ⦃ r =>
      Got (test (memory ρ p) S.val) ((partsOf names.val).flatMap (owes (¬ S.val.testBit j.val))) r.1 r.2 ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec Usize × Bool) => (((partsOf names.val).take k).flatMap (owes (¬ S.val.testBit j.val))).length ≤ 4 * k ∧
      Got (test (memory ρ p) S.val) (((partsOf names.val).take k).flatMap (owes (¬ S.val.testBit j.val))) s.1 s.2) _ _ _ _ (by simp)
      ⟨by simp, by simp [Got, nats]⟩ ?_ ?_
    · rintro k it it' ⟨out, good⟩ hk e ⟨hl, h⟩
      have hk : k.val < names.val.length := by simpa using hk
      have hk' : k.val < (partsOf names.val).length := by simpa [partsOf] using hk
      have en : (partsOf names.val)[k.val] = names.val[k.val].val.map (·.map nameId) := by simp [partsOf]
      obtain ⟨g1, g4⟩ := h2 _ (List.getElem_mem hk)
      simp only [pool.Pool.admits_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk, lift]
      step as ⟨b, hb⟩
      have hb1 : (UScalar.cast .Usize (b &&& 1#u32)).val = (S.val.testBit j.val).toNat := by
        rw [U32.cast_Usize_val_eq, UScalar.val_and, hb, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
          Nat.toNat_testBit]
      obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.sub_spec (x := 1#usize) (y := UScalar.cast .Usize (b &&& 1#u32))
        (by rw [hb1]; cases S.val.testBit j.val <;> simp))
      obtain ⟨⟨out', good'⟩, e', h'⟩ := spec_imp_exists (admits_inner ρ p L S names k a (¬ S.val.testBit j.val)
        (by rw [ha.1, hb1]; cases S.val.testBit j.val <;> simp) hk g1 h3 _ (by omega) out good h)
      simp only [ea, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk', List.flatMap_append, List.flatMap_singleton, en]
      exact ⟨by have := owes_length (¬ S.val.testBit j.val) (names.val[k.val].val.map (·.map nameId)); simp at this ⊢ hl; omega, h'⟩
    · rintro it it' ⟨out, good⟩ e ⟨-, h⟩
      simp only [pool.Pool.admits_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [partsOf])] at h⟩
  refine spec_bind key ?_
  rintro ⟨out, good⟩ ⟨-, ha, hb⟩
  have e : (memory ρ p).admits (partsOf names.val) S.val j.val =
      ((partsOf names.val).flatMap (owes (¬ S.val.testBit j.val))).mapM (test (memory ρ p) S.val) := by
    unfold Memory.admits owed owes test; congr!
  cases good
  · rw [e, hb rfl]; simp [orElse, Matches]
  · rw [e, ha rfl]; simp [orElse, Matches]
end Pool

end Refine.Serac.Proof
