import Refine.Ogive.Statement.Lists
import Refine.Ogive.Proof.Bytes.Std
/-! # The free attempts that a request names -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}
namespace Lists

section
variable {α β : Type} {R : α → β → Prop}
omit X
theorem rel_at {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) (hi : i < a.length) : R a[i] (b[i]'(h.length_eq ▸ hi)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using hi)
theorem rel_erase {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) : List.Forall₂ R (a.eraseIdx i) (b.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons h t ih => cases i with
    | zero => exact t
    | succ i => exact .cons h (ih i)
theorem erase_found (l : List β) (p : β → Bool) : l.eraseIdx (l.findIdx p) = l.eraseP p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [List.findIdx_cons, e, ih]
theorem find_erased (l : List β) (p q : β → Bool) (h : ∀ a, p a → ¬ q a) : (l.eraseP q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : q a
    · simp [e, List.find?_cons, ih]
    · have : p a = false := by simpa using fun k => h a k e
      simp [e, this]
theorem find_less (free : List Attempt) (S : ℕ) (l : List (Bytes × ℕ)) (x : Bytes × ℕ) (h : x ∉ l) :
    (lessNamed free S l).find? (Names S x ·) = free.find? (Names S x ·) := by
  induction l generalizing free with
  | nil => rfl
  | cons y l ih =>
    rw [lessNamed, List.foldl_cons, ← lessNamed, ih _ fun k => h (List.mem_cons_of_mem _ k), find_erased]
    intro a h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    exact h (by rw [show x = y from Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1)]; simp)
theorem less_snoc (free : List Attempt) (S : ℕ) (l : List (Bytes × ℕ)) (k : ℕ) (hk : k < l.length) :
    lessNamed free S (l.take (k + 1)) = (lessNamed free S (l.take k)).eraseP (Names S l[k] ·) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, lessNamed, List.foldl_append]; rfl
theorem less_le (free : List Attempt) (S : ℕ) (l : List (Bytes × ℕ)) : (lessNamed free S l).length ≤ free.length := by
  induction l generalizing free with
  | nil => exact le_rfl
  | cons y l ih => rw [lessNamed, List.foldl_cons, ← lessNamed]; exact (ih _).trans List.length_eraseP_le
theorem find_at (l : List β) (p : β → Bool) : l.find? p = l[l.findIdx p]? := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [List.findIdx_cons, e, ih]
theorem mapM_must [Inhabited β] (w : Why) (f : α → Option β) (l : List α) : l.mapM (fun y => must w (f y)) =
    if ∀ y ∈ l, (f y).isSome then .ok (l.map fun y => (f y).getD default) else .error w := by
  induction l with
  | nil => simp [pure, Except.pure]
  | cons a l ih =>
    rw [List.mapM_cons, ih]
    cases e : f a with
    | none => simp [must, e, Bind.bind, Except.bind]
    | some x => 
      by_cases c : ∀ y ∈ l, (f y).isSome
      · rw [if_pos c, if_pos (by simpa [e] using c)]; simp [must, e, Bind.bind, Except.bind, pure, Except.pure]
      · rw [if_neg c, if_neg (by simpa [e] using c)]; rfl
end

/-- The name and index of an attempt in a request. -/
def entryOf (y : Array U8 16#usize × U16) : Bytes × ℕ := (bytes y.1.val, y.2.val)
variable {τ : Terms}
theorem find_free_spec (x : keeper.Keeper) {free} (h : List.Forall₂ (IsAttempt τ) x.free.val free) (p) (s : U16) :
    list.Keeper.find_free x p s ⦃ r => r.val = free.findIdx (Names s.val (entryOf p) ·) ⦄ := by
  have hl := h.length_eq
  unfold list.Keeper.find_free list.Keeper.find_free_loop
  refine loop.spec_decr_nat (fun a => free.length - a.val)
    (fun a => a.val ≤ free.length ∧ ∀ k (hk : k < free.length), k < a.val → ¬ Names s.val (entryOf p) free[k]) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  unfold list.Keeper.find_free_loop.body
  obtain ⟨p1, p2⟩ := p
  dsimp only
  have big := x.free.property
  split
  · rename_i c
    have c : a.val < x.free.val.length := by simpa using c
    obtain ⟨n1, n2, n3, -⟩ := (rel_at h a.val c).names
    have next (no : ¬ Names s.val (entryOf (p1, p2)) (free[a.val]'(hl ▸ c))) : (do
        let at1 ← a + 1#usize
        ok (cont at1) : Result (ControlFlow Usize Usize)) ⦃ r => ∃ a', r = cont a' ∧
          a'.val ≤ free.length ∧ (∀ k (hk : k < free.length), k < a'.val → ¬ Names s.val (entryOf (p1, p2)) free[k]) ∧
            free.length - a'.val < free.length - a.val ⦄ := by
      step as ⟨b, hb⟩
      refine ⟨b, rfl, by omega, fun k hk hk' => ?_, by omega⟩
      by_cases e : k = a.val
      · subst e; exact no
      · exact h2 k hk (by omega)
    step as ⟨u, hu⟩
    rw [array_ne, bind_tc_ok]
    subst hu
    split
    · rename_i e
      refine spec_mono (next fun k => ?_) (by rintro _ ⟨b, rfl, h⟩; exact h)
      simp only [ne_eq, decide_eq_true_eq] at e
      exact e (Aeneas.Std.Array.ext _ _ (bytes_injective (n1.trans k.1)))
    rename_i e1
    step as ⟨u, hu⟩
    subst hu
    split
    · rename_i e
      refine spec_mono (next fun k => ?_) (by rintro _ ⟨b, rfl, h⟩; exact h)
      have : x.free.val[a.val].j.val = p2.val := n3.trans k.2.1
      simp only [bne_iff_ne, ne_eq] at e
      exact e (UScalar.eq_of_val_eq this)
    rename_i e2
    step as ⟨u, hu⟩
    subst hu
    split
    · rename_i e
      refine spec_mono (next fun k => ?_) (by rintro _ ⟨b, rfl, h⟩; exact h)
      have : x.free.val[a.val].set.val = s.val := n2.trans k.2.2
      simp only [bne_iff_ne, ne_eq] at e
      exact e (UScalar.eq_of_val_eq this)
    rename_i e3
    simp only [ne_eq, decide_eq_true_eq, not_not, bne_iff_ne] at e1 e2 e3
    refine (spec_ok _).2 ((List.findIdx_eq (hl ▸ c)).2 ⟨?_, fun k hk => ?_⟩).symm
    · exact decide_eq_true ⟨by rw [← n1, e1]; rfl, by rw [← n3, e2]; rfl, by rw [← n2, e3]⟩
    · exact decide_eq_false (h2 k (by omega) hk)
  · rename_i c
    have c : ¬ a.val < x.free.val.length := by simpa using c
    refine (spec_ok _).2 ?_
    show a.val = _
    rw [List.findIdx_eq_length.2 fun y hy => ?_]
    · omega
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact decide_eq_false (h2 k hk (by omega))

omit X in
theorem pair_ne (a b : Array U8 16#usize × U16) : Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray
    16#usize core.cmp.PartialEqU8) core.cmp.PartialEqU16 a b ⦃ r => r = true ↔ entryOf a ≠ entryOf b ⦄ := by
  refine spec_mono (Pair.Insts.CoreCmpPartialEqPair.ne_spec _ _ a b (decide (a.1 ≠ b.1)) (decide (a.2 ≠ b.2)) (array_ne _ _) (by simp)) ?_
  rintro r rfl
  simp only [entryOf, ne_eq, Prod.mk.injEq, bytes_inj, Bool.or_eq_true, decide_eq_true_eq, not_and_or]
  refine or_congr (not_congr ⟨fun h => by rw [h], Aeneas.Std.Array.ext _ _⟩) (not_congr ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩)
/-- The free attempt that an entry names. -/
def found (free : List Attempt) (S : ℕ) (y : Bytes × ℕ) : Option Attempt := free.find? (Names S y ·)
theorem distinct_spec (v : alloc.vec.Vec (Array U8 16#usize × U16)) (k : Usize) (hk : k.val < v.val.length) (b : Bool) :
    list.Keeper.contents_loop0_loop0 ⟨0#usize, k⟩ v k b ⦃ r => r = true ↔ b = true ∧ entryOf v.val[k.val] ∉ (v.val.map entryOf).take k.val ⦄ := by
  unfold list.Keeper.contents_loop0_loop0
  refine spec_mono (all_loop _ (fun j => ∀ h : j < v.val.length, entryOf v.val[j] ≠ entryOf v.val[k.val]) 0#usize k b (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e
    simp only [list.Keeper.contents_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    refine spec_bind (pair_ne p p') fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    subst hp hp'
    rw [Bool.and_eq_true, hc]
    exact and_congr_right fun _ => ⟨fun h _ => h, fun h => h (by omega)⟩
  · intro it it' x e
    simp [list.Keeper.contents_loop0_loop0.body, e]
  · intro r hr
    rw [hr]
    refine and_congr_right fun _ => ⟨fun h m => ?_, fun h j _ hj hj' e => h ?_⟩
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      simp only [List.length_take, List.length_map] at hj
      exact h j (by simp) (by omega) (by omega) (by simpa using e)
    · exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simpa using e⟩
theorem contents_spec (x : keeper.Keeper) {free y a} (h : List.Forall₂ (IsAttempt τ) x.free.val free) (hy : IsAsked y a) :
    list.Keeper.contents x y ⦃ r => match r with
      | .Ok v => a.attempts.Nodup ∧ (∀ z ∈ a.attempts, (found free a.set z).isSome) ∧
        v.val.map (bytes ·.val) = a.attempts.map fun z => ((found free a.set z).getD default).ct
      | .Err e => e = .Refused ∧ ¬ (a.attempts.Nodup ∧ ∀ z ∈ a.attempts, (found free a.set z).isSome) ⦄ := by
  obtain ⟨hs, -, -, -, -, -, ha⟩ := hy
  replace ha : y.attempts.val.map entryOf = a.attempts := ha
  have hl := h.length_eq
  have la : y.attempts.val.length = a.attempts.length := by rw [← ha]; simp
  have big := y.attempts.property
  unfold list.Keeper.contents list.Keeper.contents_loop0
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec (Array U8 64#usize)) => (a.attempts.take k).Nodup ∧
    (∀ z ∈ a.attempts.take k, (found free a.set z).isSome) ∧
    v.val.map (bytes ·.val) = (a.attempts.take k).map fun z => ((found free a.set z).getD default).ct) _ _ _ _ (by simp) ?_ ?_
  · rintro k it it' v - hk e ⟨h1, h2, h3⟩
    replace hk : k.val < y.attempts.val.length := by simpa using hk
    have lv : v.val.length ≤ k.val := by have := congrArg List.length h3; simp at this; omega
    simp only [list.Keeper.contents_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (find_free_spec x h p y.set) fun n hn => spec_bind (distinct_spec _ k hk _) fun b hb => ?_
    have ep : a.attempts[k.val]'(la ▸ hk) = entryOf p := by simp [← ha, hp]
    rw [ha, ← hp, decide_eq_true_eq] at hb
    have f : found free a.set (entryOf p) = free[n.val]? := by rw [found, find_at, hn, hs]
    have t : a.attempts.take (k.val + 1) = a.attempts.take k.val ++ [entryOf p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (la ▸ hk), ep]; rfl
    split
    · rename_i c
      obtain ⟨c1, c2⟩ := hb.1 c
      replace c1 : n.val < x.free.val.length := by simpa using c1
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [List.getElem?_eq_getElem (hl ▸ c1)] at f
      rw [t]
      refine ⟨List.nodup_append.2 ⟨h1, by simp, fun z hz z' hz' k => c2 ?_⟩, fun z hz => ?_, ?_⟩
      · rw [List.mem_singleton.1 hz'] at k; exact k ▸ hz
      · rcases List.mem_append.1 hz with k | k
        · exact h2 z k
        · rw [List.mem_singleton.1 k, f]; rfl
      · rw [hw, List.map_append, List.map_append, h3, List.map_singleton, List.map_singleton, f, hu]
        exact congrArg (fun z => _ ++ [z]) (rel_at h n.val c1).names.2.2.2
    · rename_i c
      refine (spec_ok _).2 (.inr ⟨_, rfl, rfl, fun ⟨k1, k2⟩ => c (hb.2 ⟨?_, fun m => ?_⟩)⟩)
      · have := k2 _ (ep ▸ List.getElem_mem _)
        rw [f] at this
        have : n.val < free.length := by simpa using this
        simpa using hl ▸ this
      · have := (t ▸ k1.sublist (List.take_sublist (k.val + 1) _) : (a.attempts.take k.val ++ [entryOf p]).Nodup)
        exact (List.nodup_append.1 this).2.2 _ m _ (by simp) rfl
  · rintro it it' v e h
    simp only [list.Keeper.contents_loop0.body, e, bind_tc_ok]
    rw [show max (0#usize).val (alloc.vec.Vec.len y.attempts).val = a.attempts.length by simp [la], List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit X in
theorem remove_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove Global v i ⦃ r => r.1 = v.val[i.val] ∧ r.2.val = v.val.eraseIdx i.val ⦄ := by
  unfold alloc.vec.Vec.remove
  rw [List.getElem?_eq_getElem h]
  exact (spec_ok _).2 ⟨rfl, by simp⟩
theorem take_named_spec (x : keeper.Keeper) {free} (S : U16) (v : alloc.vec.Vec (Array U8 16#usize × U16))
    (h : List.Forall₂ (IsAttempt τ) x.free.val free) (hd : (v.val.map entryOf).Nodup)
    (hf : ∀ z ∈ v.val.map entryOf, (found free S.val z).isSome) :
    list.Keeper.listed_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ x.s.g.terms.form x.s.g.terms.row x.s.g.terms.t x.s.g.terms.n x.s.g.terms.team
      x.s.g.terms.blocks x.s.g.did x.s.g.gid x.s.g.sid x.s.g.ids x.s.g.images x.s.g.a x.s.g.pk x.s.g.tr x.s.g.public x.s.g.steering
      x.s.g.sampler x.s.g.scale x.s.g.trials x.s.i x.s.keys x.s.held x.s.seeds x.s.pieces x.s._fill x.pools x.blocks x.free x.lists x.named S v
      (alloc.vec.Vec.new keeper.Attempt) ⦃ r => List.Forall₂ (IsAttempt τ) r.1.val (lessNamed free S.val (v.val.map entryOf)) ∧
        List.Forall₂ (IsAttempt τ) r.2.val ((v.val.map entryOf).map fun z => (found free S.val z).getD default) ∧
        r.1.val.length + v.val.length = free.length ⦄ := by
  have big := v.property
  unfold list.Keeper.listed_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec keeper.Attempt × alloc.vec.Vec keeper.Attempt) =>
    List.Forall₂ (IsAttempt τ) r.1.val (lessNamed free S.val ((v.val.map entryOf).take k)) ∧
    List.Forall₂ (IsAttempt τ) r.2.val (((v.val.map entryOf).take k).map fun z => (found free S.val z).getD default) ∧
    r.1.val.length + k = free.length) _ _ _ _ (by simp) ⟨h, by simp, by simpa using h.length_eq⟩ ?_ ?_
  · rintro k it it' ⟨u, w⟩ hk e ⟨h1, h2, h3⟩
    replace hk : k.val < v.val.length := by simpa using hk
    have lk : k.val < (v.val.map entryOf).length := by simpa using hk
    have lw : w.val.length ≤ k.val := by have := h2.length_eq; simp at this; omega
    simp only [list.Keeper.listed_loop1.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (find_free_spec _ h1 p S) fun n hn => ?_
    have ep : (v.val.map entryOf)[k.val] = entryOf p := by simp [hp]
    have out : entryOf p ∉ (v.val.map entryOf).take k.val := fun m => by
      have := hd.sublist (List.take_sublist (k.val + 1) _)
      rw [List.take_add_one, List.getElem?_eq_getElem lk, ep] at this
      exact (List.nodup_append.1 this).2.2 _ m _ (by simp) rfl
    have f : found free S.val (entryOf p) = (lessNamed free S.val ((v.val.map entryOf).take k.val))[n.val]? := by
      rw [found, ← find_less free _ _ _ out, find_at, hn]
    have c := hf _ (ep ▸ List.getElem_mem lk)
    rw [f] at c
    have l1 := h1.length_eq
    have c : n.val < u.val.length := by simpa [l1] using c
    refine spec_bind (remove_eq u n c) ?_
    rintro ⟨z, u'⟩ ⟨g1, g2⟩
    dsimp only at g1 g2 ⊢
    step as ⟨w', hw⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [g2, less_snoc _ _ _ _ lk, ep, ← erase_found, ← hn]; exact rel_erase h1 _
    · rw [hw, List.take_add_one, List.getElem?_eq_getElem lk, ep, List.map_append]
      refine List.rel_append h2 (.cons ?_ .nil)
      show IsAttempt τ z ((found free S.val (entryOf p)).getD default)
      rw [f, List.getElem?_eq_getElem (l1 ▸ c), g1]; exact rel_at h1 _ c
    · rw [g2, List.length_eraseIdx_of_lt c]; dsimp only at h3; omega
  · rintro it it' ⟨u, w⟩ e h
    simp only [list.Keeper.listed_loop1.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len v).val = (v.val.map entryOf).length by simp, List.take_length, List.length_map] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem drop_named_spec (x : keeper.Keeper) {free} (S : U16) (v : alloc.vec.Vec (Array U8 16#usize × U16))
    (h : List.Forall₂ (IsAttempt τ) x.free.val free) : list.Keeper.decline_loop ⟨0#usize, alloc.vec.Vec.len v⟩ x S v ⦃ r =>
      r = { x with free := r.free } ∧ List.Forall₂ (IsAttempt τ) r.free.val (lessNamed free S.val (v.val.map entryOf)) ⦄ := by
  unfold list.Keeper.decline_loop
  refine index_loop _ (fun k (r : keeper.Keeper) => r = { x with free := r.free } ∧
    List.Forall₂ (IsAttempt τ) r.free.val (lessNamed free S.val ((v.val.map entryOf).take k))) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro k it it' u hk e ⟨h0, h1⟩
    replace hk : k.val < v.val.length := by simpa using hk
    have lk : k.val < (v.val.map entryOf).length := by simpa using hk
    simp only [list.Keeper.decline_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (find_free_spec _ h1 p S) fun n hn => ?_
    have ep : (v.val.map entryOf)[k.val] = entryOf p := by simp [hp]
    rw [less_snoc _ _ _ _ lk, ep, ← erase_found, ← hn]
    split
    · rename_i c
      refine spec_bind (remove_eq u.free n (by simpa using c)) ?_
      rintro ⟨z, u'⟩ ⟨-, g2⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [h0], g2 ▸ rel_erase h1 _⟩
    · rename_i c
      have c : u.free.val.length ≤ n.val := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, h0, by rw [List.eraseIdx_of_length_le (h1.length_eq ▸ c)]; exact h1⟩
  · rintro it it' u e h
    simp only [list.Keeper.decline_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len v).val = (v.val.map entryOf).length by simp, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Lists
end Refine.Ogive
