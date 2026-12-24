import Gyre.Async.Proof.Digests.Alg
import Gyre.Async.Proof.Digests.CalcActs
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.Calc
open Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} (R : Rel m c') (s : Sid P A) (st : Step)
theorem position_bounds {s : Sid P A} {j : ℕ} (hj : j ∈ s.members) : 1 ≤ j ∧ j ≤ s.n := by
  simp only [Sid.members, Sid.positions, List.mem_filter, List.mem_range'_1] at hj
  omega
theorem counted_one {s : Sid P A} {D : Stmts P A} {d : ℕ × Header P A} (h : d ∈ Ctx.counted .none s 1 D) :
    d.1 ∈ s.members ∧ d.2.b = 1 := by
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 h
  obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 e
  have k := List.find?_some hH
  simp only [off, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨hi, k.1⟩
theorem lookup_mem {β : Type} {zs : List (ℕ × β)} {j : ℕ} {b : β} (h : zs.lookup j = some b) : (j, b) ∈ zs := by
  induction zs with
  | nil => simp at h
  | cons z zs ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; exact List.mem_cons.2 (.inl (by simp_all))
    · exact List.mem_cons_of_mem _ (ih h)
theorem dealtAt_mem {x : Proc P A} {s : Sid P A} {b : ℕ} {z : List (List A) × Header P A} (h : x.dealtAt s b = some z) :
    .dealt s z.1 z.2 ∈ x.mem := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp only [reduceCtorEq] at e
  split at e
  · rename_i hc; cases e; rw [hc.1] at hy; exact hy
  · cases e
theorem goodOn_mem {x : Proc P A} {s : Sid P A} {i : ℕ} {H : Header P A} {z : List A × List A} (h : x.goodOn s i H = some z) :
    .good s i H z.1 z.2 ∈ x.mem := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp only [reduceCtorEq] at e
  split at e
  · rename_i hc; cases e; rw [hc.1, hc.2.1, hc.2.2] at hy; exact hy
  · cases e
def keyList (x : Proc P A) (s : Sid P A) (pub : Pub P A) (j : ℕ) (y : ℕ × ℕ) : Option (List A) :=
  ((Ctx.counted .none s 1 pub.deal).lookup y.1).bind fun H =>
    if y.1 = j then ((x.dealtAt s 1).filter fun z => decide (z.2 = H)).map fun z => Ctx.keyOf z.1 y.2
    else ((x.goodOn s y.1 H).map (·.1)).or ((x.keyedOn s y.1 H).map fun k => [k])
theorem keyHere_list (x : Proc P A) (pub : Pub P A) (j : ℕ) (y : ℕ × ℕ) :
    Ctx.keyHere .none x s pub j y = (keyList x s pub j y).map (·.headD 0) := by
  simp only [Ctx.keyHere, keyList, off, Bool.false_eq_true, if_false]
  cases (Ctx.counted .none s 1 pub.deal).lookup y.1 with
  | none => rfl
  | some H =>
    simp only [Option.bind_some]
    split
    · simp only [Option.map_map, Function.comp_def]
    · cases x.goodOn s y.1 H <;> cases x.keyedOn s y.1 H <;> rfl
theorem key_single (b i l : ℕ) (k : A) : m.key s b i l [k] = [m.k0 s b i l k] := by
  unfold Mv.key Mv.k0; split <;> rfl
theorem keyList_key (X : Here m x) {y : ℕ × Share A} (hx : x.joinedAt s = some y) (pub : Pub P A) {i l : ℕ}
    (hl : 1 ≤ l) (hj : i = y.1 ∨ l = y.1) :
    keyList (m.proc x) s (m.pub pub) y.1 (i, l) = (keyList x s pub y.1 (i, l)).map (m.key s 1 i l) := by
  have hposn := X.position s y hx
  simp only [keyList, pub_deal, counted_key, lookup_move]
  cases hH : (Ctx.counted .none s 1 pub.deal).lookup i with
  | none => rfl
  | some H =>
    have hb : H.b = 1 := (counted_one (lookup_mem hH)).2
    simp only [Option.map_some, Option.bind_some]
    by_cases e : i = y.1
    · simp only [if_pos e, dealtAt_proc, hposn]
      cases x.dealtAt s 1 with
      | none => rfl
      | some z =>
        simp only [Option.map_some, Option.filter_some, (onHd_injective leaf_inj).eq_iff]
        split <;> simp only [Option.map_some, Option.map_none, Alg.keyOf_keys _ _ _ _ hl, e]
    · simp only [if_neg e, goodOn_proc, keyedOn_proc, hposn, hb, Option.map_map]
      have e' : l = y.1 := hj.resolve_left e
      subst e'
      cases x.goodOn s i H <;> cases x.keyedOn s i H <;> simp [key_single]
theorem keyList_ne (X : Here m x) {y : ℕ × Share A} (hx : x.joinedAt s = some y) (pub : Pub P A) {i l : ℕ}
    (hl : l ∈ s.members) {k : List A} (hk : keyList x s pub y.1 (i, l) = some k) : k ≠ [] := by
  simp only [keyList] at hk
  cases hH : (Ctx.counted .none s 1 pub.deal).lookup i with
  | none => simp [hH] at hk
  | some H =>
    simp only [hH, Option.bind_some] at hk
    have hb := position_bounds hl
    split at hk
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨hz, -⟩ := Option.filter_eq_some_iff.1 hz
      obtain ⟨-, hn, hk⟩ := X.dealt s z.1 z.2 (dealtAt_mem hz)
      have hlt : l - 1 < z.1.length := by omega
      have hm : Ctx.keyOf z.1 l ∈ z.1 := by
        simp only [Ctx.keyOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      intro e; have := hk _ hm; rw [e] at this; simp at this
    · rename_i hi
      cases hg : x.goodOn s i H with
      | none =>
        simp only [hg, Option.map_none, Option.none_or, Option.map_eq_some_iff] at hk
        obtain ⟨a, -, rfl⟩ := hk
        simp
      | some g =>
        simp only [hg, Option.map_some, Option.some_or, Option.some.injEq] at hk
        subst hk
        have := X.good s i H g.1 g.2 (goodOn_mem hg)
        rw [X.position s y hx] at this
        rcases this with h | h
        · exact absurd h.symm hi
        · intro e; rw [e] at h; simp at h
variable {s}
theorem pair_spec {ds : List ℕ} {k j : ℕ} (hk : k ∈ ds) (hd : ∀ i ∈ ds, i ∈ s.members) (hj : j ∈ s.members) {z : ℕ × ℕ}
    (hz : z ∈ padPairs .none s.f ds k j) : z.2 ∈ s.members ∧ (z.1 = j ∨ z.2 = j) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hl).1
  have hlt : (ds.idxOf k + g) % ds.length < ds.length := Nat.mod_lt _ (List.length_pos_of_mem hk)
  have hm := hd _ (List.getElem_mem hlt)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  generalize ds[(ds.idxOf k + g) % ds.length] = l at hm
  rcases le_total j l with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨hm, .inl rfl⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨hj, .inr rfl⟩
theorem dealers_mem (pub : Pub P A) : ∀ i ∈ Ctx.dealersOn .none s pub, i ∈ s.members := fun _ hi =>
  let ⟨_, hd, e⟩ := List.mem_map.1 hi; e ▸ (counted_one hd).1
variable (X : Here m x) {y : ℕ × Share A} (hx : x.joinedAt s = some y) (pub : Pub P A) {k : ℕ}
  (hk : k ∈ Ctx.dealersOn .none s pub)
include X hx hk
theorem hasKeys_key : Ctx.hasKeys .none (m.proc x) s (m.pub pub) y.1 k = Ctx.hasKeys .none x s pub y.1 k := by
  simp only [Ctx.hasKeys, dealersOn_key, keyHere_list, Option.isSome_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := pair_spec hk (dealers_mem pub) (X.committee s y hx).2.2 hz
  rw [keyList_key s X hx pub (position_bounds h1).1 h2, Option.isSome_map]
include R in
theorem partVals_key (h : Ctx.hasKeys .none x s pub y.1 k = true) (xs : List A) :
    c'.partVals .none s st (Ctx.dealersOn .none s pub) k y.1 xs
        (fun i l => (Ctx.keyHere .none (m.proc x) s (m.pub pub) y.1 (i, l)).getD 0) =
      m.c.partVals .none s st (Ctx.dealersOn .none s pub) k y.1 xs
        fun i l => (Ctx.keyHere .none x s pub y.1 (i, l)).getD 0 := by
  simp only [Ctx.partVals, I_eq R, off, Bool.false_eq_true, if_false]
  refine List.map_congr_left fun v _ => congrArg (_ + List.sum ·) (List.map_congr_left fun z hz => ?_)
  obtain ⟨h1, h2⟩ := pair_spec hk (dealers_mem pub) (X.committee s y hx).2.2 hz
  have h3 := List.all_eq_true.1 h z hz
  rw [keyHere_list, Option.isSome_map] at h3
  obtain ⟨ks, e⟩ := Option.isSome_iff_exists.1 h3
  simp only [Ctx.padAt, keyHere_list, keyList_key s X hx pub (position_bounds h1).1 h2]
  rw [show keyList x s pub y.1 (z.1, z.2) = some ks from e]
  simp only [Option.map_some, Option.getD_some, Alg.strm_key R (X.ok s y hx) 1 z.1 z.2 (keyList_ne s X hx pub h1 e)]
omit hx hk
include R in
theorem part_key (s : Sid P A) :
    c'.actPart .none (m.proc x) s st = (m.c.actPart .none x s st).map (m.res x.party) := by
  simp only [Ctx.actPart, live_proc x R, gate_key R, off, Bool.false_or, usedStep_proc, has_fell]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
    have hx : x.joinedAt s = some y := by
      unfold Ctx.live at hy
      split at hy
      · exact hy
      · cases hy
    cases m.c.gate .none x s st 1 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some, Option.map_some, map_when, res_facts, List.map_cons, List.map_append, stepVals_myPt R,
        modeOn_key R, dealersOn_key]
      generalize m.c.stepVals .none s pub st (m.c.myPt x s) = xs
      generalize hks : List.filter _ (kings (Ctx.dealersOn .none s pub) xs.length) = ks
      have hm : ∀ k ∈ ks, k ∈ Ctx.dealersOn .none s pub := fun k h =>
        List.mem_of_mem_take (List.mem_filter.1 (hks ▸ h)).1
      have e1 : ks.all (Ctx.hasKeys .none (m.proc x) s (m.pub pub) y.1) = ks.all (Ctx.hasKeys .none x s pub y.1) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall₂_congr fun k h => by rw [hasKeys_key X hx pub (hm k h)]
      rw [e1, List.filter_congr fun k h => hasKeys_key X hx pub (hm k h), List.map_map]
      refine if_congr .rfl (congrArg (fun l => some ({ facts := l } : Res P A)) ?_) rfl
      congr 2
      · congr 1
        split <;> rfl
      · refine List.map_congr_left fun k h => ?_
        obtain ⟨h1, h2⟩ := List.mem_filter.1 h
        rw [partVals_key R st X hx pub (hm k h1) h2, Function.comp]
        split <;> rfl
      · split <;> rfl
end Gyre.Async.Rename.Calc
