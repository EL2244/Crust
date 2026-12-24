import Refine.GlazeLasting.Statement.SetupShared
import Refine.GlazeLasting.Proof.Streams.Meaning
import Refine.GlazeLasting.Proof.Store.Returns
import Refine.MoulinUnaided.Proof.Bytes
import Mathlib.LinearAlgebra.Lagrange
/-! # The sums of lift and deal -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Shared
open Classical Finset Polynomial
open Common (Bytes)
open Glaze (F Flow)

section
variable {M : Type} [AddCommMonoid M] [Inhabited M]
theorem addAt_len (s : List M) (pos v) : (addAt s pos v).length = s.length := by
  unfold addAt; generalize pos.zip v = l
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, List.length_set]
theorem addAt_get (s : List M) (pos v) (nd : pos.Nodup) (lt : ∀ p ∈ pos, p < s.length) (e : v.length = pos.length) (x) :
    (addAt s pos v)[x]! = s[x]! + if x ∈ pos then v[pos.idxOf x]! else 0 := by
  induction pos generalizing s v with
  | nil => simp [addAt]
  | cons p pos ih =>
    obtain ⟨y, v, rfl⟩ := List.exists_cons_of_length_eq_add_one e
    obtain ⟨np, nd⟩ := List.nodup_cons.1 nd
    have lp := lt p (.head _)
    have := ih (s.set p (s[p]! + y)) v nd (fun q hq => by simpa using lt q (.tail _ hq)) (by simpa using e)
    unfold addAt at this ⊢
    rw [List.zip_cons_cons, List.foldl_cons, this]
    by_cases c : x = p
    · subst c; simp [np, lp]
    · simp [c, Ne.symm c, List.idxOf_cons_ne _ (Ne.symm c), List.getElem?_set_ne (Ne.symm c)]
end
variable {a : Ask}
theorem mem_dealt {d x} : x ∈ a.dealtBy d ↔ x < 143360 ∧ a.Near x d := by
  unfold Ask.dealtBy; generalize 143360 = n; simp
theorem nodup_dealt (d) : (a.dealtBy d).Nodup := by unfold Ask.dealtBy; generalize 143360 = n; exact List.nodup_range.filter _
attribute [local irreducible] Ask.dealtBy
/-- What a list by dealt value adds to value x. -/
def gain {M : Type} [Zero M] [Inhabited M] (a : Ask) (d : ℕ) (v : List M) (x : ℕ) : M := if a.Near x d then v[(a.dealtBy d).idxOf x]! else 0
theorem addAt_gain {M : Type} [AddCommMonoid M] [Inhabited M] {s : List M} (hs : s.length = 143360) {d v} (e : v.length = (a.dealtBy d).length) {x} (hx : x < 143360) :
    (addAt s (a.dealtBy d) v)[x]! = s[x]! + gain a d v x := by
  rw [addAt_get _ _ _ (nodup_dealt d) (fun p hp => hs ▸ (mem_dealt.1 hp).1) e, gain]; simp only [mem_dealt, hx, true_and]
theorem idx_lt {d x} (hx : x < 143360) (h : a.Near x d) : (a.dealtBy d).idxOf x < (a.dealtBy d).length := List.idxOf_lt_length_of_mem (mem_dealt.2 ⟨hx, h⟩)
theorem lenQ {f n x} (h : drawsQ f n = some x) : x.length = n := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Glaze.draws_length e

theorem lifted : Lifted := by
  intro _ a π key dg v y w J h
  have place (i) (hi : i < a.N) : (π i).place = i := (J i (by simpa using hi)).2.1
  have each (i) (hi : i < a.N) : (w i).length = (a.dealtBy i).length ∧ ∃ z, (π i).padP "glaze-lasting/lift-pad" [dg] (addAt (v i) (a.dealtBy i) ((w i).map Int.cast)) = some z ∧
      MoulinUnaided.Wire.readMod Moulin.P (y i) = z := by
    have := (h i hi).2
    rw [lift, place i hi] at this
    obtain ⟨z, e, e'⟩ := Option.map_eq_some_iff.1 this
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact ⟨by simp [← e2, Draws.chain], z, e2 ▸ e, e1 ▸ MoulinUnaided.Wire.read_pack MoulinUnaided.Wire.count_P z⟩
  refine ⟨fun i hi => (each i hi).1, fun x hx => ?_⟩
  have := (Streams.meaning.2.1 "glaze-lasting/lift-pad" [dg]).1 π _ 143360 (fun i => addAt (v i) (a.dealtBy i) ((w i).map Int.cast))
    (fun i => MoulinUnaided.Wire.readMod Moulin.P (y i)) J (fun i hi => by
      rw [List.length_range] at hi
      obtain ⟨-, z, e, e'⟩ := each i hi
      exact ⟨(addAt_len ..).trans (h i hi).1, e' ▸ e⟩) x
  have get (l : List F) : l.getD x 0 = l[x]! := by simp only [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
  simp only [get, List.length_range] at this
  rw [this, Ask.masks, sum_filter, Int.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have l := (each i (mem_range.1 hi)).1
  rw [addAt_gain (h i (mem_range.1 hi)).1 (by simpa using l) hx, gain]
  split
  · next c => have := idx_lt hx c; rw [getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, getElem!_pos (w i) _ (by omega)]
  · simp

/-! ## The dealer's polynomials -/
theorem near_count : ∀ N ≤ 32, ∀ d < N, ∀ T ≤ N, (((List.range N).erase d).filter fun j => decide ((j + N - d % N) % N < T)).length = T - 1 := by decide +kernel
theorem near_self (h : a.Fits) {d} (hd : d < a.N) : a.Near d d := by
  unfold Ask.Near; rw [Nat.mod_eq_of_lt hd, Nat.add_sub_cancel_left, Nat.mod_self]; have := h.1; omega
variable (a) (π : ℕ → Pairs) (dg : Bytes) (w : ℕ → List ℤ)
def after (d : ℕ) : List ℕ := (a.others d).filter (a.Near d)
def points (d : ℕ) : List ℕ := 0 :: (after a d).map (· + 1)
def drawn (l : String) (i d h : ℕ) : List ZQ := (drawsQ (between (π i) dg l d h) (a.dealtBy d).length).getD []
def known (d : ℕ) : List (List ZQ) := (w d).map (fun x : ℤ => -(x : ZQ)) :: (after a d).map (drawn a π dg "glaze-lasting/point" d d)
def row (d j : ℕ) : List ZQ := (List.range (w d).length).map fun m => ∑ k ∈ range a.T, ((known a π dg w d)[k]!)[m]! * weight (points a d) k (j + 1)
def poly (d m : ℕ) : ZQ[X] := Lagrange.interpolate (range a.T) (fun k : ℕ => (((points a d)[k]! : ℕ) : ZQ)) fun k => ((known a π dg w d)[k]!)[m]!
variable {a π dg w}
theorem points_length (h : a.Fits) {d} (hd : d < a.N) : (points a d).length = a.T := by
  have := near_count a.N h.2.2.2 d hd a.T h.2.1
  have e : (after a d).length = a.T - 1 := by rw [← this, after, Ask.others]; congr 2; ext j; exact decide_eq_decide.2 Iff.rfl
  have := h.1
  simp [points, e]; omega
theorem points_inj (h : a.Fits) {d} (hd : d < a.N) : Set.InjOn (fun k : ℕ => (((points a d)[k]! : ℕ) : ZQ)) (↑(range a.T) : Set ℕ) := by
  have nd : (points a d).Nodup := List.nodup_cons.2 ⟨by simp, ((List.nodup_range.erase d).filter _).map (add_left_injective 1)⟩
  have small (k) (hk : k < (points a d).length) : (points a d)[k] < Q := by
    have := List.getElem_mem hk
    generalize (points a d)[k] = p at this
    have := h.2.2.2
    rcases List.mem_cons.1 ‹p ∈ _› with rfl | m
    · norm_num [Q]
    · obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
      have := List.mem_range.1 (List.mem_of_mem_erase (List.mem_of_mem_filter mj))
      exact lt_of_le_of_lt (show j + 1 ≤ 32 by omega) (by norm_num [Q])
  intro i hi j hj e
  rw [coe_range, Set.mem_Iio, ← points_length h hd] at hi hj
  dsimp only at e
  rw [getElem!_pos (points a d) i hi, getElem!_pos (points a d) j hj] at e
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (small i hi), ZMod.val_cast_of_lt (small j hj)] at this
  exact (nd.getElem_inj_iff).1 this
theorem poly_row (h : a.Fits) {d} (hd : d < a.N) (j) {m} (hm : m < (w d).length) : (row a π dg w d j)[m]! = (poly a π dg w d m).eval ((j + 1 : ℕ) : ZQ) := by
  rw [row, getElem!_pos _ m (by simpa using hm), List.getElem_map, List.getElem_range, poly, Lagrange.interpolate_apply, eval_finset_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, weight, points_length h hd, Lagrange.basis, eval_prod, div_eq_mul_inv, ← prod_inv_distrib, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun l _ => by simp [Lagrange.basisDivisor, mul_comm]
theorem poly_zero (h : a.Fits) {d} (hd : d < a.N) {m} (hm : m < (w d).length) : (poly a π dg w d m).eval 0 = -((w d)[m]! : ℤ) := by
  have := Lagrange.eval_interpolate_at_node (fun k => ((known a π dg w d)[k]!)[m]!) (points_inj h hd) (i := 0) (mem_range.2 (by have := h.1; omega))
  rw [show (((points a d)[0]! : ℕ) : ZQ) = 0 by simp [points]] at this
  rw [poly, this]; simp [known, hm]
theorem poly_point (h : a.Fits) {d j} (hd : d < a.N) (hj : j < a.N) (ne : j ≠ d) (near : a.Near d j) (m) :
    (poly a π dg w d m).eval ((j + 1 : ℕ) : ZQ) = (drawn a π dg "glaze-lasting/point" d d j)[m]! := by
  have mem : j ∈ after a d := by simp [after, Ask.others, List.nodup_range.mem_erase_iff, *]
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem mem
  have := Lagrange.eval_interpolate_at_node (fun k => ((known a π dg w d)[k]!)[m]!) (points_inj h hd) (i := k + 1)
    (mem_range.2 (by rw [← points_length h hd]; simpa [points] using hk))
  rw [show (points a d)[k + 1]! = j + 1 by simp [points, hk, e]] at this
  rw [poly, this]; simp [known, hk, e]
theorem poly_degree (h : a.Fits) {d} (hd : d < a.N) (m) : (poly a π dg w d m).degree < a.T := by
  have := Lagrange.degree_interpolate_lt (fun k => ((known a π dg w d)[k]!)[m]!) (points_inj h hd)
  rwa [card_range] at this
theorem mapM_getD {α β} {f : α → Option β} (z : β) : ∀ {l : List α} {r}, l.mapM f = some r → r = l.map fun j => (f j).getD z
  | [], _, h => by cases h; rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, e', h⟩ := Option.bind_eq_some_iff.1 h
    cases h; rw [List.map_cons, e, ← mapM_getD z e']; rfl
theorem filter_at (p : ℕ → Bool) {j N} (hj : j < N) (h : p j) : ((List.range N).filter p)[((List.range j).filter p).length]? = some j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [Nat.add_assoc, List.range_add, List.filter_append, List.getElem?_append_right le_rfl, Nat.sub_self, Nat.add_comm k, List.range_add]
  simp [h]

/-! ## One party's deal -/
variable (a π dg w)
def added (i j : ℕ) : List ZQ := if j = i then row a π dg w i i else if a.Near j i then drawn a π dg "glaze-lasting/point" i j i
  else (drawn a π dg "glaze-lasting/deal-cover" i j i).map (-·)
def covered (i j : ℕ) : List ZQ := List.zipWith (· + ·) (row a π dg w i j) (drawn a π dg "glaze-lasting/deal-cover" i i j)
def sent (i j : ℕ) : Bytes := if ¬ a.Near i j then packZ (covered a π dg w i j) else []
variable {a π dg w}
theorem dealt_by (h : a.Fits) {i} (hi : i < a.N) (pl : (π i).place = i) {o : List F} (ho : o.length = 143360) (lw : (w i).length = (a.dealtBy i).length) {out share}
    (e : deal a (π i) dg o (w i) = some (out, share)) : out = (List.range a.N).flatMap (sent a π dg w i) ∧ share.length = 143360 ∧
      (∀ j < a.N, (added a π dg w i j).length = (a.dealtBy j).length ∧ (¬ a.Near i j → (covered a π dg w i j).length = (a.dealtBy i).length)) ∧
      ∀ x < 143360, share[x]! = (o[x]!.valMinAbs : ℤ) + ∑ j ∈ range a.N, gain a j (added a π dg w i j) x := by
  unfold deal at e
  rw [pl] at e
  obtain ⟨values, ev, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have vs : values = ((List.range a.N).filter fun j => j = i ∨ ¬ a.Near i j).map (row a π dg w i) := by
    unfold spread at ev
    rw [pl] at ev
    obtain ⟨dr, ed, ev⟩ := Option.bind_eq_some_iff.1 ev
    rw [← Option.some.inj ev, mapM_getD [] ed, lw]
    refine List.map_congr_left fun j _ => ?_
    rw [row, lw]; rfl
  have lr (j) : (row a π dg w i j).length = (a.dealtBy i).length := by simp [row, lw]
  generalize hf : (fun (x : List (Fin 256) × List ZQ × ℕ) (j : ℕ) => _ : _ → _ → Option (List (Fin 256) × List ZQ × ℕ)) = f at ez
  replace hf := hf.symm
  have all (n) (hn : n ≤ a.N) (z) (ez : (List.range n).foldlM f ([], o.map fun x => (x.valMinAbs : ZQ), 0) = some z) :
      z.1 = (List.range n).flatMap (sent a π dg w i) ∧ z.2.1.length = 143360 ∧ z.2.2 = ((List.range n).filter fun j => j = i ∨ ¬ a.Near i j).length ∧
      (∀ j < n, (added a π dg w i j).length = (a.dealtBy j).length ∧ (¬ a.Near i j → (covered a π dg w i j).length = (a.dealtBy i).length)) ∧
      ∀ x < 143360, z.2.1[x]! = (o[x]!.valMinAbs : ℤ) + ∑ j ∈ range n, gain a j (added a π dg w i j) x := ?_
  · have := all a.N le_rfl z ez; exact ⟨this.1, this.2.1, this.2.2.2⟩
  clear e
  induction n generalizing z with
  | zero =>
    cases ez
    exact ⟨rfl, by simpa using ho, rfl, nofun, fun x hx => by simp [ho, hx]⟩
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at ez
    obtain ⟨⟨y, s, r⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega) _ e1
    dsimp only at h1 h2 h3 h5
    have vr (c : n = i ∨ ¬ a.Near i n) : values[r]! = row a π dg w i n := by
      rw [vs, h3, List.getElem!_eq_getElem?_getD, List.getElem?_map, filter_at _ (show n < a.N by omega) (by simpa using c)]; rfl
    have key : (added a π dg w i n).length = (a.dealtBy n).length ∧ (¬ a.Near i n → (covered a π dg w i n).length = (a.dealtBy i).length) ∧
        z = (y ++ sent a π dg w i n, addAt s (a.dealtBy n) (added a π dg w i n), if n = i ∨ ¬ a.Near i n then r + 1 else r) := by
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, hf, lw] at e2
      unfold added sent covered drawn
      by_cases c : n = i
      · subst c
        have := near_self h hi
        simp only [if_true, ne_eq, not_true, false_and, if_false, true_or, this, vr (.inl rfl), Option.bind_eq_bind, Option.bind_some] at e2 ⊢
        exact ⟨lr _, nofun, (Option.some.inj e2).symm⟩
      · have second {u} (e : (if n ≠ i ∧ ¬ a.Near i n then (do
              let t ← (drawsQ (between (π i) dg "glaze-lasting/deal-cover" i n) (a.dealtBy i).length).map fun c => packZ (List.zipWith (· + ·) values[r]! c)
              pure (y ++ t, addAt s (a.dealtBy n) u, if n = i ∨ ¬ a.Near i n then r + 1 else r))
            else (do let t ← some []; pure (y ++ t, addAt s (a.dealtBy n) u, if n = i ∨ ¬ a.Near i n then r + 1 else r))) = some z) :
            (¬ a.Near i n → (covered a π dg w i n).length = (a.dealtBy i).length) ∧
              z = (y ++ sent a π dg w i n, addAt s (a.dealtBy n) u, if n = i ∨ ¬ a.Near i n then r + 1 else r) := by
          unfold sent covered drawn
          by_cases g : a.Near i n
          · rw [if_neg (by simp [g])] at e; rw [if_neg (by simp [g])]; exact ⟨fun x => absurd g x, (Option.some.inj e).symm⟩
          · rw [if_pos ⟨c, g⟩, vr (.inr g)] at e
            obtain ⟨t, e1, e⟩ := Option.bind_eq_some_iff.1 e
            obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.1 e1
            rw [if_pos g, eq]
            exact ⟨fun _ => by simp [lr, lenQ eq], (Option.some.inj e).symm⟩
        rw [if_neg c] at e2; rw [if_neg c]
        by_cases g : a.Near n i
        · rw [if_pos g] at e2; rw [if_pos g]
          obtain ⟨u, eu, e2⟩ := Option.bind_eq_some_iff.1 e2
          rw [eu]; exact ⟨lenQ eu, second e2⟩
        · rw [if_neg g] at e2; rw [if_neg g]
          obtain ⟨u, eu, e2⟩ := Option.bind_eq_some_iff.1 e2
          obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.1 eu
          rw [eq]; exact ⟨by simp [lenQ eq], second e2⟩
    obtain ⟨k1, k2, rfl⟩ := key
    refine ⟨by rw [List.range_succ, List.flatMap_append, h1]; simp, (addAt_len ..).trans h2, ?_, fun j hj => ?_, fun x hx => ?_⟩
    · rw [List.range_succ, List.filter_append, List.length_append, ← h3]; by_cases c : n = i ∨ ¬ a.Near i n <;> simp only [c, if_true, if_false] <;> simp [List.filter_cons, c]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl; exacts [h4 j c, ⟨k1, k2⟩]
    · rw [addAt_gain h2 k1 hx, h5 x hx, sum_range_succ, add_assoc]

/-! ## All parties -/
theorem part_sent {d h : ℕ} (hh : h < a.N) (far : ¬ a.Near d h) (len : ∀ j < a.N, ¬ a.Near d j → (covered a π dg w d j).length = (a.dealtBy d).length) :
    a.part d h ((List.range a.N).flatMap (sent a π dg w d)) = packZ (covered a π dg w d h) := by
  have before (n) (hn : n ≤ a.N) : ((List.range n).flatMap (sent a π dg w d)).length =
      (132 * (a.dealtBy d).length + 7) / 8 * ((List.range n).filter (¬ a.Near d ·)).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, List.length_append, ih (by omega), Nat.mul_add]
      by_cases c : a.Near d n
      · simp [sent, c]
      · have := len n (by omega) c
        simp only [sent, c, List.flatMap_singleton, not_false_iff, if_true, packZ_length, this, List.filter_cons, decide_true, List.filter_nil, List.length_singleton, Nat.mul_one]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_lt hh
  rw [Ask.part, e, Nat.add_assoc, List.range_add, List.flatMap_append, List.drop_left' (before h hh.le), Nat.add_comm k, List.range_add, List.map_append,
    List.flatMap_append, List.take_left' (by simp [sent, far, len h hh far])]
  simp [sent, far]
theorem cover_cancels {r c : List ZQ} {i : ℕ} (hr : i < r.length) (hc : i < c.length) :
    (c.map (-·))[i]! + (List.zipWith (· + ·) r c)[i]! = r[i]! := by
  rw [getElem!_pos (List.map _ _) _ (by simpa), getElem!_pos (List.zipWith _ _ _) _ (by simp [hr, hc]), getElem!_pos r _ hr]
  simp
theorem dealt_all : Dealt := by
  intro a π dg o w out share fits J ho h
  have place (i) (hi : i < a.N) : (π i).place = i := (J i (by simpa using hi)).2.1
  have each (i) (hi : i < a.N) := dealt_by fits hi (place i hi) ho (h i hi).1 (h i hi).2
  have both (l) {d j} (hd : d < a.N) (hj : j < a.N) (ne : j ≠ d) : drawn a π dg l j d j = drawn a π dg l d d j := by
    simp only [drawn, between, place d hd, place j hj, if_true, if_neg ne.symm, Pairs.stream, (J d (by simpa using hd)).2.2 j (by simpa using hj) ne]
  have sums (j) (hj : j < a.N) : (a.summedFor out j).length = a.sums ∧ ∀ x < 143360, (if x < a.sums then (a.summedFor out j)[x]! else 0) =
      ∑ d ∈ range a.N, if a.Near d j then 0 else gain a d (covered a π dg w d j) x := by
    by_cases full : a.T < a.N
    · have all (z : List ZQ) (lz : z.length = 143360) (z0 : ∀ x < 143360, z[x]! = 0) (n) (hn : n ≤ a.N) :
          let v := ((List.range n).filter (¬ a.Near · j)).foldl (fun v d => addAt v (a.dealtBy d)
            ((unpackZ (a.dealtBy d).length (a.part d j (out d))).getD [])) z
          v.length = 143360 ∧ ∀ x < 143360, v[x]! = ∑ d ∈ range n, if a.Near d j then 0 else gain a d (covered a π dg w d j) x := by
        induction n with
        | zero => exact ⟨lz, z0⟩
        | succ n ih =>
          obtain ⟨i1, i2⟩ := ih (by omega)
          rw [List.range_succ, List.filter_append, List.foldl_append]
          by_cases c : a.Near n j
          · simp only [List.filter_cons, c, not_true, decide_false, List.filter_nil, List.foldl_nil, sum_range_succ, if_true, add_zero, Bool.false_eq_true, if_false]
            exact ⟨i1, i2⟩
          · have l := (each n (by omega)).2.2.1
            rw [List.filter_cons_of_pos (by simpa using c), List.filter_nil, List.foldl_cons, List.foldl_nil]
            simp only [c, sum_range_succ, if_false]
            rw [(each n (by omega)).1, part_sent hj c fun k hk => (l k hk).2, Store.unpack_pack ((l j hj).2 c), Option.getD_some]
            exact ⟨(addAt_len ..).trans i1, fun x hx => by rw [addAt_gain i1 ((l j hj).2 c) hx, i2 x hx]⟩
      have zero (m x : ℕ) (hx : x < m) : (List.replicate m (0 : ZQ))[x]! = 0 := by simp [hx]
      replace all := all _ List.length_replicate (zero _) a.N le_rfl
      rw [Ask.summedFor, Ask.sums, if_pos full]
      exact ⟨all.1, fun x hx => by rw [if_pos hx]; exact all.2 x hx⟩
    · have near (d) : a.Near d j := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      simp [Ask.summedFor, Ask.sums, full, near]
  refine ⟨fun j => addAt (share j) (List.range a.sums) (a.summedFor out j), fun j hj => ?_, fun x hx => ?_⟩
  · rw [dealt, Store.unpack_pack (sums j hj).1, ← (sums j hj).1]; rfl
  refine ⟨C ((o[x]!.valMinAbs : ℤ) : ZQ) + ∑ d ∈ range a.N with a.Near x d, poly a π dg w d ((a.dealtBy d).idxOf x), ?_, ?_, fun j hj => ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by have := fits.1; exact_mod_cast (by omega : 0 < a.T))) ((degree_sum_le _ _).trans_lt ?_))
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun d hd => poly_degree fits (mem_range.1 (mem_filter.1 hd).1) _
  · rw [eval_add, eval_C, eval_finset_sum, Ask.masks, Int.cast_sub, Int.cast_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, c⟩ := mem_filter.1 hd
    exact poly_zero fits (mem_range.1 hd) (by rw [(h d (mem_range.1 hd)).1]; exact idx_lt hx c)
  · have le : a.sums ≤ 143360 := by unfold Ask.sums; split <;> omega
    rw [addAt_get _ _ _ List.nodup_range (fun p hp => by rw [(each j hj).2.1]; exact (List.mem_range.1 hp).trans_le le) (by rw [(sums j hj).1, List.length_range]),
      (each j hj).2.2.2 x hx, eval_add, eval_C, eval_finset_sum, sum_filter, add_assoc]
    have : (if x ∈ List.range a.sums then (a.summedFor out j)[(List.range a.sums).idxOf x]! else 0) = if x < a.sums then (a.summedFor out j)[x]! else 0 := by
      by_cases c : x < a.sums
      · have := List.nodup_range.idxOf_getElem x (show x < (List.range a.sums).length by simpa using c)
        rw [List.getElem_range] at this
        rw [if_pos (List.mem_range.2 c), if_pos c, this]
      · rw [if_neg (mt List.mem_range.1 c), if_neg c]
    rw [this, (sums j hj).2 x hx, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    have hd := mem_range.1 hd
    unfold gain
    by_cases c : a.Near x d
    · have m := idx_lt hx c
      have mw : (a.dealtBy d).idxOf x < (w d).length := by rw [(h d hd).1]; exact m
      have la := ((each j hj).2.2.1 d hd).1
      simp only [c, if_true]
      unfold added at la ⊢
      by_cases e : d = j
      · subst e; rw [if_pos rfl, if_pos (near_self fits hd), add_zero, poly_row fits hd d mw]
      · rw [if_neg e] at la ⊢
        by_cases g : a.Near d j
        · rw [if_pos g, if_pos g, add_zero, both _ hd hj (Ne.symm e), poly_point fits hd hj (Ne.symm e) g]
        · have lc := ((each d hd).2.2.1 j hj).2 g
          rw [if_neg g, both _ hd hj (Ne.symm e)] at la ⊢
          rw [if_neg g, ← poly_row fits hd j mw, covered] at *
          rw [List.length_map] at la
          have lr : (row a π dg w d j).length = (a.dealtBy d).length := by simp [row, (h d hd).1]
          exact cover_cancels (lr ▸ m) (la ▸ m)
    · simp [c]
end Refine.GlazeLasting.Setup.Shared
