import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Pack.Forms
import Refine.MoulinCore.Proof.Secret
import Refine.MoulinCore.Proof.Stream.Kept
import Rust.MoulinMajority.Funs.Relations
open Moulin
/-! # The relations that a party writes, as the model's claims

A relation is a sum of products of shared values plus a shared value, less a mask. A party writes the relations of a round
one product at a time, sends their points less the masks in one sum, and keeps each mask plus the opened value. It keeps
the factors of all relations for the check at the end. -/
noncomputable section
namespace Refine.Moulin.Eng
open Classical Finset MoulinMajority Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Refine.Moulin (FpOk fpOf)

/-- The words l hold the values v mod P, each as its least residue. -/
def PsAre (l : List U64) (v : List Fp) : Prop := (∀ x ∈ l, FpOk x) ∧ l.map fpOf = v
theorem PsAre.length {l : List U64} {v : List Fp} (h : PsAre l v) : l.length = v.length := by
  rw [← h.2, List.length_map]
theorem PsAre.nil : PsAre [] [] := ⟨by simp, rfl⟩
theorem PsAre.append {l l' : List U64} {v v' : List Fp} (h : PsAre l v) (h' : PsAre l' v') : PsAre (l ++ l') (v ++ v') :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) (h'.1 x), by rw [List.map_append, h.2, h'.2]⟩
theorem PsAre.push {l : List U64} {v : List Fp} (h : PsAre l v) {x : U64} {u : Fp} (hx : FpOk x) (e : fpOf x = u) :
    PsAre (l ++ [x]) (v ++ [u]) := h.append ⟨by simpa using hx, by simp [e]⟩

theorem PsAre.get {l : List U64} {v : List Fp} (h : PsAre l v) (i : ℕ) (hi : i < l.length) :
    FpOk l[i] ∧ fpOf l[i] = v[i]'(h.length ▸ hi) :=
  ⟨h.1 _ (List.getElem_mem hi), by have := congrArg (·[i]?) h.2; simpa [List.getElem?_eq_getElem hi, h.length ▸ hi] using this⟩
theorem PsAre.set {l : List U64} {v : List Fp} (h : PsAre l v) (i : ℕ) {x : U64} {u : Fp} (hx : FpOk x) (e : fpOf x = u) :
    PsAre (l.set i x) (v.set i u) :=
  ⟨fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h.1 y) (· ▸ hx), by rw [List.map_set, h.2, e]⟩
theorem PsAre.of_get {l : List U64} {v : List Fp} (hl : l.length = v.length)
    (h : ∀ i (hi : i < l.length), FpOk l[i] ∧ fpOf l[i] = v[i]'(hl ▸ hi)) : PsAre l v :=
  ⟨fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h i hi).1,
   List.ext_getElem (by simp [hl]) fun i h1 h2 => by simpa using (h i (by simpa using h1)).2⟩

theorem set_mapped {R0 : List Fp} {W : ℕ} (g : ℕ → Fp) (j : ℕ) (hj : j < W) (u : Fp) :
    (R0 ++ (List.range W).map g).set (R0.length + j) u = R0 ++ (List.range W).map (Function.update g j u) := by
  apply List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    Function.update_apply]
  by_cases hi : i < R0.length
  · simp [hi]; omega
  · simp only [hi, _root_.dite_false]; split_ifs <;> first | omega | rfl
theorem set_mapped' {W : ℕ} (g : ℕ → Fp) (j : ℕ) (hj : j < W) (u : Fp) :
    ((List.range W).map g).set j u = (List.range W).map (Function.update g j u) := by
  simpa using set_mapped (R0 := []) g j hj u

theorem zipWith_map_eq {α β γ δ : Type} (f : α → β → γ) (g : γ → δ) (g' : α → δ) (hg : ∀ a b, g (f a b) = g' a) :
    ∀ (l : List α) (l' : List β), l.length = l'.length → (List.zipWith f l l').map g = l.map g'
  | [], [], _ => rfl
  | a :: l, b :: l', e => by simp [hg, zipWith_map_eq f g g' hg l l' (by simpa using e)]
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e

/-- A claim that waits to open: its products, its linear part and its mask, as affine functions of the dealt values. -/
structure Pending where (pairs : List (Affine × Affine)) (v mask : Affine)
/-- The claim as the check reads it once its value y has opened. -/
def Pending.shown (c : Pending) (y : Fp) : OpenedRelation := ((c.pairs, c.v - c.mask), y)
/-- The products of the claims seen and of those that wait, in order. -/
def pairsOf (seen : List OpenedRelation) (wait : List Pending) : List (Affine × Affine) := seen.flatMap (·.1.1) ++ wait.flatMap (·.pairs)

/-- The relations r hold the claims seen, with their opened values, and those that wait, on the party's points pts. The claims
in wait are written and not yet opened, and cur holds the products of the relation that is being written. sent says that
the points of those that wait have left. -/
structure Writing (r : relations.Relations) (pts : Bool → ℕ → Fp) (seen : List OpenedRelation) (wait : List Pending)
    (cur : List (Affine × Affine)) (sent : Bool) : Prop where
  x : PsAre r.x.val ((pairsOf seen wait ++ cur).map (·.1 pts))
  y : PsAre r.y.val ((pairsOf seen wait ++ cur).map (·.2 pts))
  products : r.products.val.map (·.val) = seen.map (·.1.1.length) ++ wait.map (·.pairs.length)
  rest : PsAre r.rest.val (seen.map (fun s => s.2 - s.1.2 pts) ++ wait.map fun c => c.v pts - c.mask pts)
  waiting : PsAre r.waiting.val (if sent then [] else wait.map fun c => onPoints (· pts) (c.pairs, c.v) - c.mask pts)
  masks : PsAre r.masks.val (wait.map (·.mask pts))
  sum : ∃ s : U128, r.sum.val = [s] ∧ s.val < 2 ^ 88 * (cur.length + 1) ∧ (s.val : Fp) = (cur.map fun p => p.1 pts * p.2 pts).sum
  count : r.count.val = cur.length
  short : cur.length < 256
  room : (pairsOf seen wait ++ cur).length + seen.length + wait.length < 2 ^ 32
/-- Between relations. -/
abbrev RelationsIs (r : relations.Relations) (pts : Bool → ℕ → Fp) (seen : List OpenedRelation) (wait : List Pending) (sent : Bool) : Prop :=
  Writing r pts seen wait [] sent

theorem push_secret {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e

/-- Taking a secret list leaves an empty one. -/
theorem take_secret {T : Type} (W : secret.Wipe (alloc.vec.Vec T)) (x : secret.Secret (alloc.vec.Vec T)) :
    core.mem.take (secret.Secret.Insts.CoreDefaultDefault (alloc.vec.Vec.Insts.CoreDefaultDefault T) W) x =
      ok (x, (alloc.vec.Vec.new T : alloc.vec.Vec T)) := by
  simp [core.mem.take, secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]

/-- The next product of the relation that is being written. -/
theorem product_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen wait cur} (h : Writing r pts seen wait cur false)
    {x y : U64} {p q : Affine} (hx : FpOk x ∧ fpOf x = p pts) (hy : FpOk y ∧ fpOf y = q pts) (hc : cur.length < 255)
    (hroom : (pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32) :
    relations.Relations.product r x y ⦃ r' => Writing r' pts seen wait (cur ++ [(p, q)]) false ⦄ := by
  obtain ⟨s, es, hs, vs⟩ := h.sum
  have lx := h.x.length; have ly := h.y.length
  simp only [List.length_map, List.length_append] at lx ly
  unfold relations.Relations.product
  refine spec_bind (push_secret _ r.x x (by scalar_tac)) fun a ea => ?_
  refine spec_bind (push_secret _ r.y y (by scalar_tac)) fun b eb => ?_
  simp only [secret_deref, secret_deref_mut, bind_tc_ok]
  have hi : Array.index_usize r.sum 0#usize = ok s := by
    simp [Array.index_usize, es]
  rw [hi, bind_tc_ok]
  step as ⟨c, ec⟩
  have hc : c.val < 2 ^ 88 := by
    rw [ec]; have := hx.1; have := hy.1; unfold FpOk at *; have : P < 2 ^ 44 := by decide
    calc x.val * y.val < 2 ^ 44 * 2 ^ 44 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ 88 := by norm_num
  have hw : (core.num.U128.wrapping_add s c).val = s.val + c.val := by
    rw [core.num.U128.wrapping_add_val_eq]; apply Nat.mod_eq_of_lt
    have : s.val < 2 ^ 88 * 256 := lt_of_lt_of_le hs (Nat.mul_le_mul_left _ (by omega))
    have : s.val + c.val < 2 ^ 128 := by omega
    scalar_tac
  step as ⟨w, ew⟩
  step as ⟨u, eu⟩
  step as ⟨n, en⟩
  · have := h.count; scalar_tac
  refine ⟨?_, ?_, h.products, h.rest, h.waiting, h.masks, ⟨core.num.U128.wrapping_add s c, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have e : (show alloc.vec.Vec field.Fp from a).val = r.x.val ++ [x] := ea
    rw [show (pairsOf seen wait ++ (cur ++ [(p, q)])) = (pairsOf seen wait ++ cur) ++ [(p, q)] by simp, List.map_append]
    show PsAre (show alloc.vec.Vec field.Fp from a).val _
    rw [e]; exact h.x.push hx.1 hx.2
  · have e : (show alloc.vec.Vec field.Fp from b).val = r.y.val ++ [y] := eb
    rw [show (pairsOf seen wait ++ (cur ++ [(p, q)])) = (pairsOf seen wait ++ cur) ++ [(p, q)] by simp, List.map_append]
    show PsAre (show alloc.vec.Vec field.Fp from b).val _
    rw [e]; exact h.y.push hy.1 hy.2
  · simp [eu, es, ew]
  · rw [hw]; simp only [List.length_append, List.length_singleton]; nlinarith
  · rw [hw]; push_cast; rw [vs, ec]; push_cast
    have e1 : ((x.val : ℕ) : Fp) = p pts := hx.2
    have e2 : ((y.val : ℕ) : Fp) = q pts := hy.2
    rw [e1, e2]; simp [List.map_append, List.sum_append]
  · simp [en, h.count]
  · simp only [List.length_append, List.length_singleton]; omega
  · simp at hroom ⊢; omega
/-- The end of a relation: its products plus v, less the mask. A value that opens as it is has the mask 0. -/
theorem close_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen wait cur} (h : Writing r pts seen wait cur false)
    {v m : U64} {vh mh : Affine} (hv : FpOk v ∧ fpOf v = vh pts) (hm : FpOk m ∧ fpOf m = mh pts)
    (hroom : (pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32) :
    relations.Relations.close r v m ⦃ r' => RelationsIs r' pts seen (wait ++ [⟨cur, vh, mh⟩]) false ⦄ := by
  obtain ⟨s, es, hs, vs⟩ := h.sum
  have lw := h.waiting.length; have lr := h.rest.length; have lm := h.masks.length
  have lp : r.products.val.length = seen.length + wait.length := by
    have := congrArg List.length h.products; simpa using this
  simp only [List.length_map, List.length_append] at lw lr lm
  have hc := h.short
  unfold relations.Relations.close
  simp only [secret_deref, secret_deref_mut, bind_tc_ok]
  have hi : Array.index_usize r.sum 0#usize = ok s := by simp [Array.index_usize, es]
  rw [hi, bind_tc_ok]
  have hs' : s.val < 2 ^ 120 := by
    have : s.val < 2 ^ 88 * 256 := lt_of_lt_of_le hs (Nat.mul_le_mul_left _ (by omega))
    omega
  step with fp_reduce_sum_spec as ⟨f, hf1, hf2⟩
  step with fp_add_spec as ⟨f1, hf3, hf4⟩
  step with fp_sub_spec as ⟨f2, hf5, hf6⟩
  refine spec_bind (push_secret _ r.waiting f2 (by scalar_tac)) fun sw ew => ?_
  step with fp_sub_spec as ⟨f3, hf7, hf8⟩
  refine spec_bind (push_secret _ r.rest f3 (by scalar_tac)) fun sr er => ?_
  refine spec_bind (push_secret _ r.masks m (by scalar_tac)) fun sm em => ?_
  step as ⟨v1, ev1⟩
  step as ⟨u, eu⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0#u128, ?_, by simp, by simp⟩, by simp, by simp, ?_⟩
  · simpa [pairsOf] using h.x
  · simpa [pairsOf] using h.y
  · simp [ev1, h.products, h.count]
  · show PsAre (show alloc.vec.Vec field.Fp from sr).val _
    rw [show (show alloc.vec.Vec field.Fp from sr).val = r.rest.val ++ [f3] from er, List.map_append]
    simpa [List.append_assoc] using h.rest.push hf7 (u := vh pts - mh pts) (by rw [hf8, hv.2, hm.2])
  · show PsAre (show alloc.vec.Vec field.Fp from sw).val _
    rw [show (show alloc.vec.Vec field.Fp from sw).val = r.waiting.val ++ [f2] from ew, if_neg (by simp), List.map_append]
    have hw := h.waiting; rw [if_neg (by simp)] at hw
    refine hw.push hf5 ?_
    rw [hf6, hf4, hf2, vs, hv.2, hm.2]; simp [onPoints]
  · show PsAre (show alloc.vec.Vec field.Fp from sm).val _
    rw [show (show alloc.vec.Vec field.Fp from sm).val = r.masks.val ++ [m] from em, List.map_append]
    simpa [List.append_assoc] using h.masks.push hm.1 hm.2
  · simp [eu, es]
  · simp [pairsOf] at hroom ⊢; omega
/-- The points of the relations that wait, which leave in the round's sum. -/
theorem waiting_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen wait} (h : RelationsIs r pts seen wait false) :
    relations.Relations.impl.waiting r ⦃ z => PsAre z.1.val (wait.map fun c => onPoints (· pts) (c.pairs, c.v) - c.mask pts) ∧
      RelationsIs z.2 pts seen wait true ⦄ := by
  unfold relations.Relations.impl.waiting
  rw [take_secret, bind_tc_ok]
  have hw := h.waiting; rw [if_neg (by simp)] at hw
  refine ⟨hw, h.x, h.y, h.products, h.rest, ?_, h.masks, h.sum, h.count, h.short, h.room⟩
  simp [PsAre]
/-- The opened values ys of the relations that wait: each mask plus its value, and the claims join those seen. -/
theorem land_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen wait} (h : RelationsIs r pts seen wait true)
    (back : Slice U64) (ys : List Fp) (hb : PsAre back.val ys) (hl : ys.length = wait.length) :
    relations.Relations.land r back ⦃ z => PsAre z.1.val (List.zipWith (fun c y => c.mask pts + y) wait ys) ∧
      RelationsIs z.2 pts (seen ++ List.zipWith Pending.shown wait ys) [] false ⦄ := by
  have lr := h.rest.length; have lm := h.masks.length; have lb := hb.length
  simp only [List.length_map, List.length_append] at lr lm
  unfold relations.Relations.land
  rw [take_secret, bind_tc_ok]
  simp only [secret_deref, bind_tc_ok]
  set W := wait.length
  have hfirst : (r.rest.val.length - back.val.length) = seen.length := by omega
  step as ⟨first, ef⟩
  unfold relations.Relations.land_loop
  let R0 := seen.map (fun s => s.2 - s.1.2 pts)
  let old (j : ℕ) : Fp := (wait.getD j ⟨[], 0, 0⟩).v pts - (wait.getD j ⟨[], 0, 0⟩).mask pts
  let msk (j : ℕ) : Fp := (wait.getD j ⟨[], 0, 0⟩).mask pts
  let yy (j : ℕ) : Fp := ys.getD j 0
  let J (k : ℕ) (st : secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64)) : Prop :=
    k ≤ W ∧ PsAre st.1.val (R0 ++ (List.range W).map fun j => if j < k then yy j - old j else old j) ∧
      PsAre st.2.val ((List.range W).map fun j => if j < k then msk j + yy j else msk j)
  have hR : R0 ++ (List.range W).map (fun j => old j) = seen.map (fun s => s.2 - s.1.2 pts) ++ wait.map fun c => c.v pts - c.mask pts := by
    congr 1; apply List.ext_getElem (by simp [W]) fun j h1 h2 => by simp [old, List.getElem?_eq_getElem (show j < wait.length by simpa [W] using h1)]
  have hM : (List.range W).map (fun j => msk j) = wait.map (·.mask pts) := by
    apply List.ext_getElem (by simp [W]) fun j h1 h2 => by simp [msk, List.getElem?_eq_getElem (show j < wait.length by simpa [W] using h1)]
  refine spec_bind (Rust.range_loop _ W J (fun y => J W (y.1, y.2)) _ (r.rest, r.masks) (by simp; omega) (by simp)
    ⟨by simp, by simpa [hR] using h.rest, by simpa [hM] using h.masks⟩ ?_ ?_) fun st hst => ?_
  · intro j it it' st hj e I
    unfold relations.Relations.land_loop.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
    obtain ⟨hk, I1, I2⟩ := I
    have l1 := I1.length; have l2 := I2.length
    simp only [List.length_append, List.length_map, List.length_range] at l1 l2
    have hjb : j.val < back.val.length := by omega
    have gb := hb.get j.val hjb
    have hR0 : R0.length = seen.length := by simp [R0]
    have hF : first.val = seen.length := by
      have e1 : (alloc.vec.Vec.len r.rest).val = r.rest.val.length := by simp
      have e2 : back.len.val = back.val.length := by simp
      rw [ef, e1, e2]; omega
    have gs := I1.get (seen.length + j.val) (by omega)
    have gso : fpOf st.1.val[seen.length + j.val] = old j.val := by
      rw [gs.2, List.getElem_append_right (by simp [R0])]; simp [R0]
    have go := I2.get j.val (by omega)
    have gmo : fpOf st.2.val[j.val] = msk j.val := by rw [go.2]; simp
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨f, ef⟩
    step as ⟨i, ei⟩
    have hi : i.val = seen.length + j.val := by omega
    step as ⟨f1, ef1⟩
    step with fp_sub_spec as ⟨f2, hf2a, hf2b⟩
    · rw [ef]; exact gb.1
    · rw [ef1]; simp only [hi]; exact gs.1
    step as ⟨i1, ei1⟩
    step as ⟨z1, ez1, hz1, hs1⟩
    step as ⟨f3, ef3⟩
    step as ⟨f4, ef4⟩
    step with fp_add_spec as ⟨f5, hf5a, hf5b⟩
    · rw [ef3]; exact go.1
    · rw [ef4]; exact gb.1
    step as ⟨z2, ez2, hz2, hs2⟩
    have eyj : yy j.val = ys[j.val]'(by omega) := by simp [yy, List.getElem?_eq_getElem (show j.val < ys.length by omega)]
    have v2 : fpOf f2 = yy j.val - old j.val := by
      rw [hf2b, ef, gb.2, ef1, ← eyj]; congr 1; simp only [hi]; exact gso
    have v5 : fpOf f5 = msk j.val + yy j.val := by rw [hf5b, ef3, ef4, gmo, gb.2, eyj]
    have u1 : (fun k => if k < j.val + 1 then yy k - old k else old k) =
        Function.update (fun k => if k < j.val then yy k - old k else old k) j.val (yy j.val - old j.val) := by
      funext k; by_cases hk : k = j.val
      · subst hk; simp
      · simp only [Function.update_apply, hk, if_false]
        by_cases h3 : k < j.val
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    have u2 : (fun k => if k < j.val + 1 then msk k + yy k else msk k) =
        Function.update (fun k => if k < j.val then msk k + yy k else msk k) j.val (msk j.val + yy j.val) := by
      funext k; by_cases hk : k = j.val
      · subst hk; simp
      · simp only [Function.update_apply, hk, if_false]
        by_cases h3 : k < j.val
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    refine ⟨(ez1 f2, ez2 f5), rfl, Nat.succ_le_of_lt hj, ?_, ?_⟩
    · show PsAre (ez1 f2).val _
      rw [hs1, alloc.vec.Vec.set_val_eq, show i1.val = R0.length + j.val by omega, u1, ← set_mapped _ _ hj]
      exact I1.set _ hf2a v2
    · show PsAre (ez2 f5).val _
      rw [hs2, alloc.vec.Vec.set_val_eq, u2, ← set_mapped' _ _ hj]
      exact I2.set _ hf5a v5
  · intro it st e I
    unfold relations.Relations.land_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, rfl, I⟩
  · obtain ⟨-, h1, h2⟩ := hst
    have hz : ∀ j (hj : j < W), yy j = ys[j]'(by rw [hl]; exact hj) := fun j hj => by simp [yy, List.getElem?_eq_getElem (show j < ys.length by omega)]
    have hw : ∀ j (hj : j < W), wait.getD j ⟨[], 0, 0⟩ = wait[j] := fun j hj => by simp [List.getElem?_eq_getElem hj]
    refine (spec_ok _).2 ⟨?_, ?_⟩
    · show PsAre st.2.val _
      convert h2 using 1
      apply List.ext_getElem (by simp [W, hl]) fun j a b => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
      have : j < W := by simp at a; exact a.1
      rw [if_pos this, hz j this]; simp [msk, List.getElem?_eq_getElem (show j < wait.length from this)]
    · have fm : (List.zipWith Pending.shown wait ys).flatMap (·.1.1) = wait.flatMap (·.pairs) := by
        rw [List.flatMap_def, List.flatMap_def, zipWith_map_eq Pending.shown (·.1.1) (·.pairs) (fun _ _ => rfl) _ _ hl.symm]
      have fl : (List.zipWith Pending.shown wait ys).map (·.1.1.length) = wait.map (·.pairs.length) :=
        zipWith_map_eq Pending.shown (·.1.1.length) (·.pairs.length) (fun _ _ => rfl) _ _ hl.symm
      have fr : (List.zipWith Pending.shown wait ys).map (fun s => s.2 - s.1.2 pts) = (List.range W).map fun j => yy j - old j := by
        apply List.ext_getElem (by simp [W, hl]) fun j a b => ?_
        have : j < W := by simp at a; exact a.1
        simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, Pending.shown]
        rw [hz j this]; simp [old, List.getElem?_eq_getElem (show j < wait.length from this)]
      have fr' : (List.range W).map (fun j => if j < W then yy j - old j else old j) = (List.range W).map fun j => yy j - old j :=
        List.map_congr_left fun j hj => if_pos (List.mem_range.1 hj)
      have hp : pairsOf (seen ++ List.zipWith Pending.shown wait ys) [] = pairsOf seen wait := by
        simp [pairsOf, List.flatMap_append, fm]
      have hwt := h.waiting; rw [if_pos rfl] at hwt
      refine ⟨by rw [hp]; exact h.x, by rw [hp]; exact h.y, by rw [List.map_append, fl]; simpa using h.products, ?_, ?_,
        by simp [PsAre], h.sum, h.count, h.short, by rw [hp]; have := h.room; simp at this ⊢; omega⟩
      · show PsAre st.1.val _
        rw [List.map_append, fr, ← fr']; simpa using h1
      · simpa using hwt
/-- A party that holds no relation. -/
theorem default_spec : relations.Relations.Insts.CoreDefaultDefault.default ⦃ r => ∀ pts, RelationsIs r pts [] [] false ⦄ := by
  unfold relations.Relations.Insts.CoreDefaultDefault.default
  simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, core.default.DefaultU128]
  intro pts
  refine ⟨by simp [PsAre, pairsOf], by simp [PsAre, pairsOf], by simp, by simp [PsAre], by simp [PsAre], by simp [PsAre],
    ⟨0#u128, ?_, by simp, by simp⟩, by rfl, by simp, by simp [pairsOf]⟩
  simp [Array.repeat]; rfl
theorem with_room_spec (n : Usize) : relations.Relations.with_room n ⦃ r => ∀ pts, RelationsIs r pts [] [] false ⦄ := by
  unfold relations.Relations.with_room
  refine spec_bind default_spec fun r hr => ?_
  simp only [secret_new, bind_tc_ok, spec_ok]
  intro pts; have h := hr pts
  refine ⟨?_, ?_, h.products, ?_, h.waiting, h.masks, h.sum, h.count, h.short, h.room⟩ <;> simp [PsAre, pairsOf]
end Refine.Moulin.Eng
