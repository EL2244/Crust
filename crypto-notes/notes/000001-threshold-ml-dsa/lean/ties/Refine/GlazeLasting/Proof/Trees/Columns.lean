import Refine.GlazeLasting.Statement.Trees
import Refine.GlazeLasting.Proof.Use.Code
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeProof.Proof.HashSponge
/-! # Rows, covers and keys at the columns -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical

theorem getSet {α : Type} [Inhabited α] (s : List α) (i j : ℕ) (x : α) (h : i < s.length) : (s.set i x)[j]! = if j = i then x else s[j]! := by
  split
  · subst j; simp [h]
  · next c => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem sc_new {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem sc_deref {T : Type} (W : moulin_core.secret.Wipe T) (x : moulin_core.secret.Secret T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sc_mut {T : Type} (W : moulin_core.secret.Wipe T) (x : moulin_core.secret.Secret T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem place_lt {n r : ℕ} (c : ℕ) (hc : c < 31) (hr : r < n) : c * n + r < 31 * n := by nlinarith
theorem table_set {t T} (h : IsTable t T) (c : Fin 31) {r} (hr : r < T.length) (a : Usize) (ha : a.val = c.val * T.length + r) {z u} (hz : IsZ z u) :
    IsTable { t with data := alloc.vec.Vec.set t.data a z } (T.set r (Function.update T[r]! c u)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun c' r' hr' => ?_⟩
  rw [List.length_set] at hr' ⊢
  show IsZ (alloc.vec.Vec.set t.data a z).val[_]! _
  rw [alloc.vec.Vec.set_val_eq, getSet _ _ _ _ (by rw [h2, ha]; exact place_lt _ c.2 hr), getSet _ _ _ _ hr, ha]
  by_cases e : r' = r
  · subst e
    rw [if_pos rfl]
    by_cases e' : c' = c
    · subst e'; simpa using hz
    · rw [if_neg fun x => e' (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel x))), Function.update_of_ne e']
      exact h3 c' r' hr'
  · rw [if_neg e, if_neg fun x => e (by
      have := congrArg (· % T.length) x
      simpa [Nat.mul_add_mod_self_right, Nat.add_comm (_ * _), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this)]
    exact h3 c' r' hr'

variable [Ext] [Arith.Laws]

theorem put_place (f : columns.Fresh) {V} (h : IsTable f.values V) (place : Usize) (hp : place.val < V.length) (a) {v} (ha : IsCols a v)
    (first : Usize) (hf : first.val ≤ 31) (out : alloc.vec.Vec zq.Zq) {y} (hy : AreZ out.val y) (hl : y.length + 31 ≤ Usize.max) :
    columns.Fresh.put f place a first out ⦃ r => r.1.tags = f.tags ∧
      IsTable r.1.values (V.set place.val fun c => if first.val ≤ c.val then v c else V[place.val]! c) ∧
      AreZ r.2.val (y ++ (List.ofFn (v - V[place.val]!)).drop first.val) ⦄ := by
  unfold columns.Fresh.put columns.Fresh.put_loop
  refine index_loop _ (fun j (q : columns.Fresh × alloc.vec.Vec zq.Zq) => first.val ≤ j ∧ q.1.tags = f.tags ∧
      IsTable q.1.values (V.set place.val fun c => if first.val ≤ c.val ∧ c.val < j then v c else V[place.val]! c) ∧
      AreZ q.2.val (y ++ ((List.ofFn (v - V[place.val]!)).take j).drop first.val)) _ _ _ _ (by simpa using hf)
    ⟨le_rfl, rfl, h.congr ?_, by simpa using hy⟩ ?_ ?_
  · rw [show (fun c : Fin 31 => if first.val ≤ c.val ∧ c.val < first.val then v c else V[place.val]! c) = V[place.val]! from
      funext fun c => if_neg (by omega), getElem!_pos V _ hp, List.set_getElem_self]
  · rintro c it it' ⟨g, o⟩ hc e ⟨h0, h1, h2, h3⟩
    have hc : c.val < 31 := by simpa using hc
    dsimp only at h1 h2 h3
    have n := h2.1; have m := h2.2.1
    rw [List.length_set] at n m
    have b := place_lt _ hc hp
    have mx : g.values.data.val.length ≤ Usize.max := g.values.data.property
    have lo := h3.length
    simp only [List.length_append, List.length_drop, List.length_take, List.length_ofFn] at lo
    simp only [columns.Fresh.put_loop.body, e, bind_tc_ok, sc_deref, sc_mut,
      alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨i, hi⟩
    step as ⟨k, hk⟩
    rw [hi, n] at hk
    step as ⟨z, hz⟩
    step as ⟨z1, hz1⟩
    have q1 : IsZ z (v ⟨c, hc⟩) := by have := ha.get' hc; rwa [getElem!_pos _ _ (by simpa using hc), ← hz] at this
    have q2 : IsZ z1 (V[place.val]! ⟨c, hc⟩) := by
      have := h2.2.2 ⟨c, hc⟩ place.val (by simpa using hp)
      rw [List.length_set, ← hk, getElem!_pos _ _ (by omega), ← hz1, getSet _ _ _ _ hp, if_pos rfl, if_neg (by simp)] at this
      exact this
    step with Arith.sub_spec q1 q2 as ⟨z2, hz2⟩
    step as ⟨o1, ho1⟩
    step as ⟨z3, hz3⟩
    step as ⟨w, back, hw, hb⟩
    refine ⟨_, rfl, by omega, h1, ?_, ?_⟩
    · subst hb
      refine (table_set h2 ⟨c, hc⟩ (r := place.val) (by simpa using hp) k (by simpa using hk) (u := v ⟨c, hc⟩) (by rw [hz3, ← hz]; exact q1)).congr ?_
      rw [List.set_set, getSet _ _ _ _ hp, if_pos rfl]
      congr 1; funext c'
      by_cases x : c' = ⟨c, hc⟩
      · subst x; simp [h0]
      · rw [Function.update_of_ne x]
        have : c'.val ≠ c.val := fun y => x (Fin.ext y)
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [ho1, List.take_succ_eq_append_getElem (by simpa using hc), List.drop_append_of_le_length (by simp; omega), ← List.append_assoc]
      exact h3.push (by rw [List.getElem_ofFn]; exact hz2)
  · rintro it it' ⟨g, o⟩ e ⟨h0, h1, h2, h3⟩
    simp only [columns.Fresh.put_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2.congr ?_, by rwa [List.take_of_length_le (by simp)] at h3⟩
    congr 1; funext c; exact if_congr (by have := c.2; simp) rfl rfl

theorem digit_spec {v V} (h : IsVerifier v V) (c : Usize) (hc : c.val < 31) : columns.Verifier.digit v c ⦃ z => IsZ z (V.digit ⟨c.val, hc⟩) ⦄ := by
  unfold columns.Verifier.digit
  obtain ⟨d1, d2, -⟩ := h.digits
  have l : v.held.digits.val.length = 31 := by rw [← d2, ← d1, nats_length]
  simp only [sc_deref, bind_tc_ok, alloc.vec.Vec.index_slice_index, lift]
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  refine hz.congr ?_
  simp only [Verifier.digit, ← d1, nats, hi]
  rw [getElem!_pos _ _ (by simp; omega)]
  simp

theorem take_spec {v V} (h : IsVerifier v V) (k : columns.Keys) {K} (hk : IsTable k.keys K) (place : Usize) (hp : place.val < K.length)
    (first : Usize) (hf : first.val ≤ 31) (x : Slice zq.Zq) {d} (hx : AreZ x.val d) (hl : 31 - first.val ≤ d.length) :
    columns.Verifier.take v k place first x ⦃ r =>
      IsTable r.keys (K.set place.val (K[place.val]! + V.digit * fun c : Fin 31 => if c.val < first.val then (0 : ZQ) else d[c.val - first.val]!)) ⦄ := by
  unfold columns.Verifier.take columns.Verifier.take_loop
  refine index_loop _ (fun j (q : columns.Keys) => first.val ≤ j ∧ IsTable q.keys (K.set place.val (K[place.val]! + V.digit *
      fun c : Fin 31 => if c.val < first.val ∨ j ≤ c.val then (0 : ZQ) else d[c.val - first.val]!))) _ _ _ _ (by simpa using hf) ⟨le_rfl, hk.congr ?_⟩ ?_ ?_
  · rw [show (fun c : Fin 31 => if c.val < first.val ∨ first.val ≤ c.val then (0 : ZQ) else d[c.val - first.val]!) = 0 from
      funext fun c => if_pos (by omega), mul_zero, add_zero, getElem!_pos K _ hp, List.set_getElem_self]
  · rintro c it it' g hc e ⟨h0, h2⟩
    have hc : c.val < 31 := by simpa using hc
    have n := h2.1; have m := h2.2.1
    rw [List.length_set] at n m
    have b := place_lt _ hc hp
    have mx : g.keys.data.val.length ≤ Usize.max := g.keys.data.property
    have lx := hx.length
    simp only [columns.Verifier.take_loop.body, e, bind_tc_ok, sc_mut, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    rw [hi, n] at ha
    step as ⟨z, back, hz, hb⟩
    step with digit_spec h c hc as ⟨z1, hz1⟩
    step as ⟨i1, h1⟩
    step as ⟨z2, hz2⟩
    have q2 : IsZ z2 d[c.val - first.val]! := by have := hx.get (i := i1.val) (by omega); rwa [← hz2, h1] at this
    have q0 : IsZ z (K[place.val]! ⟨c, hc⟩) := by
      have := h2.2.2 ⟨c, hc⟩ place.val (by simpa using hp)
      rw [List.length_set, ← ha, getElem!_pos _ _ (by omega), ← hz, getSet _ _ _ _ hp, if_pos rfl] at this
      simpa using this
    step with Arith.mul_spec hz1 q2 as ⟨z3, hz3⟩
    step with Arith.add_assign_spec q0 hz3 as ⟨z4, hz4⟩
    refine ⟨_, rfl, by omega, ?_⟩
    subst hb
    refine (table_set h2 ⟨c, hc⟩ (r := place.val) (by simpa using hp) a (by simpa using ha) hz4).congr ?_
    rw [List.set_set, getSet _ _ _ _ hp, if_pos rfl]
    congr 1; funext c'
    by_cases x : c' = ⟨c, hc⟩
    · subst x; simp [h0]
    · rw [Function.update_of_ne x]
      have : c'.val ≠ c.val := fun y => x (Fin.ext y)
      simp only [Pi.add_apply, Pi.mul_apply]
      congr 2; exact if_congr (by omega) rfl rfl
  · rintro it it' g e ⟨h0, h2⟩
    simp only [columns.Verifier.take_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2.congr ?_⟩
    congr 3; funext c; exact if_congr (by have := c.2; simp) rfl rfl

theorem take_rows_spec {v V} (h : IsVerifier v V) (k : columns.Keys) {K} (hk : IsTable k.keys K) (first : Usize) (x : Slice zq.Zq) {d}
    (hx : AreZ x.val d) (hl : first.val + d.length / 31 ≤ K.length) : columns.Verifier.take_rows v k first x ⦃ r => IsTable r.keys (V.takeRows K first.val d) ⦄ := by
  unfold columns.Verifier.take_rows
  have lx := hx.length
  have c31 := columns_val
  step as ⟨n, hn⟩
  have hn : n.val = d.length / 31 := by simpa [lx] using hn
  have km : K.length ≤ Usize.max := hk.1 ▸ (by scalar_tac)
  have xm : x.val.length ≤ Usize.max := x.property
  unfold columns.Verifier.take_rows_loop
  refine index_loop _ (fun j (q : columns.Keys) => IsTable q.keys (K.mapIdx fun p k =>
    if first.val ≤ p ∧ p < first.val + j then k + V.digit * fun c : Fin 31 => d[31 * (p - first.val) + c.val]! else k)) _ _ _ _ (by simp) (hk.congr ?_) ?_ ?_
  · apply List.ext_getElem (by simp); intro i h1 h2; simp
  · rintro r it it' g hr e h2
    simp only [columns.Verifier.take_rows_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2'⟩
    step as ⟨i3, h3⟩
    rw [c31] at h1 h3
    step as ⟨s, hs, ls⟩
    have sa : AreZ s.val ((d.take i3.val).drop i1.val) := by rw [hs, List.drop_take]; exact (hx.drop _).take _
    step with take_spec h g h2 i (by simp; omega) 0#usize (by simp) s sa (by simp; omega) as ⟨g', hg⟩
    refine ⟨_, rfl, hg.congr ?_⟩
    apply List.ext_getElem (by simp); intro p p1 p2
    have pk : p < K.length := by simpa using p2
    rw [List.getElem_set, List.getElem_mapIdx, List.getElem_mapIdx]
    split
    · subst p
      rw [getElem!_pos _ _ (by simpa using pk), List.getElem_mapIdx, if_neg (by omega), if_pos (by omega)]
      congr 2; funext c
      have := c.2
      rw [if_neg (by simp), show i.val - first.val = r.val by omega, ← h1]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop, show (0#usize).val = 0 from rfl, Nat.sub_zero]
      rw [List.getElem?_take_of_lt (by omega)]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' g e h2
    simp only [columns.Verifier.take_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at h2; exact h2⟩

theorem expected_spec' {v V} (h : IsVerifier v V) {r R k K} (hr : IsCols r R) (hk : IsCols k K) :
    columns.Verifier.expected v r k ⦃ a => IsCols a (V.expected R K) ⦄ := by
  unfold columns.Verifier.expected columns.Verifier.expected_loop
  refine spec_mono (fill_loop _ (fun j z => ∀ hj : j < 31, IsZ z (V.expected R K ⟨j, hj⟩)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' x _ hc e _ _
    have hc : c.val < 31 := by simpa using hc
    simp only [columns.Verifier.expected_loop.body, e, bind_tc_ok]
    step with digit_spec h c hc as ⟨z, hz⟩
    step as ⟨z1, hz1⟩
    have q1 : IsZ z1 (R ⟨c, hc⟩) := by have := hr.get' hc; rwa [getElem!_pos _ _ (by simpa using hc), ← hz1] at this
    step with Arith.mul_spec hz q1 as ⟨z2, hz2⟩
    step as ⟨z3, hz3⟩
    have q3 : IsZ z3 (K ⟨c, hc⟩) := by have := hk.get' hc; rwa [getElem!_pos _ _ (by simpa using hc), ← hz3] at this
    step with Arith.sub_spec hz2 q3 as ⟨z4, hz4⟩
    step as ⟨a, ha⟩
    exact ⟨z4, fun _ => hz4, by rw [ha]⟩
  · intro it it' x e
    simp [columns.Verifier.expected_loop.body, e]
  · exact fun a ha => IsCols.of_get fun c => ha.1 c (by simp) (by simp) c.2

variable [Code.Laws]
theorem put_rows_spec {f F} (h : IsFresh f F) (first : Usize) {t R} (ht : IsTable t R) (out : alloc.vec.Vec zq.Zq) {y} (hf : first.val + R.length ≤ F.values.length)
    (hy : AreZ out.val y) (hl : y.length + 31 * R.length ≤ Usize.max) :
    columns.Fresh.put_rows f first t out ⦃ r => IsFresh r.1 (F.putRows first.val R).1 ∧ AreZ r.2.val (y ++ (F.putRows first.val R).2) ⦄ := by
  unfold columns.Fresh.put_rows columns.Fresh.put_rows_loop
  have n := ht.1
  have vm : F.values.length ≤ Usize.max := h.1.1 ▸ (by scalar_tac)
  refine index_loop _ (fun j (q : columns.Fresh × alloc.vec.Vec zq.Zq) => q.1.tags = f.tags ∧
      IsTable q.1.values (F.values.mapIdx fun p u => if first.val ≤ p ∧ p < first.val + j then R[p - first.val]! else u) ∧
      AreZ q.2.val (y ++ (List.range j).flatMap fun r => List.ofFn (R[r]! - F.values[first.val + r]!))) _ _ _ _ (by simp)
    ⟨rfl, h.1.congr ?_, by simpa using hy⟩ ?_ ?_
  · apply List.ext_getElem (by simp); intro i h1 h2; simp
  · rintro r it it' ⟨g, o⟩ hr e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [columns.Fresh.put_rows_loop.body, e, bind_tc_ok, sc_deref, sc_new]
    step as ⟨i, hi⟩
    step with Code.row_spec t R r ht (by omega) as ⟨a, ha⟩
    step with put_place g h2 i (by simp; omega) a ha 0#usize (by simp) o h3 (by simp [List.length_flatMap]; omega) as ⟨g', o', g1, g2, g3⟩
    have at' : (F.values.mapIdx fun p u => if first.val ≤ p ∧ p < first.val + r.val then R[p - first.val]! else u)[i.val]! = F.values[first.val + r.val]! := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_mapIdx, if_neg (by omega), getElem!_pos _ _ (by omega)]; simp [hi]
    refine ⟨_, rfl, g1.trans h1, g2.congr ?_, g3.congr ?_⟩
    · apply List.ext_getElem (by simp); intro p p1 p2
      rw [List.getElem_set, List.getElem_mapIdx, List.getElem_mapIdx]
      split
      · subst p; rw [if_pos (by omega), show i.val - first.val = r.val by omega]; simp
      · exact if_congr (by omega) rfl rfl
    · rw [at', List.range_succ, List.flatMap_append, List.append_assoc]; simp
  · rintro it it' ⟨g, o⟩ e ⟨h1, h2, h3⟩
    simp only [columns.Fresh.put_rows_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨h2.congr ?_, h1 ▸ h.2⟩, by rw [n] at h3; exact h3⟩
    apply List.ext_getElem (by simp [Fresh.putRows]; omega); intro p p1 p2
    have pk : p < F.values.length := by simpa using p1
    simp only [List.getElem_mapIdx, Fresh.putRows, List.getElem_append, List.length_append, List.length_take, List.getElem_take, List.getElem_drop, n]
    split_ifs <;> first | omega | rfl | (rw [getElem!_pos _ _ (by omega)]; congr 1; omega) | (congr 1; omega)

theorem complete_at (v : List ZQ) (t) (hv : 22 ≤ v.length) (c : Fin 31) (hc : c.val < 22) : Code.complete v t c = v[c.val]! := by
  unfold Code.complete Code.extend Code.atCols Code.through
  refine (Lagrange.eval_interpolate_at_node (v := fun j : ℕ => ((13 + j : ℕ) : ZQ)) (i := c.val) _ ?_ (by simp; omega)).trans ?_; swap
  · rw [List.getD_append _ _ _ _ (by simp; omega), getElem!_pos v _ (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
  · intro i hi j hj e
    have hi : i < 23 := by simpa using hi
    have hj : j < 23 := by simpa using hj
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Q_eq] at this; omega
theorem put_cover_spec {f F} (h : IsFresh f F) (place : Usize) (hp : place.val < F.values.length) {z t} (hz : IsZ z t) (out : alloc.vec.Vec zq.Zq) {y}
    (hy : AreZ out.val y) (hl : y.length + 31 ≤ Usize.max) :
    columns.Fresh.put_cover f place z out ⦃ r => IsFresh r.1 (F.putCover place.val t).1 ∧ AreZ r.2.val (y ++ (F.putCover place.val t).2) ⦄ := by
  unfold columns.Fresh.put_cover
  step with Code.row_spec _ _ place h.1 hp as ⟨a, ha⟩
  simp only [bind_tc_ok, sc_deref, sc_new]
  step as ⟨i, hi⟩
  step as ⟨s, hs, ls⟩
  have sa : AreZ s.val ((List.ofFn F.values[place.val]!).take 22) := by
    rw [hs, hi]; simpa [List.slice] using AreZ.take ha 22
  step with Code.complete_spec s _ z t sa (by simp) hz as ⟨a2, ha2⟩
  have e : Code.complete ((List.ofFn F.values[place.val]!).take 22) t = Code.complete (List.ofFn F.values[place.val]!) t := by
    simp only [Code.complete, Code.last, List.take_take, min_self]
  rw [e] at ha2
  step as ⟨i1, h1⟩
  refine spec_mono (put_place f h.1 place hp a2 ha2 i1 (by omega) out hy hl) fun r ⟨r1, r2, r3⟩ => ⟨⟨r2.congr ?_, r1 ▸ h.2⟩, by rw [h1] at r3; exact r3⟩
  simp only [Fresh.putCover]
  congr 1; funext c; split
  · rfl
  · rw [complete_at _ _ (by simp) c (by omega), getElem!_pos (List.ofFn _) c.val (by rw [List.length_ofFn]; exact c.2), List.getElem_ofFn]
end Refine.GlazeLasting.Trees
