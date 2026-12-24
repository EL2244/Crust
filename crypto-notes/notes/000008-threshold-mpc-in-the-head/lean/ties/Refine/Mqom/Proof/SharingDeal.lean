import Refine.Mqom.Proof.Sharing
import Refine.Mqom.Spec.Coordinator
import Faest.Proof.GFIrred
/-! sharing.rs: the corrections -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold Faest.Thr.Shamir Rounds
open mqom_threshold.sharing Selection.Thr

/-- The polynomial that is 1 at `p` and 0 at the other points of `l`. -/
def basis (l : List K) (p a : K) : K := vanishing l p a * (vanishing l p p).inverse

theorem basis_deg {l : List K} {p} (h : p ∈ l) : Deg l.length (basis l p) :=
  ((Deg.prod' (fun x => if x = p then 1 else x) (fun x => if x = p then 0 else 1) h (ite_eq_left rfl)).smul
    (vanishing l p p).inverse).congr fun a => by
    rw [basis, GF.mul_comm]
    refine congrArg (· * _) (congrArg (prodL l) (funext fun x => ?_))
    split <;> grind

theorem basis_self (l : List K) (p) : basis l p p = 1 := by
  refine GF.mul_inverse ?_
  unfold vanishing
  induction l with
  | nil => exact (by decide : (1 : K) ≠ 0)
  | cons x l ih =>
    refine GF.mul_ne_zero ?_ ih
    dsimp only
    split
    · decide
    · grind

theorem basis_other {l : List K} {p a} (h : a ∈ l) (e : a ≠ p) : basis l p a = 0 := by
  rw [basis, vanishing, prodL_zero h (by rw [ite_eq_right e, GF.add_self]), GF.zero_mul]

/-- The polynomial with the value `v j` at point number `j`. -/
def through (l : List K) (v : Nat → K) (a : K) : K := sumL (List.range l.length) fun j => basis l (l.getD j 0) a * v j

theorem through_at {l : List K} (hl : l.Nodup) (v) {j} (hj : j < l.length) : through l v l[j] = v j := by
  rw [through, sumL_congr (g := fun i => if i = j then v j else 0), sumL_single List.nodup_range (List.mem_range.2 hj)
    fun _ h => ite_eq_right h, ite_eq_left rfl]
  intro i hi
  have hi := List.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ hi]
  split
  · subst_vars; rw [basis_self, GF.one_mul]
  · rw [basis_other (List.getElem_mem _) fun e => ‹¬_› ((List.Nodup.getElem_inj hl).1 e).symm, GF.zero_mul]

theorem through_coeffs {l : List K} (hl : (0 :: l).Nodup) (v) :
    ∃ z : Fin l.length → K, ∀ a, through (0 :: l) v a = v 0 + GF.sumOver fun d => z d * a ^ (d.val + 1) := by
  have : Deg (l.length + 1) (through (0 :: l) v) := Deg.sum _ fun j =>
    ((basis_deg (l := 0 :: l) (by rw [List.getD_eq_getElem?_getD]; cases h : (0 :: l)[j]?; simp; exact List.mem_of_getElem? h)).smul
      (v j)).congr fun _ => GF.mul_comm ..
  obtain ⟨z, hz⟩ := this.coeffs
  exact ⟨z, fun a => by rw [hz, ← through_at hl v (j := 0) (by simp)]; rfl⟩

theorem weights_spec (s : Sharing) (ht : 0 < s.threshold.val) (ht' : s.threshold.val ≤ (ones s.holders).length) :
    s.weights ⦃ w => let points := 0 :: (ones s.holders).map pointOf
      w.val = tab ((points.drop s.threshold.val).length * s.threshold.val) fun i => basis (points.take s.threshold.val)
        ((points.take s.threshold.val).getD (i % s.threshold.val) 0) ((points.drop s.threshold.val).getD (i / s.threshold.val) 0) ⦄ := by
  have := usize_big
  have h32 : (ones s.holders).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  unfold Sharing.weights
  step as ⟨h, hh⟩
  have hl : h.val.length = (ones s.holders).length := by rw [← hh, List.length_map]
  step as ⟨g, hg⟩
  step as ⟨z, hz⟩
  · rfl
  have first : Sharing.weights_loop0 ⟨0#usize, h.len⟩ h z ⦃ r => r.val = 0 :: (h.val.map (·.val)).map pointOf ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = 0 :: ((h.val.take k).map (·.val)).map pointOf) _ _ _ _
      (by simp) (by simp [hz, hg]) ?_ ?_
    · intro i it it' r hi e hr
      have hi' : i.val < h.val.length := by simpa using hi
      have : r.val.length = i.val + 1 := by simp [hr]; omega
      simp only [Sharing.weights_loop0.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
      step*
      simp [*, -List.map_take, -List.map_map]
    · intro it it' r e hr
      simp [Sharing.weights_loop0.body, e, hr]
  step with first as ⟨p, hp⟩
  rw [hh] at hp
  rw [← hp]
  replace hp : p.val.length = (ones s.holders).length + 1 := by simp [hp]
  step as ⟨a, b, ha, hb, ha', hb'⟩
  · simp; omega
  have ha : a.val.length = s.threshold.val := ha
  have hb : b.val.length = p.val.length - s.threshold.val := by simpa using hb
  have : b.val.length * a.val.length ≤ 33 * 32 := Nat.mul_le_mul (by omega) (by omega)
  rw [deref_val] at ha' hb'
  rw [← ha', ← hb']
  clear ha' hb'
  step
  step as ⟨n, hn⟩
  have hn : n.val = b.val.length * s.threshold.val := by simp [hn, ha]
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = tab k fun i =>
    basis a.val (a.val.getD (i % s.threshold.val) 0) (b.val.getD (i / s.threshold.val) 0)) _ _ _ _
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' r hi e hr
    have : r.val.length = i.val := by simp [hr]
    have := Nat.mod_lt i.val ht
    have : i.val / s.threshold.val < b.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    simp only [Sharing.weights_loop1.body, answer.lagrange, e, bind_tc_ok, tab_succ]
    step*
    simp [*, basis, List.getElem?_eq_getElem this]
  · intro it it' r e hr
    simp [Sharing.weights_loop1.body, e, hr, hn]

theorem row_loop (t r k : Usize) (w : Slice K) (values : Slice (alloc.vec.Vec K)) (c : alloc.vec.Vec K) (done last : List K)
    (hc : c.val = done ++ last) (hd : done.length = k.val * r.val) (hw : (k.val + 1) * t.val ≤ w.val.length)
    (ht : t.val ≤ values.val.length) (hv : ∀ v ∈ values.val, v.val.length = last.length) :
    Sharing.corrections_loop0_loop0 ⟨0#usize, t⟩ t w values r c k ⦃ y => ∃ l, y.val = done ++ l ∧ Added l last fun e =>
      sumL (List.range t.val) fun j => w.val.getD (k.val * t.val + j) 0 * ((values.val.map (·.val)).getD j []).getD e 0 ⦄ := by
  refine index_loop _ (fun m (y : alloc.vec.Vec K) => ∃ l, y.val = done ++ l ∧ Added l last fun e =>
    sumL (List.range m) fun j => w.val.getD (k.val * t.val + j) 0 * ((values.val.map (·.val)).getD j []).getD e 0)
    _ _ _ _ (by simp) ⟨_, hc, .refl _ fun _ => rfl⟩ ?_ ?_
  · rintro j it it' y hj e ⟨l, hy, hl⟩
    have := Nat.add_one_mul k.val t.val
    have := w.property
    have := y.property
    have : y.val.length = k.val * r.val + l.length := by simp [hy, hd]
    simp only [Sharing.corrections_loop0_loop0.body, e, bind_tc_ok, List.range_succ, sumL_concat]
    step as ⟨i, hi⟩
    step as ⟨x, back, hx, _, hback⟩
    have hx : x.val = l := by rw [hx, hy, List.drop_left' (by omega)]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨g, hg⟩
    step as ⟨v, hv'⟩
    step with add_multiple_spec as ⟨u, hu⟩
    · simp only [deref_val, hx, hl.1, hv v (hv' ▸ List.getElem_mem _), le_refl]
    rw [hx] at hu
    refine ⟨_, rfl, u.val, ?_, hl.trans hu fun c => ?_⟩
    · simp [hback, List.setSlice!, hy, hi, ← hd, hu.1]
    · simp [hg, hv', h2, h1, show j.val < values.val.length by omega, show k.val * t.val + j.val < w.val.length by omega]
  · intro it it' r e hr
    simpa [Sharing.corrections_loop0_loop0.body, e] using hr

theorem corrections_spec (s : Sharing) (w : Slice K) (values : Slice (alloc.vec.Vec K)) {rows n : Nat} (hr : rows ≤ 2 ^ 16)
    (hn : n + s.threshold.val = (ones s.holders).length + 1) (hw : n * s.threshold.val ≤ w.val.length)
    (hl : values.val.length = n + s.threshold.val) (hv : ∀ v ∈ values.val, v.val.length = rows) :
    s.corrections w values ⦃ c => let V := values.val.map (·.val)
      c.val = (List.range n).flatMap fun k => tab rows fun e => (V.getD (s.threshold.val + k) []).getD e 0 +
        sumL (List.range s.threshold.val) fun j => w.val.getD (k * s.threshold.val + j) 0 * (V.getD j []).getD e 0 ⦄ := by
  have := usize_big
  unfold Sharing.corrections
  step as ⟨v, hv0⟩
  have h0 : v.len.val = rows := hv v (hv0 ▸ List.getElem_mem _)
  step as ⟨m, hm, hm'⟩
  have hm : m.val = n := by omega
  have : m.val * v.len.val ≤ 33 * 2 ^ 16 := Nat.mul_le_mul hm' (by omega)
  step
  rw [← hm]
  refine index_loop _ (fun m (c : alloc.vec.Vec K) => c.val = (List.range m).flatMap fun k => tab rows fun e =>
    ((values.val.map (·.val)).getD (s.threshold.val + k) []).getD e 0 + sumL (List.range s.threshold.val) fun j =>
      w.val.getD (k * s.threshold.val + j) 0 * ((values.val.map (·.val)).getD j []).getD e 0) _ _ _ _
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' c hk e hc
    have hc' : c.val.length = k.val * v.len.val := by
      rw [hc, length_flatMap' (k := rows) _ _ fun _ _ => length_tab .., List.length_range, h0, Nat.mul_comm]
    have : k.val * v.len.val ≤ 33 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
    have : (k.val + 1) * s.threshold.val ≤ n * s.threshold.val := Nat.mul_le_mul_right _ (by omega)
    simp only [Sharing.corrections_loop0.body, e, bind_tc_ok, List.range_succ, List.flatMap_append, ← hc]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have hx' : x.val.length = rows := hv x (hx ▸ List.getElem_mem _)
    step with extend_spec as ⟨c', hc'⟩
    · exact fun _ _ => rfl
    · simp; omega
    have := row_loop s.threshold v.len k w values c' c.val x.val (by simpa using hc') ‹_› (by omega) (by omega)
      fun v h => by rw [hv v h, hx']
    step with this as ⟨l, y, hy, hl1⟩
    obtain ⟨hl1, hl2⟩ := hl1
    refine ⟨_, rfl, hy.trans (congrArg _ ?_)⟩
    refine List.ext_getElem (by simp [hl1, hx']) fun e h1 h2 => ?_
    rw [← List.getD_eq_getElem _ 0, hl2 e (hl1 ▸ h1)]
    simp [tab, hx, hi, show s.threshold.val + k.val < values.val.length by omega]
  · intro it it' r e hr
    simpa [Sharing.corrections_loop0.body, e] using hr

theorem ones_le (x : U32) : (ones x).length ≤ 32 := (List.length_filter_le ..).trans (by simp)

variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)}

theorem SidOf.facts {id s} {sid : Protocol.Sid (protocol P seeded n t corrupt)} (h : SidOf id s sid) :
    ones s.holders = sid.signers.map (·.val) ∧ sid.signers.Nodup ∧ t ≤ sid.signers.length ∧ s.threshold.val = t ∧ 0 < t ∧ n ≤ 32 := by
  obtain ⟨Q, hQ, e⟩ := h.signers
  have := h.wellFormed
  simp only [Protocol.Sid.wellFormed, decide_eq_true_eq] at this
  exact ⟨e ▸ hQ.ones, this.1, this.2, h.sizes⟩

theorem getD_plus {m : Nat} (x y : Vector K m) (c : Nat) : (plus x y).getD c 0 = x.getD c 0 + y.getD c 0 := by
  by_cases h : c < m <;> simp [Vector.getD, h, plus_nat, GF.add_zero]

theorem exists_coeffs {S : List (Fin n)} (nd : (0 :: S.map (pointOf ·.val)).Nodup) (hS : S.length = t - 1) {m} (x : Vector K m)
    (v : Nat → Vector K m) (h0 : v 0 = x) : ∃ r, ∀ i c, ((protocol P seeded n t corrupt).shareOf x r i).getD c 0 =
      through (0 :: S.map (pointOf ·.val)) (fun j => (v j).getD c 0) (pointOf i.val) := by
  choose z hz using fun c => through_coeffs nd fun j => (v j).getD c 0
  generalize S.map (pointOf ·.val) = l, (by simp [hS] : (S.map (pointOf ·.val)).length = t - 1) = hl at *
  obtain ⟨u, rfl⟩ | rfl : (∃ u, t = u + 1) ∨ t = 0 := by cases t <;> simp
  all_goals
    first | subst hl | (obtain rfl := List.length_eq_zero_iff.1 hl)
    refine ⟨.ofFn fun d => .ofFn fun c => z c d, fun i c => ?_⟩
    by_cases hc : c < m
    · rw [hz, h0]
      simp [Protocol.shareOf, Vector.getD, hc, pointOf]
    · rw [through, sumL_zero fun j _ => by simp [Vector.getD, hc, GF.mul_zero]]
      simp [Vector.getD, hc]

theorem deals' : Deals := by
  intro P seeded _ n t corrupt id s sid h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  obtain ⟨w, e, hw⟩ := spec_imp_exists (weights_spec s (by omega) (by simp [h1]; omega))
  refine ⟨w, e, fun m rows x pad values hr hv => spec_imp_exists ?_⟩
  unfold Dealt
  obtain ⟨S, hS⟩ : ∃ S : List (Fin n), sid.signers = S := ⟨_, rfl⟩
  rw [hS] at h1 h2 h3 hv ⊢
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  simp only [h1, h4, List.map_map, List.take_succ_cons, List.drop_succ_cons, ← List.map_take, ← List.map_drop,
    List.length_map, List.length_drop, Function.comp_def] at hw
  have hl : values.val.length = S.length + 1 := by simpa using congrArg List.length hv
  have hu : (S.take u).length = u := by simp; omega
  have nd : (0 :: (S.take u).map (pointOf ·.val)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_map_of_inj (h2.sublist (List.take_sublist ..)) fun i j e =>
      Fin.ext ((pointOf_inj (by omega) (by omega)).1 e)⟩
    obtain ⟨i, -, e⟩ := List.mem_map.1 h
    have := congrArg (·.val.toNat) e
    simp [pointOf] at this
    omega
  obtain ⟨r, key⟩ := exists_coeffs (P := P) (seeded := seeded) (corrupt := corrupt) (t := u + 1) nd hu x
    ((x :: S.map pad).getD · x) rfl
  refine spec_mono (corrections_spec s w.deref values (n := S.length - u) hr (by simp [h1]; omega) (by simp [hw, h4])
    (by omega) ?_) fun c hc => ⟨r, fun i hi => ?_, ?_⟩
  · intro y hy
    have : y.val ∈ values.val.map (·.val) := List.mem_map_of_mem hy
    rw [hv] at this
    simp only [List.mem_cons, List.mem_map] at this
    obtain e | ⟨_, -, e⟩ := this <;> simp [pick, e, ← e]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    refine List.map_congr_left fun c _ => ?_
    have := through_at nd (fun j => ((x :: S.map pad).getD j x).getD c 0) (j := j + 1) (by simpa using hj)
    have hj' : j < S.length := by simp at hj; omega
    rw [getD_plus, key]
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_take] at this ⊢
    rw [this]
    simp [hj', GF.add_self]
  · rw [hc, hv, h4, deref_val, show S.drop (u + 1 - 1) = (List.range (S.length - u)).map fun k => S.getD (u + k) S[u] from
      List.ext_getElem (by simp) fun k h _ => by simp [show u + k < S.length by simp at h; omega], List.flatMap_map]
    refine List.flatMap_congr fun k hk => List.ext_getElem (by simp [pick]) fun e h1 h2 => ?_
    have hk : u + k < S.length := by simp at hk; omega
    have he : e < rows.length := by simpa using h1
    simp only [tab, pick, List.getElem_map, List.getElem_range, getD_plus, key, through, List.length_cons, List.length_map, hu]
    rw [GF.add_comm]
    congr 1
    · refine sumL_congr fun j hj => ?_
      have hj := List.mem_range.1 hj
      have : (k + 1) * (u + 1) ≤ (S.length - u) * (u + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at this
      congr 1
      · have e1 : (k * (u + 1) + j) % (u + 1) = j := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
        have e2 : (k * (u + 1) + j) / (u + 1) = k := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ h5, Nat.div_eq_of_lt hj, Nat.zero_add]
        rw [hw, List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [tab, List.getElem_map, List.getElem_range, e1, e2, List.getD_eq_getElem _ _ hk]
        rw [List.getD_eq_getElem (List.map _ (S.drop u)) _ (by simp; omega), List.getElem_map, List.getElem_drop]
      · cases j with
        | zero => simp [he]
        | succ j => simp [he, show j < S.length by omega]
    · simp [he, hk, show u + 1 + k = u + k + 1 by omega]

end Refine.Mqom
