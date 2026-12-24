import Refine.GyreHelpedBatch.Proof.KeygenKeys
/-! # The last message of a helper -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

open Forms (Stand)
/-- A row of weights on the seeds' points gives the mask at the row's point. -/
theorem mask_dot {N : ℕ} {c : List (Fin N)} (hc : c.Nodup) (t : Fq) (f : Fin N → Fq) (row held : Slice U32)
    (hr : Holds row.val (c.map fun b => helperWeight c.toFinset b t)) (hh : Holds held.val (c.map f)) :
    pack.dot row held ⦃ r => Is r ((Lagrange.interpolate c.toFinset helperPt f).eval t) ⦄ := by
  refine spec_mono (dot_spec row held hr hh (by simp)) fun r h => ?_
  rw [List.length_map, Forms.sum_getD] at h
  rw [← Forms.weight_sum helperPt hc t f]
  exact h
variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
omit X in
theorem handed_values {N : ℕ} {f : ℕ → Fq} (σ : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) (n : Usize) (hn : n.val = N) (hN : N ≤ 1024)
    (h2 : BySlot σ.val fun (a : Fin N) p c => f (5 * 256 + (a.val * 256 + p.val) * 11 + c.val)) (o : alloc.vec.Vec U32)
    (h1 : Holds o.val ((List.range 1280).map f)) : keygen.Party.hand_off_loop0 ⟨0#usize, n⟩ σ o ⦃ r =>
      Holds r.val ((List.range (1280 + N * 256 * 11)).map f) ⦄ := by
  have := Wide.max
  obtain ⟨kl, kg⟩ := h2.get
  have ol : o.val.length = 1280 := by rw [h1.length, List.length_map, List.length_range]
  have row (i : Usize) (hi : i.val < N) (out : alloc.vec.Vec U32) (ho : out.val.length < 2 ^ 40) :
      keygen.Party.hand_off_loop0_loop0 ⟨0#usize, 256#usize⟩ σ out i ⦃ r => ∃ l, r.val = out.val ++ l ∧
        l.length = 2816 ∧ ∀ j < 2816, Is l[j]! (f (1280 + (2816 * i.val + j))) ⦄ := by
    unfold keygen.Party.hand_off_loop0_loop0
    refine spec_mono (rows_loop _ 11 (fun p c s => Is s (f (5 * 256 + (i.val * 256 + p) * 11 + c))) _ out ?_ ?_) ?_
    · intro p it it' z hp e hz
      have hp : p.val < 256 := hp
      have g := kg ⟨i.val, hi⟩
      simp only [keygen.Party.hand_off_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair, Std.lift]
      step with vec_get σ i (by omega) as ⟨v, hv⟩
      subst hv
      step with vec_get _ p (by rw [g.len]; exact hp) as ⟨a, ha⟩
      have ga := ha ▸ g.ofFn_get ⟨p.val, hp⟩
      rw [IsF, coords_elem] at ga
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) z a.to_slice (by simp; omega) as ⟨z', hz'⟩
      exact ⟨a.val, z', by simp, fun c hc => ga.ofFn_get ⟨c, hc⟩, by rw [hz', to_slice_val], rfl⟩
    · intro it it' z e
      simp [keygen.Party.hand_off_loop0_loop0.body, e]
    · rintro r ⟨l, e1, e2, e3⟩
      refine ⟨l, e1, e2, fun j hj => ?_⟩
      have := e3 (j / 11) (show j / 11 < 256 by omega) (j % 11) (by omega)
      rwa [Nat.div_add_mod, show 5 * 256 + (i.val * 256 + j / 11) * 11 + j % 11 = 1280 + (2816 * i.val + j) by omega] at this
  unfold keygen.Party.hand_off_loop0
  refine spec_mono (rows_loop _ 2816 (fun i j s => Is s (f (1280 + (2816 * i + j)))) _ o ?_ ?_) ?_
  · intro i it it' z hi e hz
    simp only [keygen.Party.hand_off_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with row i (by omega) z (by omega) as ⟨l, z', e1, e2, e3⟩
    exact ⟨l, z', e2, e3, e1, rfl⟩
  · intro it it' z e
    simp [keygen.Party.hand_off_loop0.body, e]
  · rintro r ⟨l, e1, e2, e3⟩
    rw [e1, List.range_add, List.map_append, List.map_map]
    refine h1.append (holds_range (by omega) fun u hu => ?_)
    have := e3 (u / 2816) (by omega) (u % 2816) (by omega)
    rwa [Nat.div_add_mod] at this
theorem draw_masks {N : ℕ} {c : List (Fin N)} {F u} (h : Usize) (hh : h.val = c.length) (a : alloc.vec.Vec hash.Stream)
    (s : alloc.vec.Vec U32) (ha : Stand a.val c F fun _ => u) (hs : s.val.length = c.length) :
    keygen.Party.hand_off_loop3_loop0 ⟨0#usize, h⟩ a s ⦃ a' s' => (Stand a'.val c F fun _ => u + 1) ∧ Holds s'.val (c.map (F · u)) ⦄ := by
  unfold keygen.Party.hand_off_loop3_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec hash.Stream × alloc.vec.Vec U32) =>
    (Stand x.1.val c F fun j => if j < k then u + 1 else u) ∧ x.2.val.length = c.length ∧
    ∀ t (ht : t < c.length), t < k → Is x.2.val[t]! (F (c)[t] u)) _ _ _ _ (by simp) ⟨by simpa using ha, hs, by simp⟩ ?_ ?_
  · rintro t it it' ⟨a, s⟩ ht e ⟨g1, g3, g5⟩
    dsimp only at g1 g3 g5
    have := g1.1
    simp only [keygen.Party.hand_off_loop3_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨o, back, ho, hback⟩
    have st := g1.2 t.val (by omega) (by omega)
    beta_reduce at st
    rw [if_neg (lt_irrefl _), ← ho] at st
    step with Yields.draw st as ⟨z, o', hz, st'⟩
    step as ⟨_, back1, _, hback1⟩
    refine ⟨_, rfl, ?_, by simp [hback1, g3], fun j hj lt => ?_⟩ <;> dsimp only
    · rw [hback, alloc.vec.Vec.set_val_eq]
      exact g1.set (by omega) (by simpa only [Nat.add_assoc, Nat.add_comm 1 u] using st')
    · rw [hback1, alloc.vec.Vec.set_val_eq, get_set (by omega)]
      split_ifs with d
      · subst d; simpa only [Nat.zero_add] using hz
      · exact g5 j hj (by omega)
  · rintro it it' ⟨a, s⟩ e ⟨g1, g3, g5⟩
    simp only [keygen.Party.hand_off_loop3_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨g1.1, fun t p p' => ?_⟩, holds_iff.2 ⟨by simpa using g3, fun t ht => ?_⟩⟩
    · simpa only [if_pos (show t < h.val by omega)] using g1.2 t p p'
    · rw [List.getElem_map]; exact g5 t (by simpa using ht) (by simp at ht; omega)
omit X in
theorem fill_masks {N : ℕ} {c : List (Fin N)} (hc : c.Nodup) (h0 : c ≠ []) (n : Usize) (hn : n.val = N) (rows lists : alloc.vec.Vec (alloc.vec.Vec U32))
    (held : alloc.vec.Vec U32) {f} (hh : Holds held.val (c.map f)) {P : Fin N → ℕ → Fq} {u : ℕ} (hu : u < 2 ^ 30)
    (e1 : ∀ j, (Lagrange.interpolate c.toFinset helperPt f).eval (helperPt j) = P j u)
    (hr : Rows rows.val (ofFn fun j : Fin N => if j ∈ c then [] else c.map fun b => helperWeight c.toFinset b (helperPt j)))
    (hp : Rows lists.val (ofFn fun j => if j ∈ c then [] else (List.range u).map (P j))) :
    keygen.Party.hand_off_loop3_loop1 ⟨0#usize, n⟩ rows lists held ⦃ o =>
      Rows o.val (ofFn fun j => if j ∈ c then [] else (List.range (u + 1)).map (P j)) ⦄ := by
  have := Wide.max
  have l1 : rows.val.length = N := by simpa using hr.length
  unfold keygen.Party.hand_off_loop3_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U32)) => o.val.length = N ∧ ∀ b : Fin N,
    Holds o.val[b.val]!.val (if b ∈ c then [] else (List.range (if b.val < k then u + 1 else u)).map (P b))) _ _ _ _ (by simp)
    ⟨by simpa using hp.length, fun b => by simpa using hp.ofFn_get b⟩ ?_ ?_
  · rintro j it it' o hj e ⟨g1, g2⟩
    have jM : j.val < N := hn ▸ hj
    have row := hr.ofFn_get ⟨j.val, jM⟩
    have old := g2 ⟨j.val, jM⟩
    simp only [keygen.Party.hand_off_loop3_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_slice_index]
    step with vec_get rows j (by omega) as ⟨v, hv⟩
    step as ⟨b, hb⟩
    by_cases d : (⟨j.val, jM⟩ : Fin N) ∈ c
    · rw [if_pos d] at row
      rw [if_pos (by rw [hb, hv]; simpa using row.length)]
      refine (spec_ok _).2 ⟨_, rfl, g1, fun b => ?_⟩
      by_cases k : b ∈ c
      · simpa only [if_pos k] using g2 b
      · have : b.val ≠ j.val := fun q => k (by rwa [show b = ⟨j.val, jM⟩ from Fin.ext q])
        rw [if_congr (show b.val < j.val + 1 ↔ b.val < j.val by omega) rfl rfl]; exact g2 b
    · rw [if_neg d] at row old
      rw [if_neg (lt_irrefl _)] at old
      have lo := old.length
      rw [List.length_map, List.length_range] at lo
      rw [if_neg (by
        have := row.length
        rw [hb, hv]
        intro k
        simp_all)]
      step as ⟨z, back, hz, hback⟩
      rw [← getElem!_pos] at hz
      step with vec_get rows j (by omega) as ⟨v1, hv1⟩
      step with mask_dot hc _ f v1.deref held.deref (by rw [deref_val, hv1]; exact row) (by rwa [deref_val]) as ⟨p, hp⟩
      step with alloc.vec.Vec.push_spec z p (by rw [hz]; dsimp only at lo; omega) as ⟨z1, hz1⟩
      refine ⟨_, rfl, by simp [hback, g1], fun b => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
      by_cases k : b.val = j.val
      · obtain rfl : b = ⟨j.val, jM⟩ := Fin.ext k
        rw [if_pos rfl, if_neg d, if_pos (Nat.lt_succ_self _), List.range_succ, List.map_append, hz1, hz]
        exact old.push (e1 _ ▸ hp)
      · rw [if_neg k, if_congr (show b.val < j.val + 1 ↔ b.val < j.val by omega) rfl rfl]; exact g2 b
  · rintro it it' o e ⟨g1, g2⟩
    simp only [keygen.Party.hand_off_loop3_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rows_ofFn g1 fun b => by simpa only [if_pos (show b.val < n.val from hn ▸ b.2)] using g2 b⟩
/-- The points less their masks at 0, and the masks' points at the holders that are no seeds. -/
theorem mask_all {N n : ℕ} {c : List (Fin N)} (hc : c.Nodup) (h0 : c ≠ []) (x : keygen.Party) (hT : x.committee.threshold.val = c.length)
    (hN : x.committee.holders.val = N) {st : Fin N → ℕ → Fq} {f : ℕ → Fq} (len : Usize) (hl : len.val = n) (hn : n < 2 ^ 30)
    (points zero held : alloc.vec.Vec U32) (rows lists) (streams : alloc.vec.Vec hash.Stream)
    (hp : Holds points.val ((List.range n).map f)) (hz : Holds zero.val (c.map fun b => helperWeight c.toFinset b 0))
    (hr : Rows rows.val (ofFn fun j : Fin N => if j ∈ c then [] else c.map fun b => helperWeight c.toFinset b (helperPt j)))
    (hs : Stand streams.val c (fun j v => st j (Deal.place .mask v)) fun _ => 0) (he : Rows lists.val (ofFn fun _ : Fin N => []))
    (hh : held.val.length = c.length) :
    keygen.Party.hand_off_loop3 x ⟨0#usize, len⟩ points zero rows streams lists held ⦃ p l _ =>
      Holds p.val ((List.range n).map (Deal.masked c.toFinset st f)) ∧ Rows l.val (ofFn fun j => if j ∈ c then [] else
        (List.range n).map fun v => (Deal.maskPoly c.toFinset st v).eval (helperPt j)) ⦄ := by
  unfold keygen.Party.hand_off_loop3
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec hash.Stream × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U32) =>
    (s.1.val.length = n ∧ ∀ v < n, Is s.1.val[v]! (if v < k then Deal.masked c.toFinset st f v else f v)) ∧
    (Stand s.2.1.val c (fun j v => st j (Deal.place .mask v)) fun _ => k) ∧
    Rows s.2.2.1.val (ofFn fun j => if j ∈ c then [] else (List.range k).map fun v => (Deal.maskPoly c.toFinset st v).eval (helperPt j)) ∧
    s.2.2.2.val.length = c.length) _ _ _ _ (by simp)
    ⟨⟨by simpa using hp.length, fun v hv => by simpa using range_get hp hv⟩, hs, by simpa using he, hh⟩ ?_ ?_
  · rintro v it it' ⟨p, a, l, h⟩ hv e ⟨⟨g1, g2⟩, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [keygen.Party.hand_off_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_slice_index]
    step with draw_masks _ hT a h g3 g5 as ⟨a', h', k1, k2⟩
    step with vec_get p v (by omega) as ⟨z, hz'⟩
    have old := g2 v.val (by omega)
    rw [if_neg (lt_irrefl _), ← hz'] at old
    step with mask_dot hc 0 _ zero.deref h'.deref (by rwa [deref_val]) (by rwa [deref_val]) as ⟨d, hd⟩
    step with sub_is old hd as ⟨u, hu⟩
    step as ⟨_, back, _, hback⟩
    step with fill_masks hc h0 _ hN rows l h' k2 (P := fun j v => (Deal.maskPoly c.toFinset st v).eval (helperPt j)) (by omega)
      (fun _ => rfl) hr g4 as ⟨l', hl'⟩
    refine ⟨_, rfl, by simp [hback, g1], fun t ht => ?_, k1, hl', by simpa using k2.length⟩
    dsimp only
    rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
    by_cases k : t = v.val
    · rw [if_pos k, if_pos (by omega), k]; exact hu
    · rw [if_neg k, if_congr (show t < v.val + 1 ↔ t < v.val by omega) rfl rfl]; exact g2 t ht
  · rintro it it' ⟨p, a, l, h⟩ e ⟨⟨g1, g2⟩, g3, g4, g5⟩
    simp only [keygen.Party.hand_off_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_range g1 fun v hv => by simpa only [if_pos (show v < len.val by omega)] using g2 v hv, hl ▸ g4⟩
omit [Wide] X in
theorem bytes_len {a : List U8} {b : Bytes} (h : bytes a = b) : a.length = b.length := by rw [← h, bytes_length]
omit [Wide] X in
theorem handed_lt (w : Member) : w.c.handed < 2 ^ 22 := by have := w.bounds; unfold Committee.handed; omega
omit [Wide] X in
theorem maskSent_le {N : ℕ} (S st n) (j : Fin N) : (Deal.maskSent S st n j).length ≤ n := by
  unfold Deal.maskSent; split <;> simp
variable (hX : Draws X O)
include hX
theorem hand_lists {l : links.Links} (hs : Unmoved O w x) (hm : w.me < w.c.M) (sh : w.c.shared = false)
    (hl : IsLinks w.c.parties l (y.lasting, y.runKey)) (hr : bytes x.rho.val = ofFn y.rho) (ht : Holds x.t.val (ofFn y.t))
    (hk : bytes x.kid.val = ofFn y.kid) (im : Slice U8) (hi : bytes im.val = keyImage y.rho y.t) (o : wire.Writer)
    (ho : o.out.val.length < 2 ^ 40) (points lists) {v} (hv : Holds points.val v)
    (vl : v.length = w.c.handed) {S : Finset (Fin w.c.N)}
    (he : Rows lists.val (ofFn fun j => if j ∈ S then [] else (List.range w.c.handed).map fun u =>
      (Deal.maskPoly S (fun i => y.stream O w w.me (w.c.M + i)) u).eval (helperPt j))) :
    keygen.Party.hand_off_loop4 x ⟨0#usize, x.committee.holders⟩ x.me x.run x.rho x.t x.kid im o l points lists ⦃ o' =>
      bytes o'.out.val = bytes o.out.val ++ (List.finRange w.c.N).flatMap fun i =>
        wire (Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed i) ++ y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid)
          (y.handBody w v (Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed i)) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  have hd := handed_lt w
  have pn : w.c.parties = w.c.M + w.c.N := by simp [Committee.parties, sh]
  have l1 := cells_len hl.1
  have l2 := cells_len hl.2
  generalize hF : (fun i : Fin w.c.N => wire (Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed i) ++
    y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid) (y.handBody w v (Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed i))) = F
  unfold keygen.Party.hand_off_loop4
  refine index_loop _ (fun k (s : wire.Writer × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    bytes s.1.out.val = bytes o.out.val ++ ((List.finRange w.c.N).take k).flatMap F ∧ s.1.out.val.length ≤ 2 ^ 40 + k * 2 ^ 25 ∧
    s.2.val.length = w.c.N ∧ ∀ j : Fin w.c.N, k ≤ j.val → Holds s.2.val[j.val]!.val (if j ∈ S then [] else (List.range w.c.handed).map fun u =>
      (Deal.maskPoly S (fun i => y.stream O w w.me (w.c.M + i)) u).eval (helperPt j))) _ _ _ _ (by simp)
    ⟨by simp, by simp; omega, by simpa using he.length, fun j _ => he.ofFn_get j⟩ ?_ ?_
  · rintro j it it' ⟨u, m⟩ hj e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have jN : j.val < w.c.N := hj.trans_eq sz.1
    have old := g4 ⟨j.val, jN⟩ le_rfl
    simp only [keygen.Party.hand_off_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_slice_index, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨p, hp⟩
    have pv : p.val = w.c.M + j.val := by omega
    step with vec_get l.run p (by omega) as ⟨k, hk'⟩
    have kv : bytes k.val = y.runKey (w.c.M + j.val) := by
      rw [hk', ← pv]; exact cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl.2 (by omega)
    step as ⟨z, back, hz, hback⟩
    rw [← getElem!_pos] at hz
    step with Forms.pad_spec hX k x.run x.me p (by have := hs.me; omega) (by omega) .MaskPad 0 _ true (show Holds _ _ from hz ▸ old) as ⟨s, hs1⟩
    have sent : Holds s.val (Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed ⟨j.val, jN⟩) := by
      convert hs1 using 1
      unfold Deal.maskSent
      split
      · rfl
      · refine List.ext_getElem (by simp) fun u _ _ => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, if_true, Party.stream, kv, hs.run, hs.me, pv, formUse]
    have sl := maskSent_le S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed ⟨j.val, jN⟩
    generalize hM : Deal.maskSent S (fun i => y.stream O w w.me (w.c.M + i)) w.c.handed ⟨j.val, jN⟩ = M at sent sl
    have get : (back ⟨s⟩).val[j.val]! = ⟨s⟩ := by rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_pos rfl]
    have len : (back ⟨s⟩).val.length = w.c.N := by simp [hback, g3]
    step with vec_get _ j (jN.trans_eq len.symm) as ⟨a1, e1⟩
    step
    step with vec_get _ j (jN.trans_eq len.symm) as ⟨a2, e2⟩
    step with put_values_spec u a2.deref (by omega) (by rw [deref_val, e2, get]; exact sent) (by unfold GyreHelped.Small; omega) as ⟨u1, f1⟩
    have m1 := bytes_len f1
    rw [List.length_append, wire_length, bytes_length] at m1
    step with vec_get _ j (jN.trans_eq len.symm) as ⟨a3, e3⟩
    step with hand_body_spec im x.rho x.t.deref points.deref a3.deref (by rw [← bytes_length, hi, keyImage_length]) (by rwa [deref_val]) (by rwa [deref_val])
      (by rw [deref_val, e3, get]; exact sent) ⟨by rw [List.length_ofFn]; decide, by omega, by omega⟩ as ⟨body, f2, f3⟩
    step with vec_get l.lasting p (by omega) as ⟨k2, hk2⟩
    step with seal_mac_spec hX k2 x.run x.me p _ x.kid body.deref (by have := hs.me; omega) (by omega) (by rwa [deref_val]) as ⟨mac, f4⟩
    step as ⟨mac', f5⟩
    step with put_bytes_spec u1 mac'.to_slice (by omega) (by simp) as ⟨u2, f6⟩
    have m2 := bytes_len f6
    rw [List.length_append, bytes_length, bytes_length, to_slice_val, mac'.property] at m2
    refine ⟨_, rfl, ?_, by dsimp only; simp at m2; omega, len, fun i hi => ?_⟩ <;> dsimp only
    · rw [f6, f1, g1, List.take_succ_eq_append_getElem (by simpa using jN), List.flatMap_append, List.flatMap_singleton, List.getElem_finRange,
        ← hF, to_slice_val, f5, f4, deref_val, f2, hk2, cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl.1 (by omega), hr, hk, hs.run,
        hs.me, pv, hi]
      simp only [Fin.cast_mk, hM, List.append_assoc, Party.mac, Party.handBody, if_true, keygen.HAND_STAGE]
      rfl
    · rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_neg (by omega)]
      exact g4 i (by omega)
  · rintro it it' ⟨u, m⟩ e ⟨g1, _⟩
    simp only [keygen.Party.hand_off_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [g1, List.take_of_length_le (by rw [List.length_finRange]; omega)]
theorem party_hand_off (hs : Unmoved O w x) (hm : w.me < w.c.M) (sh : w.c.shared = false) (hl : Linked w y x) (hr : bytes x.rho.val = ofFn y.rho)
    (ht : Holds x.t.val (ofFn y.t)) (hk : bytes x.kid.val = ofFn y.kid) (hg : bytes x.dg.val = y.dg) (h0 : 1280 ≤ x.s.val.length)
    (h1 : Holds (x.s.val.take 1280) (ofFn fun v : Fin (5 * 256) => y.kept v))
    (h2 : BySlot x.sigma.val fun (a : Fin w.c.N) p c => y.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val))
    (im : Slice U8) (hi : bytes im.val = keyImage y.rho y.t) (o : wire.Writer) (ho : o.out.val.length < 2 ^ 20) :
    let S := Deal.maskSeeds w.c.N w.c.T w.me
    let st (i : Fin w.c.N) := y.stream O w w.me (w.c.M + i)
    let v := (List.range w.c.handed).map (Deal.masked S st y.kept)
    x.hand_off im o ⦃ r o' => r = .Ok () ∧ bytes o'.out.val = bytes o.out.val ++ (ofFn y.rho ++ wire (ofFn y.t) ++ y.dg ++ wire v ++
      (List.finRange w.c.N).flatMap fun i => wire (Deal.maskSent S st w.c.handed i) ++
        y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid) (y.handBody w v (Deal.maskSent S st w.c.handed i))) ⦄ := by
  intro S st v
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  have hd := handed_lt w
  have me := hs.me
  obtain ⟨l, el, hl⟩ := hl
  have pn : w.c.parties = w.c.M + w.c.N := by simp [Committee.parties, sh]
  have l2 := cells_len hl.2
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  obtain ⟨c, hc⟩ : ∃ c, c = cycle w.c.N w.me w.c.T := ⟨_, rfl⟩
  have nd : c.Nodup := hc ▸ Forms.cycle_nodup (by omega) b.2.1
  have cl : c.length = w.c.T := hc ▸ Forms.cycle_length (by omega)
  have cS : c.toFinset = S := hc ▸ Forms.cycle_toFinset b.2.1
  have c0 : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  unfold keygen.Party.hand_off
  simp only [links_eq el, branch_Ok, bind_tc_ok, Std.lift]
  step with handed_spec hs.shape as ⟨n, hn⟩
  step as ⟨s, s1, s2⟩
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) (.with_capacity U32 n) s (by simpa using s.property) as ⟨p1, e1⟩
  have hp1 : Holds p1.val ((List.range 1280).map y.kept) := by
    rw [e1, with_capacity_val, List.nil_append, s1, List.slice, List.drop_zero, Nat.sub_zero, n1, ← ofFn_range]; exact h1
  step with handed_values _ _ sz.1 b.2.2.1 h2 p1 hp1 as ⟨p2, hp2⟩
  replace hp2 : Holds p2.val ((List.range w.c.handed).map y.kept) := hp2
  have p2l : p2.val.length = w.c.handed := by rw [hp2.length, List.length_map, List.length_range]
  step with Forms.mask_seeds_spec x.committee.holders x.committee.threshold x.me (by omega) (by omega) (by omega) (by omega) as ⟨seeds, hsd⟩
  replace hsd : nats seeds.val = c.map (·.val) := by
    rw [hsd, hc, Forms.cycle_eq (by omega), Forms.cycle_eq (by omega), List.map_map, List.map_map, sz.2.1]
    exact List.map_congr_left fun t _ => by simp only [Function.comp, sz.1, me]
  have sdl : seeds.val.length = c.length := by rw [← nats_length, hsd, List.length_map]
  step with Forms.mask_tables_spec _ sz.1 b.2.2.1 nd seeds.deref (by rwa [deref_val]) as ⟨zero, rows, hz, hrows⟩
  have rl : rows.val.length = w.c.N := by simpa using hrows.length
  have f1 (a : alloc.vec.Vec hash.Stream) (ha : a.val = []) : keygen.Party.hand_off_loop1 x ⟨0#usize, x.committee.threshold⟩ x.me x.run l seeds a
      ⦃ l' a' => l' = l ∧ Stand a'.val c (fun j u => st j (Deal.place .mask u)) fun _ => 0 ⦄ := by
    unfold keygen.Party.hand_off_loop1
    refine index_loop _ (fun k (a : alloc.vec.Vec hash.Stream) => Stand a.val (c.take k) (fun j u => st j (Deal.place .mask u)) fun _ => 0)
      _ _ _ _ (by simp) ⟨by simp [ha], fun t h => by simp [ha] at h⟩ ?_ ?_
    · intro t it it' a ht' e g
      have tl : t.val < c.length := by omega
      have al := g.1
      rw [List.length_take] at al
      have sv := nats_get hsd (i := t.val) (by simpa using tl)
      rw [List.getD_eq_getElem _ _ (by simpa using tl), List.getElem_map] at sv
      have cb := ((c)[t.val]).2
      simp only [keygen.Party.hand_off_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with vec_get seeds t (by omega) as ⟨i, hi⟩
      rw [← hi] at sv
      step as ⟨p, hp⟩
      have pv : p.val = w.c.M + ((c)[t.val]).val := by omega
      step with vec_get l.run p (by omega) as ⟨k, hk'⟩
      step with Forms.stream_spec hX k x.run x.me p (by omega) (by omega) .Mask 0 as ⟨z, hz'⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ha' ▸ g.push tl ?_⟩
      rw [hk', cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl.2 (by omega), hs.run, me, pv] at hz'
      simpa only [st, Party.stream, if_true, formUse] using hz'
    · intro it it' a e g
      simp only [keygen.Party.hand_off_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by omega)] at g⟩
  step with f1 _ (with_capacity_val _) as ⟨l', streams, e2, hst⟩
  subst e2
  have f2 (a : alloc.vec.Vec (alloc.vec.Vec U32)) (ha : a.val = []) : keygen.Party.hand_off_loop2 ⟨0#usize, x.committee.holders⟩ p2 rows a
      ⦃ a' => Rows a'.val (ofFn fun _ : Fin w.c.N => []) ⦄ := by
    unfold keygen.Party.hand_off_loop2
    refine spec_mono (push_loop _ (fun _ (v : alloc.vec.Vec U32) => v.val = []) _ a ha ?_ ?_)
      fun r h => rows_ofFn (h.1.trans sz.1) fun i => by rw [h.2 i (i.2.trans_eq sz.1.symm)]; rfl
    · intro j it it' a hj e g
      simp only [keygen.Party.hand_off_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with vec_get rows j (by omega) as ⟨r, _⟩
      step as ⟨z, _⟩
      split <;> step as ⟨a', ha'⟩ <;> exact ⟨_, a', with_capacity_val _, ha', rfl⟩
    · intro it it' a e
      simp [keygen.Party.hand_off_loop2.body, e]
  step with f2 _ (with_capacity_val _) as ⟨lists, hlists⟩
  step as ⟨held, hh, hh'⟩
  step with mask_all nd c0 x (by omega) sz.1 p2.len (by rw [vec_len_val, p2l]) (by omega) p2 zero held rows lists streams hp2 hz hrows hst hlists
    (by rw [hh, List.length_replicate]; omega) as ⟨p3, lists', _, k1, k2⟩
  simp only [← List.mem_toFinset, cS] at k1 k2
  simp only [wipe32, bind_tc_ok]
  step
  step with put_bytes_spec o x.rho.to_slice (by omega) (by simp) as ⟨o1, g1⟩
  have m1 := bytes_len g1
  rw [List.length_append, bytes_length, to_slice_val, hr, List.length_ofFn] at m1
  step with put_values_spec o1 x.t.deref (by omega) (by rwa [deref_val]) (by rw [GyreHelped.Small, List.length_ofFn]; decide) as ⟨o2, g2⟩
  have m2 := bytes_len g2
  rw [List.length_append, bytes_length, wire_length, List.length_ofFn] at m2
  step with put_bytes_spec o2 x.dg.to_slice (by omega) (by simp) as ⟨o3, g3⟩
  have m3 := bytes_len g3
  rw [List.length_append, bytes_length, bytes_length, to_slice_val, x.dg.property] at m3
  simp only [UScalar.ofNatCore_val_eq] at m3
  have vl : v.length = w.c.handed := by simp only [v, List.length_map, List.length_range]
  step with put_values_spec (x := v) o3 p3.deref (by omega) (by rwa [deref_val]) (by unfold GyreHelped.Small; omega) as ⟨o4, g4⟩
  have m4 := bytes_len g4
  rw [List.length_append, bytes_length, wire_length, List.length_map, List.length_range] at m4
  step with hand_lists hX hs hm sh hl hr ht hk im hi o4 (by omega) p3 lists' (v := v) k1 vl k2 as ⟨o5, g5⟩
  rw [g5, g4, g3, g2, g1, to_slice_val, to_slice_val, hr, hg]
  simp only [List.append_assoc]
  rfl
variable (hL : Levels)
include hL
theorem last_message_spec (hs : Unmoved O w x) (hm : w.me < w.c.M) (hl : Linked w y x) (hr : bytes x.rho.val = ofFn y.rho)
    (ht : Holds x.t.val (ofFn y.t)) (hk : bytes x.kid.val = ofFn y.kid) (hg : bytes x.dg.val = y.dg) (h0 : 1280 ≤ x.s.val.length)
    (h1 : Holds (x.s.val.take 1280) (ofFn fun v : Fin (5 * 256) => y.kept v))
    (h2 : BySlot x.sigma.val fun (a : Fin w.c.N) p c => y.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val))
    {p} (ep : x.public = some p) (hp : IsPublic p (y.setting w)) :
    x.last_message ⦃ r => ∃ m, r = .Ok m ∧ Sent m (y.last O w) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  have me := hs.me
  obtain ⟨l, el, hl'⟩ := id hl
  have l1 := cells_len hl'.1
  obtain ⟨_, ei, im, rfl, hi⟩ := WP.spec_imp_exists (party_image (y := y) ep hp)
  have small : Small im.deref.val := by rw [GyreHelped.Small, deref_val, ← bytes_length, hi, keyImage_length]; decide
  have f (o : wire.Writer) (ho : bytes o.out.val = [21]) : keygen.Party.last_message_loop ⟨0#usize, x.committee.helpers⟩ x.me x.run x.kid im o l
      ⦃ o' => bytes o'.out.val = 21 :: y.macs O w 2 (ofFn y.kid) (keyImage y.rho y.t) ∧ o'.out.val.length < 2 ^ 20 ⦄ := by
    unfold keygen.Party.last_message_loop
    refine index_loop _ (fun k (s : wire.Writer × links.Links) => s.2 = l ∧ s.1.out.val.length = 1 + 32 * k ∧ bytes s.1.out.val =
      21 :: (List.range k).flatMap fun a => if a = w.me then List.replicate 32 0 else y.mac O w w.me a 2 (ofFn y.kid) (keyImage y.rho y.t)) _ _ _ _ (by simp)
      ⟨rfl, by simpa using bytes_len ho, by simpa using ho⟩ ?_ ?_
    · rintro a it it' ⟨u, l'⟩ ha e ⟨g0, g1, g2⟩
      obtain rfl : l = l' := g0.symm
      dsimp only at g1 g2
      simp only [keygen.Party.last_message_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, Std.lift]
      have mac : (if a = x.me then ok (l, Array.repeat 32#usize 0#u8) else do
          let k ← l.lasting.index_usize a
          let m ← keygen.seal_mac k x.run (x.me, a) keygen.KID_STAGE x.kid im.deref
          ok (l, m)) ⦃ l' m => l' = l ∧ bytes m.val = if a.val = w.me then List.replicate 32 0 else y.mac O w w.me a.val 2 (ofFn y.kid) (keyImage y.rho y.t) ⦄ := by
        split
        · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by scalar_tac), zero_mac]⟩
        · step with vec_get l.lasting a (by omega) as ⟨k, hk'⟩
          step with seal_mac_spec hX k x.run x.me a _ x.kid im.deref (by omega) (by omega) small as ⟨m, hm'⟩
          rw [if_neg (by scalar_tac), hm', hk', cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl'.1 (by omega), hs.run, me, hk, deref_val, hi]
          simp only [Party.mac, if_true, keygen.KID_STAGE]
          rfl
      step with mac as ⟨l', m, e1, e2⟩
      step as ⟨m', e3⟩
      step with put_bytes_spec u m'.to_slice (by omega) (by simp) as ⟨u', e4⟩
      have := bytes_len e4
      rw [List.length_append, bytes_length, bytes_length, to_slice_val, m'.property] at this
      refine ⟨_, rfl, e1, by dsimp only; simp at this; omega, ?_⟩
      dsimp only
      rw [e4, g2, to_slice_val, e3, e2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]
    · rintro it it' ⟨u, l'⟩ e ⟨_, g1, g2⟩
      simp only [keygen.Party.last_message_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      dsimp only at g1 g2
      exact (spec_ok _).2 ⟨_, rfl, by rw [g2, sz.2.2.1]; rfl, by omega⟩
  unfold keygen.Party.last_message
  simp only [ei, branch_Ok, bind_tc_ok]
  step as ⟨o, ho⟩
  simp only [Std.lift, bind_tc_ok]
  step with put_bytes_spec o (Array.make 1#usize [keygen.FINAL]).to_slice (by simp [ho]) (by simp) as ⟨o1, g1⟩
  simp only [links_eq el, branch_Ok, bind_tc_ok]
  step with f o1 (by rw [g1, ho, to_slice_val, made]; simp [keygen.FINAL]; rfl) as ⟨o2, g2, g3⟩
  rw [sz.2.2.2.2.2.2]
  split
  · step as ⟨m, hm'⟩
    refine ⟨m, rfl, ?_⟩
    rw [Sent, hm', g2, Party.last, if_pos ‹_›, List.append_nil]
  · have sh : w.c.shared = false := Bool.eq_false_iff.2 ‹¬ _›
    step with party_hand_off hX hs hm sh hl hr ht hk hg h0 h1 h2 im.deref (by rwa [deref_val]) o2 g3 as ⟨r, o3, e1, e2⟩
    simp only [e1, branch_Ok, bind_tc_ok]
    step as ⟨m, hm'⟩
    refine ⟨m, rfl, ?_⟩
    rw [Sent, hm', e2, g2, Party.last, if_neg ‹_›]
end Refine.GyreHelpedBatch
