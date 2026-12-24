import Refine.GyreHelped.Proof.HandShown
/-! # Labels, streams, MACs and interpolation -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem each_ok {Z : Type} {f : Z → Result Z} {d : Z} (h : ∀ x, f x = ok d) :
    ∀ l : List Z, zeroize.each f l = ok ⟨List.replicate l.length d, by simp⟩
  | [] => rfl
  | x :: l => by simp only [zeroize.each, h, each_ok h l, bind_tc_ok]; rfl
theorem wipe_vec {Z : Type} {inst : zeroize.Zeroize Z} {d : Z} (h : ∀ x, inst.zeroize x = ok d) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v = ok (alloc.vec.Vec.new Z) := by
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, each_ok h, bind_tc_ok]
theorem wipe_words (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (gyre_helped.zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v = ok (alloc.vec.Vec.new U32) := wipe_vec (d := 0#u32) (fun _ => rfl) v
theorem wipe_elems (v : alloc.vec.Vec (extension.Ext 11#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (gyre_helped.zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v = ok (alloc.vec.Vec.new _) :=
  wipe_vec (fun _ => rfl) v
theorem holds_range {l : List U32} {n : ℕ} {f : ℕ → Fq} (hl : l.length = n) (h : ∀ i < n, Is l[i]! (f i)) :
    Holds l ((List.range n).map f) :=
  holds_iff.2 ⟨by simp [hl], fun i hi => by simpa using h i (by simpa using hi)⟩
theorem _root_.Refine.GyreHelped.Holds.range_get {l : List U32} {n : ℕ} {f : ℕ → Fq} (h : Holds l ((List.range n).map f)) {i : ℕ} (hi : i < n) : Is l[i]! (f i) := by
  have := h.get (i := i) (by simpa using hi)
  rwa [List.getElem_map, List.getElem_range] at this
theorem _root_.Refine.GyreHelped.Holds.range_len {l : List U32} {n : ℕ} {f : ℕ → Fq} (h : Holds l ((List.range n).map f)) : l.length = n := by
  simpa using h.length

section Oracles
variable [Wide] [X : Ext] {O : Oracles} (hX : Plays X O)
include hX
theorem label_of_spec {P : Setting} {p x r} (rid) (shown : Slice U8) (hp : IsPublic p P) (hx : IsRequest x r) (h : r.Fits)
    (hs : Small shown.val) : hand_off.label_of p rid x shown ⦃ l => bytes l.val = ofFn (labelOf O P (bytes rid.val) r (bytes shown.val)) ⦄ := by
  unfold hand_off.label_of hash.digest
  simp only [Std.lift, bind_tc_ok]
  step with encode_spec hx h as ⟨v, hv⟩
  generalize hs4 : Array.to_slice (Array.make 4#usize _ _) = s4
  have e4 : s4.val = [p.kid.to_slice, rid.to_slice, v.deref, shown] := by rw [← hs4]; rfl
  have lv := Request.bytes_length h
  rw [← hv, bytes_length] at lv
  refine spec_mono (hX.digest _ s4 ⟨by simp [Small], ?_⟩) fun l hl => ?_
  · simp only [e4, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · simp [Small]
    · simp [Small]
    · simp only [Small, deref_val]; omega
    · exact hs
  · rw [hl, labelOf, e4, ← hp.kid, ← hv]
    congr 2
    simp [parts]
omit [Wide] in
theorem masks_spec (k) (a j : U32) (l : Array U8 64#usize) {d : Dig} (g : U32) {y : Fq} (n : Usize) (hl : bytes l.val = ofFn d)
    (hg : Is g y) (hn : n.val < 2 ^ 32) :
    hand_off.masks k a j l g n ⦃ r => Holds r.val ((List.range n.val).map (masks O (bytes k.val) a.val j.val d y)) ⦄ := by
  unfold hand_off.masks hash.values
  simp only [Std.lift, bind_tc_ok]
  generalize hs : Array.to_slice (Array.make 5#usize _ _) = s
  have e : s.val = [k.to_slice, (core.num.U32.to_le_bytes a).to_slice, (core.num.U32.to_le_bytes j).to_slice, l.to_slice,
    (core.num.U32.to_le_bytes g).to_slice] := by rw [← hs]; rfl
  refine spec_mono (hX.values _ s n ⟨by simp [Small], ?_⟩ hn) fun r hr => ?_
  · simp only [e, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp [Small]
  · rw [masks, ← hl, ← hg, ← u32_to_le, ← u32_to_le, ← u32_to_le]
    rw [e] at hr
    convert hr using 3
    · decide
    · simp [parts]
omit [Wide] in
theorem mac_spec (k) (a j : U32) (l : Array U8 64#usize) {d : Dig} (hl : bytes l.val = ofFn d) :
    hand_off.mac k a j l ⦃ r => bytes r.val = mac O (bytes k.val) a.val j.val d ⦄ := by
  unfold hand_off.mac hash.short
  simp only [Std.lift, bind_tc_ok]
  generalize hs : Array.to_slice (Array.make 4#usize _ _) = s
  have e : s.val = [k.to_slice, (core.num.U32.to_le_bytes a).to_slice, (core.num.U32.to_le_bytes j).to_slice, l.to_slice] := by
    rw [← hs]; rfl
  refine spec_mono (hX.short _ s ⟨by simp [Small], ?_⟩) fun r hr => ?_
  · simp only [e, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [Small]
  · rw [mac, ← hl, ← u32_to_le, ← u32_to_le, hr, e]
    congr 2
    simp [parts]
end Oracles

theorem combine_spec (w : Slice U32) (parts : Slice (alloc.vec.Vec U32)) (a n : Usize) (x : ℕ → Fq) (v : ℕ → ℕ → Fq)
    (hw : ∀ i < w.val.length, Is w.val[i]! (x i)) (hl : w.val.length ≤ parts.val.length)
    (hp : ∀ i < w.val.length, a.val + n.val ≤ parts.val[i]!.val.length ∧ ∀ c < n.val, Is parts.val[i]!.val[a.val + c]! (v i c)) :
    hand_off.combine w parts a n ⦃ r => Holds r.val ((List.range n.val).map fun c => ∑ i ∈ range w.val.length, x i * v i c) ⦄ := by
  unfold hand_off.combine hand_off.combine_loop0
  refine spec_mono (push_loop _ (fun c y => Is y (∑ i ∈ range w.val.length, x i * v i c)) _ _ (by simp) ?_ ?_)
    fun r h => holds_range h.1 h.2
  · intro c it it' o hc e ho
    simp only [hand_off.combine_loop0.body, e, bind_tc_ok]
    have inner : hand_off.combine_loop0_loop0 ⟨0#usize, w.len⟩ w parts a c 0#u64 ⦃ s =>
        s.val < 2 ^ 52 ∧ (s.val : Fq) = ∑ i ∈ range w.val.length, x i * v i c.val ⦄ := by
      unfold hand_off.combine_loop0_loop0
      refine index_loop _ (fun k (s : U64) => s.val < 8380417 + k % 32 * 8380417 ^ 2 ∧ (s.val : Fq) = ∑ i ∈ range k, x i * v i c.val)
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' s hi e ⟨h1, h2⟩
        have hi : i.val < w.val.length := by simpa using hi
        obtain ⟨p1, p2⟩ := hp i hi
        simp only [hand_off.combine_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step with slice_at w i hi as ⟨u, hu⟩
        step as ⟨u1, hu1⟩
        step with slice_at parts i (by omega) as ⟨t, ht⟩
        rw [← ht] at p1 p2
        step as ⟨b, hb⟩
        step with vec_at t b (by omega) as ⟨z, hz⟩
        step as ⟨z1, hz1⟩
        have k1 : Is u (x i) := hu ▸ hw i hi
        have k2 : Is z (v i c) := by rw [hz, hb]; exact p2 c hc
        have l1 : u.val < 8380417 := k1.lt
        have l2 : z.val < 8380417 := k2.lt
        have e1 : u1.val = u.val := by rw [hu1]; simp
        have e2 : z1.val = z.val := by rw [hz1]; simp
        have l3 : u1.val * z1.val < 8380417 ^ 2 := by rw [e1, e2, sq]; exact Nat.mul_lt_mul'' l1 l2
        step as ⟨m, hm⟩
        step as ⟨s1, hs1⟩
        step as ⟨r, hr⟩
        have c1 : (s1.val : Fq) = ∑ i ∈ range (i.val + 1), x i * v i c.val := by
          rw [sum_range_succ, ← h2, hs1, hm, e1, e2, Nat.cast_add, Nat.cast_mul, k1.cast, k2.cast]
        split
        · step with Mldsa.reduce_spec s1 (by omega) as ⟨y, hy⟩
          step as ⟨y1, hy1⟩
          have e3 : y1.val = s1.val % 8380417 := by rw [hy1]; simpa using hy
          exact ⟨_, rfl, by omega, by rw [e3, ← c1]; exact ZMod.natCast_mod _ q⟩
        · have : r.val ≠ 31 := by scalar_tac
          exact ⟨_, rfl, by omega, c1⟩
      · intro it it' s e ⟨h1, h2⟩
        simp only [hand_off.combine_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, by omega, by simpa using h2⟩
    step with inner as ⟨s, hs1, hs2⟩
    step with Mldsa.reduce_spec s hs1 as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    exact ⟨y, o', by rw [Is, ← hs2, hy, ZMod.val_natCast], ho', rfl⟩
  · intro it it' x e
    simp [hand_off.combine_loop0.body, e]

theorem prod_erase_at {α : Type} [DecidableEq α] {A : List α} (h : A.Nodup) (f : α → Fq) (i : Fin A.length) :
    ∏ j ∈ univ.erase i, f A[j] = ∏ b ∈ A.toFinset.erase A[i], f b := by
  refine prod_bij (fun j _ => A[j]) (fun j hj => ?_) (fun j _ j' _ e => ?_) (fun b hb => ?_) fun _ _ => rfl
  · exact mem_erase.2 ⟨fun e => (mem_erase.1 hj).1 (List.nodup_iff_injective_get.1 h e), by simp⟩
  · exact List.nodup_iff_injective_get.1 h e
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 (mem_erase.1 hb).2)
    exact ⟨⟨j, hj⟩, mem_erase.2 ⟨fun e => (mem_erase.1 hb).1 (by rw [← e]; rfl), mem_univ _⟩, rfl⟩
theorem sum_toFinset_at {α M : Type} [DecidableEq α] [AddCommMonoid M] {A : List α} (h : A.Nodup) (f : α → M) :
    ∑ b ∈ A.toFinset, f b = ∑ j : Fin A.length, f A[j] := by
  rw [List.sum_toFinset f h, ← Fin.sum_univ_fun_getElem]; rfl

/-- The rows `r` hold the Lagrange weights of the senders `A` at the lanes. -/
def Weights (P : Setting) (A : List (Fin P.m)) (r : List (alloc.vec.Vec U32)) : Prop := r.length = P.k ∧ ∀ s : Fin P.k,
  Holds r[s.val]!.val (ofFn fun i : Fin A.length => Handoff.lagrange P.points A.toFinset s A[i])

theorem lane_weights_spec {P : Setting} {A : List (Fin P.m)} (v : Slice U32) (k : Usize) (hv : nats v.val = A.map Fin.val)
    (hA : A.Nodup) (hk : k.val = P.k) : hand_off.lane_weights v k ⦃ r => Weights P A r.val ⦄ := by
  unfold hand_off.lane_weights hand_off.lane_weights_loop0 hand_off.lane_weights_loop1
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := P.helpers
  have lv : v.val.length = A.length := by simpa using congrArg List.length hv
  have at' (i : ℕ) (hi : i < A.length) : v.val[i]!.val = A[i].val := by
    have := congrArg (·[i]?) hv
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (lv ▸ hi : i < v.val.length),
      Option.map_some, Option.some.injEq] at this
    rwa [getElem!_pos v.val i (lv ▸ hi)]
  refine spec_bind (push_loop _ (fun i y => ∀ h : i < A.length, Is y (P.points.helper A[i])) _ _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi e ho
    have hi : i.val < A.length := by simpa [lv] using hi
    simp only [hand_off.lane_weights_loop0.body, e, bind_tc_ok]
    step with slice_at v i (by omega) as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    have e1 : u1.val = A[i.val].val := by rw [hu1, ← at' i hi, hu]; simp
    step with point_spec u1 (by have := A[i.val].2; omega) as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    exact ⟨y, o', fun _ => by rw [e1] at hy; exact hy, ho', rfl⟩
  · intro it it' x e
    simp [hand_off.lane_weights_loop0.body, e]
  intro nodes hn
  refine spec_bind (push_loop _ (fun i y => Is y (-(i : Fq))) _ _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [hand_off.lane_weights_loop1.body, e, bind_tc_ok]
    step with lane_spec i (by omega) as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    exact ⟨y, o', hy, ho', rfl⟩
  · intro it it' x e
    simp [hand_off.lane_weights_loop1.body, e]
  intro targets ht
  have h1 : Holds nodes.val (A.map P.points.helper) := holds_iff.2 ⟨by simpa [lv] using hn.1, fun i hi => by
    have hi : i < A.length := by simpa using hi
    simpa using hn.2 i (by simpa [lv] using hi) hi⟩
  have h2 : Holds targets.val (ofFn P.points.lane) := holds_ofFn (ht.1.trans hk) fun i => ht.2 i (by omega)
  refine spec_mono (weights_spec _ _ h1.deref h2.deref fun a ha hb => ?_) fun r hr => ?_
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨b, -, e⟩ := List.mem_map.1 hb
    exact P.points.apart b s e
  · obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 hr
    rw [List.length_ofFn] at l1
    refine ⟨l1, fun s => ?_⟩
    have := l2 s (by omega) (by simp)
    rw [getElem!_pos r.val s.val (by omega)]
    refine cast (congrArg (Holds _) ?_) this
    symm
    refine List.ext_getElem (by simp) fun i i1 i2 => ?_
    have i3 : i < A.length := by simpa using i1
    simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.getElem_fin, List.getElem_map, Handoff.lagrange]
    refine (prod_erase_at hA (fun b => (P.points.lane s - P.points.helper b) * (P.points.helper A[i] - P.points.helper b)⁻¹)
      ⟨i, i3⟩).symm.trans ?_
    refine prod_bij (fun j _ => Fin.cast (List.length_map _).symm j) (fun j hj => ?_) (fun j _ j' _ e => ?_) (fun b hb => ?_) fun _ _ => rfl
    · simpa [Fin.ext_iff] using hj
    · simpa [Fin.ext_iff] using e
    · exact ⟨Fin.cast (List.length_map _) b, by simpa [Fin.ext_iff] using hb, rfl⟩

/-- Interpolation at lane `s` of the values `v b c` that the part of sender `b` holds from place `a` on. -/
theorem interpolate_spec {P : Setting} {A : List (Fin P.m)} {r} (hr : Weights P A r) (hA : A.Nodup) (s : Fin P.k)
    (parts : Slice (alloc.vec.Vec U32)) (a n : Usize) (v : Fin P.m → ℕ → Fq) (hl : parts.val.length = A.length)
    (hp : ∀ i (hi : i < A.length), a.val + n.val ≤ parts.val[i]!.val.length ∧ ∀ c < n.val, Is parts.val[i]!.val[a.val + c]! (v A[i] c)) :
    hand_off.combine r[s.val]!.deref parts a n ⦃ x =>
      Holds x.val ((List.range n.val).map fun c => ∑ b ∈ A.toFinset, Handoff.lagrange P.points A.toFinset s b * v b c) ⦄ := by
  have h := hr.2 s
  have lw : r[s.val]!.deref.val.length = A.length := by rw [deref_val]; exact h.len
  refine spec_mono (combine_spec _ parts a n (fun i => if h : i < A.length then Handoff.lagrange P.points A.toFinset s A[i] else 0)
    (fun i c => if h : i < A.length then v A[i] c else 0) (fun i hi => ?_) (by omega) fun i hi => ?_) fun x hx => ?_
  · have hi : i < A.length := by omega
    rw [dif_pos hi, deref_val]; exact h.ofFn_get ⟨i, hi⟩
  · have hi : i < A.length := by omega
    simp only [dif_pos hi]; exact hp i hi
  · convert hx using 3
    rw [sum_toFinset_at hA, lw, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [dif_pos i.2]; rfl
end Refine.GyreHelped.Hand
