import Refine.SeedEngine.Proof.Rings.Words
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.Gr
/-! # Forms and terms modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit

theorem le_wordBits {n : ℕ} (h : n ≤ 64) : n ≤ wordBits n := by unfold wordBits; split <;> omega

namespace Forms
variable {m n c : ℕ}
/-- The words l are m planes of c points y. -/
def Ls (m n c : ℕ) (y : ℕ → GR m n) (l : List U64) : Prop := l.length = m * c ∧ ∀ i < c, laneG m n c l i = y i
theorem Ls.congr {y y' l} (h : Ls m n c y l) (e : ∀ i < c, y i = y' i) : Ls m n c y' l := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem index_lt {d i : ℕ} (hd : d < m) (hi : i < c) : d * c + i < m * c := by
  have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hd)
  rw [Nat.succ_mul] at this
  omega
theorem lane_eq (l : List U64) (i : ℕ) : laneG m n c l i = ∑ d ∈ range m, (((l[d * c + i]!).val : ℕ) : GR m n) * genG m n ^ d := by
  simp only [laneG, along, nats_get]
theorem ringAt_eq (hm : 0 < m) {l w} (h : HasWords l w (m * c)) : ringAt m n l w = laneG m n c (words l w) :=
  funext fun i => by rw [ringAt, h.2, Nat.mul_div_cancel_left _ hm]
theorem ls_zero {l : List U64} (h : l = List.replicate (m * c) 0#u64) : Ls m n c (fun _ => 0) l :=
  ⟨by simp [h], fun i _ => by rw [lane_eq]; exact sum_eq_zero fun d _ => by rw [h, replicate_zero rfl, Nat.cast_zero, zero_mul]⟩
/-- Word by word, r is a plus or minus b. -/
theorem lane_move {r a b : List U64} (σ : GR m n) (h : ∀ j < m * c, (((r[j]!).val : ℕ) : GR m n) = (a[j]!).val + σ * (b[j]!).val) {i : ℕ}
    (hi : i < c) : laneG m n c r i = laneG m n c a i + σ * laneG m n c b i := by
  rw [lane_eq, lane_eq, lane_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun d hd => by rw [h _ (index_lt (mem_range.1 hd) hi)]; ring
theorem cast_add (hn : n ≤ 64) (a b : U64) : (((core.num.U64.wrapping_add a b).val : ℕ) : GR m n) = a.val + 1 * b.val := by
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, one_mul, ← Nat.cast_add]
  exact cast_mod_pow (two_pow_G m hn) _
theorem cast_sub (hn : n ≤ 64) (a b : U64) : (((core.num.U64.wrapping_sub a b).val : ℕ) : GR m n) = a.val + -1 * b.val := by
  have hb : b.val < 2 ^ 64 := b.hBounds
  have e : (((core.num.U64.wrapping_sub a b).val + b.val : ℕ) : GR m n) = a.val := cast_of_modEq (two_pow_G m hn) (by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64]; omega)
  rw [← e]; push_cast; ring

section
variable (hm : 0 < m) (hn : n ≤ 64) (s : store.Store) {y : ℕ → GR m n} (out : Slice U64) (h : Ls m n c y out.val)
include hm hn h
theorem move_loop (σ : GR m n) (op : U64 → U64 → U64) (hop : ∀ a b, (((op a b).val : ℕ) : GR m n) = a.val + σ * b.val)
    (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) (Slice U64))) (x : Slice U64) (a : ℕ)
    (ha : HasWords s.points.val a (m * c)) (ex : x.val = words s.points.val a)
    (hb : ∀ it o, body (it, o) = (do
      let (k, it') ← nextOf it
      match k with
      | none => ok (done o)
      | some i => do
        let u ← Slice.index_usize o i
        let v ← Slice.index_usize x i
        let w ← lift (op u v)
        let o' ← Slice.update o i w
        ok (cont (it', o')))) :
    loop body (⟨0#usize, out.len⟩, out) ⦃ r => Ls m n c (fun i => y i + σ * ringAt m n s.points.val a i) r.val ⦄ := by
  have lx : x.val.length = out.val.length := by rw [ex, ha.2, h.1]
  refine spec_mono (word_loop (·.val) body (fun j u => ((u.val : ℕ) : GR m n) = (out.val[j]!).val + σ * (x.val[j]!).val) out.len out
    (fun i it it' o hi e hl eo => ?_) (fun it it' o e => ?_) (by simp)) fun r k => ⟨k.1.trans h.1, fun i hi => ?_⟩
  · have hi : i.val < out.val.length := by simpa using hi
    simp only [hb, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec o i (hl ▸ hi)) fun u eu => spec_bind (slice_at_spec x i (lx ▸ hi)) fun v ev => ?_
    refine spec_bind (Slice.update_spec o i _ (by simpa [hl] using hi)) fun o' eo' => (spec_ok _).2 ⟨op u v, o', ?_, rfl, by rw [eo', Slice.set_val_eq]⟩
    rw [hop, eu, ev, eo]
  · simp only [hb, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [lane_move σ (fun j hj => k.2.1 j (by simpa [h.1] using hj)) hi, h.2 i hi, ringAt_eq hm ha, ex]
theorem add_wire_spec (w : Option Wire) (hw : ∀ a ∈ w, HasWords s.points.val a.val (m * c)) :
    terms.add_ring_wire s w out ⦃ r => Ls m n c (fun i => y i + w.elim 0 fun a => ringAt m n s.points.val a.val i) r.val ⦄ := by
  unfold terms.add_ring_wire
  cases w with
  | none => exact (spec_ok _).2 (by simpa using h)
  | some a =>
    refine words_at s a (hw a rfl).1 fun x ex => ?_
    exact spec_mono (move_loop hm hn s out h 1 _ (cast_add hn) _ x a.val (hw a rfl) ex fun _ _ => rfl) fun r k => by simpa using k
theorem sub_wire_spec (w : Option Wire) (hw : ∀ a ∈ w, HasWords s.points.val a.val (m * c)) :
    terms.sub_ring_wire s w out ⦃ r => Ls m n c (fun i => y i - w.elim 0 fun a => ringAt m n s.points.val a.val i) r.val ⦄ := by
  unfold terms.sub_ring_wire
  cases w with
  | none => exact (spec_ok _).2 (by simpa using h)
  | some a =>
    refine words_at s a (hw a rfl).1 fun x ex => ?_
    exact spec_mono (move_loop hm hn s out h (-1) _ (cast_sub hn) _ x a.val (hw a rfl) ex fun _ _ => rfl) fun r k => by
      simpa [sub_eq_add_neg] using k
end

section
variable (W : Words64) {e : small.Small} (he : IsSmall e m) (n : Usize) (hn : n.val < 64) (s : store.Store)
include W he hn
theorem products_spec (f : Form) (hf : ∀ w ∈ formWires f, HasWords s.points.val w (m * c)) {y} (out : Slice U64) (h : Ls m n.val c y out.val) :
    terms.add_ring_products e s f n out ⦃ r => Ls m n.val c (fun i => y i +
      (f.products.val.map fun a => ringAt m n.val s.points.val a.1.val i * ringAt m n.val s.points.val a.2.val i).sum) r.val ⦄ := by
  have hm : 0 < m := by have := he.1.bounds.1; omega
  unfold terms.add_ring_products terms.add_ring_products_loop
  refine index_loop _ (fun k (o : Slice U64) => Ls m n.val c (fun i => y i + ((f.products.val.take k).map fun a =>
    ringAt m n.val s.points.val a.1.val i * ringAt m n.val s.points.val a.2.val i).sum) o.val) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro t it it' o ht k ho
    have ht : t.val < f.products.val.length := by simpa using ht
    obtain ⟨m1, m2⟩ := product_wires ht
    simp only [terms.add_ring_products_loop.body, k, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a, b⟩ ea
    rw [← ea] at m1 m2
    refine words_at s a (hf _ m1).1 fun x ex => spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a', b'⟩ ea'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea'.trans ea.symm)
    refine words_at s b' (hf _ m2).1 fun z ez => ?_
    refine spec_bind (Polys.add_product_spec W e he n o x z ho.1 (ex ▸ (hf _ m1).2) (ez ▸ (hf _ m2).2)) fun o' ho' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ho'.1, fun i hi => ?_⟩
    rw [ho'.2 _ (le_wordBits hn.le) i hi, ho.2 i hi, ex, ez, ← ringAt_eq hm (hf _ m1), ← ringAt_eq hm (hf _ m2)]
    simp only [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, add_assoc, ← ea]
  · intro it it' o k ho
    simp only [terms.add_ring_products_loop.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

omit W he hn in
/-- s' is s with one more entry for a star, if there is one. -/
def Kept (m n c : ℕ) (s s' : store.Store) (star : Option (Wire × Wire)) : Prop := ∃ new, s' = { s with stars := s'.stars } ∧
  s'.stars.val = s.stars.val ++ new ∧ List.Forall₂ (fun e a => KeptStar m n s.points.val c a e) new star.toList
theorem put_star_spec (star : Option (Wire × Wire)) (hs : s.stars.val.length < 2 ^ 60)
    (hv : ∀ a ∈ star, 256 ∣ c ∧ ∃ p, 0 < p ∧ p * c < cap ∧ 256 * p < cap ∧
      HasWords s.points.val a.2.val (m * (256 * p)) ∧ HasWords s.points.val a.1.val (m * (p * c)))
    (out : Slice U64) (h : Ls m n.val c (fun _ => 0) out.val) :
    terms.put_star e s star n out ⦃ s' r => Kept m n.val c s s' star ∧ Ls m n.val c (fun i => star.elim 0 fun a => starAt (polys m s.points.val a)
      (ringAt m n.val s.points.val a.1.val) (ringAt m n.val s.points.val a.2.val) (i / 256) (i % 256)) r.val ⦄ := by
  have hm : 0 < m := by have := he.1.bounds.1; omega
  have M := umax W
  unfold terms.put_star
  match star, hv with
  | none, _ => exact (spec_ok _).2 ⟨⟨[], rfl, by simp, .nil⟩, h⟩
  | some (a, b), hv =>
    obtain ⟨hc, p, hp, -, -, h2, h1⟩ := hv _ rfl
    dsimp only at h1 h2 ⊢
    have ep : polys m s.points.val (a, b) = p := by rw [polys, h2.2, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ (by norm_num)]
    refine words_at s a h1.1 fun x ex => words_at s b h2.1 fun z ez => ?_
    refine spec_bind (Polys.star_spec W e he n x z hp hc (ez ▸ h2.2) (ex ▸ h1.2)) fun v ⟨l, u, k⟩ => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [l, h.1])) fun o eo => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t et => (spec_ok _).2 ⟨⟨_, rfl, et, .cons ⟨rfl, v, rfl, l, u, ?_⟩ .nil⟩, ?_⟩
    · intro i hi
      rw [k _ le_rfl i hi, ep, ringAt_eq hm h1, ringAt_eq hm h2, ex, ez]
    · rw [eo, deref_val]
      refine ⟨l, fun i hi => ?_⟩
      simp only [k _ (le_wordBits hn.le) i hi, Option.elim, ep, ringAt_eq hm h1, ringAt_eq hm h2, ex, ez]
theorem put_form_spec (t : Step) (hs : s.stars.val.length < 2 ^ 60) (ht : RingThere m s.points.val t)
    (out : Slice U64) (h : Ls m n.val t.count.val (fun _ => 0) out.val) :
    terms.put_ring_form e s t.form n out ⦃ s' r => Kept m n.val t.count.val s s' (starOf t) ∧ Ls m n.val t.count.val
      (fun i => t.form.elim 0 (formAt (ringAt m n.val s.points.val) (polys m s.points.val) · i)) r.val ⦄ := by
  have hm : 0 < m := by have := he.1.bounds.1; omega
  obtain ⟨-, h2, h3⟩ := ht
  unfold terms.put_ring_form
  unfold starOf at h3 ⊢
  generalize t.form = form at h2 h3 ⊢
  match form, h2, h3 with
  | none, _, _ => exact (spec_ok _).2 ⟨⟨[], rfl, by simp, .nil⟩, h⟩
  | some f, h2, h3 =>
    refine spec_bind (put_star_spec W he n hn s f.star hs h3 out h) ?_
    rintro ⟨s', o⟩ ⟨k, ho⟩
    have e : s'.points = s.points := by obtain ⟨_, e, -⟩ := k; rw [e]
    refine spec_bind (products_spec W he n hn s' f (e ▸ h2 f rfl) o ho) fun o1 h1 => ?_
    refine spec_bind (add_wire_spec hm hn.le s' o1 h1 f.linear fun a ha => e ▸ h2 f rfl _ (linear_wire ha)) fun o2 h2 => ?_
    rw [e] at h2
    exact (spec_ok _).2 ⟨k, h2.congr fun i _ => by simp only [Option.elim, formAt]⟩
end
end Forms
open Forms

theorem ringForms (W : Words64) (e m) (s : store.Store) (t : Step) (n : Usize) (he : IsSmall e m) (hn : n.val < 64) (hc : t.count.val < cap)
    (hs : s.stars.val.length < 2 ^ 60) (ht : RingThere m s.points.val t) : terms.ring_form e s t n ⦃ r s' =>
    r.val.length = m * t.count.val ∧ Under n.val r.val ∧ Starred m s s' [(n.val, t)] ∧ ∀ i < t.count.val,
      laneG m n.val t.count.val r.val i = maskedAt (ringAt m n.val s.points.val) (polys m s.points.val) t i ⦄ := by
  have M := umax W
  have hm := he.1.bounds
  have big : m * t.count.val ≤ 8 * t.count.val := Nat.mul_le_mul_right _ hm.2.1
  rw [cap_eq] at hc
  unfold terms.ring_form
  refine spec_bind (Usize.mul_spec (x := e.m) (y := t.count) (by rw [he.2.1]; omega)) fun i ei => ?_
  refine spec_bind (fromElem_spec _ _ rfl i) fun z ez => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (put_form_spec W he n hn s t hs ht _ (ls_zero (by rw [← he.2.1, ← ei]; exact ez))) ?_
  rintro ⟨s', o⟩ ⟨⟨new, k1, k2, k3⟩, ho⟩
  have e : s'.points = s.points := by rw [k1]
  refine spec_bind (sub_wire_spec (by omega) hn.le s' o ho t.mask (e ▸ ht.1)) fun o1 h1 => spec_bind (lifts_holds.1 _ n hn) fun o2 h2 => ?_
  have l : o2.val.length = o1.val.length := by simpa using congrArg List.length h2
  refine (spec_ok _).2 ⟨l.trans h1.1, fun x hx => ?_, ⟨new, k1, k2, ?_⟩, fun i hi => ?_⟩
  · obtain ⟨a, -, ea⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := (·.val)) hx : x.val ∈ (nats o1.val).map (· % 2 ^ n.val))
    exact ea ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  · cases c : starOf t <;> rw [c] at k3
    · simpa [c] using k3
    · obtain ⟨_, _, h, h', rfl⟩ := List.forall₂_cons_right_iff.1 k3
      cases h'
      simpa [c] using h
  · rw [e] at h1
    refine Eq.trans ?_ (h1.2 i hi)
    refine along_congr _ fun d hd => ?_
    have lt : d * t.count.val + i < (nats o1.val).length := by rw [nats_length, h1.1]; exact index_lt hd hi
    show (((nats o2.val)[_]! : ℕ) : GR m n.val) = _
    rw [h2, getElem!_pos (List.map _ (nats o1.val)) _ (by simpa using lt), List.getElem_map, cast_mod_pow (two_pow_G m le_rfl),
      getElem!_pos (nats o1.val) _ lt]

theorem coords_elL {n : ℕ} (hn : 1 ≤ n) {r : Array U64 256#usize} {y} (h : IsL n r y) : coordsL n y = nats r.val := by
  rw [← h.2]
  exact coordsOn_along (monic_L n) (degree_L hn) ((nats_length _).trans r.property) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h.1 a ha
theorem weighsL (W : Words64) (x mask : Slice lam.Lam) (w : lam.Lam) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64) (hl : x.val.length < cap)
    (hm : mask.val = [] ∨ mask.val.length = x.val.length) : terms.weigh_l x mask w n ⦃ r => ∃ v, r = .Wide v n ∧ nats v.val =
    (List.range x.val.length).flatMap fun i => coordsL n.val
      (((x.val.map (elL n.val)).getD i 0 - (mask.val.map (elL n.val)).getD i 0) * elL n.val w) ⦄ := by
  have M := umax W
  have get : ∀ (l : List lam.Lam) i (h : i < l.length), elL n.val l[i] = (l.map (elL n.val)).getD i 0 := fun l i h => by
    simp [List.getD_eq_getElem?_getD, h]
  rw [cap_eq] at hl
  unfold terms.weigh_l
  refine spec_bind (Usize.mul_spec (x := 256#usize) (y := x.len) (by simp; omega)) fun _ _ => ?_
  refine spec_bind (Pₘ := fun v => nats v.val = (List.range x.val.length).flatMap fun i => coordsL n.val
    (((x.val.map (elL n.val)).getD i 0 - (mask.val.map (elL n.val)).getD i 0) * elL n.val w)) ?_ fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
  unfold terms.weigh_l_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val.length = 256 * k ∧ nats o.val = (List.range k).flatMap fun i => coordsL n.val
    (((x.val.map (elL n.val)).getD i 0 - (mask.val.map (elL n.val)).getD i 0) * elL n.val w)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' o hi e ⟨l, h⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [terms.weigh_l_loop.body, e, bind_tc_ok]
    refine spec_bind (core.slice.Slice.is_empty_spec mask) fun b hb => ?_
    refine spec_bind (Pₘ := fun v => elL n.val v = (x.val.map (elL n.val)).getD i.val 0 - (mask.val.map (elL n.val)).getD i.val 0) ?_
      fun v hv => ?_
    · split <;> rename_i c
      · have : mask.val = [] := by simpa [hb] using c
        exact spec_mono (Slice.index_usize_spec x i hi) fun r er => by rw [er, get, this]; simp
      · have : mask.val.length = x.val.length := hm.resolve_left (by simpa [hb] using c)
        refine spec_bind (Slice.index_usize_spec x i hi) fun a ea => spec_bind (Slice.index_usize_spec mask i (hi.trans_eq this.symm)) fun b eb => ?_
        exact spec_mono (Polys.lam_minus a b n hn) fun r k => by rw [k.2, ea, eb, get, get]
    refine spec_bind (Polys.lam_times v w n hn) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    have lu : u.val.length = 256 := u.property
    refine spec_bind (extend_spec' core.clone.CloneU64 (fun _ => rfl) o _ (by simp [lu]; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simp [eo, lu]; omega
    · rw [eo, nats_append, h, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hv, coords_elL h1 hu]; simp
  · rintro it it' o e ⟨-, h⟩
    simp only [terms.weigh_l_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem ringForms_holds : RingForms := ringForms
theorem weighsL_holds : WeighsL := weighsL

end Refine.SeedEngine.Batch.Words.Rings
