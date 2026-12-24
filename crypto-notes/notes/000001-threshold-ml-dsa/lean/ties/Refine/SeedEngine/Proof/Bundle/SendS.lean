import Refine.SeedEngine.Proof.Bundle.SendQ
import Refine.SeedEngine.Proof.Bundle.CoverS
/-! # The bundle of residues modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Finset Residue Classical
namespace Shorts
open Residues (ring_spec wipe_values)
variable {P : Plan} {s : store.Store} {x : Mem} {c : ℕ}

theorem res_getD (l : List U32) (i : ℕ) : resS l[i]! = (l.map resS).getD i 0 := by
  by_cases h : i < l.length
  · simp [h]
  · rw [resS_past (by omega), List.getD_eq_default _ _ (by simpa using h)]
theorem sub_getD {a b : List Fs} (h : a.length = b.length) (i : ℕ) :
    (List.zipWith (· + ·) a (b.map (- ·))).getD i 0 = a.getD i 0 - b.getD i 0 := by
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi), List.getElem_zipWith,
      List.getElem_map, sub_eq_add_neg]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), sub_zero]

theorem add_form_spec {y : Fs} (W : Words64) {p : ℕ} (h : Regular P) (hs : Stands P s x) (hp : p < P.steps.val.length)
    (hr : (step P p).ring = .Short) (hf : (step P p).form.isSome) (ht : Sendable x.points (step P p) .none) (sum : Slice U32) (a : U32)
    (ha : IsS a y) (hq : RedS sum.val) (hl : (step P p).count.val ≤ sum.val.length) :
    (masked x.points (step P p) .none).ss.length = (step P p).count.val ∧
    bundle.Field.add_form ⟨true⟩ sum s (step P p) a ⦃ r => r.val.length = sum.val.length ∧ RedS r.val ∧
      ∀ i : ℕ, resS r.val[i]! = resS sum.val[i]! + y * (masked x.points (step P p) .none).ss.getD i 0 ⦄ := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨tm, tf⟩ := ht
  rw [ef] at tf
  have pts := Terms.points_of_spec W h hs hp ef (by simp [hr]) (.inr (.inl hr)) fun a ha =>
    tf a ((List.mem_append.1 ha).elim (fun c => List.mem_append_left _ (List.mem_append_left _ c)) (List.mem_append_right _))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmask, -⟩ := h.steps p hp
  generalize step P p = t at *
  rw [hr] at pts hmask
  obtain ⟨_, -, hv, th⟩ := spec_imp_exists pts
  have has := (hv.has th).2
  unfold bundle.Field.add_form
  simp only [masked, ef, Option.elim_some]
  have first : ∀ {β : Type} (k : Slice U32 → Result β) (post : β → Prop), (∀ u : Slice U32, u.val.length = sum.val.length → RedS u.val →
      (∀ i : ℕ, resS u.val[i]! = resS sum.val[i]! + y * (pointsAt x.points t f).ss.getD i 0) → k u ⦃ post ⦄) →
      (do let d ← terms.points_of s t; let l ← store.Data.residues d; let u ← bundle.Field.add_scaled ⟨true⟩ sum l a; k u) ⦃ post ⦄ := by
    intro β k post hk
    refine spec_bind pts fun d ⟨hd, _⟩ => spec_bind (residues_spec d) fun l hl' => ?_
    obtain ⟨e1, e2, e3⟩ := hd.tenIn
    rw [← hl'] at e1 e2 e3
    refine spec_bind (field_scaledS_spec sum l a ha hq e2 ((e3 has.there).trans_le hl)) fun u ⟨u1, u2, u3⟩ => hk u u1 u2 fun i => ?_
    rw [u3, res_getD l.val, e1]
  cases em : t.mask with
  | none => exact ⟨has.2, first _ _ fun u u1 u2 u3 => (spec_ok _).2 ⟨u1, u2, u3⟩⟩
  | some w =>
    have hw := (hmask w em).1
    have hm : (x.points w.val).Has .Short t.count.val := hw.2.2 ▸ Terms.lanesShort.wire hs hw.1 hw.2.1 (tm w em)
    refine ⟨(has.add hm.neg).2, first _ _ fun u u1 u2 u3 => ?_⟩
    refine spec_bind (point_is hs w hw.1) fun d hd => spec_bind (residues_spec d) fun l hl' => ?_
    rw [hw.2.1, hw.2.2] at hd
    obtain ⟨e1, e2, e3⟩ := hd.tenIn
    rw [← hl'] at e1 e2 e3
    simp only [bundle.Field.sub, if_true]
    refine spec_bind (fp.sub_spec _ _ (isS_of_val (n := 0) rfl (by norm_num)) ha) fun b hb => ?_
    refine spec_mono (field_scaledS_spec u l b hb u2 e2 (by rw [e3 hm.there, u1]; exact hl)) fun v ⟨v1, v2, v3⟩ => ⟨v1.trans u1, v2, fun i => ?_⟩
    rw [v3, u3, res_getD l.val, e1, Option.elim_some, Vec.sub, has.1, hm.1]
    show _ = _ + _ * (List.zipWith _ _ _).getD i 0
    rw [sub_getD (has.2.trans hm.2.symm)]
    simp only [Vec.ss]
    push_cast; ring

theorem factor_spec {β : Type} (t : keys.Terms) (h : Valid t) (u : Usize) (hu : u.val < t.slots.val) (a : U32) {y : Fs} (ha : IsS a y)
    {k : U32 → Result β} {post : β → Prop} (hk : ∀ b, IsS b (indicator t.slots.val slotS u.val y) → k b ⦃ post ⦄) :
    (do let i ← bundle.Field.sub ⟨true⟩ 0#u32 (UScalar.cast .U32 u)
        let z ← bundle.Field.zeros ⟨true⟩ t i u core.num.U32.MAX
        let there ← bundle.Field.inverse ⟨true⟩ z
        let w ← bundle.Field.zeros ⟨true⟩ t a u core.num.U32.MAX
        let b ← bundle.Field.mul ⟨true⟩ w there
        k b) ⦃ post ⦄ := by
  have hn := h.2.2.1
  have hs : t.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := h; omega
  have none : range t.n.val \ members core.num.U32.MAX.val = ∅ := by
    refine sdiff_eq_empty_iff_subset.2 fun l hl => mem_members.2 ⟨by have := mem_range.1 hl; omega, ?_⟩
    rw [show core.num.U32.MAX.val = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
    have := mem_range.1 hl
    simp; omega
  simp only [bundle.Field.sub, bundle.Field.inverse, bundle.Field.mul, if_true]
  refine spec_bind (fp.sub_spec _ _ (isS_of_val (n := 0) rfl (by omega)) (isS_of_val (cast_word (by omega)) (by omega))) fun i hi => ?_
  refine spec_bind (zerosS_spec t i u _ h hi) fun z hz => spec_bind (fp.inverse_spec z (isS_self hz.1)) fun v hv => ?_
  refine spec_bind (zerosS_spec t a u _ h ha) fun w hw => spec_bind (fp.mul_spec _ _ hw hv) fun b hb => hk b ?_
  rw [hz.2, none, prod_empty, prod_empty, mul_one, mul_one, Nat.cast_zero, zero_sub] at hb
  rwa [indicator, prod_mul_distrib, ← inverse_prod]

/-- The lanes of slot u among the places l. -/
def lanesOf (P : Plan) (x : Mem) (u : ℕ) (l : List ℕ) : List Fs :=
  (packedIn P .Short u l).flatMap fun p => (masked x.points (step P p) .none).ss
theorem lanesOf_append (u : ℕ) (l : List ℕ) (p : ℕ) : lanesOf P x u (l ++ [p]) = lanesOf P x u l ++
    if (step P p).ring = .Short ∧ (step P p).packed.map (·.val) = some u then (masked x.points (step P p) .none).ss else [] := by
  simp only [lanesOf, packedIn, List.filter_append, List.flatMap_append]
  congr 1
  split <;> rename_i c
  · rw [List.filter_cons_of_pos (by simpa using c)]; simp
  · rw [List.filter_cons_of_neg (by simpa using c)]; simp
/-- The state of the loop over the places l. -/
def Joined (P : Plan) (x : Mem) (y : Fs) (n : ℕ) (l : List ℕ) (sum : List U32) (a : List Usize) : Prop :=
  sum.length = n ∧ RedS sum ∧ a.length = P.terms.slots.val ∧
  (∀ u < P.terms.slots.val, (a[u]!).val = lanesIn P .Short u l ∧ (lanesOf P x u l).length = lanesIn P .Short u l) ∧
  ∀ i < n, resS sum[i]! = ∑ u ∈ range P.terms.slots.val, indicator P.terms.slots.val slotS u y * (lanesOf P x u l).getD i 0
theorem Joined.skip {y n l sum a p} (h : Joined P x y n l sum a)
    (c : ∀ u, ¬ ((step P p).ring = .Short ∧ (step P p).packed.map (·.val) = some u)) : Joined P x y n (l ++ [p]) sum a := by
  simpa only [Joined, lanesOf_append, lanesIn_append, if_neg (c _), List.append_nil, add_zero] using h
theorem getD_append {l v : List Fs} (i : ℕ) : (l ++ v).getD i 0 = l.getD i 0 + if l.length ≤ i then v.getD (i - l.length) 0 else 0 := by
  split
  · rw [List.getD_append_right _ _ _ _ ‹_›, List.getD_eq_default l _ ‹_›, zero_add]
  · rw [List.getD_append _ _ _ _ (by omega), add_zero]
theorem Joined.add {y n l sum a p u d} {v : List U32} {w : Usize} (h : Joined P x y n l sum a) (hu : u < P.terms.slots.val)
    (c : (step P p).ring = .Short ∧ (step P p).packed.map (·.val) = some u) (hd : d = lanesIn P .Short u l) (room : d ≤ n)
    (lv : (masked x.points (step P p) .none).ss.length = (step P p).count.val) (v1 : v.length = n - d) (v2 : RedS v)
    (v3 : ∀ i : ℕ, resS v[i]! = resS (sum.drop d)[i]! + indicator P.terms.slots.val slotS u y * (masked x.points (step P p) .none).ss.getD i 0)
    (hw : w.val = d + (step P p).count.val) : Joined P x y n (l ++ [p]) (sum.take d ++ v) (a.set u w) := by
  obtain ⟨l1, r1, l2, g1, g2⟩ := h
  have other : ∀ u', u' ≠ u → ¬ ((step P p).ring = .Short ∧ (step P p).packed.map (·.val) = some u') := fun u' ne e =>
    ne (Option.some.inj (e.2.symm.trans c.2))
  have lt : (sum.take d).length = d := by rw [List.length_take]; omega
  refine ⟨by rw [List.length_append]; omega, fun c hc => (List.mem_append.1 hc).elim (fun c' => r1 c (List.mem_of_mem_take c')) (v2 c),
    by simp [l2], fun u' hu' => ?_, fun j hj => ?_⟩
  · rw [lanesOf_append, lanesIn_append, List.length_append, (g1 _ hu').2]
    by_cases e : u' = u
    · subst e
      rw [if_pos c, if_pos c, lv, ← hd, ← hw]
      exact ⟨by simp_lists, rfl⟩
    · rw [if_neg (other _ e), if_neg (other _ e), ← (g1 _ hu').1]
      exact ⟨by simp_lists, rfl⟩
  · have next : resS (sum.take d ++ v)[j]! = resS sum[j]! + indicator P.terms.slots.val slotS u y *
        if d ≤ j then (masked x.points (step P p) .none).ss.getD (j - d) 0 else 0 := by
      split
      · have := v3 (j - d)
        rw [List.getElem!_drop, show d + (j - d) = j by omega] at this
        rw [← this, List.getElem!_append_right _ _ _ (by omega), lt]
      · rw [mul_zero, add_zero, List.getElem!_append_left _ _ _ (by omega), List.getElem!_take_of_lt _ _ _ (by omega)]
    rw [next, g2 j hj, ← add_sum_erase _ _ (mem_range.2 hu), ← add_sum_erase _ _ (mem_range.2 hu), lanesOf_append,
      if_pos c, getD_append, (g1 _ hu).2, ← hd, mul_add, add_right_comm]
    congr 1
    refine sum_congr rfl fun u' hu' => ?_
    rw [lanesOf_append, if_neg (other _ (ne_of_mem_erase hu')), List.append_nil]

theorem join_spec (W : Words64) {y : Fs} (r : Usize) (h : Regular P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hs : Stands P s x)
    (hp : PackedThere P x r.val) (a : U32) (ha : IsS a y) (len : Usize) (hl : len.val = (places P r.val).length) (sum at')
    (h0 : Joined P x y (bundle P r.val .Short) [] sum.val at'.val) :
    bundle.send_residues_loop ⟨0#usize, len⟩ P.steps P.rounds s r ⟨true⟩ P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots
      a sum at' ⦃ o => ∃ z, Joined P x y (bundle P r.val .Short) (places P r.val) o.val z ⦄ := by
  have M := umax W
  unfold bundle.send_residues_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U32 × alloc.vec.Vec Usize) =>
    Joined P x y (bundle P r.val .Short) ((places P r.val).take i) o.1.val o.2.val) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro i it it' ⟨o, z⟩ hi n hI
    dsimp only at hI
    simp only [bundle.send_residues_loop.body, n, bind_tc_ok]
    refine place_at h r i h1 h2 (hl ▸ hi) fun p ep hp' _ => spec_bind (step_at p hp') ?_
    rintro _ rfl
    rw [List.take_succ_eq_append_getElem (hl ▸ hi), ← ep]
    simp only [bundle.Field.ring, if_true, bind_tc_ok, ringEq_eq]
    cases eu : (step P p.val).packed with
    | none => exact (spec_ok _).2 ⟨_, rfl, hI.skip (by simp [eu])⟩
    | some u =>
      by_cases hr : (step P p.val).ring = .Short
      swap
      · simp only [hr, decide_false, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, hI.skip (by simp [hr])⟩
      have ok := h.steps _ hp'
      obtain ⟨-, -, -, -, -, -, -, slot, -, -, -, -, -, -, -, -, pk, -⟩ := ok
      obtain ⟨eu', -, -, hf, -⟩ := pk u eu
      have hu : u.val < P.terms.slots.val := eu' ▸ slot
      obtain ⟨l1, r1, l2, g1, -⟩ := id hI
      have a1 := (g1 _ hu).1
      have mem : p.val ∈ places P r.val := ep ▸ List.getElem_mem _
      have room : lanesIn P .Short u.val ((places P r.val).take i.val) + (step P p.val).count.val ≤ bundle P r.val .Short := by
        refine le_trans ?_ ((lanesIn_mono _ _ (List.take_sublist (i.val + 1) _)).trans (Framed.lanes_le (by simp) hu))
        rw [List.take_succ_eq_append_getElem (hl ▸ hi), ← ep, lanesIn_append, if_pos ⟨hr, by simp [eu]⟩]
      have small := h.bundle_lt h1 h2 .Short
      rw [cap_eq] at small
      simp only [hr, decide_true, if_true, lift, bind_tc_ok]
      refine factor_spec P.terms h.terms u hu a ha fun b hb => spec_bind (cell_spec z u (by omega)) ?_
      rintro _ rfl
      step as ⟨rest, back, e1, e2, e3⟩
      have lr : rest.val.length = bundle P r.val .Short - (z.val[u.val]!).val := by rw [e1, List.length_drop, l1]
      obtain ⟨lv, hv⟩ := add_form_spec W h hs hp' hr hf (hp _ mem (by simp [eu])) rest b hb
        (fun w hw => r1 w (List.mem_of_mem_drop (e1 ▸ hw))) (by omega)
      refine spec_bind hv fun v ⟨v1, v2, v3⟩ => ?_
      step as ⟨w, back', f1, f2⟩
      have f1 : w = z.val[u.val]! := by rw [f1, getElem!_pos]
      step as ⟨w', f3⟩
      have eo : (back v).val = o.val.take (z.val[u.val]!).val ++ v.val := by
        rw [e3, List.setSlice!, Nat.min_eq_left (by omega), List.take_length, List.drop_of_length_le (by omega), List.append_nil]
      have ez : (back' w').val = z.val.set u.val w' := by rw [f2]; simp
      refine ⟨_, rfl, ?_⟩
      dsimp only
      rw [eo, ez]
      exact hI.add hu ⟨hr, by simp [eu]⟩ a1 (by omega) lv (by omega) v2 (e1 ▸ v3) (by rw [f3, f1])
  · rintro it it' ⟨o, z⟩ n hI
    simp only [bundle.send_residues_loop.body, n, bind_tc_ok]
    rw [hl, List.take_length] at hI
    exact (spec_ok _).2 ⟨_, rfl, _, hI⟩
end Shorts
open Shorts
open Residues (ring_spec wipe_values)

theorem send_shorts_spec (W : Words64) {P : Plan} {k : keys.Keys} {s : store.Store} {x : Mem} (r : Usize) (g : Array U8 64#usize)
    (out : alloc.vec.Vec U8) (h : Regular P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hk : Keyed k) (ht : k.terms = P.terms)
    (hs : Stands P s x) (hp : PackedThere P x r.val) (hd : CoversDrawS k r.val (bytes g.val) (bundle P r.val .Short))
    (ho : out.val.length < 2 ^ 60) :
    bundle.send_residues k P s (r, ⟨true⟩) (some g) out ⦃ o => bytes o.val = bytes out.val ++
      pack 10 ((List.range (bundle P r.val .Short)).map fun i => (shortPoint k P x r.val (bytes g.val) i).val) ⦄ := by
  have me : k.me.val < 31 := hk.me.trans_le hk.valid.2.2.1
  by_cases h0 : bundle P r.val .Short = 0
  · refine spec_mono (send_none_spec W s r _ _ out h h1 h2 me h0) ?_
    rintro _ rfl
    simp [h0, pack, le]
  have small := h.bundle_lt h1 h2 .Short
  rw [cap_eq] at small
  have cm := cast_word (j := k.me) (by omega)
  unfold bundle.send_residues
  refine spec_bind (ring_spec ⟨true⟩) ?_
  rintro _ rfl
  simp only [lift, bind_tc_ok, if_true, ht]
  refine spec_bind (bundle_spec W P r _ h h1 h2) fun n hn => ?_
  step as ⟨a, ea⟩
  have ha : IsS a (pointS k.me.val) := isS_of_val (n := k.me.val + 1) (by omega) (by omega)
  rw [if_neg (by scalar_tac)]
  refine spec_bind (fromElem_spec _ _ rfl n) fun sum e1 => spec_bind (fromElem_spec _ _ rfl _) fun z e2 => ?_
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun v hv => ?_
  refine spec_bind (join_spec W r h h1 h2 hs hp a ha _ (by rw [← hv]; simp) sum z ⟨by simp [e1, hn], fun w hw => ?_, by simp [e2],
    fun u hu => ?_, fun j hj => ?_⟩) ?_
  · rw [e1] at hw
    rw [List.eq_of_mem_replicate hw]; decide
  · rw [e2, replicate_zero rfl]; simp [lanesIn, lanesOf, packedIn]
  · rw [resS, e1, replicate_zero rfl]; simp [lanesOf, packedIn]
  rintro o ⟨_, l1, r1, -, -, g1⟩
  simp only [alloc.vec.Vec.deref_mut]
  have l1' : o.slice.val.length = bundle P r.val .Short := l1
  refine spec_bind (Pₘ := fun c : alloc.vec.Vec U32 => c.val.length = o.slice.val.length ∧ RedS c.val ∧ ∀ i < o.slice.val.length,
    resS c.val[i]! = resS o.slice.val[i]! + coverShorts k r.val (bytes g.val) o.slice.val.length i)
    (spec_bind (cover_shorts_spec W k r g o.slice hk r1 (by omega) (l1' ▸ hd)) fun c hc => (spec_ok _).2 hc) fun c ⟨c1, c2, c3⟩ => ?_
  refine spec_bind (put_values_spec W out _ 10#usize ho (by simp; omega) (by simp) fun w hw =>
    lt_trans (c2 w (by simpa using hw)) (by show _ < 2 ^ 10; norm_num)) fun o' ho' => ?_
  refine spec_bind (wipe_values _) fun _ _ => (spec_ok _).2 ?_
  rw [ho']
  congr 2
  refine List.ext_getElem (by simp; omega) fun j j1 j2 => ?_
  have hj : j < bundle P r.val .Short := by simpa using j2
  have := c3 j (by omega)
  rw [show resS o.slice.val[j]! = _ from g1 j hj, l1'] at this
  rw [List.getElem_map, List.getElem_range, shortPoint, show slotShorts P x r.val = fun u => lanesOf P x u (places P r.val) from rfl, ← this,
    resS, ZMod.val_cast_of_lt (redS_get c2 j), ← nats_get, getElem!_pos _ j (by simp; omega)]
  simp

end Refine.SeedEngine.Batch.Proof
