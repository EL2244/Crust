import Refine.Stateless.Proof.LateBase
import Refine.Nunatak.Proof.Wire
/-! # Steps 6 to 9: reading and checking a claim, writing one, and the records of facts -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (IsTag RustTag bitsAt residuesAt below_iff nats_iff)
open nunatak_stateless
variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}

/-- The check of a tag. -/
theorem check_tag_eq (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (l : Slice Usize) (x : Slice U32)
    (t : RustTag) {ps : List Poly} {cl : Claim} (test : Test) (hl : nats l.val = ps.map place) (hn : ps.Nodup)
    (hp : cl.ps = ps.toFinset) (hx : nats x.val = valuesOf ps cl.val) (ht : IsTag t cl.tag) :
    party.Run.check_tag r k i l x t = ok (if L.Holds ⟨it, cl, test⟩ then .Ok () else .Err .Tag) := by
  obtain ⟨j, p, eo, hj, ep⟩ := other_eq K h
  obtain ⟨a, ea, ha⟩ := forall₂_at h.attempts hi
  obtain ⟨ll, hp'⟩ := listed hl
  obtain ⟨-, -, -, me, mu⟩ := h.begun.2.1.session
  have big := usize_big
  obtain ⟨⟨χ, u⟩, e1, h1, h2⟩ := spec_imp_exists (K.lasting r.me me)
  have loop : party.Run.check_tag_loop ⟨0#usize, l.len⟩ r.me r.mu k.kd k.seeds l j a
      (alloc.vec.Vec.with_capacity RustTag l.len) ⦃ t b => t = a ∧
        List.Forall₂ IsTag b.val (ps.map fun p => L.κ.2.2 (label L.mu) (maskAt it p) p) ⦄ := by
    unfold party.Run.check_tag_loop
    refine index_loop _ (fun n (b : alloc.vec.Vec RustTag) =>
      List.Forall₂ IsTag b.val ((ps.take n).map fun p => L.κ.2.2 (label L.mu) (maskAt it p) p)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro n it1 it2 b hn e hb
      have hn : n.val < ps.length := by simpa [ll] using hn
      have lb : b.val.length = n.val := by rw [hb.length_eq]; simp; omega
      have := place_lt ps[n.val]
      obtain ⟨u, eu, hu⟩ := spec_imp_exists (Nunatak.slice_read l n (by omega))
      have hu : u.val = place ps[n.val] := by rw [hu, hp' _ hn]
      have code : (if u ≥ 5#usize then party.item_code a.nu (some a.a) else party.item_code a.nu none) ⦃ c =>
          bytes c.val = itemCode it ps[n.val] ⦄ := by
        split <;> refine spec_mono (item_code_spec _ _) fun c hc => ?_ <;> rw [hc, ha.1] <;>
          generalize ps[n.val] = p at * <;> rcases p with p | p
        · have := p.isLt; simp only [place] at hu; scalar_tac
        · simp [itemCode, ha.2.1]
        · simp [itemCode]
        · simp only [place] at hu; scalar_tac
      simp only [party.Run.check_tag_loop.body, vec_wipe, e, eu, bind_tc_ok, Std.uncurry_apply_pair,
        array_eq' k.seeds j (hj ▸ L.other.isLt), hj]
      refine spec_bind code fun c hc => ?_
      step as ⟨p1, e1⟩
      step as ⟨w, ew⟩
      have := L.me.isLt
      refine spec_bind (K.mask r.mu _ p1 w it ps[n.val] mu (by simpa using hc) (by scalar_tac) (by scalar_tac)) fun y hy => ?_
      step as ⟨b1, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, List.take_succ_eq_append_getElem hn, List.map_append]
      exact List.rel_append hb (by simpa using hy)
    · rintro it1 it2 b e hb
      simp only [party.Run.check_tag_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [ll])] at hb
  obtain ⟨⟨a', b⟩, e2, ea', h3⟩ := spec_imp_exists loop
  obtain rfl : a = a' := ea'.symm
  obtain ⟨w, e3, h4⟩ := spec_imp_exists (expect_spec χ b.deref u.deref a.c l x h1 (by simpa using h2) ha.2.2.2.2.2.1 hl
    (by simpa using h3) hx)
  obtain ⟨y, e4, h5⟩ := spec_imp_exists (Nunatak.same_spec w t)
  unfold party.Run.check_tag
  simp only [vec_wipe, array_wipe, bind_ok_id]
  simp only [eo, ep, get_eq ea, array_eq' k.seeds j (hj ▸ L.other.isLt), hj, e1, e2, e3, e4, bind_tc_ok, Std.uncurry_apply_pair]
  have : y = true ↔ L.Holds ⟨it, cl, test⟩ := by
    rw [h5, h4.inj ht, Setting.Holds, hp, expected_list _ _ _ _ hn, eq_comm]
  by_cases c : L.Holds ⟨it, cl, test⟩
  · rw [if_pos (this.2 c), if_pos c]
  · rw [if_neg (mt this.1 c), if_neg c]

omit [nunatak_stateless.Ext] in
theorem wide_val : party.WIDE.val = 23 := by unfold party.WIDE; rfl
omit [nunatak_stateless.Ext] in
theorem read_values_spec (x : Slice U8) (a n : Usize) (m : ℕ) (hn : n.val = 256 * m) (hm : m ≤ 11) :
    party.read_values x a n ⦃ y a' =>
      if a.val + 736 * m ≤ x.val.length ∧ ∀ j < 256 * m, bitsAt 23 (bytes x.val) a.val j < q then
        ∃ v, y = .Ok v ∧ nats v.val = List.ofFn (fun j : Fin (256 * m) => bitsAt 23 (bytes x.val) a.val j) ∧
          a'.val = a.val + 736 * m
      else y = .Err .Malformed ⦄ := by
  unfold party.read_values
  have e : n.val * party.WIDE.val / 8 = 736 * m := by rw [hn, wide_val]; omega
  refine spec_bind (unpack_spec x a n party.WIDE (by rw [wide_val]; omega) (by rw [hn, wide_val]; omega) (by omega)) ?_
  rintro ⟨y, a'⟩ h
  rw [e, wide_val] at h
  split_ifs at h with c
  · obtain ⟨v, rfl, hv, ha⟩ := h
    obtain ⟨lv, gv⟩ := nats_iff.1 hv
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have loop : party.read_values_loop ⟨0#usize, n⟩ v false ⦃ b =>
        b = false ↔ ∀ j < n.val, bitsAt 23 (bytes x.val) a.val j < q ⦄ := by
      unfold party.read_values_loop
      refine index_loop _ (fun t b => b = false ↔ ∀ j < t, bitsAt 23 (bytes x.val) a.val j < q) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro t it1 it2 b ht e hb
        simp only [party.read_values_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair,
          get_eq (List.getElem?_eq_getElem (lv ▸ ht : t.val < v.val.length))]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have := gv ⟨_, ht⟩
        rw [← bang _ _ (show t.val < v.val.length from lv ▸ ht)] at this
        have eq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
        rw [Bool.or_eq_false_iff, hb, decide_eq_false_iff_not, Nat.forall_lt_succ_right, ← this, ← eq]
        exact and_congr_right fun _ => by scalar_tac
      · intro it1 it2 b e hb
        simp only [party.read_values_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, hb⟩
    refine spec_bind loop fun b hb => ?_
    rw [hn] at hb
    cases b
    · refine pair_ok ?_
      rw [if_pos ⟨c, hb.1 rfl⟩]
      exact ⟨v, rfl, by rw [hv]; exact List.ofFn_congr hn _, ha⟩
    · refine pair_ok ?_
      rw [if_neg fun d => by simpa using hb.2 d.2]
  · obtain ⟨rfl, -⟩ := h
    simp only [Std.uncurry_apply_pair, halt, back, bind_tc_ok]
    refine pair_ok ?_
    rw [if_neg fun d => c d.1]
omit [nunatak_stateless.Ext] in
theorem read_tag_spec (x : Slice U8) (a : Usize) : party.read_tag x a ⦃ y a' =>
    match (if a.val + 27 ≤ x.val.length then residuesAt 24 9 ((rest x a).take 27) 0 else none) with
    | some τ => ∃ t, y = .Ok t ∧ IsTag t τ ∧ a'.val = a.val + 27
    | none => y = .Err .Malformed ⦄ := by
  unfold party.read_tag
  refine spec_bind Nunatak.tag_bytes_spec fun n en => ?_
  refine spec_bind (read_spec x a n) ?_
  rintro ⟨y, a'⟩ h
  rw [en] at h
  split_ifs at h ⊢ with c
  · obtain ⟨w, rfl, hw, ha⟩ := h
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (Nunatak.decode_spec w 0#usize (by simp [hw]; omega)) fun o ho => ?_
    rw [hw, bytes_take, bytes_drop, show (0#usize).val = 0 from rfl] at ho
    generalize residuesAt 24 9 (((bytes x.val).drop a.val).take 27) 0 = z at ho ⊢
    rcases o with _ | t <;> rcases z with _ | τ <;> simp only [core.option.Option.ok_or, bind_tc_ok]
    · exact pair_ok rfl
    · exact ho.elim
    · exact ho.elim
    · exact pair_ok ⟨t, rfl, ho, ha⟩
  · obtain ⟨rfl, -⟩ := h
    simp only [Std.uncurry_apply_pair, halt, back, bind_tc_ok]
    exact pair_ok rfl

omit [nunatak_stateless.Ext] in
theorem bitsAt_take (x : Bytes) (a n j : ℕ) (h : 23 * j + 23 ≤ 8 * n) : bitsAt 23 ((x.drop a).take n) 0 j = bitsAt 23 x a j := by
  unfold bitsAt
  rw [List.drop_zero]
  by_cases c : n ≤ (x.drop a).length
  · conv_rhs => rw [← List.take_append_drop n (x.drop a), Nunatak.number_append, List.length_take_of_le c,
      show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; rfl, Nunatak.window_add _ _ _ _ _ h]
  · rw [List.take_of_length_le (by omega)]
/-- The reading of a claim and the check of its tag: it is malformed, or the three calls give its values, its tag and the check. -/
theorem claim_cases (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a n : Usize)
    {ps : List Poly} (hn : n.val = 256 * ps.length) (nd : ps.Nodup) (h11 : ps.length ≤ 11) (ha : a.val ≤ x.val.length) :
    (readClaim ps (rest x a) = none ∧ ((∃ a1, party.read_values x a n = ok (.Err .Malformed, a1)) ∨
      ∃ v a1 a2, party.read_values x a n = ok (.Ok v, a1) ∧ party.read_tag x a1 = ok (.Err .Malformed, a2))) ∨
    ∃ cl v t a1 a2, readClaim ps (rest x a) = some (cl, rest x a2) ∧ a2.val = a.val + 736 * ps.length + 27 ∧
      a2.val ≤ x.val.length ∧ party.read_values x a n = ok (.Ok v, a1) ∧ party.read_tag x a1 = ok (.Ok t, a2) ∧
      nats v.val = valuesOf ps cl.val ∧ ∀ (l : Slice Usize) test, nats l.val = ps.map place →
        party.Run.check_tag r k i l v.deref t = ok (if L.Holds ⟨it, cl, test⟩ then .Ok () else .Err .Tag) := by
  obtain ⟨⟨y, a1⟩, e1, h1⟩ := spec_imp_exists (read_values_spec x a n _ hn h11)
  have lr : (rest x a).length = x.val.length - a.val := by simp [rest]
  have small : (∀ j < 256 * ps.length, bitsAt 23 ((rest x a).take (736 * ps.length)) 0 j < q) ↔
      ∀ j < 256 * ps.length, bitsAt 23 (bytes x.val) a.val j < q :=
    forall₂_congr fun j hj => by rw [rest, bitsAt_take _ _ _ _ (by omega)]
  split_ifs at h1 with c
  · obtain ⟨v, rfl, hv, ha1⟩ := h1
    obtain ⟨⟨z, a2⟩, e2, h2⟩ := spec_imp_exists (read_tag_spec x a1)
    have er : (rest x a).drop (736 * ps.length) = rest x a1 := by simp only [rest, List.drop_drop, ha1]
    have lr1 : (rest x a1).length = x.val.length - a1.val := by simp [rest]
    have c1 : cut (736 * ps.length) (rest x a) = some ((rest x a).take (736 * ps.length), rest x a1) := by
      rw [cut, if_pos (by omega), er]
    by_cases d : a1.val + 27 ≤ x.val.length
    · have c2 : cut 27 (rest x a1) = some ((rest x a1).take 27, (rest x a1).drop 27) := by rw [cut, if_pos (by omega)]
      rw [if_pos d] at h2
      cases e : residuesAt 24 9 ((rest x a1).take 27) 0 with
      | none =>
        rw [e] at h2
        exact .inl ⟨by simp only [readClaim, c1, c2, e, Option.bind_eq_bind, Option.bind_some, Option.bind_none],
          .inr ⟨v, a1, a2, e1, h2 ▸ e2⟩⟩
      | some τ =>
        rw [e] at h2
        obtain ⟨t, rfl, ht, ha2⟩ := h2
        have er2 : (rest x a1).drop 27 = rest x a2 := by simp only [rest, List.drop_drop, ha2]
        have rc : readClaim ps (rest x a) = some (⟨ps.toFinset, fun p k => if p ∈ ps then
            (bitsAt 23 ((rest x a).take (736 * ps.length)) 0 (256 * ps.idxOf p + k) : Fq) else 0, τ⟩, rest x a2) := by
          simp only [readClaim, c1, c2, e, er2, Option.bind_eq_bind, Option.bind_some]
          rw [if_pos (small.2 c.2)]; rfl
        have hv' : nats v.val = valuesOf ps fun p k => if p ∈ ps then
            (bitsAt 23 ((rest x a).take (736 * ps.length)) 0 (256 * ps.idxOf p + k) : Fq) else 0 := by
          rw [hv]
          refine List.ext_getElem? fun j => ?_
          by_cases b : j < 256 * ps.length
          · have hj : j / 256 < ps.length := by omega
            have := (Sign.blocks_get (n := 256) (fun r => List.ofFn fun k : Fin 256 => (if r ∈ ps then
              (bitsAt 23 ((rest x a).take (736 * ps.length)) 0 (256 * ps.idxOf r + k) : Fq) else 0).val) ps
              fun _ => List.length_ofFn).2 _ hj (j % 256) (Nat.mod_lt _ (by norm_num))
            rw [Nat.div_add_mod] at this
            have lawful := poly_lawful
            rw [valuesOf, this, List.getElem?_ofFn, List.getElem?_ofFn, dif_pos b, dif_pos (Nat.mod_lt _ (by norm_num)),
              if_pos (List.getElem_mem _), nd.idxOf_getElem, Nat.div_add_mod, ZMod.val_natCast, rest,
              bitsAt_take _ _ _ _ (by omega), Nat.mod_eq_of_lt (c.2 j b)]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [valuesOf_length]; omega)]
        exact .inr ⟨_, v, t, a1, a2, rc, by omega, by omega, e1, e2, hv', fun l test hl =>
          check_tag_eq K h hi l _ t test hl nd rfl (by simpa using hv') ht⟩
    · rw [if_neg d] at h2
      have c2 : cut 27 (rest x a1) = none := by rw [cut, if_neg (by omega)]
      exact .inl ⟨by simp only [readClaim, c1, c2, Option.bind_eq_bind, Option.bind_some, Option.bind_none],
        .inr ⟨v, a1, a2, e1, h2 ▸ e2⟩⟩
  · refine .inl ⟨?_, .inl ⟨a1, h1 ▸ e1⟩⟩
    cases e : readClaim ps (rest x a) with
    | none => rfl
    | some y =>
      have l := (readClaim_some e).2.2.2
      refine absurd ⟨by omega, small.1 ?_⟩ c
      by_contra b
      simp only [readClaim, cut, if_pos (show 736 * ps.length ≤ (rest x a).length by omega), Option.bind_eq_bind,
        Option.bind_some, if_neg b] at e
      split at e <;> simp at e

/-- The values of the piece that the other lacks, packed, and then their tag. -/
theorem shows_spec {β : Type} (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (v : Slice U32)
    (out : alloc.vec.Vec U8) {ps : List Poly} (hv : nats v.val = valuesOf ps (L.part L.other it)) (h11 : ps.length ≤ 11)
    (ho : out.val.length < 2 ^ 30) {ls : Result (Slice Usize)} (hl : ls ⦃ l => nats l.val = ps.map place ⦄)
    {f : alloc.vec.Vec U8 → Result β} {post : β → Prop} (hf : ∀ o, bytes o.val = bytes out.val ++ L.shows it ps →
      o.val.length = out.val.length + 736 * ps.length + 27 → f o ⦃ post ⦄) :
    (link.pack v party.WIDE out >>= fun o => ls >>= fun l => party.Run.show_tag r k i l >>= fun t =>
      nunatak.tags.encode t o >>= f) ⦃ post ⦄ := by
  have big := usize_big
  have lv : v.val.length = 256 * ps.length := by rw [← valuesOf_length, ← hv]; simp [nats]
  have e : v.val.length * 23 / 8 = 736 * ps.length := by omega
  refine spec_bind (pack_spec' v _ out 23 wide_val (by norm_num) (fun y hy => ?_) (by omega) (by omega)) fun o eo => ?_
  · exact (valuesOf_lt _ _ _ (by rw [← hv]; exact List.mem_map_of_mem hy)).trans (by norm_num [q])
  rw [e, hv, pack_values] at eo
  have lo : o.val.length = out.val.length + 736 * ps.length := by
    rw [← bytes_length, eo, List.length_append, values_length, bytes_length]
  refine spec_bind hl fun l hl => spec_bind (show_tag_spec K h hi l hl) fun t ht => ?_
  refine spec_bind (Nunatak.encode_spec t o ht (by omega)) fun y ey => hf y ?_ ?_
  · rw [ey, eo, Setting.shows, claimBytes, List.append_assoc]
  · rw [← bytes_length, ey, List.length_append, tagBytes_length, bytes_length, lo]

/-! ## Facts -/

omit [nunatak_stateless.Ext] in
theorem limit_val : params.LIMIT.val = 1024 := by unfold params.LIMIT; rfl
omit [nunatak_stateless.Ext] in
theorem fail_low_spec (h : Fixed s L r) (hi : L.items[i.val]? = some it) {told : List Told}
    (ht : List.Forall₂ IsTold r.report.val told) (hl : told.length < 2 ^ 20) : party.Run.fail_low r i ⦃ r' =>
      r' = { r with report := r'.report } ∧ List.Forall₂ IsTold r'.report.val (told ++ failed it) ⦄ := by
  obtain ⟨a, ea, ha⟩ := forall₂_at h.attempts hi
  have big := usize_big
  have l := ht.length_eq
  have := it.2.isLt
  have e2 := ha.2.1
  have lim := limit_val
  unfold party.Run.fail_low
  simp only [get_eq ea, bind_tc_ok]
  step as ⟨v, ev⟩
  step as ⟨b, eb⟩
  have low : List.Forall₂ IsTold v.val (told ++ [.low it.1 it.2]) := ev ▸ List.rel_append ht (by simp [IsTold, ha.1, e2])
  split
  · have := low.length_eq
    rw [List.length_append, List.length_singleton] at this
    step as ⟨w, ew⟩
    rw [failed, if_pos (by scalar_tac), ew]
    simpa using List.rel_append low (show List.Forall₂ IsTold [.High a.nu] [.high it.1] by simp [IsTold, ha.1])
  · refine (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [failed, if_neg (by scalar_tac)]
omit [nunatak_stateless.Ext] in
theorem recorded_spec {told : List Told} (ht : List.Forall₂ IsTold r.report.val told) {f : link.Fact} {y : Told}
    (hf : IsTold f y) : party.Run.recorded r f ⦃ b => b = true ↔ y ∈ told ⦄ := by
  have l := ht.length_eq
  unfold party.Run.recorded party.Run.recorded_loop
  refine index_loop _ (fun n b => b = true ↔ y ∈ told.take n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro n it1 it2 b hn e hb
    have hn : n.val < told.length := by simpa [l] using hn
    obtain ⟨g, eg, hg⟩ := forall₂_at ht (List.getElem?_eq_getElem hn)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (fact_eq_spec g f)
    rw [hg.eq_iff hf] at hc
    simp only [party.Run.recorded_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, get_eq eg, ec]
    split <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩ <;> rw [List.take_succ_eq_append_getElem hn, List.mem_append, List.mem_singleton]
    · simp [(hc.1 ‹_›).symm]
    · rw [hb, or_iff_left fun d => ‹¬ c = true› (hc.2 d.symm)]
  · intro it1 it2 b e hb
    simp only [party.Run.recorded_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l])] at hb⟩
omit [nunatak_stateless.Ext] in
theorem passes_at {o t} (h : Ready s L o t r) {n : ℕ} {ν : Index} (hν : L.nonces[n]? = some ν) :
    ∃ p, r.passes.val[n]? = some p ∧ p.map (·.val) = (o.find? (·.1 = ν)).map L.items.idxOf := by
  have := congrArg (·[n]?) h.passes
  simp only [List.getElem?_map, hν, Option.map_some] at this
  obtain ⟨p, e, hp⟩ := Option.map_eq_some_iff.1 this
  exact ⟨p, e, hp⟩
theorem failed_all_spec (K : Keyed s L k) {o t} (h : Ready s L o t r) {n : Usize} {ν : Index} (hν : L.nonces[n.val]? = some ν)
    (high : (ν, 1023) ∈ L.items → o.find? (·.1 = ν) = none → .high ν ∈ t) : party.Run.failed_all r n ⦃ b =>
      b = true ↔ (ν, 1023) ∈ L.items ∧ o.find? (·.1 = ν) = none ⦄ := by
  obtain ⟨-, -, la, -, -, -, nd⟩ := K.count h.fixed
  obtain ⟨ln, en⟩ := List.getElem?_eq_some_iff.1 hν
  have lim := limit_val
  have loop : party.Run.failed_all_loop ⟨0#usize, r.attempts.len⟩ r.attempts n false ⦃ b => b = true ↔ (ν, 1023) ∈ L.items ⦄ := by
    unfold party.Run.failed_all_loop
    refine index_loop _ (fun m b => b = true ↔ (ν, 1023) ∈ L.items.take m) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro m it1 it2 b hm e hb
      have hm : m.val < L.items.length := by simpa [la] using hm
      have hi := List.getElem?_eq_getElem hm
      obtain ⟨a, ea, ha⟩ := forall₂_at h.attempts hi
      have same : a.nonce = n ↔ L.items[m.val].1 = ν := by
        have := nonce_at hi
        rw [← ha.2.2.1] at this
        refine ⟨fun d => by rw [d, hν] at this; exact (Option.some.inj this).symm, fun d => ?_⟩
        have := ha.2.2.1
        rw [d, ← en, nd.idxOf_getElem] at this; scalar_tac
      have e2 := ha.2.1
      have := L.items[m.val].2.isLt
      have mem : (ν, 1023) ∈ L.items.take (m.val + 1) ↔ b = true ∨ a.nonce = n ∧ a.a.val = 1023 := by
        rw [List.take_succ_eq_append_getElem hm, List.mem_append, List.mem_singleton, hb, same, e2, Prod.ext_iff, Fin.ext_iff (a := 1023)]
        exact or_congr_right (and_congr eq_comm eq_comm)
      simp only [party.Run.failed_all_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, get_eq ea]
      split
      · step as ⟨c, ec⟩
        split <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩ <;> rw [mem]
        · exact iff_of_true rfl (.inr ⟨‹_›, by scalar_tac⟩)
        · exact (or_iff_left fun d => by scalar_tac).symm
      · exact (spec_ok _).2 ⟨_, rfl, by rw [mem, or_iff_left fun d => ‹¬ a.nonce = n› d.1]⟩
    · intro it1 it2 b e hb
      simp only [party.Run.failed_all_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at hb⟩
  obtain ⟨p, ep, hp⟩ := passes_at h hν
  obtain ⟨y, ey, hy, -⟩ := h.fixed.held hν
  unfold party.Run.failed_all
  refine spec_bind loop fun b hb => ?_
  split
  · simp only [get_eq ep, get_eq ey, bind_tc_ok]
    have none : core.option.Option.is_none p = true ↔ o.find? (·.1 = ν) = none := by
      cases p <;> cases c : o.find? (·.1 = ν) <;> simp_all [core.option.Option.is_none]
    split
    · refine spec_mono (recorded_spec h.report (y := .high ν) hy) fun c hc => ?_
      have := hb.1 ‹_›
      have := none.1 ‹_›
      rw [hc]; tauto
    · exact (spec_ok _).2 (iff_of_false (by simp) fun d => ‹¬ _› (none.2 d.2))
  · exact (spec_ok _).2 (iff_of_false (by simp) fun d => ‹¬ _› (hb.2 d.1))

end Refine.Stateless.Late
