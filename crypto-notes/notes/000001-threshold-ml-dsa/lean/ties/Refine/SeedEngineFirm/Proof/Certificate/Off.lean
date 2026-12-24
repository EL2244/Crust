import Refine.SeedEngineFirm.Statement.Certificate
import Refine.SeedEngineFirm.Proof.Sketch
/-! # Marks of rings, and the holders that are off -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.firm.spot (Spot Signed)
open Signers Sketches
namespace Certificates

theorem rings_val : check.prove.RINGS.val = accountRings := by unfold check.prove.RINGS; rfl
theorem count_val : check.prove.COUNT.val = 6 := by unfold check.prove.COUNT; rfl
theorem ring_check {r : Ring} (h : r ∈ accountRings) : CheckRing r ∧ r ≠ .Six := by
  simp only [accountRings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CheckRing]
theorem mark_spec (rings : Slice Ring) : firm.certificate.mark rings ⦃ r => r.val = ringMark rings.val ⦄ := by
  unfold firm.certificate.mark firm.certificate.mark_loop
  have c := count_val
  refine index_loop _ (fun k (o : U8) => o.val = ∑ i ∈ Finset.range k with accountRings[i]! ∈ rings.val, 2 ^ i ∧ o.val < 2 ^ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [firm.certificate.mark_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    rw [contains_eq _ ringEq_eq, bind_tc_ok]
    simp only [Std.lift, bind_tc_ok]
    step as ⟨y, hy, _⟩
    have er : r = accountRings[i.val]! := by rw [hr, ← getElem!_pos, rings_val]
    have p := Nat.pow_le_pow_right (n := 2) (by norm_num) (show i.val ≤ 5 by omega)
    have ey : y.val = (if r ∈ rings.val then 1 else 0) * 2 ^ i.val := by
      rw [hy, Nat.shiftLeft_eq]; by_cases k : r ∈ rings.val <;> simp [k, U8.size, U8.numBits]; omega
    refine ⟨_, rfl, ?_⟩
    rw [Scalar.or_high h2 ey, Finset.range_add_one, Finset.filter_insert, ← er]
    split
    · rw [Finset.sum_insert (by simp), h1]; exact ⟨by omega, by rw [← h1, pow_succ]; omega⟩
    · exact ⟨by omega, by rw [pow_succ]; omega⟩
  · rintro it it' o e h
    simp only [firm.certificate.mark_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h.1, c]; rfl⟩
theorem marked_spec (mark : U8) : firm.certificate.marked mark ⦃ r => r.val = markedBy mark.val ⦄ := by
  unfold firm.certificate.marked firm.certificate.marked_loop
  have c := count_val
  refine index_loop _ (fun k (o : alloc.vec.Vec Ring) => o.val = ((List.range k).filter mark.val.testBit).map (accountRings[·]!)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e h
    have l : o.val.length ≤ i.val := by rw [h, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
    have := usize_big
    simp only [firm.certificate.marked_loop.body, e, bind_tc_ok]
    step as ⟨a, ha, _⟩
    step as ⟨b, hb, _⟩
    have bit : b = 1#u8 ↔ mark.val.testBit i.val := by rw [← shr_and_one, ← ha, UScalar.eq_equiv, hb, UScalar.val_and]; rfl
    rw [List.range_succ, List.filter_append, List.map_append, ← h]
    split
    · step as ⟨r, hr⟩
      step as ⟨o1, ho⟩
      exact ⟨_, rfl, by rw [ho, hr, ← getElem!_pos, rings_val]; simp [bit.1 ‹_›]⟩
    · rename_i k; exact (spec_ok _).2 ⟨_, rfl, by simp [mt bit.2 k]⟩
  · rintro it it' o e h
    simp only [firm.certificate.marked_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h, c]; rfl⟩
theorem marked_in {mark : ℕ} : ∀ r ∈ markedBy mark, r ∈ accountRings := fun r h => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have : i < accountRings.length := List.mem_range.1 (List.mem_of_mem_filter hi)
  rw [getElem!_pos accountRings i this]; exact List.getElem_mem this
theorem number_zeros (n : ℕ) : number (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
theorem unpack_zeros (w c n : ℕ) (h : n = (c * w + 7) / 8) : unpack w c (List.replicate n 0) = some (List.replicate c 0) := by
  simp [unpack, number_zeros, h, Refine.SeedEngine.split, List.map_const']
theorem along_zeros {R : Type} [CommRing R] (z : R) (d c a : ℕ) : along z d (fun i => (List.replicate c 0)[a + i]!) = 0 :=
  (along_congr z (g := fun _ => 0) fun i _ => by rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl).trans (by simp [along])
theorem decode_zero {ring : Ring} (h : ring ∈ accountRings) : decode ring 1 (List.replicate (ringBytes ring 1) 0) = some (.zero ring 1) := by
  simp only [accountRings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [decode, ringBytes, Vec.zero]
  · simp only [List.length_replicate, if_true, List.range_one, List.map_cons, List.map_nil, List.drop_replicate, List.take_replicate, kOf, number_zeros]
    simp [digits]
  · simp only [unpackRing, List.length_replicate, if_true, List.range_one, List.mapM_cons, List.mapM_nil, List.drop_replicate, List.take_replicate, unpackQ,
      unpack_zeros 23 11 _ (show min 32 (32 * 1 - 32 * 0) = _ by norm_num)]
    simp [Option.filter, q, fOf]
  · rw [unpackS, unpack_zeros _ _ _ (by norm_num)]; simp [Option.filter, pList, pOf]
  · rw [unpack_zeros _ _ _ (by norm_num)]; simp only [Option.map_some, wholeL, List.range_one, List.map_cons, List.map_nil, along_zeros]; rfl
  · rw [unpack_zeros _ _ _ (by norm_num)]; simp only [Option.map_some, wholeL, List.range_one, List.map_cons, List.map_nil, along_zeros]; rfl
  · rw [Large.unpackP, unpack_zeros _ _ _ (by norm_num)]; simp [Option.filter, wholeLarge, Large.sixFrom, Large.P, Finset.sum_range_succ]
theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {v : List β} (h : l.mapM f = some v) : v.length = l.length := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, u, e2, rfl⟩ := h
    simp [ih e2]
theorem points_spec (W : Words64) {ring} (h : CheckRing ring) (l : Slice Signed) (a : Usize) (hl : ∀ c ∈ l.val, a.val + ringBytes ring 1 ≤ c.values.val.length) :
    firm.certificate.points ring l a ⦃ r => Matches (fun d y => List.Forall₂ (fun x v => IsVec 2 1 ring 1 x v ∧ v.There) d.val y) r (orElse .Malformed
      ((l.val.map entryIn).mapM fun e => decode ring 1 ((e.values.drop a.val).take (ringBytes ring 1)))) ⦄ := by
  unfold firm.certificate.points firm.certificate.points_loop
  have ok' := Entries.check_ok h
  have := l.property
  step with ringBytes_spec W ring 1#usize ok' (by simp) as ⟨n, hn⟩
  replace hn : n.val = ringBytes ring 1 := hn
  refine span_loop stepsSize _ (fun k (d : alloc.vec.Vec store.Data) => ∃ y, ((l.val.map entryIn).take k).mapM (fun e => decode ring 1
    ((e.values.drop a.val).take (ringBytes ring 1))) = some y ∧ d.val.length = k ∧ List.Forall₂ (fun x v => IsVec 2 1 ring 1 x v ∧ v.There) d.val y)
    _ _ _ _ ⟨[], rfl, rfl, .nil⟩ ?_ ?_
  · rintro i it it' d - hi e ⟨y, h1, h2, h3⟩
    have hi' : i.val < l.val.length := by simpa using hi
    simp only [firm.certificate.points_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    have := hl s (hs ▸ List.getElem_mem hi')
    have := s.values.property
    step as ⟨z, hz⟩
    step as ⟨b, hb, _⟩
    step with decode_spec W 2 ring 1#usize b ok' (by simp) as ⟨r, k0⟩
    rw [show bytes b.val = ((bytes s.values.val).drop a.val).take (ringBytes ring 1) by rw [hb, List.slice, bytes_take, bytes_drop]; congr 1; omega] at k0
    rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨x, v, rfl, k, hx⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, spec_ok]
    · refine .inr ⟨_, rfl, ?_⟩
      rw [← List.take_append_drop i.val (l.val.map entryIn), List.mapM_append, h1, List.drop_eq_getElem_cons (by simpa), List.mapM_cons, List.getElem_map, ← hs]
      erw [k]; rfl
    · step as ⟨d1, hd⟩
      refine .inl ⟨_, rfl, y ++ [v], ?_, by simp [hd, h2], hd ▸ List.rel_append h3 (.cons ⟨hx, (has_of_decode ok' k).there⟩ .nil)⟩
      rw [take_snoc (by simpa), List.mapM_append, h1, List.mapM_cons, List.getElem_map, ← hs]
      erw [k]; rfl
  · rintro it it' d e ⟨y, h1, -, h3⟩
    simp only [firm.certificate.points_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1
    exact ⟨_, rfl, by rw [h1]; exact h3⟩
/-- The last item goes down to the rank. -/
theorem lower_spec (p : Slice store.Data) (rank : Usize) (h : rank.val < p.val.length) : firm.certificate.lower p rank ⦃ r =>
    r.val.length = p.val.length ∧ ∀ i < p.val.length, r.val[i]! = p.val[if i < rank.val then i else if i = rank.val then p.val.length - 1 else i - 1]! ⦄ := by
  unfold firm.certificate.lower firm.certificate.lower_loop
  step as ⟨last, hl⟩
  replace hl : last.val = p.val.length - 1 := hl
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (r : Slice store.Data) => r.val.length = p.val.length ∧ ∀ i < p.val.length,
    r.val[i]! = p.val[if i < last.val - k then i else if i = last.val - k then last.val else i - 1]!) _ _ _ _ (by simp)
    ⟨rfl, fun i hi => by split_ifs <;> congr 1 <;> simp at * <;> omega⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [firm.certificate.lower_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s, s1, s2, s3, s4⟩
    refine ⟨_, rfl, s1.trans h1, fun i hi => ?_⟩
    by_cases x : i = b.val
    · rw [x, s2, h2 _ (by omega)]; split_ifs <;> first | rfl | omega
    by_cases y : i = c.val
    · rw [y, s3, h2 _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)
    · rw [s4 i x y, h2 i hi]; split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [firm.certificate.lower_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, show last.val - n.val = rank.val by omega, hl]⟩
/-- The holders with j, rising, from those without j. -/
theorem listed_insert {l : List ℕ} {j : ℕ} (h : l.Pairwise (· < ·)) (h32 : ∀ x ∈ l, x < 32) (hj : j < 32) (hn : j ∉ l) :
    let k := (l.filter (· < j)).length; listed (gather l ||| 2 ^ j) = l.take k ++ j :: l.drop k := by
  intro k
  have split : l.filter (· < j) = l.take k ∧ ∀ x ∈ l.drop k, j < x := by
    clear h32
    induction l with
    | nil => simp [k]
    | cons a l ih =>
      rw [List.pairwise_cons] at h
      have := ih h.2 fun c => hn (by simp [c])
      by_cases c : a < j
      · simp only [k, List.filter_cons, c, decide_true, if_true, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
        exact ⟨congrArg _ this.1, this.2⟩
      · have lt : j < a := by have : a ≠ j := fun e => hn (by simp [e]); omega
        have e : (a :: l).filter (· < j) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · simpa using c
          · have := h.1 x hx; simp; omega
        simp only [k, e, List.length_nil, List.take_zero, List.drop_zero, List.mem_cons, forall_eq_or_imp, true_and]
        exact ⟨lt, fun x hx => lt.trans (h.1 x hx)⟩
  refine List.Pairwise.eq_of_mem_iff (listed_sorted _) ?_ fun x => ?_
  · have hs := List.pairwise_append.1 ((List.take_append_drop k l).symm ▸ h)
    refine List.pairwise_append.2 ⟨hs.1, List.pairwise_cons.2 ⟨split.2, hs.2.1⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [← split.1] at ha; simpa using (List.mem_filter.1 ha).2
    · exact hs.2.2 a ha b hb
  · rw [in_listed, Nat.testBit_or, Bool.or_eq_true, bit_gather, Nat.testBit_two_pow, List.mem_append, List.mem_cons, ← or_assoc, or_right_comm, ← List.mem_append,
      List.take_append_drop]
    exact ⟨fun k => k.2.imp id (by simp [eq_comm]), fun k => ⟨k.elim (h32 x) (· ▸ hj), k.imp id (by simp [eq_comm])⟩⟩
theorem off_spec (W : Words64) {t ring} (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (hr : ring ∈ accountRings) (l : Slice Signed) (a j : Usize) (U : U32)
    (R : Rising t (l.val.map entryIn)) (hU : U.val = signerSet (l.val.map entryIn)) (hj : j.val < t.n.val) (out : j.val ∉ (l.val.map entryIn).map (·.by'))
    (hl : ∀ c ∈ l.val, a.val + ringBytes ring 1 ≤ c.values.val.length) :
    firm.certificate.off t ring l a U j ⦃ r => Matches (·.val = ·) r (offIn t ring (l.val.map entryIn) j.val a.val) ⦄ := by
  unfold firm.certificate.off offIn
  obtain ⟨c, six⟩ := ring_check hr
  have ok' := Entries.check_ok c
  have n31 := ht.2.2.1
  obtain ⟨s1, s2, s3, s4⟩ := Rising.set ht R
  step with points_spec W c l a hl as ⟨r, k0⟩
  rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨d, y, rfl, k, hd⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
  · exact (spec_ok _).2 rfl
  rw [bind_some]
  have ly : y.length = l.val.length := by simpa using mapM_length k
  have ld := hd.length_eq
  step with ringBytes_spec W ring 1#usize ok' (by simp) as ⟨n, hn⟩
  step as ⟨v, hv, _⟩
  step with decode_spec W 2 ring 1#usize v.deref ok' (by simp) as ⟨r, k0⟩
  rw [deref_val, hv, show bytes (List.replicate n.val 0#u8) = List.replicate (ringBytes ring 1) 0 by rw [← show n.val = _ from hn]; simp [bytes, byte]] at k0
  erw [decode_zero hr] at k0
  rcases Take.cases k0 with ⟨-, k⟩ | ⟨z, _, rfl, k, hz⟩
  · cases k
  obtain rfl := Option.some.inj k
  simp only [List.length_map] at s3 s4
  have := usize_big
  simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift]
  step as ⟨d2, hd2⟩
  step as ⟨i1, h1, _⟩
  replace h1 := one_shl (by omega) h1
  have := Nat.two_pow_pos j.val
  step as ⟨i2, h2⟩
  step as ⟨i4, h4⟩
  set L := (l.val.map entryIn).map (·.by') with hL
  have L32 : ∀ x ∈ L, x < 32 := fun x hx => (in_listed.1 (s2 ▸ hx)).1
  have rank : (UScalar.cast .Usize i4).val = (L.filter (· < j.val)).length := by
    rw [show (UScalar.cast .Usize i4).val = i4.val by scalar_tac, h4, ← listed_length, ← s2, ← hU, listed, listed, List.filter_filter]
    congr 1
    refine List.filter_congr fun x _ => ?_
    rw [UScalar.val_and, Nat.testBit_and, show i2.val = 2 ^ j.val - 1 by omega, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  have le : (L.filter (· < j.val)).length ≤ l.val.length := (List.length_filter_le ..).trans (by simp [hL])
  have l2 : d2.slice.val.length = l.val.length + 1 := by rw [show d2.slice.val = d2.val from rfl, hd2]; simp; omega
  step with lower_spec d2.slice (UScalar.cast .Usize i4) (by omega) as ⟨q, q1, q2⟩
  step as ⟨i6, h6, _⟩
  replace h6 := one_shl (by omega) h6
  have eH : (U ||| i6).val = signerSet (l.val.map entryIn) ||| 2 ^ j.val := by rw [UScalar.val_or, hU, h6]
  have lt : (U ||| i6).val < 2 ^ t.n.val := eH ▸ Nat.or_lt_two_pow s1 (Nat.pow_lt_pow_right (by norm_num) hj)
  have F : Fitting t ring 1 (U ||| i6).val := ⟨ht, lt, ⟨ok', by rintro rfl; simp [CheckRing] at c, six⟩, by simp [cap]⟩
  have P : ArePoints t ring 1 (U ||| i6).val (alloc.vec.Vec.deref ⟨q⟩).val fun x => if x = j.val then .zero ring 1 else y[L.idxOf x]! := by
    rw [ArePoints, deref_val, vec_mk_val, eH, signerSet_eq, listed_insert R.1 L32 (by omega) out, ← rank]
    have lL : L.length = l.val.length := by simp [hL]
    refine List.forall₂_iff_get.2 ⟨by simp; omega, fun i k1 k2 => ?_⟩
    have nd : L.Nodup := R.1.imp ne_of_lt
    have at' : ∀ x (hx : x < L.length), IsVec (degreeOf t) (degreeOf t) ring 1 d2.slice.val[x]! (if L[x] = j.val then .zero ring 1 else y[L.idxOf L[x]]!) ∧
        (if L[x] = j.val then Vec.zero ring 1 else y[L.idxOf L[x]]!).There := fun x hx => by
      have := (List.forall₂_iff_get.1 hd).2 x (by omega) (by omega)
      rw [if_neg fun e : L[x] = j.val => out (e ▸ List.getElem_mem hx), nd.idxOf_getElem, getElem!_pos y x (by omega), show d2.slice.val = d2.val from rfl, hd2,
        getElem!_pos _ x (by simp; omega), List.getElem_append_left (by omega)]
      exact ⟨IsVec.whole c this.1, this.2⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, ← getElem!_pos q.val, q2 i (by omega)]
    generalize (UScalar.cast .Usize i4).val = k at *
    rcases lt_trichotomy i k with a | rfl | a
    · rw [if_pos a, List.getElem_append_left (by simp; omega), List.getElem_take]; exact at' i (by omega)
    · have e : (L.take i ++ j.val :: L.drop i)[i] = j.val := by rw [List.getElem_append_right (by simp)]; simp [show min i L.length = i by omega]
      have e' : d2.slice.val[d2.slice.val.length - 1]! = z := by rw [show d2.slice.val = d2.val from rfl, hd2]; simp
      rw [if_neg (lt_irrefl _), if_pos rfl, e, e', if_pos rfl]
      exact ⟨IsVec.whole c hz, (Vec.has_zero ring 1).there⟩
    · have e : (L.take k ++ j.val :: L.drop k)[i] = L[i - 1]'(by omega) := by
        rw [List.getElem_append_right (by simp; omega), List.getElem_cons, dif_neg (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
      rw [if_neg (by omega), if_neg (by omega), e]
      exact at' (i - 1) (by omega)
  step with (fitCalls_holds W t ring 1#usize _ _ _ F P).2.2.2 (by have := card_le lt; omega) as ⟨g, hg⟩
  rw [← eH, show agreed t ring 1 (U ||| i6).val _ = g.map (·.val) from hg.symm]
  rcases g with _ | S
  · exact (spec_ok _).2 rfl
  have Q := Spots.agreed_quorum hg.symm
  step as ⟨i8, h8, _⟩
  obtain rfl : i8 = i6 := UScalar.eq_of_val_eq (by rw [one_shl (by omega) h8, h6])
  exact and_not rfl rfl Q.1

end Certificates
end Refine.SeedEngineFirm.Proof
