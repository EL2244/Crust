import Refine.Chain.Proof.Vote
import Refine.Chain.Proof.Committee
import Refine.Chain.Proof.ListAux
import Refine.Chain.Proof.ClientAux
/-! # Lists of signatures -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

theorem SIGNATURE_val : SIGNATURE.val = 3309 := by simp [SIGNATURE]
theorem MAX_MEMBERS_val : committee.MAX_MEMBERS.val = 1024 := by simp [committee.MAX_MEMBERS]

theorem head_wide (n : Std.Usize) (h : n.val + 7 ≤ Usize.max) : list.head n ⦃ r => r.val = 2 + (n.val + 7) / 8 ⦄ := by
  have := Rust.usize_big
  unfold list.head
  step*

@[step] theorem head_spec (n : Std.Usize) (h : n.val ≤ 1024) : list.head n ⦃ r => r.val = 2 + (n.val + 7) / 8 ⦄ :=
  head_wide n (by have := Rust.usize_big; omega)

theorem size_wide (n count : Std.Usize) (h : n.val + 7 ≤ Usize.max)
    (hc : 2 + (n.val + 7) / 8 + 3309 * count.val ≤ Usize.max) :
    list.size n count ⦃ s => s.val = 2 + (n.val + 7) / 8 + 3309 * count.val ⦄ := by
  have := SIGNATURE_val
  unfold list.size
  step with head_wide n h as ⟨i, hi⟩
  step*

@[step] theorem list_size_spec (n count : Std.Usize) (h : n.val ≤ 1024) (hc : count.val ≤ n.val) :
    list.size n count ⦃ s => s.val = 2 + (n.val + 7) / 8 + 3309 * count.val ⦄ :=
  size_wide n count (by have := Rust.usize_big; omega) (by have := Rust.usize_big; omega)

@[step] theorem bit_spec (l : Slice Std.U8) (i : Std.Usize) (h : 2 + i.val / 8 < l.val.length) :
    list.bit l i ⦃ b => b = (l.val[2 + i.val / 8]!).val.testBit (i.val % 8) ⦄ := by
  have := l.property
  unfold list.bit
  step*
  have e : i2.val = 2 + i.val / 8 := by omega
  have e3 : i3 = l.val[2 + i.val / 8]! := by rw [getElem!_pos l.val _ h, i3_post]; simp only [e]
  have e6 : i6.val = (i3.val >>> (i.val % 8)) % 2 := by
    rw [i6_post, UScalar.val_and, i5_post, i4_post]; exact Nat.and_one_is_mod _
  rw [← e3, Nat.testBit, Nat.one_and_eq_mod_two, ← e6, Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv]
  have : i6.val < 2 := by rw [e6]; exact Nat.mod_lt _ (by decide)
  simp
  omega

/-- The Rust bit is the bit of the bytes. -/
theorem bit_eq (l : List Std.U8) (i : ℕ) (h : 2 + i / 8 < l.length) :
    (l[2 + i / 8]!).val.testBit (i % 8) = Coding.bitAt (Rust.bytes l) i := by
  unfold Coding.bitAt
  rw [getElem!_pos l _ h, List.getD_eq_getElem _ _ (by rw [Rust.bytes_length]; exact h)]
  simp [Rust.bytes]

@[step] theorem shaped_spec (n count : Std.Usize) (l : Slice Std.U8) : list.shaped n count l ⦃ b =>
    b = true ↔ n.val ≤ 1024 ∧ count.val ≤ n.val ∧ l.val.length = 2 + (n.val + 7) / 8 + 3309 * count.val ∧
      be 2 n.val = Rust.bytes (l.val.take 2) ⦄ := by
  have := MAX_MEMBERS_val
  unfold list.shaped
  step*
  have h1 : n.val ≤ 1024 := by scalar_tac
  have h2 : count.val ≤ n.val := by scalar_tac
  have h3 : l.val.length = 2 + (n.val + 7) / 8 + 3309 * count.val := by scalar_tac
  rw [decide_eq_true_iff, UScalar.eq_equiv, ← i2_post1]
  refine ⟨fun e => ⟨h1, h2, h3, by rw [e]⟩, fun e => ?_⟩
  exact (_root_.Consensus.be_inj 2 _ _ (by omega) (by omega) e.2.2.2).symm

theorem signature_wide (n : Std.Usize) (l : Slice Std.U8) (j : Std.Usize) (h : n.val + 7 ≤ Usize.max)
    (hl : 2 + (n.val + 7) / 8 + 3309 * (j.val + 1) ≤ l.val.length) :
    list.signature n l j ⦃ s => Rust.bytes s.val = chunk n.val j.val (Rust.bytes l.val) ∧
      ∀ count c, Listed n.val count (Rust.bytes l.val) c → ∀ x ∈ (c.drop j.val).head?, Rust.bytes s.val = x.2 ⦄ := by
  have := l.property
  have hS := SIGNATURE_val
  unfold list.signature
  step with head_wide n h as ⟨i, i_post⟩
  step*
  have e : Rust.bytes s.val = chunk n.val j.val (Rust.bytes l.val) := by
    rw [s_post, List.slice, Rust.bytes_take, Rust.bytes_drop, chunk, i2_post, at_post, i1_post, i_post, hS]
    congr 1
    · omega
    · congr 1; omega
  exact ⟨e, fun count c hc x hx => e.trans (Coding.listed_chunk hc j.val x hx)⟩

@[step] theorem signature_spec (n : Std.Usize) (l : Slice Std.U8) (j : Std.Usize) (h : n.val ≤ 1024)
    (hl : 2 + (n.val + 7) / 8 + 3309 * (j.val + 1) ≤ l.val.length) :
    list.signature n l j ⦃ s => Rust.bytes s.val = chunk n.val j.val (Rust.bytes l.val) ∧
      ∀ count c, Listed n.val count (Rust.bytes l.val) c → ∀ x ∈ (c.drop j.val).head?, Rust.bytes s.val = x.2 ⦄ :=
  signature_wide n l j (by have := Rust.usize_big; omega) hl

theorem signers_loop_spec (n : Std.Usize) (l : Slice Std.U8) (bits : Std.Usize) (hb : bits.val = 8 * ((n.val + 7) / 8))
    (hl : 2 + (n.val + 7) / 8 ≤ l.val.length) (hn : n.val ≤ 1024) :
    list.signers_loop n l (alloc.vec.Vec.new Std.Usize) false bits 0#usize ⦃ r =>
      r.1.val.map (·.val) = Coding.seats n.val (Rust.bytes l.val) ∧
      (r.2 = true ↔ ∃ j, n.val ≤ j ∧ j < 8 * ((n.val + 7) / 8) ∧ Coding.bitAt (Rust.bytes l.val) j = true) ⦄ := by
  have := Rust.usize_big
  unfold list.signers_loop
  apply loop.spec_decr_nat (fun x => bits.val - x.2.2.val)
    (fun x => x.2.2.val ≤ bits.val ∧ x.1.val.length ≤ x.2.2.val ∧
      x.1.val.map (·.val) = (List.range x.2.2.val).filter (fun j => decide (j < n.val) && Coding.bitAt (Rust.bytes l.val) j) ∧
      (x.2.1 = true ↔ ∃ j, n.val ≤ j ∧ j < x.2.2.val ∧ Coding.bitAt (Rust.bytes l.val) j = true))
  · rintro ⟨out, padded, i⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    simp only [list.signers_loop.body]
    split
    · rename_i hlt
      have hi : i.val < bits.val := by scalar_tac
      step as ⟨b, hbit⟩
      rw [bit_eq l.val i.val (by omega)] at hbit
      have last : ∀ P : ℕ → Prop, (∃ j, n.val ≤ j ∧ j < i.val + 1 ∧ P j) ↔
          (∃ j, n.val ≤ j ∧ j < i.val ∧ P j) ∨ (n.val ≤ i.val ∧ P i.val) := fun P =>
        ⟨fun ⟨j, a, b, c⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inl ⟨j, a, b, c⟩) fun e => .inr (e ▸ ⟨a, c⟩),
          fun h => h.elim (fun ⟨j, a, b, c⟩ => ⟨j, a, by omega, c⟩) fun ⟨a, c⟩ => ⟨_, a, by omega, c⟩⟩
      by_cases cb : b = true
      · by_cases ci : i < n
        · have ci' : i.val < n.val := by scalar_tac
          simp only [cb, ci, if_true, bind_assoc, bind_tc_ok]
          step as ⟨out2, ho⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, by rw [ho, List.length_append]; simp; omega, ?_, ?_, by omega⟩
          · rw [ho, hi1, List.range_succ, List.filter_append, List.map_append, h3]
            simp [ci', ← hbit, cb]
          · rw [hi1, last, h4]
            exact ⟨.inl, fun h => h.elim id fun h => by omega⟩
        · have ci' : n.val ≤ i.val := by scalar_tac
          simp only [cb, ci, if_true, if_false, bind_tc_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, by omega, ?_, ?_, by omega⟩
          · rw [hi1, List.range_succ, List.filter_append, h3]
            simp [ci']
          · rw [hi1, last]
            exact ⟨fun _ => .inr ⟨ci', hbit ▸ cb⟩, fun _ => trivial⟩
      · simp only [cb, if_false, bind_tc_ok, Bool.false_eq_true]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hi1, List.range_succ, List.filter_append, h3]
          simp [← hbit, cb]
        · rw [hi1, last, h4]
          exact ⟨.inl, fun h => h.elim id fun h => absurd (hbit ▸ h.2) cb⟩
    · have e : i.val = 8 * ((n.val + 7) / 8) := by scalar_tac
      simp only [WP.spec_ok]
      rw [h3, h4, e]
      exact ⟨rfl, Iff.rfl⟩
  · simp

@[step] theorem signers_spec (n count : Std.Usize) (l : Slice Std.U8) : list.signers n count l ⦃ r =>
    (r.isSome ↔ ∃ c, Listed n.val count.val (Rust.bytes l.val) c) ∧
    ∀ who ∈ r, ∀ c, Listed n.val count.val (Rust.bytes l.val) c → who.val.map (·.val) = c.map (·.1) ⦄ := by
  have := Rust.usize_big
  unfold list.signers
  step as ⟨b, hb⟩
  split
  · rename_i hb1
    obtain ⟨h1, h2, h3, h4⟩ := hb.1 hb1
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨bits, hbits⟩
    step with signers_loop_spec as ⟨out, padded, ho, hp⟩
    have hlen : out.val.length = (Coding.seats n.val (Rust.bytes l.val)).length := by rw [← ho, List.length_map]
    split
    · rename_i hpad
      obtain ⟨j, a1, a2, a3⟩ := hp.1 hpad
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
        false_imp_iff, implies_true, and_true]
      rintro ⟨c, hc⟩
      rw [(Coding.listed_shape hc).2.2.2.1 j a1 a2] at a3
      cases a3
    · rename_i hpad
      split
      · rename_i hne
        have : out.val.length ≠ count.val := by scalar_tac
        simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
          false_imp_iff, implies_true, and_true]
        rintro ⟨c, hc⟩
        exact this (hlen.trans (Coding.listed_shape hc).2.2.2.2)
      · rename_i hne
        have : out.val.length = count.val := by scalar_tac
        simp only [WP.spec_ok, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq]
        refine ⟨Coding.listed_of h1 (by rw [Rust.bytes_length]; exact h3) (by rw [h4, Rust.bytes_take])
          (fun j a1 a2 => ?_) (hlen.symm.trans this), ?_⟩
        · rw [← Bool.not_eq_true]
          exact fun a3 => hpad (hp.2 ⟨j, a1, a2, a3⟩)
        · rintro _ rfl c hc
          rw [ho, Coding.listed_seats hc]
  · rename_i hb1
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
      false_imp_iff, implies_true, and_true]
    rintro ⟨c, hc⟩
    obtain ⟨a1, a2, a3, -⟩ := Coding.listed_shape hc
    exact hb1 (hb.2 ⟨hc.1, a1, by rwa [Rust.bytes_length] at a2, by rw [a3, Rust.bytes_take]⟩)

theorem encode_head_loop0_spec (n : Std.Usize) (out : alloc.vec.Vec Std.U8) (hn : n.val ≤ 1024)
    (h : out.val.length = 2) : list.encode_head_loop0 n out ⦃ r =>
      r.val = out.val ++ List.replicate ((n.val + 7) / 8) 0#u8 ⦄ := by
  have := Rust.usize_big
  unfold list.encode_head_loop0
  apply loop.spec_decr_nat (fun x => 2 + (n.val + 7) / 8 - x.val.length)
    (fun x => ∃ k ≤ (n.val + 7) / 8, x.val = out.val ++ List.replicate k 0#u8)
  · rintro x ⟨k, hk, hx⟩
    have hl : x.val.length = 2 + k := by rw [hx, List.length_append, h, List.length_replicate]
    simp only [list.encode_head_loop0.body]
    step as ⟨i1, e1⟩
    split
    · have hlt : k < (n.val + 7) / 8 := by scalar_tac
      step as ⟨out1, e2⟩
      refine ⟨⟨k + 1, hlt, ?_⟩, by rw [e2, List.length_append, hl]; simp; omega⟩
      rw [e2, hx, List.append_assoc, List.replicate_succ']
    · have hk' : k = (n.val + 7) / 8 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hx, hk']
  · exact ⟨0, by omega, by simp⟩

theorem encode_head_loop1_spec (n : Std.Usize) (who : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) (hn : n.val ≤ 1024)
    (hl : out.val.length = 2 + (n.val + 7) / 8) (h2 : be 2 n.val = (Rust.bytes out.val).take 2)
    (h0 : ∀ i < 8 * ((n.val + 7) / 8), Coding.bitAt (Rust.bytes out.val) i = false) :
    list.encode_head_loop1 n who out true 0#usize 0#usize ⦃ r =>
      (r.2 = true ↔ (who.val.map (·.val)).Pairwise (· < ·) ∧ ∀ i ∈ who.val, i.val < n.val) ∧
      (r.2 = true → Rust.bytes r.1.val = be 2 n.val ++ bitmap n.val (who.val.map (·.val))) ⦄ := by
  have := Rust.usize_big
  have := who.property
  unfold list.encode_head_loop1
  apply loop.spec_decr_nat (fun x => who.val.length + (if x.2.1 then 1 else 0) - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ who.val.length ∧ x.1.val.length = 2 + (n.val + 7) / 8 ∧
      (x.2.1 = true → be 2 n.val = (Rust.bytes x.1.val).take 2 ∧
        (∀ i < 8 * ((n.val + 7) / 8), Coding.bitAt (Rust.bytes x.1.val) i = true ↔ i ∈ (who.val.take x.2.2.2.val).map (·.val)) ∧
        ((who.val.take x.2.2.2.val).map (·.val)).Pairwise (· < ·) ∧
        (∀ i ∈ (who.val.take x.2.2.2.val).map (·.val), i < n.val ∧ i < x.2.2.1.val) ∧
        (x.2.2.1.val = 0 ∨ x.2.2.1.val - 1 ∈ (who.val.take x.2.2.2.val).map (·.val))) ∧
      (x.2.1 = false → ¬ ((who.val.map (·.val)).Pairwise (· < ·) ∧ ∀ i ∈ who.val, i.val < n.val)))
  · rintro ⟨o, ordered, least, j⟩ ⟨a1, a2, a3, a4⟩
    simp only at a1 a2 a3 a4
    simp only [list.encode_head_loop1.body]
    split
    · rename_i hord
      obtain ⟨b1, b2, b3, b4, b5⟩ := a3 hord
      split
      · rename_i hj
        have hj' : j.val < who.val.length := by scalar_tac
        step as ⟨i, hi⟩
        have hmem : i ∈ who.val := hi ▸ List.getElem_mem _
        have htake : (who.val.take (j.val + 1)).map (·.val) = (who.val.take j.val).map (·.val) ++ [i.val] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj', List.map_append, hi]; rfl
        by_cases c1 : least ≤ i
        · by_cases c2 : i < n
          · have c1' : least.val ≤ i.val := by scalar_tac
            have c2' : i.val < n.val := by scalar_tac
            simp only [c1, c2, if_true, bind_tc_ok, decide_true, bind_assoc]
            step as ⟨i2, e2⟩
            step as ⟨i3, e3, e3'⟩
            step as ⟨i4, e4⟩
            step as ⟨i5, e5⟩
            step as ⟨x, e6, e7⟩
            obtain ⟨i6, back⟩ := x
            try simp only at e6 e7
            show (((lift (i6 ||| i3) : Result Std.U8) >>= fun i7 => (i + 1#usize : Result Std.Usize) >>= fun least2 =>
              Result.ok (back i7, least2)) >>= _) ⦃ _ ⦄
            simp only [bind_assoc, bind_tc_ok]
            step as ⟨i7, e8, e8'⟩
            step as ⟨least2, e9⟩
            step as ⟨j1, e10⟩
            have hp : i5.val = 2 + i.val / 8 := by omega
            have hlt : 2 + i.val / 8 < (Rust.bytes o.val).length := by rw [Rust.bytes_length]; omega
            have hb : Rust.bytes (back i7).val = (Rust.bytes o.val).set (2 + i.val / 8) (Rust.byte i7) := by
              rw [e7, ← hp]; simp [Rust.bytes, List.map_set]
            have h3 : i3.val = 2 ^ (i.val % 8) := by
              have hs : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
              rw [e3, e2, Nat.one_shiftLeft, hs]
              exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
            have hv : (Rust.byte i7).val = ((Rust.bytes o.val).getD (2 + i.val / 8) 0).val ||| 2 ^ (i.val % 8) := by
              rw [Rust.byte_val, e8, UScalar.val_or, h3, e6, List.getD_eq_getElem _ _ hlt]
              simp [Rust.bytes, hp]
            rw [e10, htake, e9]
            refine ⟨by omega, ?_, fun _ => ⟨?_, fun k hk => ?_, ?_, fun k hk => ?_, .inr ?_⟩, fun h => (by cases h),
              by simp; omega⟩
            · rw [← Rust.bytes_length, hb, List.length_set, Rust.bytes_length, a2]
            · rw [hb, List.take_set_of_le (by omega), b1]
            · rw [hb, Coding.bitAt_set hlt hv, b2 k hk, List.mem_append, List.mem_singleton]
            · rw [List.pairwise_append]
              refine ⟨b3, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
              have := (b4 a ha).2
              rw [List.mem_singleton.1 hb']; omega
            · rcases List.mem_append.1 hk with hk | hk
              · have := b4 k hk; omega
              · rw [List.mem_singleton.1 hk]; omega
            · simp
          · have c2' : ¬ i.val < n.val := by scalar_tac
            simp only [c1, c2, if_true, bind_tc_ok, decide_false, Bool.false_eq_true, if_false]
            step as ⟨j1, e1⟩
            exact ⟨by omega, a2, fun h => (by cases h), fun _ h => c2' (h.2 i hmem), by simp; omega⟩
        · have c1' : i.val < least.val := by scalar_tac
          simp only [c1, if_false, bind_tc_ok, Bool.false_eq_true]
          step as ⟨j1, e1⟩
          refine ⟨by omega, a2, fun h => (by cases h), fun _ h => ?_, by simp; omega⟩
          have hx := b5.resolve_left (by omega)
          rw [List.map_take] at hx
          exact Coding.not_ascending (j := j.val) (by rw [List.length_map]; exact hj') hx
            (by rw [List.getElem_map, ← hi]; omega) h.1
      · have hj' : who.val.length ≤ j.val := by scalar_tac
        rw [List.take_of_length_le hj'] at b2 b3 b4
        simp only [WP.spec_ok, true_iff, true_imp_iff]
        exact ⟨⟨b3, fun i hi => (b4 i.val (List.mem_map_of_mem hi)).1⟩,
          Coding.head_eq (by rw [Rust.bytes_length]; exact a2) b1 b2⟩
    · rename_i hord
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, false_imp_iff, and_true]
      exact a4 (by simpa using hord)
  · refine ⟨by simp, hl, fun _ => ⟨h2, fun i hi => ?_, by simp, by simp, .inl rfl⟩, fun h => by cases h⟩
    simp [h0 i hi]

@[step] theorem encode_head_spec (n : Std.Usize) (who : Slice Std.Usize) : list.encode_head n who ⦃ r =>
    (r.isSome ↔ n.val ≤ 1024 ∧ (who.val.map (·.val)).Pairwise (· < ·) ∧ ∀ i ∈ who.val, i.val < n.val) ∧
    ∀ y ∈ r, Rust.bytes y.val = be 2 n.val ++ bitmap n.val (who.val.map (·.val)) ⦄ := by
  have := Rust.usize_big
  have := MAX_MEMBERS_val
  unfold list.encode_head
  split
  · have : ¬ n.val ≤ 1024 := by scalar_tac
    simp [this]
  · have hn : n.val ≤ 1024 := by scalar_tac
    step as ⟨out, e1⟩
    have e1' : Rust.bytes out.val = be 2 n.val := by simpa using e1
    have l1 : out.val.length = 2 := by rw [← Rust.bytes_length, e1', _root_.Consensus.length_be]
    step with encode_head_loop0_spec as ⟨out1, e2⟩
    have e2' : Rust.bytes out1.val = be 2 n.val ++ bitmap n.val [] ++ [] := by
      rw [e2, Rust.bytes_append, e1', List.append_nil]
      congr 1
      apply List.ext_getElem <;> simp [bitmap, Rust.bytes, Rust.byte]
    have hl : out1.val.length = 2 + (n.val + 7) / 8 := by rw [e2, List.length_append, l1, List.length_replicate]
    have h2 : be 2 n.val = (Rust.bytes out1.val).take 2 := by
      rw [e2', List.append_assoc]; exact (List.take_left' (_root_.Consensus.length_be 2 _)).symm
    have h0 : ∀ i < 8 * ((n.val + 7) / 8), Coding.bitAt (Rust.bytes out1.val) i = false := fun i hi => by
      rw [← Bool.not_eq_true, e2', Coding.bitAt_head _ _ hi]; simp
    step with encode_head_loop1_spec as ⟨out2, ordered, e3, e4⟩
    split
    · rename_i ho
      simp only [WP.spec_ok, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq]
      exact ⟨⟨hn, e3.1 ho⟩, fun _ e => e ▸ e4 ho⟩
    · rename_i ho
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
        false_imp_iff, implies_true, and_true]
      exact fun h => ho (e3.2 h.2)

@[step] theorem shorten_spec (n count keep : Std.Usize) (l : Slice Std.U8) : list.shorten n count keep l ⦃ r =>
    (r.isSome ↔ keep.val ≤ count.val ∧ ∃ c, Listed n.val count.val (Rust.bytes l.val) c) ∧
    ∀ y ∈ r, ∀ c, Listed n.val count.val (Rust.bytes l.val) c → Rust.bytes y.val = encodeList n.val (c.take keep.val) ⦄ := by
  have := Rust.usize_big
  unfold list.shorten
  step as ⟨o, e1, e2⟩
  cases o with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, WP.spec_ok, Option.isSome_none, Bool.false_eq_true,
      false_iff, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true] at e1 ⊢
    exact fun h => e1 h.2
  | some who =>
    obtain ⟨c, hc⟩ := e1.1 rfl
    have hw := e2 who rfl c hc
    obtain ⟨s1, s2, -⟩ := Coding.listed_shape hc
    rw [Rust.bytes_length] at s2
    have hn := hc.1
    have hlen : who.val.length = count.val := by rw [← List.length_map (f := (·.val)), hw, List.length_map, hc.2.1]
    simp only [Rust.branch_some, bind_tc_ok]
    split
    · have : ¬ keep.val ≤ count.val := by scalar_tac
      simp [this]
    · have hk : keep.val ≤ count.val := by scalar_tac
      step as ⟨s, e3⟩
      step as ⟨o1, e4, e5⟩
      have hs : s.val.map (·.val) = (c.map (·.1)).take keep.val := by
        rw [e3, ← hw, ← List.map_take]; simp [List.slice]
      have hsome : o1.isSome := by
        refine e4.2 ⟨hn, ?_, fun i hi => ?_⟩
        · rw [hs]; exact (List.pairwise_map.2 hc.2.2.1).sublist (List.take_sublist _ _)
        · have : i.val ∈ c.map (·.1) := List.mem_of_mem_take (hs ▸ List.mem_map.2 ⟨i, hi, rfl⟩)
          obtain ⟨x, hx, e⟩ := List.mem_map.1 this
          rw [← e]; exact (hc.2.2.2.1 x hx).1
      obtain ⟨out, rfl⟩ := Option.isSome_iff_exists.1 hsome
      have e6 := e5 out rfl
      have lo : out.val.length = 2 + (n.val + 7) / 8 := by
        rw [← Rust.bytes_length, e6, List.length_append, _root_.Consensus.length_be, Coding.bitmap_length]
      have hkn : keep.val ≤ n.val := by omega
      simp only [Rust.branch_some, bind_tc_ok]
      step as ⟨i, e7⟩
      step as ⟨i1, e8⟩
      have r1 : i.val ≤ i1.val := by omega
      have r2 : i1.val ≤ l.val.length := by omega
      step as ⟨t, e9, e10⟩
      have lt : t.val.length = 3309 * keep.val := by rw [e9, List.slice, List.length_take, List.length_drop]; omega
      have r3 : out.val.length + t.val.length ≤ Usize.max := by omega
      step as ⟨y, e11⟩
      simp only [Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq]
      refine ⟨⟨hk, c, hc⟩, ?_⟩
      rintro _ rfl c' hc'
      rw [listed_unique hc' hc, ← Coding.listed_take hc, e11, Rust.bytes_append, e6, hs, e9, List.slice, Rust.bytes_take,
        Rust.bytes_drop, e7, e8]
      congr 2
      omega

variable {S : Suite} [Ext]

@[step] theorem signed_by_spec (hA : Agrees S) (K : committee.Committee) (d : Array Std.U8 48#usize)
    (body l : Slice Std.U8) (j i : Std.Usize) (hK : Formed K.members.val) (hi : i.val < K.members.val.length)
    (hl : 2 + (K.members.val.length + 7) / 8 + 3309 * (j.val + 1) ≤ l.val.length) (hb : body.val.length + 65 ≤ Usize.max) :
    list.signed_by K d body l j i ⦃ b => b = true ↔ SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) i.val
      (chunk K.members.val.length j.val (Rust.bytes l.val)) ⦄ := by
  unfold list.signed_by
  step as ⟨signed, e1⟩
  step as ⟨s, e2⟩
  step as ⟨m, e3⟩
  step as ⟨s1, e4⟩
  step as ⟨i1, e5⟩
  rw [Reading.size_eq] at e5
  refine spec_bind (signature_spec i1 l j (e5 ▸ hK.2.1) (e5 ▸ hl)) fun s3 e6 => ?_
  refine spec_mono (hA.verify _ _ _) fun b hb' => ?_
  have hseat : (toCommittee K)[i.val]? = some (toMember m) := by
    rw [Reading.seat K i.val hi, e3]
    simp [e2]
  rw [hb', e6.1, e5, Rust.deref_val, e1, e4, Rust.to_slice_val, SignedBy, hseat]
  simp [toMember]

theorem check_loop_spec (hA : Agrees S) (K : committee.Committee) (d : Array Std.U8 48#usize)
    (body l : Slice Std.U8) (who : alloc.vec.Vec Std.Usize) (hK : Formed K.members.val)
    (hw : ∀ i ∈ who.val, i.val < K.members.val.length)
    (hl : 2 + (K.members.val.length + 7) / 8 + 3309 * who.val.length ≤ l.val.length)
    (hb : body.val.length + 65 ≤ Usize.max) :
    list.check_loop K d body l who true 0#usize ⦃ b => b = true ↔ ∀ j (h : j < who.val.length),
      SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) (who.val[j]).val
        (chunk K.members.val.length j (Rust.bytes l.val)) ⦄ := by
  have := who.property
  unfold list.check_loop
  apply loop.spec_decr_nat (fun x => who.val.length + (if x.1 then 1 else 0) - x.2.val)
    (fun x => x.2.val ≤ who.val.length ∧ (x.1 = true ↔ ∀ j (h : j < who.val.length), j < x.2.val →
      SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) (who.val[j]).val
        (chunk K.members.val.length j (Rust.bytes l.val))))
  · rintro ⟨valid, j⟩ ⟨a1, a2⟩
    simp only at a1 a2
    simp only [list.check_loop.body]
    split
    · rename_i hv
      split
      · have hj : j.val < who.val.length := by scalar_tac
        step as ⟨i, e1⟩
        have hi : i.val < K.members.val.length := hw i (e1 ▸ List.getElem_mem _)
        have hl' : 2 + (K.members.val.length + 7) / 8 + 3309 * (j.val + 1) ≤ l.val.length := by omega
        refine spec_bind (signed_by_spec hA K d body l j i hK hi hl' hb) fun v e2 => ?_
        step as ⟨j1, e3⟩
        refine ⟨by omega, ?_, by split <;> omega⟩
        rw [e2, e3]
        refine ⟨fun h k hk hk' => ?_, fun h => e1 ▸ h j.val hj (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | rfl
        · exact a2.1 hv k hk c
        · exact e1 ▸ h
      · have hj : who.val.length ≤ j.val := by scalar_tac
        simp only [WP.spec_ok, true_iff]
        exact fun k hk => a2.1 hv k hk (by omega)
    · rename_i hv
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => hv (a2.2 fun k hk _ => h k hk)
  · simp

@[step] theorem list_check_spec (hA : Agrees S) (K : committee.Committee) (d : Array Std.U8 48#usize)
    (body : Slice Std.U8) (count : Std.Usize) (l : Slice Std.U8) (hK : Formed K.members.val)
    (hb : body.val.length + 65 ≤ Usize.max) : list.check K d body count l ⦃ b =>
      (b = true ↔ ∃ c, Listed (toCommittee K).length count.val (Rust.bytes l.val) c ∧
        ∀ x ∈ c, SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) x.1 x.2) ∧
      ∀ (T : Term) (s : Subject), toCommittee K = T.seats → dig d = T.domain S → Rust.bytes body.val = s.body →
        (b = true ↔ ∃ c, Listed T.size count.val (Rust.bytes l.val) c ∧ Passes S T s c) ⦄ := by
  suffices h : list.check K d body count l ⦃ b =>
      b = true ↔ ∃ c, Listed (toCommittee K).length count.val (Rust.bytes l.val) c ∧
        ∀ x ∈ c, SignedBy S (toCommittee K) (dig d) (Rust.bytes body.val) x.1 x.2 ⦄ by
    refine spec_mono h fun b h => ⟨h, fun T s e1 e2 e3 => ?_⟩
    rw [h, e1, e2, e3]
    exact exists_congr fun c => and_congr_right fun hc => ⟨fun h => ⟨hc.2.2.1, h⟩, fun h => h.2⟩
  unfold list.check
  step as ⟨n, e1⟩
  step as ⟨o, e2, e3⟩
  rw [e1] at e2 e3
  cases o with
  | none =>
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff] at e2 ⊢
    exact fun ⟨c, h, _⟩ => e2 ⟨c, h⟩
  | some who =>
    obtain ⟨cs, hc⟩ := e2.1 rfl
    have hw := e3 who rfl cs hc
    obtain ⟨-, s2, -⟩ := Coding.listed_shape hc
    have hlen : who.val.length = cs.length := by rw [← List.length_map (f := (·.val)), hw, List.length_map]
    rw [Rust.bytes_length, Reading.size_eq, ← hc.2.1, ← hlen] at s2
    have seat : ∀ j (h : j < who.val.length) (h' : j < cs.length), (who.val[j]).val = (cs[j]).1 := fun j h h' => by
      have := congrArg (fun x => x[j]?) hw
      simpa [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h'] using this
    have sig : ∀ j (h : j < cs.length), chunk K.members.val.length j (Rust.bytes l.val) = (cs[j]).2 := fun j h => by
      rw [← Reading.size_eq]
      exact Coding.listed_chunk hc j _ (by rw [List.head?_drop, List.getElem?_eq_getElem h]; rfl)
    refine spec_mono (check_loop_spec hA K d body l who hK (fun i hi => ?_) s2.ge hb) fun b e4 => ?_
    · have : i.val ∈ cs.map (·.1) := hw ▸ List.mem_map.2 ⟨i, hi, rfl⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 this
      rw [← e, ← Reading.size_eq]; exact (hc.2.2.2.1 x hx).1
    · rw [e4]
      constructor
      · refine fun h => ⟨cs, hc, fun x hx => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have := h j (hlen ▸ hj)
        rwa [seat j _ hj, sig j hj] at this
      · rintro ⟨c', hc', h⟩ j hj
        rw [listed_unique hc' hc] at h
        rw [seat j hj (hlen ▸ hj), sig j (hlen ▸ hj)]
        exact h _ (List.getElem_mem _)

theorem lists (hA : Agrees S) : Lists S :=
  ⟨head_wide, size_wide, signers_spec, signature_wide, list_check_spec hA, encode_head_spec, shorten_spec⟩

end Refine.Chain
