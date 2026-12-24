import Refine.SeedEngine.Proof.Numbers.WideRun
/-! # The sums of eight bytes go into the wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {room c : ℕ} {x : draw.numbers.Wide} {k : keys.Keys} {G : Region} {L : Layout} {aes : Cipher} {streams : List (Array U8 64#usize)}

theorem spread_none {T : Type} [Inhabited T] {planes own len F a next} {parts : List (draw.Part T)} (h : Spread planes own len F [] a next parts) (b : ℕ) :
    Spread planes own len F [] b next parts := by
  obtain rfl : parts = [] := List.map_eq_nil_iff.1 h.marks
  exact ⟨rfl, h.order, by simp, by simp, h.next.1, by simp⟩

theorem put_rings (W : Words64) (hL : L.Ok k G) (M : Usize) (hM : M.val = degreeOf k.terms) (h8 : M.val ≤ 8)
    (h : WideShape G.unit L.own L.slots.length M.val room x) (h16 : 16 ∣ room) (hr : room < 2 ^ 20) (hl : G.len.val < 2 ^ 40) (w : draw.numbers.Wires)
    (a cnt len : Usize) (hlen : len.val = M.val * (room / 16)) (ha : a.val + cnt.val < 2 ^ 40) (hc : cnt.val ≤ room)
    (hw : Filling aes k streams G L 48 a.val w)
    (hq : Ringed L.slots.length M.val room cnt.val (heldOf k G).length (yOf k G L) (zOf aes k streams G a.val) x.sums.val) :
    draw.numbers.Wide.put_loop M ⟨0#usize, w.rings.len⟩ x.room x.sums x.run w.rings w.next a cnt len ⦃ run rings next =>
      run.val.length = M.val * room ∧ rings.val.length = L.slots.length ∧ next.val.length = L.slots.length + 1 ∧ next.val[0]! = w.next.val[0]! ∧
      ∀ s < L.slots.length, Spread (degreeOf k.terms) false G.len.val (RingSum 48 (inFamily k G) (wordG k L.slots[s]!)
        fun i => pieceZ aes k.terms.long G (keyAt streams i)) (L.rings s) (a.val + cnt.val) (next.val[s + 1]!).val (rings.val[s]!).val ⦄ := by
  have um := umax W
  have few := hL.few
  have lanes := h.lanes
  have ls := h.sums
  have m8 : M.val * room ≤ 8 * room := Nat.mul_le_mul_right _ h8
  rw [← hlen] at ls
  unfold draw.numbers.Wide.put_loop
  refine index_loop _ (fun j (z : alloc.vec.Vec U64 × alloc.vec.Vec (alloc.vec.Vec (draw.Part U64)) × alloc.vec.Vec Usize) =>
    z.1.val.length = M.val * room ∧ z.2.1.val.length = L.slots.length ∧ z.2.2.val.length = L.slots.length + 1 ∧ z.2.2.val[0]! = w.next.val[0]! ∧
      ∀ s < L.slots.length, Spread (degreeOf k.terms) false G.len.val (RingSum 48 (inFamily k G) (wordG k L.slots[s]!)
        fun i => pieceZ aes k.terms.long G (keyAt streams i)) (L.rings s) (if s < j then a.val + cnt.val else a.val)
        (z.2.2.val[s + 1]!).val (z.2.1.val[s]!).val) _ _ _ _ (by simp)
    ⟨h.run, hw.lengths.1, hw.lengths.2, rfl, fun s hs => by rw [if_neg (by simp)]; exact hw.rings s hs⟩ ?_ ?_
  · rintro j it it' ⟨run, rings, next⟩ hj e ⟨l1, l2, l3, n0, p⟩
    dsimp only at l1 l2 l3 n0 p
    have hj : j.val < L.slots.length := by rw [← hw.lengths.1]; simpa using hj
    have le := plane_le (n := len.val) hj
    have big := x.sums.property
    simp only [draw.numbers.Wide.put_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    have : i1.val * len.val = j.val * len.val + len.val := by rw [h1, Nat.succ_mul]
    step as ⟨i2, h2⟩
    step with alloc.vec.Vec.index_Range_spec x.sums ⟨i0, i2⟩ (show i0.val ≤ i2.val by omega) (show i2.val ≤ x.sums.val.length by omega) as ⟨y, y1, y2⟩
    have y2 : y.val.length = len.val := by have : y.val.length = i2.val - i0.val := y2; omega
    refine spec_bind (gather_wide_spec W M run.slice y x.room cnt h8 (lanes ▸ h16) (by omega) (lanes ▸ l1) (by rw [y2, hlen, lanes])) fun r ⟨r1, r2⟩ => ?_
    have r1 : r.val.length = M.val * room := r1.trans l1
    step as ⟨ps, back, hps, hback⟩
    step as ⟨i3, h3⟩
    refine spec_bind (cell_spec next i3 (by omega)) fun nx hnx => ?_
    have old := p _ hj
    rw [if_neg (by omega), ← h3, ← hnx, getElem!_pos rings.val _ (by omega), ← hps, ← hM] at old
    refine spec_bind (spread_own W core.marker.CopyU64 ps.slice nx (alloc.vec.Vec.deref ⟨r⟩) M x.room a cnt old hl ha
      (by simp [r1, lanes]) (by simp only [deref_val, vec_mk_val, r1]; omega) h8 (by omega) fun d hd o t ht _ => ?_) ?_
    · have hd : d < M.val := lt_of_le_of_ne hd fun z => absurd (o z) (by simp)
      have bk := block_lt (m := M.val) h16 hd (ht.trans_le hc)
      have q := hq _ hj d hd t ht
      rw [← hlen] at bk q
      refine ⟨?_, fun z => absurd z (by norm_num)⟩
      rw [deref_val, vec_mk_val, r2 d hd t ht, y1, List.getElem!_slice _ _ _ _ (by omega), h0,
        ← sum_held k G fun i => pieceZ aes k.terms.long G (keyAt streams i) (a.val + t) * wordG k L.slots[j.val]! i d]
      exact ((Nat.mod_modEq _ _).of_dvd (by norm_num)).trans q
    rintro ⟨nx', ps'⟩ new
    simp only [uncurry_apply_pair]
    step as ⟨i6, h6⟩
    step as ⟨_, back1, _, hback1⟩
    refine ⟨_, rfl, r1, by simp [hback, l2], by simp [hback1, l3], ?_, fun s hs => ?_⟩
    · dsimp only
      rw [hback1, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), if_neg (by omega), n0]
    · dsimp only
      rw [hback1, hback, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), table_set _ _ _ _ (by omega)]
      by_cases q : s = j.val
      · subst q
        rw [if_pos (by omega), if_pos (by omega), if_pos rfl, ← hM]; exact new
      · rw [if_neg (c := s + 1 = i6.val) (by omega), if_neg q, show (if s < j.val + 1 then _ else _) = _ from if_congr (show _ ↔ s < j.val by omega) rfl rfl]
        exact p s hs
  · rintro it it' ⟨run, rings, next⟩ e ⟨l1, l2, l3, n0, p⟩
    simp only [draw.numbers.Wide.put_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, l2, l3, n0, fun s hs => ?_⟩
    have := p s hs
    rwa [if_pos (by rw [← hw.lengths.1] at hs; simpa using hs)] at this

theorem wide_put (W : Words64) (hL : L.Ok k G) (hu : WideUnit G.unit) (M : Usize) (hM : M.val = degreeOf k.terms) (h2 : 2 ≤ M.val) (h8 : M.val ≤ 8)
    (h : WideShape G.unit L.own L.slots.length M.val room x) (h16 : 16 ∣ room) (hr : room < 2 ^ 20) (hl : G.len.val < 2 ^ 40) (w : draw.numbers.Wires)
    (a cnt : Usize) (ha : a.val + cnt.val < 2 ^ 40) (hc : cnt.val ≤ room) (hw : Filling aes k streams G L 48 a.val w)
    (hp : Primed G.unit L.own room cnt.val (heldOf k G).length c (wOf k G) (pOf aes k streams G a.val) x.totals.val x.ups.val)
    (hq : Ringed L.slots.length M.val room cnt.val (heldOf k G).length (yOf k G L) (zOf aes k streams G a.val) x.sums.val) :
    draw.numbers.Wide.put M x w a cnt ⦃ x' w' => WideShape G.unit L.own L.slots.length M.val room x' ∧
      Filling aes k streams G L 48 (a.val + cnt.val) w' ⦄ := by
  have um := umax W
  have side := side_val
  have lanes := h.lanes
  have m8 : M.val * room ≤ 8 * room := Nat.mul_le_mul_right _ h8
  have m2 : 2 * room ≤ M.val * room := Nat.mul_le_mul_right _ h2
  have small : G.unit ≠ .Small := by rcases hu with ⟨s, e, -⟩ | e | e | e <;> simp [e]
  unfold draw.numbers.Wide.put
  step as ⟨cells, hcells⟩
  rw [side, lanes] at hcells
  have : M.val * cells.val ≤ 8 * cells.val := Nat.mul_le_mul_right _ h8
  step as ⟨len, hlen⟩
  rw [hcells] at hlen
  refine spec_bind (put_rings W hL M hM h8 h h16 hr hl w a cnt len hlen ha hc hw hq) ?_
  rintro ⟨run, rings, next⟩ ⟨l1, l2, l3, n0, p⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have lt := h.totals
  have lu := h.ups
  refine spec_bind (join_strings_spec x.totals.deref run.slice (show _ ≤ run.val.length by rw [deref_val, lt]; split <;> omega)) fun r1 ⟨a1, b1⟩ => ?_
  have a1 : r1.val.length = M.val * room := a1.trans l1
  refine spec_bind (join_up_spec x.ups.deref r1 (room := if G.unit = .Up then room else 0) (by rw [deref_val, lu]; split <;> rfl)
    (by split <;> omega)) fun r2 ⟨a2, b2⟩ => ?_
  rw [a1] at a2
  rw [deref_val] at b1 b2
  refine spec_bind (cell_spec next 0#usize (by simp; omega)) fun nx hnx => ?_
  have old := hw.primes
  rw [← n0, ← show nx = next.val[0]! from hnx] at old
  have sums (t : ℕ) (d : ℕ) : ∑ i ∈ inFamily k G, (if d = 0 then weightP k i else 1) * (pieceP aes k.terms.long G (keyAt streams i) (a.val + t) : Fp) =
      ∑ j ∈ Finset.range (heldOf k G).length, (if d = 0 then wOf k G j else 1) * (pOf aes k streams G a.val j t : Fp) :=
    (sum_held k G _).symm
  refine spec_bind (Pₘ := fun z : Usize × Slice (draw.Part U64) => Spread 1 L.own G.len.val (PrimeSum (inFamily k G) (weightP k)
    fun i => pieceP aes k.terms.long G (keyAt streams i)) L.primes (a.val + cnt.val) z.1.val z.2.val) ?_ ?_
  · by_cases num : ∃ s, G.unit = .Number s
    · rw [hL.number num] at old ⊢
      exact spread_nil _ w.primes.slice nx _ _ a cnt old _
    have tn := Nat.mul_le_mul_right x.room.val (Nat.add_le_add_left (Bool.toNat_le L.own) 1)
    refine spread_own W core.marker.CopyU64 w.primes.slice nx (alloc.vec.Vec.deref ⟨r2⟩) 1#usize x.room a cnt old hl ha
      (by simp only [deref_val, vec_mk_val, a2]; exact tn.trans (by omega)) (by simp only [deref_val, vec_mk_val, a2]; omega) (by simp) (by omega)
      fun d hd o t ht _ => ?_
    have hd : d ≤ 1 := hd
    rw [deref_val, vec_mk_val, PrimeSum, sums, lanes]
    by_cases up : G.unit = .Up
    · obtain rfl : d = 0 := by
        by_contra z
        rcases hL.own (o (show d = 1 by omega)) with e | e <;> rw [e] at up <;> cases up
      have := ((hp.ups up).2 t ht).2.2
      have e := b2 t
      rw [if_pos up, if_pos (by omega)] at e
      simpa only [Nat.zero_mul, Nat.zero_add, if_true, this] using isP_mod e
    have s : Strung G.unit := by
      rcases hu with ⟨s, e, -⟩ | e | e | e
      exacts [absurd ⟨s, e⟩ num, absurd e up, .inl e, .inr e]
    rw [if_pos s] at lt
    have e := b2 (d * room + t)
    have le := Nat.mul_le_mul_right room hd
    rw [if_neg up, if_neg (by omega), b1, if_pos (by omega)] at e
    obtain ⟨⟨p1, -⟩, p2⟩ := hp.strings s t ht
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · simpa only [Nat.zero_mul, Nat.zero_add, if_true, p1] using isP_mod e
    · simpa only [Nat.one_mul, Nat.one_ne_zero, if_false, one_mul, (p2 (o rfl)).1] using isP_mod e
  rintro ⟨nx', ps⟩ new
  simp only [uncurry_apply_pair]
  step as ⟨_, back, _, hback⟩
  obtain ⟨nr, res⟩ := hw.residues
  rw [hL.small small] at res
  refine ⟨{ h with run := a2 }, ⟨l2, by simp [hback, l3]⟩, fun s hs => ?_, ?_, nr, hL.small small ▸ spread_none res _⟩
  · dsimp only
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by simp; omega), if_neg (by simp)]
    exact p s hs
  · dsimp only
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by simp; omega), if_pos (by simp)]
    exact new

end Refine.SeedEngine.Batch.Proof.Num
