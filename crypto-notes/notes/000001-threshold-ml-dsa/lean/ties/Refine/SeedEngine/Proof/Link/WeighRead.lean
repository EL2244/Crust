import Refine.SeedEngine.Proof.Link.Base
import Refine.SeedEngine.Proof.Long.Pour
import Refine.SeedEngine.Proof.Hash.Residues
import Refine.SeedEngine.Proof.Pads.Short
/-! # The reader of weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Rust.Scalar
open ControlFlow

/-- w reads the tape t from place p on, in strings of k bytes. -/
structure Serves (k : ℕ) (w : link.Weights) (t : Tape) (p : ℕ) : Prop where
  reader : Reads w.reader .Keccak
  tape : t = longTape (fun _ _ _ => 0) .Keccak (bytes w.key.val)
  length : w.held.val.length = 26112
  place : w.at.val ≤ 26112 ∧ w.at.val % k = 0 ∧ 16 * w.next.val + w.at.val = p + 26112
  held : ∀ i, w.at.val ≤ i → i < 26112 → (w.held.val[i]!).val = (t (p + (i - w.at.val))).val

theorem blocks_val : link.Weights.BLOCKS ⦃ r => r.val = 1632 ⦄ := by
  unfold link.Weights.BLOCKS
  have : long.PAGE.val = 68 := by simp [long.PAGE]
  step as ⟨r, hr⟩
  omega

theorem held_keeps (t : Tape) (first : ℕ) : Keeps link.Held.Insts.Seed_engineExtSink t first 1632
    (fun k s => s.val.length = 26112 ∧ ∀ i < 16 * k, (s.val[i]!).val = (t (16 * first + i)).val) := by
  rintro s place b m h1 h2 ⟨h3, h4⟩ hb
  have lb : b.val.length = 16 * m := by simpa [Refine.Mldsa.read] using congrArg List.length hb
  show link.Held.Insts.Seed_engineExtSink.take s place b ⦃ _ ⦄
  unfold link.Held.Insts.Seed_engineExtSink.take
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨s1, back, hs1, hs2, hs3⟩
  have l1 : s1.length = b.length := by scalar_tac
  step as ⟨s2, hs4⟩
  have e : (back s2).val = s.val.setSlice! i.val b.val := by rw [hs3, hs4]; simp [alloc.vec.Vec.setSlice!]; rfl
  refine ⟨by rw [e, Reader.put_length _ _ _ (by omega), h3], fun j hj => ?_⟩
  rw [e]
  by_cases c : j < 16 * place.val
  · rw [← h4 j c]; simp_lists
  · have e2 := congrArg (fun y => (y.getD (j - 16 * place.val) 0).val) hb
    rw [bytes_getD (by omega), Reader.getD_read _ _ _ _ (by omega)] at e2
    have : (s.val.setSlice! i.val b.val)[j]! = b.val[j - i.val]! := by simp_lists
    rw [this, hi, getElem!_pos b.val _ (by omega), e2]
    congr 2; omega

theorem triples_spec (t : Tape) (p : ℕ) (held : Slice U8) (out : alloc.vec.Vec U32) (n here : Usize)
    (hl : 3 * here.val ≤ held.val.length) (ho : n.val + here.val < out.val.length)
    (hb : ∀ i < 3 * here.val, (held.val[i]!).val = (t (p + i)).val) :
    link.Weights.values_loop0_loop1 ⟨0#usize, here⟩ out n held ⦃ o m => o.val.length = out.val.length ∧
      m.val = n.val + (kept t p here.val).length ∧ nats (o.val.take m.val) = nats (out.val.take n.val) ++ kept t p here.val ⦄ := by
  unfold link.Weights.values_loop0_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × Usize) => x.1.val.length = out.val.length ∧
      x.2.val = n.val + (kept t p k).length ∧ nats (x.1.val.take x.2.val) = nats (out.val.take n.val) ++ kept t p k)
    _ _ _ _ (by simp) (by simp [kept]) ?_ ?_
  · rintro i it it' ⟨o, m⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [link.Weights.values_loop0_loop1.body, e, bind_tc_ok]
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    have kl := kept_le t p i.val
    have := out.property
    step*
    · have : i14.val ≤ 1 := by rw [i14_post]; exact Bool.toNat_le _
      omega
    have g : ∀ j < 3, (b.val[j]!).val = (t (p + 3 * i.val + j)).val := fun j hj => by
      rw [Nat.add_assoc, ← hb _ (by omega), b_post, ← i1_post]; simp_lists
    have b0 : i5.val = (t (p + 3 * i.val)).val := by
      rw [i5_post, U8.cast_U32_val_eq, i4_post, ← getElem!_pos, g 0 (by omega)]; rfl
    have b1 : i7.val = (t (p + 3 * i.val + 1)).val := by
      rw [i7_post, U8.cast_U32_val_eq, i6_post, ← getElem!_pos, g 1 (by omega)]
    have b2 : i11.val = (t (p + 3 * i.val + 2)).val := by
      rw [i11_post, U8.cast_U32_val_eq, i10_post, ← getElem!_pos, g 2 (by omega)]
    have l0 := (t (p + 3 * i.val)).isLt
    have l1 := (t (p + 3 * i.val + 1)).isLt
    have e8 : i8.val = i7.val * 2 ^ 8 := by rw [i8_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have e9 : i9.val = i5.val + i7.val * 2 ^ 8 := by rw [i9_post]; exact or_high (by omega) e8
    have e12 : i12.val = i11.val % 2 ^ 7 := by rw [i12_post]; exact and_low rfl
    have e13 : i13.val = i12.val * 2 ^ 16 := by rw [i13_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x.val = triple t (p + 3 * i.val) := by
      rw [x_post, or_high (k := 16) (by omega) e13, triple_eq]; omega
    have e14 : i14.val = if triple t (p + 3 * i.val) < q then 1 else 0 := by
      rw [i14_post, ← ex]
      by_cases c : x.val < q
      · rw [if_pos c, decide_eq_true (show x < mldsa.ring.Q by scalar_tac)]; simp
      · rw [if_neg c, decide_eq_false (show ¬ x < mldsa.ring.Q by scalar_tac)]; simp
    refine ⟨_, rfl, by simp [*], ?_, ?_⟩
    · dsimp only
      rw [n1_post, e14, kept_succ, List.length_append]; split <;> simp [h2, Nat.add_assoc]
    · dsimp only
      rw [n1_post, e14, kept_succ, index_mut_back_post, alloc.vec.Vec.set_val_eq, ← List.append_assoc, ← h3]
      split
      · rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), nats_append, ← ex]; rfl
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
  · rintro it it' ⟨o, m⟩ e h
    simp only [link.Weights.values_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem doubles_spec (t : Tape) (p : ℕ) (held : Slice U8) (out : alloc.vec.Vec U32) (n here : Usize)
    (hl : 2 * here.val ≤ held.val.length) (ho : n.val + here.val < out.val.length)
    (hb : ∀ i < 2 * here.val, (held.val[i]!).val = (t (p + i)).val) :
    link.Weights.values_loop0_loop0 ⟨0#usize, here⟩ out n held ⦃ o m => o.val.length = out.val.length ∧
      m.val = n.val + (Pads.good 1021 (fun k => double t (p + 2 * k)) here.val).length ∧
      nats (o.val.take m.val) = nats (out.val.take n.val) ++ Pads.good 1021 (fun k => double t (p + 2 * k)) here.val ⦄ := by
  unfold link.Weights.values_loop0_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × Usize) => x.1.val.length = out.val.length ∧
      x.2.val = n.val + (Pads.good 1021 (fun k => double t (p + 2 * k)) k).length ∧
      nats (x.1.val.take x.2.val) = nats (out.val.take n.val) ++ Pads.good 1021 (fun k => double t (p + 2 * k)) k)
    _ _ _ _ (by simp) (by simp [Pads.good]) ?_ ?_
  · rintro i it it' ⟨o, m⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [link.Weights.values_loop0_loop0.body, e, bind_tc_ok]
    have hq := Pads.mod_val
    have kl := Pads.good_le 1021 (fun k => double t (p + 2 * k)) i.val
    have := out.property
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8, _⟩
    step as ⟨i9, e9, _⟩
    step as ⟨old, back, _, eb⟩
    step as ⟨x, ex, _⟩
    have lm : m.val < o.val.length := by omega
    have ev : (back x).val = o.val.set m.val x := by rw [eb]; simp
    step with cell_spec (back x) m (by rw [ev, List.length_set]; exact lm) as ⟨z, ez⟩
    rw [ev, Groups.get_set lm, if_pos rfl] at ez
    subst ez
    step as ⟨i12, e12⟩
    have b0 : i3.val = (t (p + 2 * i.val)).val := by rw [e3, U8.cast_U32_val_eq, e2, ← getElem!_pos, e1, hb _ (by omega)]
    have b1 : i7.val = (t (p + 2 * i.val + 1)).val := by
      rw [e7, U8.cast_U32_val_eq, e6, ← getElem!_pos, e5, e4, hb _ (by omega), Nat.add_assoc]
    have l0 := (t (p + 2 * i.val)).isLt
    have f8 : i8.val = i7.val % 2 ^ 2 := by rw [e8]; exact and_low rfl
    have f9 : i9.val = i8.val * 2 ^ 8 := by rw [e9, Nat.shiftLeft_eq, U32.size_eq]; omega
    have fx : z.val = double t (p + 2 * i.val) := by rw [ex, or_high (k := 8) (by omega) f9, Pads.double_eq]; omega
    have f12 : i12.val = if double t (p + 2 * i.val) < 1021 then 1 else 0 := by
      rw [e12, ← fx]
      by_cases c : z.val < 1021
      · rw [if_pos c, decide_eq_true (show z < fp.MOD by scalar_tac)]; simp
      · rw [if_neg c, decide_eq_false (show ¬ z < fp.MOD by scalar_tac)]; simp
    have l12 : i12.val ≤ 1 := by rw [f12]; split <;> omega
    step as ⟨n1, en⟩
    refine ⟨_, rfl, by simp [ev, h1], ?_, ?_⟩
    · dsimp only
      rw [en, f12, Pads.good_succ, List.length_append]; split <;> simp [h2, Nat.add_assoc]
    · dsimp only
      rw [en, f12, Pads.good_succ, ev, ← List.append_assoc, ← h3]
      split
      · rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self lm, nats_append, ← fx]; rfl
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
  · rintro it it' ⟨o, m⟩ e h
    simp only [link.Weights.values_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem new_spec {s t i} (k : ℕ) (hk : 26112 % k = 0) (h : Gives s t i) : link.Weights.new s ⦃ w s' =>
    Serves k w (longTape (fun _ _ _ => 0) .Keccak (read t i 64)) 0 ∧ Gives s' t (i + 64) ⦄ := by
  unfold link.Weights.new
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step with squeeze_array s (Array.repeat 64#usize 0#u8) h as ⟨s', y, h1, h2⟩
  step with blocks_val as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with fromElem_spec core.clone.CloneU8 0#u8 rfl b as ⟨v, hv⟩
  step with blocks_val as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step with reader_new_spec as ⟨r, hr⟩
  exact ⟨⟨hr, by rw [← h1], by simp [hv]; omega, by rw [show d.val = 26112 by omega]; simp [hk], fun j h1 h2 => by dsimp only at h1; omega⟩, h2⟩

theorem no_turn (held : Slice U8) (out : alloc.vec.Vec U32) (n : Usize) :
    link.Weights.values_loop0_loop0 ⟨0#usize, 0#usize⟩ out n held ⦃ o m => o = out ∧ m = n ⦄ := by
  unfold link.Weights.values_loop0_loop0
  refine index_loop _ (fun _ (x : alloc.vec.Vec U32 × Usize) => x.1 = out ∧ x.2 = n) _ _ _ _ le_rfl ⟨rfl, rfl⟩ ?_ ?_
  · intro i it it' x hi; simp at hi
  · rintro it it' ⟨o, m⟩ e h
    simp only [link.Weights.values_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem no_turn' (held : Slice U8) (out : alloc.vec.Vec U32) (n : Usize) :
    link.Weights.values_loop0_loop1 ⟨0#usize, 0#usize⟩ out n held ⦃ o m => o = out ∧ m = n ⦄ := by
  unfold link.Weights.values_loop0_loop1
  refine index_loop _ (fun _ (x : alloc.vec.Vec U32 × Usize) => x.1 = out ∧ x.2 = n) _ _ _ _ le_rfl ⟨rfl, rfl⟩ ?_ ?_
  · intro i it it' x hi; simp at hi
  · rintro it it' ⟨o, m⟩ e h
    simp only [link.Weights.values_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem values_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {w t i l j} (count : Usize) (h : Serves 3 w t i)
    (e : manyBelowQ t count.val i = some (l, j)) (hj : j < 2 ^ 56) :
    link.Weights.values w count false ⦃ r w' => nats r.val = l ∧ Serves 3 w' t j ⦄ := by
  have um := umax W
  have far := (manyBelowQ_facts e).2.2
  have key : ∀ out : alloc.vec.Vec U32, out.val.length = count.val + 1 → link.Weights.values_loop0 w count false out 0#usize
      ⦃ w' r => nats (r.val.take count.val) = l ∧ Serves 3 w' t j ⦄ := fun out ho => by
    unfold link.Weights.values_loop0
    refine ghost_loop _ (fun m (x : link.Weights × alloc.vec.Vec U32 × Usize) => ∃ p l', m = j - p ∧ Serves 3 x.1 t p ∧
      x.2.1.val.length = count.val + 1 ∧ x.2.2.val ≤ count.val ∧ l = nats (x.2.1.val.take x.2.2.val) ++ l' ∧
      manyBelowQ t (count.val - x.2.2.val) p = some (l', j)) _ ?_ _ _ ⟨i, l, rfl, h, ho, by simp, by simp [nats], by simpa using e⟩
    rintro m ⟨s, o, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold link.Weights.values_loop0.body
    split
    · rename_i ha
      have ha : a.val < count.val := by scalar_tac
      have far := (manyBelowQ_facts h5).2.2
      obtain ⟨p1, p2, p3⟩ := h1.place
      dsimp only
      apply spec_bind (Pₘ := fun x : long.Reader × Usize × link.Held × Usize =>
        Serves 3 ⟨x.1, s.key, x.2.1, x.2.2.1, x.2.2.2⟩ t p ∧ x.2.2.2.val < 26112)
      · split
        · rename_i c
          have c : s.at.val = 26112 := by rw [c, ← h1.length]; simp
          step with blocks_val as ⟨b, hb⟩
          step with pour_spec W A h1.reader s.key s.next b s.held (I := fun k s' => s'.val.length = 26112 ∧
            ∀ i < 16 * k, (s'.val[i]!).val = (t (16 * s.next.val + i)).val) (by omega) ⟨h1.length, by simp⟩ _
            (by rw [hb, h1.tape]; exact held_keeps _ _) as ⟨r1, s1, g1, g2, g3⟩
          step with blocks_val as ⟨b', hb'⟩
          step as ⟨n, hn⟩
          refine ⟨⟨g1, h1.tape, g2, by simp; omega, fun i _ hi => ?_⟩, by simp⟩
          rw [g3 i (by omega)]; congr 2; simp; omega
        · rename_i c
          refine (spec_ok _).2 ⟨h1, ?_⟩
          have : s.at.val ≠ 26112 := fun x => c (UScalar.eq_of_val_eq (by rw [x, ← h1.length]; simp))
          dsimp only; omega
      rintro ⟨r, n, held, b⟩ ⟨g, gb⟩
      obtain ⟨q1, q2, q3⟩ := g.place
      have gl := g.length
      dsimp only at gb q1 q2 q3 gl ⊢
      step as ⟨rest, hr1, hr2⟩
      simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have lr : rest.val.length = 26112 - b.val := by rw [hr1, List.length_drop, gl]
      apply spec_bind (Pₘ := fun c : Usize => 0 < c.val ∧ 3 * c.val ≤ 26112 - b.val ∧ a.val + c.val ≤ count.val)
      · split
        · step as ⟨c, hc⟩
          scalar_tac
        · step as ⟨c, hc⟩
          scalar_tac
      rintro c ⟨c0, c1, c2⟩
      step with no_turn as ⟨o1, a1, e1, e2⟩
      subst e1 e2
      step with triples_spec t p rest o1 a1 c (by omega) (by omega) (fun k hk => by
        have := g.held (b.val + k) (by simp) (by omega)
        dsimp only at this
        rw [Nat.add_sub_cancel_left] at this
        rw [← this, hr1]; simp_lists) as ⟨o2, a2, u1, u2, u3⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      obtain ⟨l'', m1, m2⟩ := many_pass h5 c.val (by omega)
      have kl := kept_le t p c.val
      refine .inl ⟨_, _, rfl, ?_, p + 3 * c.val, l'', rfl, ⟨g.reader, g.tape, g.length, by dsimp only; omega, fun k k1 k2 => ?_⟩,
        u1.trans h2, by dsimp only; omega, ?_, ?_⟩
      · omega
      · dsimp only at k1 ⊢
        have := g.held k (by dsimp only; omega) k2
        dsimp only at this
        rw [this]; congr 2; omega
      · dsimp only
        rw [h4, m1, u3, List.append_assoc]
      · dsimp only
        rwa [u2, ← Nat.sub_sub]
    · rename_i ha
      have ha : a.val = count.val := by scalar_tac
      rw [ha, Nat.sub_self] at h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
      rw [ha, List.append_nil] at h4
      exact (spec_ok _).2 (.inr ⟨_, rfl, h4.symm, h1⟩)
  unfold link.Weights.values
  step as ⟨c, hc⟩
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl c as ⟨v, hv⟩
  step with key v (by simp [hv, hc]) as ⟨w', r, h1, h2⟩
  step as ⟨u, hu⟩
  exact ⟨hu ▸ h1, h2⟩

theorem shorts_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {w t i l j} (count : Usize) (h : Serves 2 w t i)
    (e : manyBelowP t count.val i = some (l, j)) (hj : j < 2 ^ 56) :
    link.Weights.values w count true ⦃ r w' => nats r.val = l ∧ Serves 2 w' t j ⦄ := by
  have um := umax W
  have far := (Pads.manyBelowP_facts e).2.2
  have key : ∀ out : alloc.vec.Vec U32, out.val.length = count.val + 1 → link.Weights.values_loop0 w count true out 0#usize
      ⦃ w' r => nats (r.val.take count.val) = l ∧ Serves 2 w' t j ⦄ := fun out ho => by
    unfold link.Weights.values_loop0
    refine ghost_loop _ (fun m (x : link.Weights × alloc.vec.Vec U32 × Usize) => ∃ p l', m = j - p ∧ Serves 2 x.1 t p ∧
      x.2.1.val.length = count.val + 1 ∧ x.2.2.val ≤ count.val ∧ l = nats (x.2.1.val.take x.2.2.val) ++ l' ∧
      manyBelowP t (count.val - x.2.2.val) p = some (l', j)) _ ?_ _ _ ⟨i, l, rfl, h, ho, by simp, by simp [nats], by simpa using e⟩
    rintro m ⟨s, o, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold link.Weights.values_loop0.body
    split
    · rename_i ha
      have ha : a.val < count.val := by scalar_tac
      have far := (Pads.manyBelowP_facts h5).2.2
      obtain ⟨p1, p2, p3⟩ := h1.place
      dsimp only
      apply spec_bind (Pₘ := fun x : long.Reader × Usize × link.Held × Usize =>
        Serves 2 ⟨x.1, s.key, x.2.1, x.2.2.1, x.2.2.2⟩ t p ∧ x.2.2.2.val < 26112)
      · split
        · rename_i c
          have c : s.at.val = 26112 := by rw [c, ← h1.length]; simp
          step with blocks_val as ⟨b, hb⟩
          step with pour_spec W A h1.reader s.key s.next b s.held (I := fun k s' => s'.val.length = 26112 ∧
            ∀ i < 16 * k, (s'.val[i]!).val = (t (16 * s.next.val + i)).val) (by omega) ⟨h1.length, by simp⟩ _
            (by rw [hb, h1.tape]; exact held_keeps _ _) as ⟨r1, s1, g1, g2, g3⟩
          step with blocks_val as ⟨b', hb'⟩
          step as ⟨n, hn⟩
          refine ⟨⟨g1, h1.tape, g2, by simp; omega, fun i _ hi => ?_⟩, by simp⟩
          rw [g3 i (by omega)]; congr 2; simp; omega
        · rename_i c
          refine (spec_ok _).2 ⟨h1, ?_⟩
          have : s.at.val ≠ 26112 := fun x => c (UScalar.eq_of_val_eq (by rw [x, ← h1.length]; simp))
          dsimp only; omega
      rintro ⟨r, n, held, b⟩ ⟨g, gb⟩
      obtain ⟨q1, q2, q3⟩ := g.place
      have gl := g.length
      dsimp only at gb q1 q2 q3 gl ⊢
      step as ⟨rest, hr1, hr2⟩
      simp only [if_true, bind_tc_ok]
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have lr : rest.val.length = 26112 - b.val := by rw [hr1, List.length_drop, gl]
      apply spec_bind (Pₘ := fun c : Usize => 0 < c.val ∧ 2 * c.val ≤ 26112 - b.val ∧ a.val + c.val ≤ count.val)
      · split
        · step as ⟨c, hc⟩
          scalar_tac
        · step as ⟨c, hc⟩
          scalar_tac
      rintro c ⟨c0, c1, c2⟩
      step with doubles_spec t p rest o a c (by omega) (by omega) (fun k hk => by
        have := g.held (b.val + k) (by simp) (by omega)
        dsimp only at this
        rw [Nat.add_sub_cancel_left] at this
        rw [← this, hr1]; simp_lists) as ⟨o2, a2, u1, u2, u3⟩
      step with no_turn' as ⟨o1, a1, e1, e2⟩
      subst e1 e2
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      obtain ⟨l'', m1, m2⟩ := Pads.short_pass h5 c.val (by omega)
      have kl := Pads.good_le 1021 (fun k => double t (p + 2 * k)) c.val
      refine .inl ⟨_, _, rfl, ?_, p + 2 * c.val, l'', rfl, ⟨g.reader, g.tape, g.length, by dsimp only; omega, fun k k1 k2 => ?_⟩,
        u1.trans h2, by dsimp only; omega, ?_, ?_⟩
      · omega
      · dsimp only at k1 ⊢
        have := g.held k (by dsimp only; omega) k2
        dsimp only at this
        rw [this]; congr 2; omega
      · dsimp only
        rw [h4, m1, u3, List.append_assoc]
      · dsimp only
        rwa [u2, ← Nat.sub_sub]
    · rename_i ha
      have ha : a.val = count.val := by scalar_tac
      rw [ha, Nat.sub_self] at h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
      rw [ha, List.append_nil] at h4
      exact (spec_ok _).2 (.inr ⟨_, rfl, h4.symm, h1⟩)
  unfold link.Weights.values
  step as ⟨c, hc⟩
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl c as ⟨v, hv⟩
  step with key v (by simp [hv, hc]) as ⟨w', r, h1, h2⟩
  step as ⟨u, hu⟩
  exact ⟨hu ▸ h1, h2⟩

theorem many_split {t a b i l j} (e : manyBelowQ t (a + b) i = some (l, j)) :
    ∃ k, manyBelowQ t a i = some (l.take a, k) ∧ manyBelowQ t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, manyBelowQ, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨k', e5, e6⟩ := ih e3
    exact ⟨k', by rw [manyBelowQ, e1, Option.bind_some, e5]; rfl, e6⟩
theorem many_split' {t a b i l j} (e : manyBelowP t (a + b) i = some (l, j)) :
    ∃ k, manyBelowP t a i = some (l.take a, k) ∧ manyBelowP t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, manyBelowP, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨k', e5, e6⟩ := ih e3
    exact ⟨k', by rw [manyBelowP, e1, Option.bind_some, e5]; rfl, e6⟩

/-- BelowQ or BelowP, by the modulus. -/
def manyIn (m : ℕ) (t : Tape) (n i : ℕ) : Option (List ℕ × ℕ) := if m = 0 then manyBelowQ t n i else manyBelowP t n i
def widthIn (m : ℕ) : ℕ := if m = 0 then 3 else 2
theorem manyIn_facts {m t n i l j} (e : manyIn m t n i = some (l, j)) : l.length = n ∧ (∀ x ∈ l, x < modValue m) ∧ i ≤ j := by
  unfold manyIn at e
  unfold modValue
  split at e <;> rename_i c
  · rw [if_pos c]; have := manyBelowQ_facts e; exact ⟨this.1, this.2.1, by omega⟩
  · rw [if_neg c]; have := Pads.manyBelowP_facts e; exact ⟨this.1, this.2.1, by omega⟩
theorem manyIn_split {m t a b i l j} (e : manyIn m t (a + b) i = some (l, j)) :
    ∃ k, manyIn m t a i = some (l.take a, k) ∧ manyIn m t b k = some (l.drop a, j) := by
  unfold manyIn at *
  split_ifs at *
  · exact many_split e
  · exact many_split' e
theorem valuesIn_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {w t i l j} (m count : Usize) (hm : m.val ≤ 1)
    (h : Serves (widthIn m.val) w t i) (e : manyIn m.val t count.val i = some (l, j)) (hj : j < 2 ^ 56) :
    link.Weights.values w count (decide (m = 1#usize)) ⦃ r w' => nats r.val = l ∧ Serves (widthIn m.val) w' t j ⦄ := by
  rcases two_cases hm with c | c
  · obtain rfl : m = 0#usize := UScalar.eq_of_val_eq c
    exact values_spec W A count h e hj
  · obtain rfl : m = 1#usize := UScalar.eq_of_val_eq c
    exact shorts_spec W A count h e hj

end Refine.SeedEngine.Batch.Proof.Link
