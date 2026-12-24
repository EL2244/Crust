import Refine.MoulinHelped.Core.Proof.Stream.Draw
import Refine.MoulinHelped.Core.Proof.Stream.DrawsMath
open Refine.Moulin
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Helped.Code ControlFlow
variable {F : Type} {I : field.Scalar F} {m bits w : ℕ}

structure Sizes (m bits w : ℕ) : Prop where
  hb : bits = m.log2 + 1
  hw : w = (bits + 7) / 8
  h3 : w = 3 ∨ w = 6
theorem width_spec (L : Laws I m) (z : Sizes m bits w) : hash.width I ⦃ r => r.val = 8 * w ⦄ := by
  obtain ⟨hb, hw, h3⟩ := z
  unfold hash.width
  refine spec_bind L.bits_eq fun b eb => ?_
  step as ⟨i1, h1⟩
  have : i1.val = b.val := by scalar_tac
  have : i1.val ≤ 48 := by omega
  step as ⟨i2, h2⟩
  step as ⟨i3, h4⟩
  have : i3.val ≤ 6 := by omega
  step as ⟨r, hr⟩
  omega
theorem try_at_spec (L : Laws I m) (z : Sizes m bits w) (own : Std.Array U64 4#usize) (u : Xof) («at» : Usize) (i : ℕ)
    (h : ∀ j < 3, own.val[j]!.val = Xof.lead (u.past (8 * j)) 8) (h0 : own.val[3]!.val = 0) (ha : «at».val = 8 * (w * i))
    (hi : w * i + w ≤ 24) : hash.word_from I own «at» ⦃ r => r.val = u.word' bits w i ⦄ := by
  obtain ⟨hb, hw, h3⟩ := z
  have hl : own.val.length = 4 := own.property
  unfold hash.word_from
  step as ⟨q, hq⟩
  step as ⟨a, ea⟩
  step as ⟨r, hr⟩
  step as ⟨x, hx, _⟩
  step as ⟨q', hq'⟩
  step as ⟨q1, hq1⟩
  step as ⟨b, eb⟩
  step as ⟨b1, hb1, _⟩
  step as ⟨r', hr'⟩
  step as ⟨s, hs⟩
  step as ⟨y, hy, _⟩
  step as ⟨j, hj⟩
  refine spec_bind L.bits_eq fun c ec => mask_spec c (by omega) (by omega) fun k hk => (spec_ok _).2 ?_
  have sz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have ea' : a.val = own.val[q.val]!.val := by rw [ea, getElem!_pos]
  have eb' : b.val = own.val[q.val + 1]!.val := by rw [eb, getElem!_pos own.val _ (by omega)]; congr 2; omega
  rw [UScalar.val_and, hk, Nat.and_two_pow_sub_one_eq_mod, hj, UScalar.val_or, hx, hy, hb1, hs, sz, show r'.val = r.val by omega,
    join_words (A := a.val) a.bv.isLt (by omega), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), show c.val = bits by omega, Xof.word',
    show w * i = 8 * q.val + r.val / 8 by omega, ← past_past, show r.val = 8 * (r.val / 8) by omega, Nat.mul_div_cancel_left _ (by decide)]
  change (2 ^ 64 * b.val + a.val) / _ % _ = _
  rw [ea', eb', h q.val (by omega)]
  by_cases c : q.val < 2
  · rw [← lead_cut (n := 8 + 8) _ (by omega) (by omega), lead_add, past_past, h _ (by omega), Nat.add_comm, Nat.mul_add_one]
    rfl
  · rw [show q.val + 1 = 3 by omega, h0, ← lead_cut (n := 8) _ (by omega) (by omega), Nat.mul_zero, Nat.zero_add]

def Holds (L : Laws I m) (kept : List F) (held : ℕ) (ks : List ℕ) : Prop :=
  held = ks.length ∧ (∀ x ∈ kept.take held, L.good x) ∧ (kept.take held).map L.val = ks.map (Nat.cast)
theorem keep_spec (L : Laws I m) (z : Sizes m bits w) (own : Std.Array U64 4#usize) (t : Xof) (read room : Usize) (kept : Slice F)
    (held : Usize) (h : ∀ j < 3, own.val[j]!.val = Xof.lead ((t.past (w * read.val)).past (8 * j)) 8) (h0 : own.val[3]!.val = 0)
    (hr : read.val + 24 / w ≤ kept.val.length) (hk : Holds L kept.val held.val (t.vals' m bits w (min read.val room.val))) :
    hash.keep I own read room kept held ⦃ r => r.2.val.length = kept.val.length ∧
      Holds L r.2.val r.1.val (t.vals' m bits w (min (read.val + 24 / w) room.val)) ⦄ := by
  obtain ⟨W, eW, hW⟩ := spec_imp_exists (width_spec L z)
  obtain ⟨mm, em, hm⟩ := spec_imp_exists L.modulus
  have := z.h3
  have hm' : m < 2 ^ 48 := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by have := z.hb; have := z.hw; omega))
  have W0 : W.val ≠ 0 := by omega
  unfold hash.keep hash.keep_loop
  rw [eW, bind_tc_ok]
  step as ⟨n, hn⟩
  have en : n.val = 24 / w := by rw [hn, hW]; exact Nat.mul_div_mul_left 24 w (m := 8) (by decide)
  refine Turns.span_loop _ (fun k (x : Slice F × Usize) => x.1.val.length = kept.val.length ∧
    Holds L x.1.val x.2.val (t.vals' m bits w (min (read.val + k) room.val))) _ _ _ _ (Nat.zero_le _) ⟨rfl, hk⟩ ?_ ?_
  · rintro i it it' ⟨v, c⟩ hi e ⟨v0, v1, v2, v3⟩
    dsimp only at v0 v1 v2 v3
    have hc := vals_length_le (t := t) (m := m) (bits := bits) (w := w) (min (read.val + i.val) room.val)
    have hi' : w * i.val + w ≤ 24 := by rcases this with c | c <;> subst c <;> omega
    have := kept.property
    simp only [hash.keep_loop.body, e, eW, em, bind_tc_ok]
    step as ⟨a, ha⟩
    · have := usize_big
      rw [hW, show i.val * (8 * w) = 8 * (w * i.val) by ring]; omega
    refine spec_bind (try_at_spec L z own _ a i.val h h0 (by rw [ha, hW]; ring) hi') fun x hx => ?_
    rw [word_past] at hx
    have lx : x.val < 2 ^ 48 := hx ▸ (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right two_pos (by have := z.hw; omega))
    obtain ⟨y, ey, -⟩ := spec_imp_exists (L.residue_any x)
    rw [ey, bind_tc_ok]
    step as ⟨s, es⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf, _⟩
    step as ⟨f', hf'⟩
    step as ⟨p, hp⟩
    step as ⟨g, hg⟩
    step as ⟨o, ho⟩
    have ef : f'.val = if x.val < m then 1 else 0 := by
      have : f.val = if x.val < m then 1 else 0 := by
        rw [hf, hd, core.num.U64.wrapping_sub_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.shiftRight_eq_div_pow]
        split <;> omega
      rw [hf', UScalar.cast_val_eq, this]
      split <;> simp
    have eo : o.val = if x.val < m ∧ read.val + i.val < room.val then 1 else 0 := by
      rw [ho, UScalar.val_and, ef, hg]
      by_cases c1 : x.val < m <;> by_cases c2 : read.val + i.val < room.val <;> simp [c1, c2, hp]
    step as ⟨c', hc'⟩
    · split at eo <;> omega
    have tk : s.val.take c.val = v.val.take c.val := by rw [es, Slice.set_val_eq, List.take_set_of_le le_rfl]
    refine ⟨_, rfl, by simp [es, v0], ?_⟩
    dsimp only
    split at eo
    · next k =>
      obtain ⟨y', ey', g1, g2⟩ := spec_imp_exists (L.residue x k.1)
      obtain rfl : y = y' := by simpa [ey] using ey'
      have t1 : s.val.take (c.val + 1) = v.val.take c.val ++ [y] := by
        rw [List.take_succ_eq_append_getElem (by simp [es]; omega), tk]; simp [es]
      rw [show min (read.val + i.val) room.val = read.val + i.val by omega] at v1 v3
      rw [show min (read.val + (i.val + 1)) room.val = read.val + i.val + 1 by omega, vals_succ, ← hx, if_pos k.1, hc', eo]
      refine ⟨by simp [v1], fun a ha => ?_, by rw [t1]; simp [v3, g2]⟩
      rw [t1] at ha
      exact (List.mem_append.1 ha).elim (v2 a) fun ha => List.mem_singleton.1 ha ▸ g1
    · next k =>
      have : t.vals' m bits w (min (read.val + (i.val + 1)) room.val) = t.vals' m bits w (min (read.val + i.val) room.val) := by
        by_cases c2 : read.val + i.val < room.val
        · rw [show min (read.val + (i.val + 1)) room.val = read.val + i.val + 1 by omega, vals_succ, ← hx,
            if_neg fun c1 => k ⟨c1, c2⟩, List.append_nil, min_eq_left c2.le]
        · congr 1; omega
      rw [this, hc', eo, Nat.add_zero]
      exact ⟨v1, tk ▸ v2, tk ▸ v3⟩
  · rintro it it' ⟨v, c⟩ e h
    simp only [hash.keep_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, en ▸ h⟩
theorem kept_of_spec (L : Laws I m) (z : Sizes m bits w) (words : Slice U64) (t : ℕ → Xof) (lane room : Usize) (kept : Slice F)
    (hl : lane.val < 4) (hw : words.val.length = 204) (h : ∀ j < 204, words.val[j]!.val = wordOfFour t j)
    (hk : kept.val.length = 17 * (24 / w)) : hash.kept_of I words lane room kept ⦃ r => r.2.val.length = kept.val.length ∧
      Holds L r.2.val r.1.val ((t lane.val).vals' m bits w (min kept.val.length room.val)) ⦄ := by
  obtain ⟨W, eW, hW⟩ := spec_imp_exists (width_spec L z)
  have := z.h3
  have W0 : W.val ≠ 0 := by omega
  unfold hash.kept_of hash.kept_of_loop hash.WORDS
  step as ⟨n, hn⟩
  refine Turns.span_loop _ (fun k (x : Slice F × Usize) => x.1.val.length = kept.val.length ∧
    Holds L x.1.val x.2.val ((t lane.val).vals' m bits w (min (k * (24 / w)) room.val))) _ _ _ _ (Nat.zero_le _)
    ⟨rfl, by simp [Holds, Xof.vals']⟩ ?_ ?_
  · rintro i it it' ⟨v, c⟩ hi e ⟨v0, v1⟩
    dsimp only at v0 v1
    simp only [hash.kept_of_loop.body, e, eW, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨p0, h0⟩
    step as ⟨x0, e0⟩
    step as ⟨p1, h1⟩
    step as ⟨x1, e1⟩
    step as ⟨p2, h2⟩
    step as ⟨x2, e2⟩
    step as ⟨k, hk'⟩
    have ek : k.val = 24 / w := by rw [hk', hW]; exact Nat.mul_div_mul_left 24 w (m := 8) (by decide)
    step as ⟨rd, hrd⟩
    · rcases this with c | c <;> subst c <;> scalar_tac
    have wr : w * rd.val = 24 * i.val := by rw [hrd, ek]; rcases this with c | c <;> subst c <;> omega
    have one (j : ℕ) (hj : j < 3) (p : Usize) (hp : p.val = 12 * i.val + lane.val + 4 * j) (b : p.val < words.val.length) :
        words.val[p.val].val = Xof.lead (((t lane.val).past (w * rd.val)).past (8 * j)) 8 := by
      rw [← getElem!_pos words.val p.val b, h _ (by omega), wordOfFour, past_past, wr, show p.val % 4 = lane.val by omega]
      congr 2; omega
    refine spec_bind (keep_spec L z _ (t lane.val) rd room v c (fun j hj => ?_) rfl
      (by rw [v0, hk, hrd, ek, ← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)) (by rw [hrd, ek]; exact v1)) ?_
    · interval_cases j
      · exact e0 ▸ one 0 (by decide) p0 (by omega) _
      · exact e1 ▸ one 1 (by decide) p1 (by omega) _
      · exact e2 ▸ one 2 (by decide) p2 (by omega) _
    rintro ⟨c', v'⟩ ⟨a1, a2⟩
    exact (spec_ok _).2 ⟨_, rfl, a1.trans v0, by rw [Nat.add_one_mul, ← ek, ← hrd, ek]; exact a2⟩
  · rintro it it' ⟨v, c⟩ e h
    simp only [hash.kept_of_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1, by rw [hk, show 17 = n.val by omega]; exact h.2⟩
end Refine.Helped
