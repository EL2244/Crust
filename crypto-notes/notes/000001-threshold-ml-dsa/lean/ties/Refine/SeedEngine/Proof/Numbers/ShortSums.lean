import Refine.SeedEngine.Proof.Numbers.Short
import Refine.SeedEngine.Proof.Draw.ShortSums
/-! # The sums of a short region modulo P, set by set -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {aes : Cipher} {k : keys.Keys} {streams : List (Array U8 64#usize)} {G : Region} {t c : ℕ} {s : draw.short.Sums}

/-- The sums after t sets, with c products since the last reduction. -/
def SummedP (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (t c : ℕ) (s : draw.short.Sums) : Prop :=
  s.wide.val.val.length = 2 * G.len.val ∧ ∀ i < G.len.val,
    (((s.wide.val.val[i]!).val : Fp) = ∑ j ∈ upTo k G t, weightP k j * stringAt aes k.terms.long G (keyAt streams j) i ∧
      (s.wide.val.val[i]!).val ≤ 2 ^ 49 + c * 2 ^ 113) ∧
    (s.own = true → ((s.wide.val.val[G.len.val + i]!).val : Fp) = ∑ j ∈ upTo k G t, (stringAt aes k.terms.long G (keyAt streams j) i : Fp) ∧
      (s.wide.val.val[G.len.val + i]!).val ≤ t * 2 ^ 64)

theorem SummedP.skip (h : SummedP aes k streams G t c s) (hn : ¬ InFamily G.family (setAt k t)) : SummedP aes k streams G (t + 1) (c + 1) s := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 i hi
  refine ⟨⟨by rw [sum_upTo, if_neg hn, add_zero]; exact h1, h2.trans (by rw [Nat.add_mul]; omega)⟩, fun o => ?_⟩
  exact ⟨by rw [sum_upTo, if_neg hn, add_zero]; exact (h3 o).1, (h3 o).2.trans (by rw [Nat.add_mul]; omega)⟩
theorem roomP_spec (W : Words64) (hk : Keyed k) (u : G.unit = .Prime) (hl : G.len.val < 2 ^ 39) :
    draw.short.room k G ⦃ s => (s.own = true ↔ Owns G.family k.me.val) ∧ SummedP aes k streams G 0 0 s ⦄ := by
  have big := umax W
  have hme : k.me.val < 32 := by have := hk.me; have := hk.valid.2.2.1; omega
  unfold draw.short.room
  simp only [u, bind_assoc, bind_tc_ok]
  step as ⟨i, hi⟩
  step with fromElem_spec as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step with fromElem_spec as ⟨v1, hv1⟩
  step as ⟨z1, hz1⟩
  step with knows_spec k _ hme as ⟨b, hb⟩
  have zero (j : ℕ) : (z1.val.val[j]!).val = 0 := by
    rw [hz1, hv1]
    by_cases c : j < i.val
    · rw [getElem!_pos _ j (by simpa using c), List.getElem_replicate]; rfl
    · rw [getElem!_neg _ j (by simpa using c)]; rfl
  exact ⟨hb, by simp [hz1, hv1, hi], fun j _ => by simp only [zero]; simp [upTo]⟩
theorem SummedP.add (W : Words64) [X : Ext] (A : Aes X aes) (h : SummedP aes k streams G t c s) (u : G.unit = .Prime)
    (hs : G.start.val < 2 ^ 50) (hl : G.len.val < 2 ^ 39) (hf : InFamily G.family (setAt k t)) (hc : c < 2 ^ 14) (ht : t < 2 ^ 32)
    (words : Slice U64) (weight : U64) (hy : IsP weight (weightP k t)) (key : Array U8 64#usize) (a : Usize) (hw : words.val.length = G.len.val)
    (he : ∀ w < G.len.val, (words.val[w]!).val = wordAt (longTape aes k.terms.long (keyAt streams t)) (2 * G.start.val + w))
    (hk : bytes key.val = keyAt streams t) (ha : a.val = 4 * G.start.val) : draw.short.add_primes s words weight k key a ⦃ s' words' =>
      s'.own = s.own ∧ SummedP aes k streams G (t + 1) (c + 1) s' ∧ words'.val.length = words.val.length ⦄ := by
  have lt : weight.val < 2 ^ 49 := hy.1.trans (by decide)
  refine spec_mono (add_primes_spec W A s words weight k key a h.1 hw (by omega) (fun i hi => by have := (h.2 i hi).1.2; omega)
    fun o i hi => by have := ((h.2 i hi).2 o).2; omega) ?_
  rintro ⟨s', x⟩ ⟨o, -, l, lx, p⟩
  refine ⟨o, ⟨l, fun i hi => ?_⟩, lx.trans hw.symm⟩
  obtain ⟨p1, p2, p3⟩ := p i hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 i hi
  have e : (x.val[i]!).val = stringAt aes k.terms.long G (keyAt streams t) i := by
    rw [p1, he i hi, stringAt, numberAt, u, wordAt, hk, ha, show 8 * (2 * G.start.val + i) = 16 * G.start.val + 8 * i by omega]; rfl
  have bx : (x.val[i]!).val < 2 ^ 64 := (x.val[i]!).hBounds
  have := Nat.mul_le_mul bx.le lt.le
  refine ⟨⟨?_, by rw [p2, Nat.add_mul]; omega⟩, fun o' => ?_⟩
  · rw [sum_upTo, if_pos hf, p2, ← h1, ← hy.2, ← e, resP]; push_cast; ring
  · rw [o] at o'
    rw [if_pos o'] at p3
    exact ⟨by rw [sum_upTo, if_pos hf, p3, ← (h3 o').1, ← e]; push_cast; ring, by have := (h3 o').2; rw [p3, Nat.add_mul]; omega⟩
theorem SummedP.lower (h : SummedP aes k streams G t c s) (u : G.unit = .Prime) :
    draw.short.lower G s ⦃ s' => s'.own = s.own ∧ SummedP aes k streams G t 0 s' ⦄ := by
  have hl := h.1
  unfold draw.short.lower
  simp only [unitEq, u, reduceCtorEq, decide_true, decide_false, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
  unfold draw.short.lower_loop1
  refine index_loop _ (fun j (z : draw.short.Sums) => z.own = s.own ∧ z.wide.val.val.length = s.wide.val.val.length ∧
    ∀ i, (z.wide.val.val[i]!).val = if i < j then (s.wide.val.val[i]!).val % wideP else (s.wide.val.val[i]!).val) _ _ _ s (by simp)
    ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' z hi e ⟨h1, l, p⟩
    simp only [draw.short.lower_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
    refine spec_bind (cell_spec z.wide.val i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (reduce_wide _) fun v hv => ?_
    step as ⟨o, back, ho, hb⟩
    step as ⟨y, hy⟩
    have hy : y.val = v.val := by rw [hy]; exact U64.cast_U128_val_eq _
    refine ⟨_, rfl, h1, by simp [hb, l], fun w => ?_⟩
    dsimp only
    rw [hb, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    by_cases c : w = i.val
    · subst c; rw [if_pos rfl, if_pos (by omega), hy, hv, p, if_neg (by omega)]
    · rw [if_neg c, p w]; exact if_congr (by omega) rfl rfl
  · rintro it it' z e ⟨h1, l, p⟩
    simp only [draw.short.lower_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, l.trans hl, fun i hi => ?_⟩
    obtain ⟨⟨g1, -⟩, g3⟩ := h.2 i hi
    have := (Nat.mod_lt (s.wide.val.val[i]!).val wideP_pos).trans (show wideP < 2 ^ 49 by decide)
    rw [p, p, if_pos hi, if_neg (by omega), h1]
    exact ⟨⟨by rw [ZMod.natCast_mod, g1], by omega⟩, g3⟩

end Refine.SeedEngine.Batch.Proof.Num
