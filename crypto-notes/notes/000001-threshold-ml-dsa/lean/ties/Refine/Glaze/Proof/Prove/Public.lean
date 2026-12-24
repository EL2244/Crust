import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Tree
import Refine.Glaze.Proof.Link
import Refine.Glaze.Proof.Prove.Rules
/-! # The statement of a proof -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rules
/-- What Public::new gives: the parts of the statement that read the toss. -/
theorem public_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (pool) (t : session.Checked) (party b k : Usize) (c : Ints)
    (hc : Small 1 (ip c)) (hb : b.val < 2 ^ 16) (hk : k.val < 2 ^ 16) :
    let gk := b.val * (setting g).perBlock + k.val
    Runs (session.Public.new g pool t party b k c) (O.expand (bytes t.seed.val) party.val gk >>= O.rounded) fun r y =>
      bytes r.party.val = two party.val ∧ r.attempt.val = gk ∧ ints r.challenge.val = (ip c).toList ∧ ints r.rotation.val = y ∧
      r.rotation.length = 257 * 257 ∧ nats r.shifts.val = [(shifts cshake (bytes t.seed.val) party.val gk).1,
        (shifts cshake (bytes t.seed.val) party.val gk).2] ∧ r.link = t.lambda ∧
      text r.context = context (bytes pool.val) party.val b.val ∧ r.context.length = 36 := by
  intro gk
  have hw := S.words
  have hmax := hw.max
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have : b.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hb.le hp
  unfold session.Public.new
  refine Runs.step ?_; step as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨j, hj⟩
  refine Runs.step ?_; step as ⟨sh, h1, h2, h3⟩
  refine Runs.step ?_; step as ⟨i1, hi1⟩
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i2, hi2⟩
  refine Runs.step ?_; step as ⟨a1, ha1⟩
  refine Runs.step ?_; step as ⟨s, hs⟩
  have ej : j.val = gk := by rw [hj, hi]; rfl
  have es : s.val = t.seed.val := by rw [hs]; simp
  have hx := S.computes.expand s party j (by rw [hs]; simp)
  rw [es, ej] at hx
  refine Runs.bind hx ?_
  rintro r _ hr rfl
  have hrot := S.shaped.expand _ _ _ _ hr
  have hr2 := S.computes.rounded r hrot
  cases e : O.rounded (rotOf r) with
  | none => rw [e] at hr2; rw [show r.rounded = div from hr2]; show _ = _; simp
  | some y =>
    rw [e] at hr2
    refine Runs.some ?_
    have hy := S.shaped.rounded _ hrot y e
    apply spec_bind hr2
    intro v hv
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨v1, hv1, hv2⟩
    rw [← ej, ← h1]
    refine ⟨two_cast party a i1 hi1 ha, by rw [hi2, usize_cast_u64], ha1, hv, ?_, ?_, hv1, hv2⟩
    · rw [← hy, ← hv]; simp
    · have e3 : i3.val = sh.shift.val := by rw [hi3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have e4 : i4.val = sh.shift2.val := by rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      simp [nats, e3, e4]

/-- The statement that the code builds is the specification's. -/
theorem statement_is [Ext] {g K O ρ} (S : Premises g K O ρ) (P : Pool) (t : session.Checked) (party b k : ℕ) (c : R)
    (r : session.Public) (y : List ℤ) (ht : Canons t.lambda.val)
    (hy : O.expand (bytes t.seed.val) party (b * (setting g).perBlock + k) >>= O.rounded = some y)
    (hr : bytes r.party.val = two party ∧ r.attempt.val = b * (setting g).perBlock + k ∧ ints r.challenge.val = c.toList ∧
      ints r.rotation.val = y ∧ r.rotation.length = 257 * 257 ∧
      nats r.shifts.val = [(shifts cshake (bytes t.seed.val) party (b * (setting g).perBlock + k)).1,
        (shifts cshake (bytes t.seed.val) party (b * (setting g).perBlock + k)).2] ∧ r.link = t.lambda ∧
      text r.context = context P.id party b ∧ r.context.length = 36)
    (content block : Std.Array U8 64#usize) (sent half : Fp) (links : Std.Array Fp 4#usize) (opened : Slice Fp)
    (h1 : Canon sent) (h2 : Canon half) (h3 : fp half = (g.derived.half_b2_units.val : F)) (h4 : Canons links.val)
    (h5 : Canons opened.val) (h6 : opened.length = 1035) :
    let st : glaze_proof.relation.Statement :=
      { party := r.party.to_slice, content := content.to_slice, attempt := r.attempt, challenge := r.challenge
        rotation := r.rotation.deref, shifts := r.shifts, low := tables.LOW, high := tables.HIGH, link_challenge := r.link
        sent, links, b_scaled := IScalar.hcast .U64 g.derived.b, half_b2 := half
        multiplier := IScalar.hcast .U64 g.derived.m0, block_context := r.context.deref, block, opened }
    InputOk st ∧ P.statement O (setting g) (tossOf t.seed t.lambda t.links) party b k c (bytes content.val) (fp sent)
      (fourOf links) (bytes block.val) (opened.val.map fp) = some (input st) := by
  intro st
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hr
  obtain ⟨b0, b1, m0, m1, -⟩ := S.group.scale
  have cast (x : I64) (h0 : 0 ≤ x.val) : (IScalar.hcast .U64 x).val = x.val.toNat := by
    have := x.hBounds
    rw [IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits, IScalarTy.numBits] at this ⊢
    rw [Int.emod_eq_of_lt h0 (by omega)]
  refine ⟨⟨?_, by simp [st], by simp [st], ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [st, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, a7] at hw
    rcases hw with ((hw | hw) | hw) | rfl | rfl
    exacts [ht w hw, h4 w hw, h5 w hw, h1, h2]
  · simp only [st, Slice.length, deref_val]; rw [show r.rotation.val.length = 257 * 257 from a5]; norm_num
  · simp only [st, Slice.length, deref_val]; rw [show r.context.val.length = 36 from a9]; norm_num
  · simp only [st]; rw [h6]; norm_num
  · have hH := S.computes.H
    simp only [Pool.statement, tossOf, hy, hH, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
    simp only [input, st, to_slice_val, deref_val, a1, a2, a3, a4, a6, a7, h3, ofFn_fourOf, cast _ b0, cast _ m0]
    rw [show bytes r.context.val = _ from a8]
    rfl

end Refine.Glaze
