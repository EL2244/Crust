import Refine.Frazil.Proof.Joined.Plan.Parts
/-! # A part of the nonces of a slot -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.tables (Constants)
open Refine.Frazil.Batch (ofNonces part nonces call digitForms gates)
open Refine.Frazil.Tables (vector «alias» rows)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n : ℕ}

/-- The rounds of the forms of part a, and of the part. -/
def formDepths (k : Constants) (short : Bool) (a : ℕ) : List (Tables.Form ℕ) :=
  let bits := List.replicate (4 + a + (k.cells.val[a]!).bits.val) 0
  if short then «alias» depth k.cells.val[a]! ((List.range (4 + a)).map fun i x => x < 2 ^ (4 + a) ∧ x.testBit i) (bits.take (4 + a)) (bits.drop (4 + a))
  else rows depth (nats (k.rows.val[a]!).val) (bits.take (4 + a - 1)) (bits.drop (4 + a - 1))
@[irreducible] def partDepth (k : Constants) (short : Bool) (a : ℕ) : ℕ := underDepth (some 0) (formDepths k short a) (4 + a + 1)

variable (E : Engine) (W : Words64) (hk : frazil.tables.constants p.row = ok k)
include E W hk
theorem forms_ok {a lanes : ℕ} (ha : a < 2) {bits : List Wire} (h : BSt b n) (hn : n + 1200 * (lanes + 1024) < 2 ^ 31)
    (hb : List.Forall₂ (Bits lanes b) bits (List.replicate (4 + a + (k.cells.val[a]!).bits.val) 0)) :
    (if o.short then digitForms k.cells.val[a]! (4 + a) bits else
      rows gates (nats (k.rows.val[a]!).val) (bits.take (4 + a - 1)) (bits.drop (4 + a - 1))) b ⦃ y b' =>
    BSt b' (n + 1200 * (lanes + 1024)) ∧ BGo b b' ∧ List.Forall₂ (FormRel (Bits lanes b')) y (formDepths k o.short a) ∧ y.length = 4 + a ∧
      ∀ t ∈ y, Form.Small 16 t ⦄ := by
  obtain ⟨fit, rows⟩ := Batch.cell_facts (Batch.shaped hk) ha
  have len : bits.length = 4 + a + (k.cells.val[a]!).bits.val := by simpa using hb.length_eq
  have S := steady E W lanes
  have hb64 := fit.bits
  have r4 := rows.2.2.2.1
  unfold formDepths
  generalize lanes + 1024 = U at *
  split
  · have e : (bits.take (4 + a)).length = 4 + a := by rw [List.length_take]; omega
    have le : 5 * 2 ^ (4 + a) + 1000 + 2 * (4 + a) ≤ 1200 := by interval_cases a <;> norm_num
    have := Nat.mul_le_mul_right U le
    refine spec_mono (alias_ok S k.cells.val[a]! _ h (by rw [e, List.length_map, List.length_range]; omega) (List.forall₂_take _ hb)
      (List.forall₂_drop _ hb) (e.symm ▸ fit) (by rw [List.length_drop]; omega)) fun ⟨y, d⟩ ⟨s, g, r, l, m, _⟩ => ?_
    rw [e, List.length_map, List.length_range] at s
    exact ⟨s.mono (by omega), g, r, by simpa using l, fun t ht => ⟨(m t ht).1.trans (by omega), (m t ht).2⟩⟩
  · have e : (bits.take (4 + a - 1)).length = 4 + a - 1 := by rw [List.length_take]; omega
    exact spec_mono (rows_ok S _ h (by omega) (List.forall₂_take _ hb) (List.forall₂_drop _ hb) (by omega) (by rw [List.length_drop]; omega))
      fun ⟨y, d⟩ ⟨s, g, r, l, m⟩ => ⟨s.mono (by omega), g, r, by rw [l, e]; omega, m⟩
theorem part_ok {a lanes : ℕ} (ha : a < 2) (h : BSt b n) (hn : n + 1500 * (lanes + 1024) < 2 ^ 31) :
    part p k o a lanes b ⦃ r b' => BSt b' (n + 1500 * (lanes + 1024)) ∧ BGo b b' ∧ r.1.length = 4 + a + 1 ∧ (∀ l ∈ r.1, Lft b'.program lanes r.2 l) ∧
      r.2 = partDepth k o.short a ∧ r.2 * 512 ≤ n + 1500 * (lanes + 1024) ∧ 1 ≤ r.2 ⦄ := by
  obtain ⟨fit, -⟩ := Batch.cell_facts (Batch.shaped hk) ha
  have hb64 := fit.bits
  have rb := Proof.ringBits_le p
  have ra : 16 ≤ ringBits p a ∧ ringBits p a ≤ 19 := by interval_cases a <;> omega
  have F := fun {b n} => fair_ok E W (b := b) (n := n) (k := lanes) (4 + a + (k.cells.val[a]!).bits.val)
  have L := fun {b n} => newLifts_ok E W (b := b) (n := n) (k := lanes) (m := ringBits p a) (count := 4 + a) (by omega)
  have L1 := fun {b n} => newLift_ok E W (b := b) (n := n) (k := lanes) (m := ringBits p a) (by omega)
  have M := fun {b n bits} => forms_ok (o := o) E W hk (b := b) (n := n) (lanes := lanes) (bits := bits) ha
  have N := fun y z {forms s lifts b n} => under_ok E W (k := lanes) 16 (further := y) (y := z) (forms := forms) (s := s) (lifts := lifts) (b := b) (n := n)
  have hU : 1024 ≤ lanes + 1024 := by omega
  generalize lanes + 1024 = U at *
  have c1 : (4 + a + (k.cells.val[a]!).bits.val) * (2 * U) ≤ 138 * U := by nlinarith
  have c2 : (4 + a) * (7 * U) ≤ 35 * U := by nlinarith
  have c3 : (4 + a) * ((16 + 5) * U) ≤ 105 * U := by nlinarith
  unfold part
  dsimp only
  refine then_spec (F h (by omega)) fun bits b1 ⟨s1, g1, r1⟩ => ?_
  refine then_spec (L s1 (by omega)) fun lifts b2 ⟨s2, g2, l2, r2⟩ => ?_
  refine then_spec (L1 s2 (by omega)) fun sign b3 ⟨s3, g3, r3⟩ => ?_
  refine then_spec (M s3 (by omega) (r1.imp fun _ _ => (g2.trans g3).live)) fun forms b4 ⟨s4, g4, r4, l4, m4⟩ => ?_
  obtain ⟨m, z, -⟩ := g4.lft r3
  refine then_spec (call_spec (f := fun _ => Script.low sign.drawn) (low_go E W s4 z (by omega))) fun w b5 ⟨s5, g5, r5, _⟩ => ?_
  have g := g4.trans g5
  refine spec_mono (N (some w) (some 0) s5 (by rw [l4]; omega) (r4.imp fun _ _ q => ⟨q.1.imp fun _ _ z => ⟨g5.live z.1, g5.live z.2⟩,
    q.2.imp fun _ _ => g5.live, q.3⟩) (.some r5) (fun t ht => ⟨m4 t ht, .inr rfl⟩) fun l hl => ?_) fun ⟨r, b6⟩ ⟨s6, g6, a1, a2, a3, a4, a5⟩ => ?_
  · rcases List.mem_append.1 hl with hl | hl
    exacts [(g3.trans g).lft (r2 l hl), List.eq_of_mem_singleton hl ▸ g.lft r3]
  · rw [l4] at s6 a4
    have e : (lifts ++ [sign]).length = 4 + a + 1 := by simp [l2]
    exact ⟨s6.mono (by omega), ((g1.trans g2).trans g3).trans (g.trans g6), a1.trans e, a2, a3.trans (by rw [e, partDepth]), a4.trans (by omega),
      a5 (List.length_pos_iff.1 (by omega)) (by simp)⟩

end Refine.Frazil.Joined
