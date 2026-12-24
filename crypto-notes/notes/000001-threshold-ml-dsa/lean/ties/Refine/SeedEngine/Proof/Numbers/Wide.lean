import Refine.SeedEngine.Proof.Numbers.WidePut
/-! # Regions whose sums have eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

theorem wide_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {k : keys.Keys} {G : Region} {L : Layout} (streams : Slice (Array U8 64#usize)) (C : Scene k streams.val G)
    (hL : L.Ok k G) (M : Usize) (hM : M.val = degreeOf k.terms)
    (hu : (∃ s, G.unit = .Number s ∧ (s.val = 2 ∨ s.val = 4 ∨ s.val = 8)) ∨ G.unit = .Up ∨ G.unit = .Prime ∨ G.unit = .Down)
    (t : draw.numbers.Task) (h1 : Tabled k G L t.seeds t.weights.val) (h2 : Filling aes k streams.val G L 48 0 t.wires)
    (reader : long.Reader) (hr : Reads reader k.terms.long) :
    draw.numbers.Task.wide M t k G streams reader L.own ⦃ t' reader' => Reads reader' k.terms.long ∧
      ∃ upto, G.len.val ≤ upto ∧ Filling aes k streams.val G L 48 upto t'.wires ⦄ := by
  have um := umax W
  have size := WideUnit.size hu
  have st := C.start
  have ln := C.len
  have hm := (degree_of C.fit.valid).1.bounds
  have few := hL.few
  have block : draw.kernels.BLOCK.val = 64 := by unfold draw.kernels.BLOCK; rfl
  unfold draw.numbers.Task.wide
  step with WideUnit.bytes hu as ⟨sz, hsz⟩
  have : sz.val ≠ 0 := by omega
  step as ⟨each, he⟩
  have he : each.val = 16 / unitSize G.unit := by rw [he, hsz]
  have e8 : each.val = 2 ∨ each.val = 4 ∨ each.val = 8 := by rw [he]; rcases size with z | z | z <;> simp [z]
  step with wide_chunk_spec W hr sz t.weights.len (by omega) as ⟨chunk, c0, c1⟩
  step with core.num.Usize.div_ceil_spec G.len each (by omega) as ⟨blocks, hb⟩
  have bl : blocks.val ≤ G.len.val ∧ G.len.val ≤ each.val * blocks.val ∧ each.val * blocks.val ≤ G.len.val + 8 := by
    rw [hb]; rcases e8 with z | z | z <;> rw [z] <;> omega
  step as ⟨least, hleast⟩
  have hleast : least.val = min blocks.val chunk.val := by rw [hleast]; simp
  have : each.val * least.val ≤ 8 * 1088 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, e1⟩
  step with core.num.Usize.div_ceil_spec i1 draw.kernels.BLOCK (by omega) as ⟨i2, e2⟩
  rw [block] at e2
  have : draw.kernels.BLOCK.val * i2.val ≤ Usize.max := by rw [block]; omega
  step as ⟨room, hroom⟩
  rw [block] at hroom
  have lw : t.weights.len.val = L.slots.length := by simpa using h1.weights.1
  refine spec_bind (wide_new W hu t.weights.len M room L.own (by omega) (by omega) (by omega)) fun x hx => ?_
  rw [lw] at hx
  refine spec_bind (Pₘ := fun z : draw.numbers.Seeds × alloc.vec.Vec draw.numbers.Weights × draw.numbers.Wires × long.Reader =>
    Reads z.2.2.2 k.terms.long ∧ ∃ upto, G.len.val ≤ upto ∧ Filling aes k streams.val G L 48 upto z.2.2.1) ?_
    fun ⟨_, _, _, _⟩ h => (spec_ok _).2 h
  unfold draw.numbers.Task.wide_loop
  refine loop.spec_decr_nat (fun z => blocks.val - z.2.2.2.2.2.val) (fun z => Tabled k G L z.1 z.2.1.val ∧ Reads z.2.2.2.1 k.terms.long ∧
    WideShape G.unit L.own L.slots.length M.val room.val z.2.2.2.2.1 ∧ z.2.2.2.2.2.val ≤ blocks.val ∧
    Filling aes k streams.val G L 48 (each.val * z.2.2.2.2.2.val) z.2.2.1) _ _ _ ?_ ⟨h1, hr, hx, by simp, by simpa using h2⟩
  rintro ⟨s, ws, w, rd, y, a⟩ ⟨t1, r1, s1, ha, f1⟩
  dsimp only at t1 r1 s1 ha f1
  simp only [draw.numbers.Task.wide_loop.body]
  split
  · rename_i lt
    have lt : a.val < blocks.val := lt
    step with run_end_spec W chunk G a blocks c0 (by omega) (by omega) lt as ⟨b, b1, b2, b3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have fit : each.val * i5.val ≤ room.val := (Nat.mul_le_mul_left _ (show i5.val ≤ least.val by omega)).trans (by omega)
    refine spec_bind (wide_run W A streams C hL hu M (by omega) s1 (by omega) (by omega) ⟨s, ws, w⟩ t1 rd r1 i4 i5 h4 (by omega) (he ▸ fit)) ?_
    rintro ⟨t', y1, rd1⟩ ⟨r2, t2, ew, s2, ⟨c, p2⟩, q2⟩
    simp only [uncurry_apply_pair]
    have m1 := Nat.mul_le_mul_left each.val b2
    have m2 : each.val * a.val + each.val * i5.val = each.val * b.val := by rw [← Nat.mul_add]; congr 1; omega
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    obtain rfl : i7 = i5 := UScalar.eq_of_val_eq (by omega)
    step as ⟨i8, h8⟩
    rw [← he, ← h6, ← h8] at p2 q2
    refine spec_bind (wide_put W hL hu M hM (by omega) (by omega) s2 (by omega) (by omega) (by omega) t'.wires i6 i8 (by omega) (by omega)
      (by rw [ew, h6]; exact f1) p2 q2) ?_
    rintro ⟨y2, w2⟩ ⟨s3, f2⟩
    refine (spec_ok _).2 ⟨t2, r2, s3, b2, ?_, by dsimp only; omega⟩
    rwa [h6, h8, m2] at f2
  · rename_i lt
    have lt : ¬ a.val < blocks.val := lt
    exact (spec_ok _).2 ⟨r1, _, by rw [show a.val = blocks.val by omega]; exact bl.2.1, f1⟩

end Refine.SeedEngine.Batch.Proof.Num
