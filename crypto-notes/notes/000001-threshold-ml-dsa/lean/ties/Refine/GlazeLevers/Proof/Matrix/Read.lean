import Refine.GlazeLevers.Proof.Matrix.Words
import Refine.GlazeProof.Proof.HashSponge
/-! # The matrix of a class -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_levers Classical Finset
open GlazeLasting GlazeLasting.Matrix
open Glaze (Flow Runs loop_div cshake digest)
open moulin_core (Xof wordOfFour)
theorem stream_eq [Ext] (c) (seed : Std.Array U8 64#usize) (r : Usize) :
    matrix.stream c seed r = ok (moulin_core.hash.opened 136#usize (source (sizes c) (bytes seed.val) r.val)) := by
  have num : class.Class.number c ⦃ y => y.val = (sizes c).number ⦄ := by
    have d := disc_cast .U8 c
    have n : 1 ≤ (sizes c).number ∧ (sizes c).number ≤ 6 := by cases c <;> simp [sizes, kind]
    simp only [class.Class.number, lift, bind_tc_ok]
    step as ⟨y, hy⟩
    omega
  have hsh : class.Class.hashed c = ok (sizes c).hashed := by
    have d := disc_cast .U8 c
    simp only [class.Class.hashed, lift, bind_tc_ok, ge_iff_le, UScalar.le_equiv, d]
    cases c <;> simp [sizes, kind]
  suffices matrix.stream c seed r ⦃ y => y = moulin_core.hash.opened 136#usize (source (sizes c) (bytes seed.val) r.val) ⦄ by
    obtain ⟨y, e, h⟩ := spec_imp_exists this; rw [e, h]
  have tail (s : Slice U8) (l : String) (hs : bytes s.val = Glaze.label l) (h0 : Glaze.label l ≠ []) (hl : s.length < 2 ^ 30) : (do
      let x ← mldsa.keccak.Xof.labelled s
      let x1 ← mldsa.keccak.Xof.absorb_string x seed.to_slice
      let i ← class.Class.number c
      let x2 ← mldsa.keccak.Xof.absorb_string x1 (Array.make 2#usize [i, UScalar.cast .U8 r]).to_slice
      let a ← mldsa.keccak.Xof.digest64 x2
      moulin_core.hash.shake 136#usize (Array.make 1#usize [a.to_slice]).to_slice) ⦃ y => y = moulin_core.hash.opened 136#usize
        (moulin_core.Ext.shake256 (digest cshake l [bytes seed.val, le 1 (sizes c).number ++ le 1 r.val])) ⦄ := by
    refine spec_bind (Glaze.Argument.labelled_after s l hs h0 hl) fun x hx => spec_bind (Glaze.Argument.after_string x _ hx (by simp)) fun x1 h1 =>
      spec_bind num fun i hi => spec_bind (Glaze.Argument.after_string x1 _ h1 (by simp)) fun x2 h2 => spec_bind (Mldsa.digest64_spec x2 h2.2) fun a ha => ?_
    have two : bytes [i, UScalar.cast .U8 r] = le 1 (sizes c).number ++ le 1 r.val := by
      simp only [bytes, le, List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.cons.injEq, and_true]
      exact ⟨Fin.ext (by simp [← hi]), Fin.ext (by simp [UScalar.cast_val_eq])⟩
    rw [Mldsa.labelled_eq _ _ h2.1] at ha
    rw [moulin_core.hash.shake, if_pos (by simp), spec_ok]
    simp only [to_slice_val, Array.make_val, two] at ha
    simp only [to_slice_val, Array.make_val, parts, List.map, List.flatten_cons, List.flatten_nil, List.append_nil, ha, digest, Glaze.stream, Glaze.strings]
    simp [cshake]
  unfold matrix.stream source
  rw [hsh]
  simp only [lift, bind_tc_ok]
  cases (sizes c).hashed <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok] <;>
    exact tail _ _ (by rw [to_slice_val]; decide) (by decide) (by simp)
theorem read_runs [Ext] (k) (t : Std.Array U8 64#usize) (n : Usize) (hn : n.val ≤ 65536) :
    Runs (matrix.Matrix.read k t n) (read (sizes k) (bytes t.val) n.val) fun m G => Is m k n.val G := by
  have := usize_big
  obtain ⟨-, top, -⟩ := sizes_le k
  set F : ℕ → Flow := source (sizes k) (bytes t.val) with hF
  obtain ⟨M, hM⟩ : ∃ M, M = ((sizes k).rows + 3) / 4 := ⟨_, rfl⟩
  have b0 : n.val * (4 * M) ≤ 65536 * 100 := Nat.mul_le_mul hn (by omega)
  have b1 : n.val * (sizes k).rows ≤ n.val * (4 * M) := Nat.mul_le_mul_left _ (by omega)
  unfold matrix.Matrix.read matrix.Matrix.read_loop0
  refine Runs.step ?_; step with constants_spec k as ⟨z, hz, hz1, hz2⟩
  refine Runs.step ?_; step with starts_spec as ⟨st, hs⟩
  refine Runs.step ?_; step as ⟨m0, hm0⟩
  have hm0 : m0.val = M := by rw [hm0, hz, hM]; simp
  refine Runs.step ?_; step as ⟨c0, hc0⟩
  have hc0 : c0.val = 4 * M := by omega
  have b2 : c0.val * n.val ≤ 65536 * 100 := by rw [hc0, mul_comm]; exact b0
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step ?_; step as ⟨g, hg⟩
  refine Runs.step ?_; step as ⟨m, hm⟩
  have hm : m.val = M := by rw [hm, hz, hM]; simp
  have run := Runs.index_loop (fun (iter1, g1, words1) => matrix.Matrix.read_loop0.body k t n st iter1 g1 words1)
    (fun _ i => if ∀ l < 4, (drawn (F (4 * i + l)) n.val).isSome then some () else none)
    (fun j (s : alloc.vec.Vec I16 × Std.Array U64 68#usize) _ => s.1.val.length = n.val * (4 * M) ∧ ∀ r < 4 * j, ∀ c < n.val, s.1.val[n.val * r + c]!.val = ((drawn (F r) n.val).getD [])[c]!)
    (fun g _ => g.val.length = n.val * (4 * M) ∧ ∀ r < 4 * M, ∀ c < n.val, g.val[n.val * r + c]!.val = ((drawn (F r) n.val).getD [])[c]!)
    0#usize m (g, Array.repeat 68#usize 0#u64) () (by simp) ⟨by rw [hg, List.length_replicate, hc, hc0, mul_comm], by simp⟩ ?_ ?_
  · rw [fold_all, hm] at run
    rw [read, ← hM, mapM_all _ []]
    split at run
    · next all =>
      have all r (h : r < 4 * M) : (drawn (F r) n.val).isSome := by
        have := all (r / 4) (by simp; omega) (r % 4) (by omega); rwa [Nat.div_add_mod] at this
      rw [if_pos fun r h => all r (List.mem_range.1 h)]
      rw [Option.map_some, ← List.map_take, List.take_range, min_eq_left (by omega)]
      refine spec_bind run fun g ⟨lg, I⟩ => ?_
      have b3 : z.rows.val * n.val ≤ 65536 * 100 := by rw [hz, mul_comm]; omega
      step as ⟨e, he⟩
      rw [hz, mul_comm] at he
      simp only [alloc.vec.Vec.truncate, bind_tc_ok, spec_ok]
      have rows : ∀ x ∈ (List.range (sizes k).rows).map fun r => (drawn (F r) n.val).getD [], x.length = n.val ∧ ∀ a ∈ x, |a| ≤ 733 := fun x m => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 m
        obtain ⟨T, le⟩ := kept_of_row (all r (by have := List.mem_range.1 hr; omega))
        rw [row_kept _ _ le]
        exact ⟨by simpa using le, fun a m => kept_le a (List.mem_of_mem_take m)⟩
      have fl := flat_length _ fun x m => (rows x m).1
      refine ⟨⟨rfl, hz, rfl, hn⟩, ⟨by simp, rows⟩, List.ext_getElem (by rw [fl]; simp [he, lg]; omega) fun i h1 h2 => ?_⟩
      have h1' : i < n.val * (sizes k).rows := by have := h2.trans_eq fl; simpa using this
      have p : 0 < n.val := by by_contra z; rw [show n.val = 0 by omega] at h1'; omega
      have q : i / n.val < (sizes k).rows := Nat.div_lt_of_lt_mul h1'
      have a := I _ (by omega : i / n.val < 4 * M) _ (Nat.mod_lt i p)
      have b := flat_row _ (i / n.val) (fun x m => (rows x m).1) (by simpa using q)
      rw [getElem!_pos (List.map _ _) _ (by simpa using q), List.getElem_map, List.getElem_range] at b
      have y := Nat.div_add_mod i n.val; have := Nat.mod_lt i p
      rw [← b, y, getElem!_pos g.val i (by omega), getElem!_pos _ _ (by rw [List.length_take, List.length_drop, fl]; simp; omega), List.getElem_take, List.getElem_drop] at a
      simpa [y] using a
    · next some =>
      rw [if_neg fun all => some fun i h l hl => all _ (by simp at h ⊢; omega)]
      simp only [Runs, Option.map_none] at run ⊢
      rw [run]; simp
  · intro i it it' ⟨g, words⟩ _ _ hi e ⟨lg, I⟩
    dsimp only at lg I
    simp only [matrix.Matrix.read_loop0.body, e, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r, hr⟩
    rw [stream_eq, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r1, h1⟩
    rw [stream_eq, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r2, h2⟩
    rw [stream_eq, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r3, h3⟩
    rw [stream_eq, bind_tc_ok]
    refine Runs.step ?_; step with four_new as ⟨four, f0, f1, f2, f3⟩
    refine Runs.step ?_; step as ⟨left, hl⟩
    rw [h3] at f3; rw [h2] at f2; rw [h1] at f1; rw [hr] at f0 f1 f2 f3
    have G := group (m := 4 * M) (n := n) (r := r) hs hn (by omega) (by omega) (f := fun l => F (4 * i.val + l)) (g₀ := g.val) (s := (g, words, four, Array.repeat 4#usize 0#usize, left))
      ⟨⟨lg, fun l h => by interval_cases l <;> simp [kept], fun l h c _ z => by simp [kept] at z, by simp [hl], fun _ _ => rfl⟩, fun l h => by
        funext x
        simp only [Xof.past, Nat.mul_zero, Nat.zero_add]
        interval_cases l
        exacts [congrFun f0 x, congrFun f1 x, congrFun f2 x, congrFun f3 x]⟩
    have e' : (if ∀ l < 4, (drawn (F (4 * i.val + l)) n.val).isSome then some () else none) =
      (if ∀ l < 4, (drawn (F (4 * i.val + l)) n.val).isSome then some () else none).map id := by simp
    rw [e']
    refine Runs.map G fun ⟨g', w'⟩ _ _ ⟨a, b, c⟩ => (spec_ok _).2 ⟨_, rfl, a, fun q hq x hx => ?_⟩
    dsimp only at b c ⊢
    by_cases o : q < 4 * i.val
    · have : n.val * (q + 1) ≤ n.val * r.val := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      rw [b _ (by omega), I q o x hx]
    · have := c (q - 4 * i.val) (by omega) x hx
      rwa [hr, show 4 * i.val + (q - 4 * i.val) = q by omega] at this
  · intro it it' ⟨g, words⟩ _ e I
    simp only [matrix.Matrix.read_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [hm] using I⟩
end Refine.GlazeLevers.Matrix
