import Refine.Pingo.Proof.Draws.Unit
import Refine.Pingo.Proof.Hash
import Refine.Glaze.Proof.Draw.Stream
import Refine.GlazeProof.Proof.Runs
/-! # Values and points from a stream -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Fx
open Rust.Scalar Wd Dr latent.direction
open Refine.Pingo.Fd (low lt64 c64 c128)

theorem read_len (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp only [Mldsa.read, List.length_ofFn]
theorem read_two (f : Flow) (i a b : ℕ) : read f i (a + b) = read f i a ++ read f (i + a) b := by
  simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, add_assoc]
theorem read_cut (f : Flow) (i a b n : ℕ) (h : a + b ≤ n) : ((read f i n).drop a).take b = read f (i + a) b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, read_two, read_two, List.drop_left' (read_len ..), List.take_left' (read_len ..)]
theorem number_two (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  rw [number, List.map_append, Nat.ofDigits_append, List.length_map]; rfl
theorem long_read (f : Flow) (i : ℕ) :
    number (read f i 24) = number (read f i 8) + number (read f (i + 8) 8) * 2 ^ 64 + number (read f (i + 8 + 8) 8) * 2 ^ 128 := by
  rw [show 24 = 8 + (8 + 8) from rfl, read_two, read_two, number_two, number_two, read_len, read_len]; ring
variable {f : Flow} {i : ℕ} {d : glaze.draw.Draw}

theorem coordinate_spec (h : Gives d f i) :
    coordinate d ⦃ x d' => x.val = (number (read f i 14) % 2 ^ 105 : ℕ) - 2 ^ 104 ∧ Gives d' f (i + 14) ⦄ := by
  have sz : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]
  unfold coordinate
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨t, bk, t1, t2, t3⟩
  step with Glaze.fill_spec d t h as ⟨s', y, y1, y2, y3⟩
  have lt : t.length = 14 := by scalar_tac
  rw [lt] at y1 y2 y3
  step as ⟨a, ea⟩
  have va : a.val = 2 ^ 105 := by rw [ea, size128]; decide +kernel
  step as ⟨m, em⟩
  step as ⟨b, eb⟩
  have vb : b.val = 2 ^ 104 := by rw [eb, sz]; decide +kernel
  refine ⟨?_, y3⟩
  have e : (core.num.U128.from_le_bytes (bk y) &&& m).val = number (read f i 14) % 2 ^ 105 := by
    rw [and_low (k := 105) (by rw [em, va]), u128_from_le, t3, ← y2, ← number_zeros (bytes y.val) 2]
    have ly : y.val.length = 14 := y1
    congr 2
    rw [Array.repeat_val, List.setSlice!, List.take_zero, List.nil_append, List.take_of_length_le (by simp [ly]), bytes_append,
      List.drop_replicate]
    simp [bytes, ly]; rfl
  have : number (read f i 14) % 2 ^ 105 < 2 ^ 105 := Nat.mod_lt _ (by positivity)
  rw [core.num.I128.wrapping_sub_val_eq, s128, e, vb]
  generalize number (read f i 14) % 2 ^ 105 = n at this ⊢
  rw [bmod_of (k := 127) (a := n) (z := n) rfl (by omega) (by omega)]
  exact bmod_of (k := 127) rfl (by omega) (by omega)
theorem point_read (f : Flow) (j : ℕ) : pointOf (read f j 28) =
    (((number (read f j 14) % 2 ^ 105 : ℕ) : ℤ) - 2 ^ 104, ((number (read f (j + 14) 14) % 2 ^ 105 : ℕ) : ℤ) - 2 ^ 104) := by
  rw [pointOf, show 28 = 14 + 14 from rfl, read_two, List.take_left' (read_len ..), List.drop_left' (read_len ..)]
theorem coord_in (n : ℕ) : |((n % 2 ^ 105 : ℕ) : ℤ) - 2 ^ 104| ≤ 2 ^ 104 := by rw [abs_le]; omega
abbrev Ps := zeroize.Zeroizing (Std.Array (Std.Array I128 2#usize) 129#usize)
def pt (p : Ps) (k : ℕ) : ℤ × ℤ := (((p.val.val[k]!).val[0]!).val, ((p.val.val[k]!).val[1]!).val)
abbrev keepPoint (b : Bytes) : Option (ℤ × ℤ) := if InRing (pointOf b) then some (pointOf b) else none
theorem point_runs (h : Gives d f i) (p : Ps) (j : Usize) (hj : j.val < 129) : Runs (draw_loop0_loop1_loop0 d p j) (firstKept 28 keepPoint f i)
    fun r y => Gives r.1 f y.2 ∧ pt r.2 j.val = y.1 ∧ InRing y.1 ∧ ∀ k ≠ j.val, pt r.2 k = pt p k := by
  unfold draw_loop0_loop1_loop0
  refine Runs.firstKept _ _ _ f (fun (s : _ × Ps) k => Gives s.1 f k ∧ ∀ k ≠ j.val, pt s.2 k = pt p k) _ _ i ⟨h, fun _ _ => rfl⟩ ?_
  rintro ⟨d, q⟩ k ⟨h, hq⟩
  simp only [draw_loop0_loop1_loop0.body, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open, bind_tc_ok]
  step with coordinate_spec h as ⟨x, d1, ex, h1⟩
  step with coordinate_spec h1 as ⟨y, d2, ey, h2⟩
  step as ⟨a, ea⟩
  have g (k) : a.val[k]! = if k = j.val then Array.make 2#usize [x, y] else q.val.val[k]! := by
    rw [ea, Array.set_val_eq, get_set _ _ _ _ (by simpa using hj)]
  step as ⟨u, eu⟩
  step as ⟨x', ex'⟩
  step as ⟨v, ev⟩
  step as ⟨y', ey'⟩
  rw [bang, g, if_pos rfl] at eu ev
  obtain rfl : x' = x := by rw [ex', eu]; rfl
  obtain rfl : y' = y := by rw [ey', ev]; rfl
  step with ring_spec x' y' (ex ▸ coord_in _) (ey ▸ coord_in _) as ⟨_, b, _, hb⟩
  have e : pointOf (read f k 28) = (x'.val, y'.val) := by rw [point_read, ex, ey]
  have rest : ∀ k ≠ j.val, pt ⟨a⟩ k = pt p k := fun k hk => by rw [← hq k hk, pt, pt, g, if_neg hk]
  rw [keepPoint, e]
  split
  · rename_i c
    rw [if_pos (hb.1 c)]
    exact (spec_ok _).2 ⟨_, rfl, h2, by rw [pt, g, if_pos rfl]; rfl, hb.1 c, rest⟩
  · rename_i c
    rw [if_neg (mt hb.2 c)]
    exact (spec_ok _).2 ⟨_, rfl, h2, rest⟩
theorem points_runs (h : Gives d f i) (p : Ps) (n : Usize) (hn : n.val = 129) :
    Runs (draw_loop0_loop1 ⟨0#usize, n⟩ d p) (draws (firstKept 28 keepPoint f) n.val i)
      fun r y => Gives r.1 f y.2 ∧ ∀ k < 129, pt r.2 k = y.1[k]! ∧ InRing y.1[k]! := by
  unfold draw_loop0_loop1
  refine Runs.draws_loop _ _ (fun xs k (s : _ × Ps) => Gives s.1 f k ∧ ∀ l < xs.length, pt s.2 l = xs[l]! ∧ InRing xs[l]!) _ _ _ _
    ⟨h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨d, q⟩ xs j hk e lx ⟨h, hq⟩
    simp only [draw_loop0_loop1.body, e, bind_tc_ok]
    have := Runs.map (g := id) (f := fun r : glaze.draw.Draw × Ps => ok (ControlFlow.cont (it', r.1, r.2) : ControlFlow _ (glaze.draw.Draw × Ps)))
      (R := fun r y => ∃ s', r = .cont (it', s') ∧ Gives s'.1 f y.2 ∧ ∀ l < (xs ++ [y.1]).length, pt s'.2 l = (xs ++ [y.1])[l]! ∧ InRing (xs ++ [y.1])[l]!)
      (point_runs h q k (by omega)) fun r y _ ⟨g1, g2, g3, g4⟩ => (spec_ok _).2 ⟨_, rfl, g1, fun l hl => by
        by_cases c : l = k.val
        · rw [c, g2, ← lx]; simpa using g3
        · have : l < xs.length := by simp at hl; omega
          rw [g4 l c, getElem!_pos _ l hl, List.getElem_append_left this, ← getElem!_pos xs l this]
          exact hq l this⟩
    rw [Option.map_id, id] at this
    exact this
  · rintro it it' ⟨d, q⟩ xs j e lx ⟨h, hq⟩
    simp only [draw_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h, fun k hk => hq k (by omega)⟩
abbrev Ss := zeroize.Zeroizing (Std.Array Long 128#usize)
theorem longs_loop (h : Gives d f i) (s : Ss) (n : Usize) (hn : n.val = 128) : draw_loop0_loop0 ⟨0#usize, n⟩ d s ⦃ d' s' =>
    Gives d' f (i + 3072) ∧ ∀ j < 128, low (s'.val.val[j]!).val 3 = number (read f (i + 24 * j) 24) ⦄ := by
  unfold draw_loop0_loop0
  refine index_loop _ (fun k (s : _ × Ss) => Gives s.1 f (i + 24 * k) ∧ ∀ j < k, low (s.2.val.val[j]!).val 3 = number (read f (i + 24 * j) 24))
    _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨d, s⟩ hk e ⟨h, hs⟩
    simp only [draw_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with Glaze.u64_spec d h as ⟨x, d1, ex, h1⟩
    step with Glaze.u64_spec d1 h1 as ⟨y, d2, ey, h2⟩
    step with Glaze.u64_spec d2 h2 as ⟨z, d3, ez, h3⟩
    step as ⟨a, ea⟩
    refine ⟨_, rfl, by rwa [show i + 24 * (k.val + 1) = i + 24 * k.val + 8 + 8 + 8 by ring], fun j hj => ?_⟩
    dsimp only
    rw [ea, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    split_ifs with c
    · rw [c, long_read, ← ex, ← ey, ← ez, low_three]; rfl
    · exact hs j (by omega)
  · rintro it it' ⟨d, s⟩ e ⟨h, hs⟩
    simp only [draw_loop0_loop0.body, e, bind_tc_ok]
    rw [hn] at h hs
    exact (spec_ok _).2 ⟨_, rfl, h, hs⟩
/-- A sorted list with the values of v is v in the model's order. -/
theorem sorted_eq (v : Fin 128 → ℤ) (l m : List ℕ) (hm : m.map Nat.cast = List.ofFn v) (hl : l.Pairwise (· ≤ ·)) (p : l.Perm m) :
    l.map Nat.cast = List.ofFn (v ∘ Tuple.sort v) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (hl.map _ fun _ _ => Int.ofNat_le.2)
    (List.pairwise_ofFn.2 fun _ _ h => Tuple.monotone_sort v h.le) ?_
  exact ((p.map _).trans (hm ▸ .refl _)).trans (Equiv.Perm.ofFn_comp_perm _ v).symm
end Fx

end Refine.Pingo
