import Refine.Glaze.Proof.Steer.Times
/-! # Centre -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q modpm)
open Fips204 (R Rq)
open Mldsa (par rq Red Poly)
open Ans (q_eq)
open Comb (vec_read)
open Tab

theorem dim_val : centred.DIM = 512#usize := by unfold centred.DIM; rfl
theorem planes_val : centred.PLANES = 192#usize := by unfold centred.PLANES; rfl
theorem sgn32 (x : ℤ) : sgn 32 x = x.bmod (2 ^ 32) := by simp only [sgn, Int.bmod]; omega
theorem cast32 (x : I16) : (IScalar.cast .I32 x).val = x.val := by scalar_tac
variable {f : centred.File} {F : File}

theorem start_spec (h : FileIs f F) (w : Poly) (W : ℕ → ℤ) (hw : ∀ i < 256, u32 w.val[i]! = W i ∧ W i < q) :
    f.start w ⦃ g => ∀ j < 512, (g.val[j]!).val = F.start W j ⦄ := by
  unfold centred.File.start centred.File.start_loop0
  refine spec_bind (fill_loop _ (fun p (v : U16) => (v.val : ℤ) = (phase (W p) + 128) / 256 % 16) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro p it it' z _ hp e _ _
    simp only [centred.File.start_loop0.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec w p hp as ⟨x, ex⟩
    have xv : (UScalar.hcast IScalarTy.I64 x).val = W p.val := by rw [widen32, ex]; exact (hw _ hp).1
    step with phase_spec (UScalar.hcast IScalarTy.I64 x) (by rw [widen32]; positivity) (by rw [xv]; exact (hw _ hp).2) as ⟨y, ey⟩
    have a := add16 y 128#u16
    step as ⟨s, es⟩
    step as ⟨z', ez⟩
    refine ⟨_, ?_, by rw [ez]⟩
    rw [UScalar.val_and, show (15#u16 : U16).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, es, Nat.shiftRight_eq_div_pow,
      ← xv, ← ey]
    simp only [show ((128#u16 : U16).val : ℤ) = 128 from rfl] at a
    omega
  · intro it it' z e; simp [centred.File.start_loop0.body, e]
  rintro a ⟨ha, -⟩
  unfold centred.File.start_loop1
  rw [dim_val]
  refine index_loop _ (fun n (s : centred.File × Std.Array I16 512#usize) => s.1 = f ∧ ∀ j < n, (s.2.val[j]!).val = F.start W j)
    _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro j it it' ⟨f', g⟩ hj e ⟨ef, hg⟩
    obtain rfl : f = f' := ef.symm
    have hj : j.val < 512 := hj
    simp only [centred.File.start_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (?_ : WP.spec _ fun s : centred.File × U16 => s.1 = f ∧
      (s.2.val : ℤ) = (8 + ∑ p ∈ range 256, F.dual j.val p * ((phase (W p) + 128) / 256 % 16)) % 2 ^ 16) ?_
    · unfold centred.File.start_loop1_loop0
      refine index_loop _ (fun n (s : U16) => (s.val : ℤ) = (8 + ∑ p ∈ range n, F.dual j.val p * ((phase (W p) + 128) / 256 % 16)) % 2 ^ 16)
        _ _ _ _ (by simp) rfl ?_ ?_
      · intro p it it' s hp e hs
        simp only [centred.File.start_loop1_loop0.body, e, bind_tc_ok, lift]
        step with vec_read f.dual j (hj.trans_eq h.lengths.1.symm) as ⟨r, er⟩
        step with Mldsa.read_spec r p hp as ⟨x, ex⟩
        step with Mldsa.read_spec a p hp as ⟨y, ey⟩
        refine ⟨_, rfl, ?_⟩
        rw [add16, core.num.U16.wrapping_mul_val_eq, U8.cast_U16_val_eq, hs, sum_range_succ, ← h.dual _ hj _ hp,
          ← ha _ (Nat.zero_le _) hp, ← er, ← ex, ← ey]
        simp only [UScalar.size, UScalarTy.numBits]
        push_cast
        omega
      · intro it it' s e hs
        simp only [centred.File.start_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
    rintro ⟨f', s⟩ ⟨ef, hs⟩
    obtain rfl : f = f' := ef.symm
    dsimp only at hs ⊢
    have m : (s &&& 15#u16).val = s.val % 16 := by
      rw [UScalar.val_and, show (15#u16 : U16).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have c : (UScalar.hcast IScalarTy.I16 (s &&& 15#u16)).val = s.val % 16 := by
      rw [UScalar.hcast_val_eq, m]; simp only [IScalarTy.numBits, Int.bmod]; omega
    step as ⟨x, ex⟩
    step as ⟨g', eg⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    dsimp only
    rw [eg, Mldsa.set_get _ _ _ _ hj]
    split
    · rename_i d
      rw [d, ex, c, File.start]; omega
    · exact hg k (by omega)
  · rintro it it' ⟨_, g⟩ e ⟨-, hg⟩
    simp only [centred.File.start_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hg⟩

theorem planes_spec (h : FileIs f F) (g : Std.Array I16 512#usize) (G : ℕ → ℤ) (hg : ∀ j < 512, (g.val[j]!).val = G j) :
    f.planes g ⦃ g' => ∀ j < 512, (g'.val[j]!).val = (List.range 192).reverse.foldl F.plane G j ⦄ := by
  unfold centred.File.planes centred.File.planes_loop0
  rw [planes_val]
  refine index_loop _ (fun n (s : centred.File × Std.Array I16 512#usize) => s.1 = f ∧
    ∀ j < 512, (s.2.val[j]!).val = ((List.range 192).reverse.take n).foldl F.plane G j) _ _ _ _ (by simp) ⟨rfl, hg⟩ ?_ ?_
  · rintro n it it' ⟨f', g⟩ hn e ⟨ef, hg⟩
    obtain rfl : f = f' := ef.symm
    have hn : n.val < 192 := hn
    dsimp only at hg
    rw [List.take_succ_eq_append_getElem (by simpa using hn), List.foldl_append, List.getElem_reverse, List.getElem_range,
      List.length_range]
    generalize ((List.range 192).reverse.take n.val).foldl F.plane G = H at hg
    simp only [centred.File.planes_loop0.body, e, bind_tc_ok, lift, planes_val, dim_val]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    have hj : j.val < 192 := by omega
    rw [show 192 - 1 - n.val = j.val by omega]
    step with Mldsa.read_spec g j (by show _ < 512; omega) as ⟨x, ex⟩
    have xv : x.val = H j.val := by rw [ex]; exact hg _ (by omega)
    have xb : -2 ^ 15 ≤ x.val ∧ x.val < 2 ^ 15 := by scalar_tac
    have xc := cast32 x
    step as ⟨i3, e3⟩
    step as ⟨a, ea⟩
    step as ⟨i4, e4⟩
    have lo : (i4 &&& ~~~31#usize).val ≤ j.val + 1 := by rw [UScalar.val_and, ← e4]; exact Nat.and_le_left
    generalize i4 &&& ~~~31#usize = s at lo
    refine spec_bind (?_ : WP.spec _ fun r : centred.File × I32 => r.1 = f ∧
      r.2.val = sgn 32 (512 * H j.val + ∑ i ∈ Ioo j.val 512, F.mu j.val i * H i + 4096)) ?_
    · unfold centred.File.planes_loop0_loop0
      refine span_loop stepsSize _ (fun m (r : I32) =>
        r.val = (512 * H j.val + ∑ i ∈ Ioo j.val m, F.mu j.val i * H i + 4096).bmod (2 ^ 32)) _ _ _ _ ?_ ?_ ?_
      · rw [show Ioo j.val s.val = ∅ by ext; simp; omega, sum_empty, ea, e3, xc, ← xv]; simp only [Int.bmod]; omega
      · intro i it it' r _ hi e hr
        have hi : i.val < 512 := hi
        simp only [centred.File.planes_loop0_loop0.body, e, bind_tc_ok, lift]
        step with vec_read f.mu j (hj.trans_eq h.lengths.2.1.symm) as ⟨row, er⟩
        step with Mldsa.read_spec row i hi as ⟨m, em⟩
        step with Mldsa.read_spec g i hi as ⟨y, ey⟩
        refine .inl ⟨_, rfl, ?_⟩
        rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, cast32, cast32, hr, em, er, ey, hg _ hi, h.mu _ hj _ hi,
          Int.bmod_add_bmod, Int.add_bmod_bmod]
        split
        · rename_i d
          rw [show Ioo j.val (i.val + 1) = insert i.val (Ioo j.val i.val) by ext; simp; omega, sum_insert (by simp)]; congr 1; ring
        · rename_i d
          have z (m : ℕ) (hm : m ≤ j.val + 1) : Ioo j.val m = ∅ := by ext; simp; omega
          rw [z _ (by omega), z _ (by omega), zero_mul, add_zero]
      · intro it it' r e hr
        simp only [centred.File.planes_loop0_loop0.body, e, bind_tc_ok]
        rw [show max s.val (512#usize : Usize).val = 512 by simp; omega] at hr
        exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [sgn32]; exact hr⟩
    rintro ⟨f', r⟩ ⟨ef, hr⟩
    obtain rfl : f = f' := ef.symm
    dsimp only at hr ⊢
    step with Mldsa.read_spec g j (by show _ < 512; omega) as ⟨x', ex'⟩
    step as ⟨i9, e9⟩
    have rb : -2 ^ 31 ≤ r.val ∧ r.val < 2 ^ 31 := by scalar_tac
    rw [Int.shiftRight_eq_div_pow] at e9
    step as ⟨i10, e10⟩
    step as ⟨g', eg⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    dsimp only
    rw [eg, Mldsa.set_get _ _ _ _ (by show j.val < 512; omega), List.foldl_cons, List.foldl_nil, File.plane, Function.update_apply]
    split
    · rw [IScalar.cast_val_eq, core.num.I32.wrapping_sub_val_eq, cast32, e10, e9, ← hr, ex', ← ex, xv]
      show Int.bmod _ (2 ^ 16) = _
      simp only [sgn, Int.bmod]; omega
    · exact hg k hk
  · rintro it it' ⟨_, g⟩ e ⟨-, hg⟩
    simp only [centred.File.planes_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hg
    exact (spec_ok _).2 ⟨_, rfl, hg⟩

theorem shl8 (x : I32) : (core.num.I32.wrapping_shl x 8#u32).val = (x.val * 256).bmod (2 ^ 32) := by
  show (x.bv.shiftLeft 8).toInt = _
  rw [BitVec.shiftLeft_eq, BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, show x.val = x.bv.toInt from rfl, BitVec.toInt_eq_toNat_bmod,
    Int.bmod_mul_bmod]
  push_cast; rfl
theorem centre_spec (h : FileIs f F) (w : Poly) (W : ℕ → ℤ) (hw : ∀ i < 256, u32 w.val[i]! = W i ∧ W i < q) :
    f.centre w ⦃ y => ∀ p < 256, (y.val[p]!).val = F.centre W p ⦄ := by
  unfold centred.File.centre
  step with start_spec h w W hw as ⟨g0, h0⟩
  step with planes_spec h g0 _ h0 as ⟨g, hg⟩
  unfold File.centre
  generalize (List.range 192).reverse.foldl F.plane (F.start W) = G at hg
  refine spec_bind (?_ : WP.spec _ fun y : Std.Array I32 256#usize =>
    ∀ p < 256, (y.val[p]!).val = (∑ j ∈ range 512, G j * F.y j p).bmod (2 ^ 32)) fun y hy => ?_
  · unfold centred.File.centre_loop0
    rw [dim_val]
    refine index_loop _ (fun n (s : centred.File × Std.Array I32 256#usize) => s.1 = f ∧
      ∀ p < 256, (s.2.val[p]!).val = (∑ j ∈ range n, G j * F.y j p).bmod (2 ^ 32)) _ _ _ _ (by simp)
      ⟨rfl, fun p hp => by rw [repeat_get _ _ _ hp]; rfl⟩ ?_ ?_
    · rintro j it it' ⟨f', y⟩ hj e ⟨ef, hy⟩
      obtain rfl : f = f' := ef.symm
      have hj : j.val < 512 := hj
      dsimp only at hy
      simp only [centred.File.centre_loop0.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec g j hj as ⟨c, ec⟩
      refine spec_bind (?_ : WP.spec _ fun s : centred.File × Std.Array I32 256#usize => s.1 = f ∧
        ∀ p < 256, (s.2.val[p]!).val = (∑ j ∈ range (j.val + 1), G j * F.y j p).bmod (2 ^ 32)) fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
      unfold centred.File.centre_loop0_loop0
      refine index_loop _ (fun n (z : Std.Array I32 256#usize) => ∀ p < 256, (z.val[p]!).val =
        (∑ j ∈ range (if p < n then j.val + 1 else j.val), G j * F.y j p).bmod (2 ^ 32)) _ _ _ _ (by simp) hy ?_ ?_
      · intro p it it' z hp e hz
        have hp : p.val < 256 := hp
        simp only [centred.File.centre_loop0_loop0.body, e, bind_tc_ok, lift]
        step with Mldsa.read_spec z p hp as ⟨x, ex⟩
        step with vec_read f.y j (hj.trans_eq h.lengths.2.2.symm) as ⟨row, er⟩
        step with Mldsa.read_spec row p hp as ⟨v, ev⟩
        step as ⟨z', ez⟩
        refine ⟨_, rfl, fun k hk => ?_⟩
        rw [ez, Mldsa.set_get _ _ _ _ hp]
        split
        · rename_i d
          rw [d, if_pos (Nat.lt_succ_self _), core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, cast32, ex, hz _ hp,
            if_neg (lt_irrefl _), ec, hg _ hj, ev, er, h.y _ hj _ hp, Int.bmod_add_bmod, Int.add_bmod_bmod, sum_range_succ]
        · rw [hz k hk]; congr 3; exact if_congr (by omega) rfl rfl
      · intro it it' z e hz
        simp only [centred.File.centre_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, fun p hp => by rw [hz p hp, if_pos (show p < (256#usize : Usize).val from hp)]⟩
    · rintro it it' ⟨_, y⟩ e ⟨-, hy⟩
      simp only [centred.File.centre_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
  unfold centred.File.centre_loop1
  refine spec_mono (fill_loop _ (fun p (v : I32) => v.val = sgn 24 (∑ j ∈ range 512, G j * F.y j p) / 16) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr p hp => hr.1 p (Nat.zero_le _) hp
  · intro p it it' z _ hp e _ hz
    simp only [centred.File.centre_loop1.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec z p hp as ⟨x, ex⟩
    step as ⟨v, ev⟩
    step as ⟨z', ez⟩
    refine ⟨v, ?_, by rw [ez]⟩
    rw [ev, Int.shiftRight_eq_div_pow, shl8, ex, hz _ (.inr le_rfl), hy _ hp]
    simp only [sgn, Int.bmod]; omega
  · intro it it' z e; simp [centred.File.centre_loop1.body, e]
theorem centre_range (F : File) (W p) : -2 ^ 19 ≤ F.centre W p ∧ F.centre W p < 2 ^ 19 := by
  simp only [File.centre, sgn]; omega

end Refine.Glaze.Steer
