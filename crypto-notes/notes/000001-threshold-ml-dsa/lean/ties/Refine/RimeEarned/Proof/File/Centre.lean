import Refine.RimeEarned.Proof.File.Base
/-! # Centre -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics Files ControlFlow
namespace Centre
theorem sgn32 (x : ℤ) : sgn 32 x = x.bmod (2 ^ 32) := by simp only [sgn, Int.bmod]; omega
theorem cast32 (x : I16) : (core.convert.num.FromI32I16.from x).val = x.val := by simp
theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ a => a = v.val[i.val]! ⦄ := by
  step as ⟨a, e⟩; rw [e, getElem!_pos]
theorem add16 (x y : U16) : ((core.num.U16.wrapping_add x y).val : ℤ) = (x.val + y.val) % 2 ^ 16 := by
  rw [core.num.U16.wrapping_add_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
theorem sixteenth_spec (w : U32) : file.sixteenth w ⦃ r => (r.val : ℤ) = (phase w.val + 128) / 256 % 16 ⦄ := by
  have hQ := q_val
  have bw : w.val < 2 ^ 32 := by scalar_tac
  unfold file.sixteenth
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  have e1 : i1.val = w.val * 65536 := by
    rw [e1, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt] <;> simp
    omega
  step as ⟨i2, e2⟩
  have c3 : (core.convert.num.FromU64U32.from i2).val = 4190208 := by rw [hQ] at e2; simp [e2]
  have c5 : (core.convert.num.FromU64U32.from mldsa.ring.Q).val = 8380417 := by simp [hQ]
  generalize core.convert.num.FromU64U32.from i2 = i3 at c3
  generalize core.convert.num.FromU64U32.from mldsa.ring.Q = i5 at c5
  step as ⟨i4, e4⟩
  step as ⟨p, ep⟩
  rw [c5, e4, e1, c3] at ep
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [Scalar.and_low (k := 4) rfl, UScalar.cast_val_eq, e7, Nat.shiftRight_eq_div_pow, e6, ep, phase, show q = 8380417 from rfl]
  have e (n : ℕ) : (((n + 128) / 2 ^ 8 % 2 ^ 16 % 2 ^ 4 : ℕ) : ℤ) = ((n : ℤ) % 2 ^ 16 + 128) / 256 % 16 := by omega
  refine (e _).trans ?_
  push_cast; rfl
variable {f : file.File} {F : File}

theorem start_spec (h : IsFile f F) (w : Poly) (W : ℕ → ℤ) (hw : ∀ i < 256, ((w.val[i]!).val : ℤ) = W i) :
    file.File.start f w ⦃ g => ∀ j < 512, (g.val[j]!).val = F.start W j ⦄ := by
  unfold file.File.start file.File.start_loop0
  refine spec_bind (fill_loop _ (fun p (v : U16) => (v.val : ℤ) = (phase (W p) + 128) / 256 % 16) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro p it it' z _ hp e _ _
    simp only [file.File.start_loop0.body, e, bind_tc_ok]
    step with Mldsa.read_spec w p hp as ⟨x, ex⟩
    step with sixteenth_spec x as ⟨y, ey⟩
    step as ⟨z', ez⟩
    exact ⟨_, by rw [ey, ex, hw _ hp], by rw [ez]⟩
  · intro it it' z e; simp [file.File.start_loop0.body, e]
  rintro a ⟨ha, -⟩
  unfold file.File.start_loop1
  rw [dim_val]
  refine index_loop _ (fun n (s : file.File × Std.Array I16 512#usize) => s.1 = f ∧ ∀ j < n, (s.2.val[j]!).val = F.start W j)
    _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro j it it' ⟨f', g⟩ hj e ⟨ef, hg⟩
    obtain rfl : f = f' := ef.symm
    have hj : j.val < 512 := hj
    simp only [file.File.start_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (?_ : WP.spec _ fun s : file.File × U16 => s.1 = f ∧
      (s.2.val : ℤ) = (8 + ∑ p ∈ range 256, F.dual j.val p * ((phase (W p) + 128) / 256 % 16)) % 2 ^ 16) ?_
    · unfold file.File.start_loop1_loop0
      refine index_loop _ (fun n (s : U16) => (s.val : ℤ) = (8 + ∑ p ∈ range n, F.dual j.val p * ((phase (W p) + 128) / 256 % 16)) % 2 ^ 16)
        _ _ _ _ (by simp) rfl ?_ ?_
      · intro p it it' s hp e hs
        simp only [file.File.start_loop1_loop0.body, e, bind_tc_ok, lift]
        step with vec_at f.dual j (hj.trans_eq h.dual.1.symm) as ⟨r, er⟩
        step with Mldsa.read_spec r p hp as ⟨x, ex⟩
        step with Mldsa.read_spec a p hp as ⟨y, ey⟩
        refine ⟨_, rfl, ?_⟩
        rw [add16, core.num.U16.wrapping_mul_val_eq, show (core.convert.num.FromU16U8.from x).val = x.val by simp, hs, sum_range_succ,
          ← h.dual.2 _ hj _ hp, ← ha _ (Nat.zero_le _) hp, ← er, ← ex, ← ey]
        simp only [UScalar.size, UScalarTy.numBits]
        push_cast
        omega
      · intro it it' s e hs
        simp only [file.File.start_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
    rintro ⟨f', s⟩ ⟨ef, hs⟩
    obtain rfl : f = f' := ef.symm
    dsimp only at hs ⊢
    have m : (s &&& 15#u16).val = s.val % 16 := Scalar.and_low (k := 4) rfl
    have c : (UScalar.hcast IScalarTy.I16 (s &&& 15#u16)).val = s.val % 16 := by
      rw [UScalar.hcast_val_eq, m]; simp only [IScalarTy.numBits, Int.bmod]; omega
    step as ⟨x, ex⟩
    step as ⟨g', eg⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    dsimp only
    rw [eg, Mldsa.set_get _ _ _ _ hj]
    split
    · rename_i d
      rw [d, ex, c, RimeCappedLevers.File.start]; omega
    · exact hg k (by omega)
  · rintro it it' ⟨_, g⟩ e ⟨-, hg⟩
    simp only [file.File.start_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hg⟩
theorem planes_spec (h : IsFile f F) (g : Std.Array I16 512#usize) (V : ℕ → ℤ) (hg : ∀ j < 512, (g.val[j]!).val = V j) :
    file.File.planes f g ⦃ g' => ∀ j < 512, (g'.val[j]!).val = (List.range 192).reverse.foldl F.plane V j ⦄ := by
  unfold file.File.planes file.File.planes_loop0
  rw [planes_val]
  refine index_loop _ (fun n (s : file.File × Std.Array I16 512#usize) => s.1 = f ∧
    ∀ j < 512, (s.2.val[j]!).val = ((List.range 192).reverse.take n).foldl F.plane V j) _ _ _ _ (by simp) ⟨rfl, hg⟩ ?_ ?_
  · rintro n it it' ⟨f', g⟩ hn e ⟨ef, hg⟩
    obtain rfl : f = f' := ef.symm
    have hn : n.val < 192 := hn
    dsimp only at hg
    rw [List.take_succ_eq_append_getElem (by simpa using hn), List.foldl_append, List.getElem_reverse, List.getElem_range,
      List.length_range]
    generalize ((List.range 192).reverse.take n.val).foldl F.plane V = H at hg
    simp only [file.File.planes_loop0.body, e, bind_tc_ok, lift, planes_val, dim_val]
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
    refine spec_bind (?_ : WP.spec _ fun r : file.File × I32 => r.1 = f ∧
      r.2.val = sgn 32 (512 * H j.val + ∑ i ∈ Ioo j.val 512, F.mu j.val i * H i + 4096)) ?_
    · unfold file.File.planes_loop0_loop0
      refine span_loop stepsSize _ (fun m (r : I32) =>
        r.val = (512 * H j.val + ∑ i ∈ Ioo j.val m, F.mu j.val i * H i + 4096).bmod (2 ^ 32)) _ _ _ _ ?_ ?_ ?_
      · rw [show Ioo j.val s.val = ∅ by ext; simp; omega, sum_empty, ea, e3, xc, ← xv]; simp only [Int.bmod]; omega
      · intro i it it' r _ hi e hr
        have hi : i.val < 512 := hi
        simp only [file.File.planes_loop0_loop0.body, e, bind_tc_ok, lift]
        step with vec_at f.mu j (hj.trans_eq h.mu.1.symm) as ⟨row, er⟩
        step with Mldsa.read_spec row i hi as ⟨m, em⟩
        step with Mldsa.read_spec g i hi as ⟨y, ey⟩
        refine .inl ⟨_, rfl, ?_⟩
        rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, cast32, cast32, hr, em, er, ey, hg _ hi, h.mu.2 _ hj _ hi,
          Int.bmod_add_bmod, Int.add_bmod_bmod]
        split
        · rename_i d
          rw [show Ioo j.val (i.val + 1) = insert i.val (Ioo j.val i.val) by ext; simp; omega, sum_insert (by simp)]; congr 1; ring
        · rename_i d
          have z (m : ℕ) (hm : m ≤ j.val + 1) : Ioo j.val m = ∅ := by ext; simp; omega
          rw [z _ (by omega), z _ (by omega), zero_mul, add_zero]
      · intro it it' r e hr
        simp only [file.File.planes_loop0_loop0.body, e, bind_tc_ok]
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
    rw [eg, Mldsa.set_get _ _ _ _ (by show j.val < 512; omega), List.foldl_cons, List.foldl_nil, RimeCappedLevers.File.plane, Function.update_apply]
    split
    · rw [IScalar.cast_val_eq, core.num.I32.wrapping_sub_val_eq, cast32, e10, e9, ← hr, ex', ← ex, xv]
      show Int.bmod _ (2 ^ 16) = _
      simp only [sgn, Int.bmod]; omega
    · exact hg k hk
  · rintro it it' ⟨_, g⟩ e ⟨-, hg⟩
    simp only [file.File.planes_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hg
    exact (spec_ok _).2 ⟨_, rfl, hg⟩

theorem shl8 (x : I32) : (core.num.I32.wrapping_shl x 8#u32).val = (x.val * 256).bmod (2 ^ 32) := by
  show (x.bv.shiftLeft 8).toInt = _
  rw [BitVec.shiftLeft_eq, BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, show x.val = x.bv.toInt from rfl, BitVec.toInt_eq_toNat_bmod,
    Int.bmod_mul_bmod]
  push_cast; rfl
theorem centre_spec (h : IsFile f F) (w : Poly) (W : ℕ → ℤ) (hw : ∀ i < 256, ((w.val[i]!).val : ℤ) = W i) :
    file.File.centre f w ⦃ y => ∀ p < 256, (y.val[p]!).val = F.centre W p ⦄ := by
  unfold file.File.centre
  step with start_spec h w W hw as ⟨g0, h0⟩
  step with planes_spec h g0 _ h0 as ⟨g, hg⟩
  unfold RimeCappedLevers.File.centre
  generalize (List.range 192).reverse.foldl F.plane (F.start W) = V at hg
  refine spec_bind (?_ : WP.spec _ fun y : Std.Array I32 256#usize =>
    ∀ p < 256, (y.val[p]!).val = (∑ j ∈ range 512, V j * F.y j p).bmod (2 ^ 32)) fun y hy => ?_
  · unfold file.File.centre_loop0
    rw [dim_val]
    refine index_loop _ (fun n (s : file.File × Std.Array I32 256#usize) => s.1 = f ∧
      ∀ p < 256, (s.2.val[p]!).val = (∑ j ∈ range n, V j * F.y j p).bmod (2 ^ 32)) _ _ _ _ (by simp)
      ⟨rfl, fun p hp => by rw [Mldsa.repeat_get _ _ _ hp]; rfl⟩ ?_ ?_
    · rintro j it it' ⟨f', y⟩ hj e ⟨ef, hy⟩
      obtain rfl : f = f' := ef.symm
      have hj : j.val < 512 := hj
      dsimp only at hy
      simp only [file.File.centre_loop0.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec g j hj as ⟨c, ec⟩
      refine spec_bind (?_ : WP.spec _ fun s : file.File × Std.Array I32 256#usize => s.1 = f ∧
        ∀ p < 256, (s.2.val[p]!).val = (∑ j ∈ range (j.val + 1), V j * F.y j p).bmod (2 ^ 32)) fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
      unfold file.File.centre_loop0_loop0
      refine index_loop _ (fun n (z : Std.Array I32 256#usize) => ∀ p < 256, (z.val[p]!).val =
        (∑ j ∈ range (if p < n then j.val + 1 else j.val), V j * F.y j p).bmod (2 ^ 32)) _ _ _ _ (by simp) hy ?_ ?_
      · intro p it it' z hp e hz
        have hp : p.val < 256 := hp
        simp only [file.File.centre_loop0_loop0.body, e, bind_tc_ok, lift]
        step with Mldsa.read_spec z p hp as ⟨x, ex⟩
        step with vec_at f.y j (hj.trans_eq h.y.1.symm) as ⟨row, er⟩
        step with Mldsa.read_spec row p hp as ⟨v, ev⟩
        step as ⟨z', ez⟩
        refine ⟨_, rfl, fun k hk => ?_⟩
        rw [ez, Mldsa.set_get _ _ _ _ hp]
        split
        · rename_i d
          rw [d, if_pos (Nat.lt_succ_self _), core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, cast32, ex, hz _ hp,
            if_neg (lt_irrefl _), ec, hg _ hj, ev, er, h.y.2 _ hj _ hp, Int.bmod_add_bmod, Int.add_bmod_bmod, sum_range_succ]
        · rw [hz k hk]; congr 3; exact if_congr (by omega) rfl rfl
      · intro it it' z e hz
        simp only [file.File.centre_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, fun p hp => by rw [hz p hp, if_pos (show p < (256#usize : Usize).val from hp)]⟩
    · rintro it it' ⟨_, y⟩ e ⟨-, hy⟩
      simp only [file.File.centre_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
  unfold file.File.centre_loop1
  refine spec_mono (fill_loop _ (fun p (v : I32) => v.val = sgn 24 (∑ j ∈ range 512, V j * F.y j p) / 16) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr p hp => hr.1 p (Nat.zero_le _) hp
  · intro p it it' z _ hp e _ hz
    simp only [file.File.centre_loop1.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec z p hp as ⟨x, ex⟩
    step as ⟨v, ev⟩
    step as ⟨z', ez⟩
    refine ⟨v, ?_, by rw [ez]⟩
    rw [ev, Int.shiftRight_eq_div_pow, shl8, ex, hz _ (.inr le_rfl), hy _ hp]
    simp only [sgn, Int.bmod]; omega
  · intro it it' z e; simp [file.File.centre_loop1.body, e]
end Centre
open Centre
theorem Files.centre_for_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) (b : Usize) (hb : b.val < 128) (base : Slice U16) (hl : 256 ≤ base.length) :
    file.File.centre_for f gx b base ⦃ r => ∀ p < 256, (r.val[p]!).val = F.centred g b.val (nats base.val) p ⦄ := by
  have hQ := q_val
  have hq : q = 8380417 := rfl
  have hl : 256 ≤ base.val.length := hl
  have z := h.row.sizes.L0
  have l0 := h.row.l0
  have cell := cell_val
  have zk := h.row.sizes.k
  have la : gx.a1.val.length = g.ρ.k := h.matrix.2.1
  obtain ⟨ra, ea⟩ := column h (r := 0) (by omega)
  unfold file.File.centre_for
  step as ⟨d, ed⟩
  have ed : d.val = g.ρ.wide.dA := by rw [ed, cell, l0]; rfl
  let W (p : ℕ) : ℤ := (g.ρ.wide.dA * ((nats base.val)[p]! % g.ρ.L0 : ℕ) + (RimeCapped.Group.rot (intt (g.A[0]!)[1]!) b.val p).val - F.high p) % q
  refine spec_bind (?_ : WP.spec _ fun s : file.File × Poly => s.1 = f ∧ ∀ p < 256, ((s.2.val[p]!).val : ℤ) = W p) ?_
  · unfold file.File.centre_for_loop
    refine index_loop _ (fun n (s : Poly) => ∀ p < n, ((s.val[p]!).val : ℤ) = W p) _ _ _ _ (by simp) nofun ?_ ?_
    · intro p it it' s hp e hs
      have hp : p.val < 256 := hp
      simp only [file.File.centre_for_loop.body, e, bind_tc_ok, lift]
      step with slice_index base p (by omega) as ⟨i1, e1⟩
      have c2 : (core.convert.num.FromU32U16.from i1).val = (nats base.val)[p.val]! := by
        rw [getElem!_pos (nats base.val) _ (by simp; omega), e1, getElem!_pos base.val _ (by omega)]; simp [nats]
      generalize core.convert.num.FromU32U16.from i1 = i2 at c2
      step as ⟨β, eβ⟩
      rw [c2, l0] at eβ
      have bβ : β.val < g.ρ.L0 := eβ ▸ Nat.mod_lt _ (by omega)
      have m : d.val * β.val ≤ 523776 := by
        rw [ed, show 523776 = G from rfl, ← z.2.2, Nat.mul_comm]; exact Nat.mul_le_mul_right _ bβ.le
      step as ⟨i3, e3⟩
      step with vec_at gx.a1 0#usize (by simp; omega) as ⟨a, ea'⟩
      have ea' : a = gx.a1.val[0]! := ea'
      step with turned_spec a (ea' ▸ ra) b p (by omega) hp as ⟨t, bt, et⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step with vec_at f.high 0#usize (by have := hf.high.1.1; simp; omega) as ⟨a2, e2⟩
      have e2 : a2 = f.high.val[0]! := e2
      step with array_index a2 p hp as ⟨i7, e7⟩
      have b7 : i7.val < q := by rw [e7, e2]; exact hf.high.1.2 0 (by omega) _ hp
      have v7 : (i7.val : ℤ) = F.high p.val := by
        have := hf.high.2.2 p.val (by omega)
        rwa [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, ← e2, ← e7] at this
      step as ⟨i8, e8⟩
      have le7 : i7.val ≤ i6.val := by omega
      step as ⟨i9, e9⟩
      step as ⟨s', es⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [es, Mldsa.set_get _ _ _ _ hp]
      split
      · next c =>
        have vt : (RimeCapped.Group.rot (intt (g.A[0]!)[1]!) b.val p.val).val = t.val := by
          rw [← ea, ← ea', ← et, ZMod.val_natCast, Nat.mod_eq_of_lt bt]
        rw [c]
        show _ = (_ * _ + _ - _) % _
        rw [vt, ← eβ, ← ed, ← v7, ← Nat.cast_mul, ← e3, hq, e9, hQ]
        clear_value W
        omega
      · exact hs k (by omega)
    · intro it it' s e hs
      simp only [file.File.centre_for_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
  rintro ⟨f', w⟩ ⟨ef, hw⟩
  obtain rfl : f = f' := ef.symm
  exact centre_spec hf w W hw
end Refine.RimeEarned
