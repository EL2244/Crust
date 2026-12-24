import Refine.Pingo.Proof.Ramp.Subsets
import Refine.Pingo.Proof.Draws
import Refine.Pingo.Proof.Seeds
/-! # The parameters of a ramp -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Common (Pair)
open Rime.Lemmas.Sampler (bound)
variable {d : params.Derived} {ρ : Row} {g : ramp.Ramp}

def rampNumbers (ρ : Row) : List ℕ := let K := rampOf ρ
  [ρ.N, ρ.active, K.s, K.piece.1, K.piece.2, K.noise.1, K.noise.2] ++ (List.range 4).map (K.beta.getD · 0)
/-- g holds the numbers of the row. -/
structure IsRamp (g : ramp.Ramp) (ρ : Row) : Prop where
  (n : g.n.val = ρ.N) (active : g.active.val = ρ.active) (numbers : nats g.numbers.val = rampNumbers ρ) (lcm : g.lcm.val = Ramp.scale ρ)
  piece : Gauss.IsShape g.piece ((rampOf ρ).piece.1, 1) ((rampOf ρ).piece.2, 1) 5 6
  noise : Gauss.IsShape g.noise ((rampOf ρ).noise.1, 1) ((rampOf ρ).noise.2, 1) 5 6
namespace Rp
theorem sizes_of : ∀ ρ ∈ Coin.rows.take 10, 0 < ρ.active ∧ ρ.active < ρ.N ∧ ρ.N ≤ 25 ∧ 0 < (rampOf ρ).s ∧ (rampOf ρ).s ≤ 4 ∧ (rampOf ρ).s < Ramp.holders ρ ∧
    Ramp.holders ρ ≤ 9 ∧ 0 < Ramp.scale ρ ∧ Ramp.scale ρ ≤ 2520 ∧
    [1, 1, 2, 6, 12, 60, 60, 420, 840, 2520][min (ρ.N - ρ.active + 1) ρ.active]! = Ramp.scale ρ := by decide +kernel
theorem draws_of : ∀ ρ ∈ Coin.rows.take 10, let K := rampOf ρ
    Gauss.Fits (K.piece.1, 1) (K.piece.2, 1) 5 6 ∧ Gauss.Fits (K.noise.1, 1) (K.noise.2, 1) 5 6 ∧
    (∀ v ∈ [K.piece.1, K.piece.2, K.noise.1, K.noise.2], bound v 1 < 2 ^ 20) ∧
    (K.piece.1 ≤ 2 ^ 20 → bound K.piece.1 1 < 2 ^ 15 ∧ bound K.piece.2 1 < 2 ^ 15) := by decide +kernel
theorem table_of : ∀ ρ ∈ Coin.rows.take 10, let T := ramp.RAMP.val.map (nats ·.val)
    (∃ j < 10, (T[j]!)[0]! = ρ.N ∧ (T[j]!)[1]! = ρ.active) ∧ ∀ j < 10, (T[j]!)[0]! = ρ.N → (T[j]!)[1]! = ρ.active → T[j]! = rampNumbers ρ := by
  unfold ramp.RAMP; decide +kernel
theorem cast64 (x : Usize) (h : x.val ≤ 25) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
theorem new_is (h : OnRow d ρ) : ramp.Ramp.new d.row ⦃ o => ∃ g, o = some g ∧ IsRamp g ρ ⦄ := by
  obtain ⟨s1, s2, s3, -, -, -, s7, -, -, s8⟩ := sizes_of ρ h.2
  obtain ⟨f1, f2, -⟩ := draws_of ρ h.2
  obtain ⟨⟨j, hj, t1⟩, t2⟩ := table_of ρ h.2
  have hN := h.1.N; have hA := h.1.active
  have lr : ramp.RAMP.val.length = 10 := ramp.RAMP.property
  have big := @usize_big
  unfold ramp.Ramp.new ramp.Ramp.new_loop
  simp only [lift, bind_tc_ok]
  refine loop.spec_decr_nat (fun x : core.ops.range.Range Usize => 10 - x.start.val) (fun x => x.end.val = 10 ∧ x.start.val ≤ j) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨a, b⟩ ⟨k1, k2⟩
  dsimp only at k1 k2
  obtain ⟨⟨o, it⟩, e, e1, e2, e3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ (by dsimp only; omega))
  dsimp only at e1 e2 e3; subst e1
  simp only [ramp.Ramp.new_loop.body, e, bind_tc_ok, lift, Dr.L_eq, Dr.K_eq]
  step as ⟨r, hr⟩
  have l11 : r.val.length = 11 := r.property
  have er : (ramp.RAMP.val.map (nats ·.val))[a.val]! = nats r.val := by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, hr]
  have at' (i : ℕ) (hi : i < 11) : (nats r.val)[i]! = (r.val[i]'(by omega)).val := by
    rw [nats, getElem!_pos _ _ (by simp; omega), List.getElem_map]
  have c1 := cast64 d.row.n (by omega); have c2 := cast64 d.row.active (by omega)
  have go : ¬ ((nats r.val)[0]! = ρ.N ∧ (nats r.val)[1]! = ρ.active) → it.end.val = 10 ∧ it.start.val ≤ j ∧ 10 - it.start.val < 10 - a.val := fun n => by
    have : a.val ≠ j := fun q => n (by rwa [← q, er] at t1)
    rw [e3]; omega
  step as ⟨i1, e4⟩
  split_ifs with q1
  · step as ⟨i3, e5⟩
    split_ifs with q2
    · have nb := t2 a.val (by omega) (by rw [er, at' 0 (by omega), ← e4, q1, c1, hN]) (by rw [er, at' 1 (by omega), ← e5, q2, c2, hA])
      rw [er] at nb
      have v (i : ℕ) (hi : i < 11) : (r.val[i]'(by omega)).val = (rampNumbers ρ)[i]! := by rw [← nb, at' i hi]
      step as ⟨i5, e6⟩
      step as ⟨i6, e7⟩
      step as ⟨i7, e8⟩
      have m : i7.val = min (ρ.N - ρ.active + 1) ρ.active := by
        rw [e8, core.cmp.impls.OrdUsize.min_val]; omega
      have m9 : i7.val < 10 := by rw [m]; unfold Ramp.holders at s7; omega
      refine spec_bind (Sq.get_spec (N := 10#usize) _ i7 m9) fun lcm e9 => ?_
      have el : lcm.val = Ramp.scale ρ := by
        rw [← s8, ← m, e9]
        exact (by decide +kernel : ∀ z < 10, ((Array.make 10#usize [1#i64, 1#i64, 2#i64, 6#i64, 12#i64, 60#i64, 60#i64, 420#i64, 840#i64, 2520#i64]).val[z]!).val =
          (([1, 1, 2, 6, 12, 60, 60, 420, 840, 2520][z]! : ℕ) : ℤ)) _ m9
      step as ⟨i8, e10⟩
      step as ⟨i9, e11⟩
      step with Gauss.new_spec (i8, 1#u64) (i9, 1#u64) 5#usize 6#usize (by rw [e10, e11, v 3 (by omega), v 4 (by omega)]; exact f1) as ⟨p, hp⟩
      step as ⟨i12, e12⟩
      step as ⟨i13, e13⟩
      step with Gauss.new_spec (i12, 1#u64) (i13, 1#u64) 5#usize 6#usize (by rw [e12, e13, v 5 (by omega), v 6 (by omega)]; exact f2) as ⟨w, hw⟩
      rw [e10, e11, v 3 (by omega), v 4 (by omega)] at hp
      rw [e12, e13, v 5 (by omega), v 6 (by omega)] at hw
      exact ⟨_, rfl, hN, hA, nb, el, hp, hw⟩
    · exact (spec_ok _).2 (go fun n => q2 (UScalar.eq_of_val_eq (by rw [e5, ← at' 1 (by omega), n.2, c2, hA])))
  · exact (spec_ok _).2 (go fun n => q1 (UScalar.eq_of_val_eq (by rw [e4, ← at' 0 (by omega), n.1, c1, hN])))
theorem bit_iff (x : U64) (p : Usize) (hp : p.val < 64) : x >>> p ⦃ y => (y &&& 1#u64 = 1#u64 ↔ x.val.testBit p.val) ⦄ := by
  step as ⟨y, hy⟩
  rw [UScalar.eq_equiv, UScalar.val_and, hy]
  simp [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
end Rp
open Rp

theorem ramp_exists (h : OnRow d ρ) : ∃ g, ramp.Ramp.new d.row = ok (some g) := by
  obtain ⟨_, e, g, rfl, -⟩ := spec_imp_exists (new_is h); exact ⟨g, e⟩
variable (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g))
include h hg
theorem is_ramp : IsRamp g ρ := by
  have := new_is h
  rw [hg, spec_ok] at this
  obtain ⟨_, ⟨⟩, q⟩ := this; exact q
theorem numbers_eq : nats g.numbers.val = [ρ.N, ρ.active, (rampOf ρ).s, (rampOf ρ).piece.1, (rampOf ρ).piece.2, (rampOf ρ).noise.1,
    (rampOf ρ).noise.2] ++ (List.range 4).map ((rampOf ρ).beta.getD · 0) := (is_ramp h hg).numbers
theorem scale_spec : ramp.Ramp.scale g ⦃ D => D.val = scaleOf ρ ⦄ := by
  have l := (is_ramp h hg).lcm
  obtain ⟨-, -, -, -, -, -, -, s1, s2, -⟩ := sizes_of ρ h.2
  have : ramp.GRID.val = 10 := by simp [ramp.GRID]
  unfold ramp.Ramp.scale
  step as ⟨D, hD⟩
  rw [hD, l, this, scaleOf, Int.shiftLeft_eq, Int.bmod_eq_of_le] <;> simp [I64.size, I64.numBits] <;> omega
theorem g_spec : ramp.Ramp.g g ⦃ x => x.val = Ramp.holders ρ ⦄ := by
  have r := is_ramp h hg
  have := r.n; have := r.active; have := @usize_big
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  unfold ramp.Ramp.g Ramp.holders
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem count_spec : ramp.Ramp.held g ⦃ _ => True ⦄ := by
  have n := (is_ramp h hg).n
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  have : Ramp.holders ρ = ρ.N - ρ.active + 1 := rfl
  unfold ramp.Ramp.held
  step as ⟨a, ha⟩
  step with g_spec h hg as ⟨x, hx⟩
  step as ⟨b, hb⟩
  exact spec_mono (choose_spec a b (by omega) (by omega)) fun _ _ => trivial
theorem holders_spec : ramp.Ramp.holders g ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = holderSets ρ ⦄ := by
  have n := (is_ramp h hg).n
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  unfold ramp.Ramp.holders
  step with g_spec h hg as ⟨x, hx⟩
  have : Ramp.holders ρ = ρ.N - ρ.active + 1 := rfl
  exact spec_mono (try_subsets_spec g.n x (by omega) (by omega) (by omega)) fun _ ⟨v, e, hv⟩ => ⟨v, e, by rw [hv, n, hx, holderSets]⟩
theorem groups_spec : ramp.Ramp.groups g ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = lex (List.range ρ.N) (rampOf ρ).s ⦄ := by
  have r := is_ramp h hg
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := sizes_of ρ h.2
  have : Ramp.holders ρ = ρ.N - ρ.active + 1 := rfl
  have n := r.n
  unfold ramp.Ramp.groups
  step as ⟨i, hi⟩
  have e : i.val = (rampOf ρ).s := by
    have := congrArg (·[2]!) r.numbers
    rwa [nats, getElem!_pos _ _ (by simp), List.getElem_map, ← hi] at this
  have c : (UScalar.cast .Usize i).val = (rampOf ρ).s := by
    rw [UScalar.cast_val_eq, e]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (n := 2) (i := 3) (by norm_num) (by
      simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega)))
  simp only [lift, bind_tc_ok]
  exact spec_mono (try_subsets_spec g.n _ (by omega) (by omega) (by omega)) fun _ ⟨v, e, hv⟩ => ⟨v, e, by rw [hv, n, c]⟩
theorem held_spec (k : Keyed ρ) (i : Usize) (hi : i.val = k.i) : key.held g i ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = k.held ⦄ := by
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  have := k.i.isLt
  unfold key.held
  refine spec_bind (holders_spec h hg) ?_
  rintro _ ⟨all, rfl, ha⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (count_spec h hg) fun n _ => ?_
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U64 => nats v.val = k.held) ?_ fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
  unfold key.held_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec U64) => nats v.val = ((nats all.val).take m).filter (·.testBit k.i) ∧ v.val.length ≤ m) _ _ _ _ (by simp)
    (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro m it it' v hm e ⟨k1, k2⟩
    have hm : m.val < all.val.length := by simpa using hm
    have := all.property
    simp only [key.held_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step with bit_iff x i (by omega) as ⟨y, hy⟩
    have t : (nats all.val).take (m.val + 1) = (nats all.val).take m.val ++ [x.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa [nats] using hm)]; simp [nats, hx]
    rw [hi] at hy
    split_ifs with c
    · step as ⟨z, hz⟩
      step as ⟨v', hv⟩
      exact ⟨_, rfl, by rw [t, List.filter_append, ← k1]; simp [nats, hv, hz, ← hx, hy.1 c], by simp [hv]; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [t, List.filter_append, ← k1]; simp [mt hy.2 c], by omega⟩
  · rintro it it' v e ⟨k1, -⟩
    simp only [key.held_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [k1, List.take_of_length_le (by simp [nats]), ha]; rfl⟩

end Refine.Pingo
