import Quantum.Proof.BaseServe
import Refine.MoulinMajorityFull.Proof.DrawDist
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.AlgSeats
import MoulinMajority.Proof.Packed.Base
open Common Moulin.Sampler MoulinMajority
open moulin_majority_full.engine.widths
noncomputable section
namespace Refine.MoulinMajorityFull.Draw
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Shared.Games Refine.MoulinMajorityFull.Scan Moulin.Proof

def thin (f : ℕ) : Row := { Class.c32.row with d1 := narrowChain f Class.c32.row.d1, d2 := narrowChain f Class.c32.row.d2 }
theorem thin_narrow {G : Setup} {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) : thin t.f = t.roundingRow := by
  have c : G.params t.committee = .c32 := ((hG.2 t.committee).2.2.resolve_left fun e => (ht.2.1.mono ht.1).ne_empty e).2.2
  rw [Task.roundingRow, Setup.roundingRow, c]; rfl
theorem f_range {G : Setup} {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) : 1 ≤ t.f ∧ t.f ≤ 63 := by
  have := Finset.card_le_card_of_injOn (s := t.parties) (t := Finset.Icc 1 128) G.point (fun j _ => by simpa using point_le hG j)
    ((point_injOn hG t.committee).mono (by simpa using old_subset ht))
  have f := f_bounds hG ht
  simp only [Nat.card_Icc] at this
  omega

def sq (d : ℕ × ℕ) : ℕ := ((weights d.1 d.2).map (· ^ 2)).sum
def Ends (f : ℕ) (d y : ℕ × ℕ) : Prop := let share := (sq d + f) / (f + 1); let rest := share - sq (y.1, 0)
  let e := (rest.log2 + 2) / 2 - 10; let top := y.2 / 2 ^ e
  y.1 ≤ 20 ∧ sq (y.1, 0) ≤ share ∧ (y.1 = 20 ∨ share < sq (y.1 + 1, 0)) ∧ 2 ^ 18 ≤ rest ∧ rest < 2 ^ 120 ∧ y.2 = top * 2 ^ e ∧ top ≤ 1024 ∧
    y.2 < 2 ^ 62 ∧ ((top - 1) * 2 ^ e) ^ 2 < rest ∧ rest ≤ y.2 ^ 2 ∧ (weights y.1 y.2).sum * 155 < 2 ^ 62
instance (f d y) : Decidable (Ends f d y) := by unfold Ends; infer_instance
theorem ends_all : ∀ f < 63, Ends (f + 1) Class.c32.row.d1 (thin (f + 1)).d1 ∧ Ends (f + 1) Class.c32.row.d2 (thin (f + 1)).d2 := by
  decide +kernel
theorem ends {f : ℕ} (hf : 1 ≤ f ∧ f ≤ 63) : Ends f Class.c32.row.d1 (thin f).d1 ∧ Ends f Class.c32.row.d2 (thin f).d2 := by
  have := ends_all (f - 1) (by omega)
  rwa [Nat.sub_add_cancel hf.1] at this
theorem thin_fits {f : ℕ} (hf : 1 ≤ f ∧ f ≤ 63) {d} (hd : d ∈ [(thin f).d1, (thin f).d2]) :
    d.1 ≤ 20 ∧ (weights d.1 d.2).sum * 155 < 2 ^ 62 := by
  have h := ends hf
  rcases List.mem_pair.1 hd with rfl | rfl
  exacts [⟨h.1.1, h.1.2.2.2.2.2.2.2.2.2.2⟩, ⟨h.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩]
theorem sq_facts : ∀ k < 20, sq (k + 1, 0) = sq (k, 0) + Moulin.Sampler.w (k + 1) ^ 2 ∧ sq (k + 1, 0) < 2 ^ 120 := by decide +kernel
theorem sq_extra (n e : ℕ) : sq (n, e) = sq (n, 0) + e ^ 2 := by unfold sq weights; by_cases h : e = 0 <;> simp [h]
theorem sq_lt {k : ℕ} (h : k ≤ 20) : sq (k, 0) < 2 ^ 120 := by
  cases k with
  | zero => decide
  | succ k => exact (sq_facts k (by omega)).2
theorem sq_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ 20) : sq (a, 0) ≤ sq (b, 0) := by
  induction h with
  | refl => rfl
  | step _ ih => exact (ih (by omega)).trans (by rw [(sq_facts _ (by omega)).1]; omega)

theorem wide_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (x.hBounds.trans (by decide))
theorem square_spec (law : Gaussian) (h : law.draws.val ≤ 20) (he : law.extra.val < 2 ^ 62) :
    widths.square law ⦃ r => r.val = sq (chainOf law) ⦄ := by
  have loop : widths.square_loop law 0#u128 0#usize ⦃ r => r.1 = law.extra ∧ r.2.val = sq (law.draws.val, 0) ⦄ := by
    unfold widths.square_loop
    refine loop.spec_decr_nat (fun x => 20 - x.2.val) (fun x => x.2.val ≤ law.draws.val ∧ x.1.val = sq (x.2.val, 0)) _ _ _ ?_
      ⟨by simp, by decide⟩
    rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold widths.square_loop.body
    dsimp only
    split
    · have lt : i.val < law.draws.val := by scalar_tac
      obtain ⟨f1, f2⟩ := sq_facts i.val (by omega)
      obtain ⟨a, ea, ha⟩ := spec_imp_exists chain_spec
      have w : (a.val[i.val]!).val = Moulin.Sampler.w (i.val + 1) := by
        have := congrArg (·[i.val]?) ha
        rw [getElem!_pos a.val _ (by simp; omega)]
        simpa [Rust.nats, List.getElem?_eq_getElem (show i.val < a.val.length by simp; omega), show i.val < 20 by omega, Nat.add_comm] using this
      obtain ⟨x, rx, ex⟩ := spec_imp_exists (at_spec a i (by simp; omega))
      simp only [ea, rx, bind_tc_ok, Std.lift]
      have xv : (UScalar.cast .U128 x).val = Moulin.Sampler.w (i.val + 1) := by rw [wide_val, ex, w]
      generalize UScalar.cast .U128 x = y at xv
      rw [Nat.pow_two] at f1
      have b1 : y.val * y.val < 2 ^ 120 := by rw [xv]; omega
      step as ⟨p, ep⟩
      rw [xv] at ep
      have b2 : s.val + p.val < 2 ^ 120 := by omega
      step as ⟨s', es⟩
      step as ⟨j, ej⟩
      exact ⟨by omega, by rw [es, ep, h2, ej, f1], by omega⟩
    · exact (spec_ok _).2 ⟨rfl, by rw [h2, show i.val = law.draws.val by scalar_tac]⟩
  unfold widths.square
  refine spec_bind loop ?_
  rintro ⟨e, s⟩ ⟨rfl, hs⟩
  have lt := sq_lt h
  have xv := wide_val law.extra
  have : law.extra.val * law.extra.val < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul'' he he
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  generalize UScalar.cast .U128 law.extra = y at xv
  step as ⟨p, ep⟩
  rw [xv] at ep
  dsimp only at hs
  have b2 : s.val + p.val < 2 ^ 125 := by omega
  step as ⟨r, er⟩
  rw [er, ep, hs, chainOf, sq_extra _ law.extra.val, Nat.pow_two]
theorem draws_spec (share : U128) {n : ℕ} (h : n ≤ 20) (lo : sq (n, 0) ≤ share.val) (hi : n = 20 ∨ share.val < sq (n + 1, 0)) :
    widths.narrowed_loop0 share 20#usize ⦃ r => r.val = n ⦄ := by
  unfold widths.narrowed_loop0
  refine loop.spec_decr_nat (·.val) (fun x => n ≤ x.val ∧ x.val ≤ 20) _ _ _ ?_ ⟨h, by simp⟩
  rintro k ⟨h1, h2⟩
  unfold widths.narrowed_loop0.body gauss.Gaussian.levels
  simp only [bind_tc_ok]
  step with square_spec ⟨k, 0#u64⟩ h2 (by simp) as ⟨s, es⟩
  replace es : s.val = sq (k.val, 0) := es
  split
  · have : n ≠ k.val := fun e => by subst e; scalar_tac
    step as ⟨j, ej⟩
    omega
  · refine (spec_ok _).2 (le_antisymm (not_lt.1 fun c => ?_) h1)
    have := sq_mono (show n + 1 ≤ k.val from c) h2
    scalar_tac
theorem top_loop (rest : U128) (shift : I64) {e top : ℕ} (he : shift.val = e) (small : top * 2 ^ e < 2 ^ 62) (pos : 0 < rest.val)
    (lo : ((top - 1) * 2 ^ e) ^ 2 < rest.val) (hi : rest.val ≤ (top * 2 ^ e) ^ 2) :
    widths.narrowed_loop1 rest shift 0#u64 ⦃ r => r.val = top ⦄ := by
  have t0 : 0 < top := Nat.pos_of_ne_zero fun z => by simp [z] at hi; omega
  have e62 : e < 62 := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.le_mul_of_pos_left _ t0).trans_lt small)
  unfold widths.narrowed_loop1
  refine loop.spec_decr_nat (fun x => top - x.val) (fun x => x.val ≤ top) _ _ _ ?_ (by simp)
  intro a ha
  unfold widths.narrowed_loop1.body
  have le : a.val * 2 ^ e ≤ top * 2 ^ e := Nat.mul_le_mul_right _ ha
  obtain ⟨x, ex, hx, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec a shift (by omega) (by omega))
  have xv : (UScalar.cast .U128 x).val = a.val * 2 ^ e := by
    rw [wide_val, hx, show IScalar.toNat shift = e by simp [he], Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; norm_num at small ⊢; omega)
  simp only [ex, bind_tc_ok, Std.lift]
  generalize UScalar.cast .U128 x = y at xv
  have : y.val * y.val < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul'' (by omega) (by omega)
  step as ⟨p, ep⟩
  rw [xv, ← Nat.pow_two] at ep
  split
  · have ne : a.val ≠ top := fun z => by subst z; scalar_tac
    have : top ≤ top * 2 ^ e := Nat.le_mul_of_pos_right _ (by positivity)
    step as ⟨j, ej⟩
    omega
  · refine (spec_ok _).2 (le_antisymm ha (not_lt.1 fun c => ?_))
    have := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2 ^ e) (show a.val ≤ top - 1 by omega)) 2
    scalar_tac
theorem narrowed_spec (whole : Gaussian) (f : Usize) (hf : f.val ≤ 63) (h : whole.draws.val ≤ 20) (he : whole.extra.val < 2 ^ 60) {y}
    (hy : Ends f.val (chainOf whole) y) : widths.narrowed whole f ⦃ law => chainOf law = y ⦄ := by
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, -⟩ := hy
  have fv : (UScalar.cast .U128 f).val = f.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have big : sq (chainOf whole) < 2 ^ 121 := by
    have := sq_lt h
    have := Nat.pow_lt_pow_left he (n := 2) (by decide)
    rw [chainOf, sq_extra]; norm_num at *; omega
  unfold widths.narrowed gauss.Gaussian.levels gauss.Gaussian.plus
  step with square_spec whole h (by omega) as ⟨i, ei⟩
  simp only [Std.lift, bind_tc_ok]
  generalize UScalar.cast .U128 f = g at fv
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨share, es⟩
  rw [e2, e4, ei, fv] at es
  rw [← es] at y2 y3 y4 y5 y6 y7 y9 y10
  step with draws_spec share y1 y2 y3 as ⟨n, en⟩
  step with square_spec ⟨n, 0#u64⟩ (en ▸ y1) (by simp) as ⟨s, ss⟩
  replace ss : s.val = sq (y.1, 0) := en ▸ ss
  step as ⟨rest, er⟩
  rw [ss] at er
  rw [← er] at y4 y5 y6 y7 y9 y10
  have l1 : 18 ≤ rest.val.log2 := (Nat.le_log2 (by omega)).2 y4
  have l2 : rest.val.log2 < 120 := (Nat.log2_lt (by omega)).2 y5
  have z : (core.num.U128.leading_zeros rest).val = 128 - rest.val.log2 - 1 := by
    have ne : rest.bv ≠ 0 := fun c => by have : rest.val = 0 := congrArg BitVec.toNat c; omega
    show (BitVec.ofNat 32 (BitVec.leadingZeros rest.bv)).toNat = _
    rw [BitVec.leadingZeros, if_neg ne, BitVec.toNat_ofNat, ← Nat.log2_eq_log_two]
    exact Nat.mod_eq_of_lt (by omega)
  generalize core.num.U128.leading_zeros rest = lz at z
  have hz : (UScalar.hcast .I64 lz).val = lz.val := by
    rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
  generalize UScalar.hcast .I64 lz = i7 at hz
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have e10 : i10.val = ((rest.val.log2 + 2) / 2 : ℕ) := by rw [e10, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  step as ⟨shift, esh⟩
  have sv : shift.val = ((rest.val.log2 + 2) / 2 - 10 : ℕ) := by omega
  generalize (rest.val.log2 + 2) / 2 - 10 = e at sv y6 y7 y9
  rw [massert, if_pos (show shift ≥ 0#i64 from show (0 : ℤ) ≤ shift.val by omega), bind_tc_ok]
  step with top_loop rest shift sv (y6 ▸ y8) (by omega) y9 (y6 ▸ y10) as ⟨top, et⟩
  rw [massert, if_pos (show top ≤ 1024#u64 from show top.val ≤ 1024 by omega), bind_tc_ok]
  have e62 : e < 62 := by omega
  refine spec_bind (U64.ShiftLeft_IScalar_spec top shift (by omega) (by omega)) fun x ⟨hx, _⟩ => (spec_ok _).2 (Prod.ext en ?_)
  show x.val = y.2
  rw [hx, show IScalar.toNat shift = e by simp [sv], Nat.shiftLeft_eq, et, ← y6]
  exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; norm_num at y8 ⊢; omega)
instance : Inhabited Gaussian := ⟨⟨0#usize, 0#u64⟩⟩
theorem laws_spec : SHARED_DITHERS ⦃ a => ∀ k < 63, (a.val[k]!).val.map chainOf = [(thin (k + 1)).d1, (thin (k + 1)).d2] ⦄ := by
  have whole : WHOLE_DITHER ⦃ a => ∃ l l', a.val = [l, l'] ∧ chainOf l = Class.c32.row.d1 ∧ chainOf l' = Class.c32.row.d2 ⦄ := by
    unfold WHOLE_DITHER gauss.Gaussian.plus
    step*
    simp [Array.make, chainOf, Class.row, *, U64.size, U64.numBits]
  obtain ⟨w, ew, l, l', hw, c1, c2⟩ := spec_imp_exists whole
  have d1 : l.draws.val ≤ 20 ∧ l.extra.val < 2 ^ 60 := by
    rw [show l.draws.val = _ from congrArg Prod.fst c1, show l.extra.val = _ from congrArg Prod.snd c1]; decide
  have d2 : l'.draws.val ≤ 20 ∧ l'.extra.val < 2 ^ 60 := by
    rw [show l'.draws.val = _ from congrArg Prod.fst c2, show l'.extra.val = _ from congrArg Prod.snd c2]; decide
  unfold SHARED_DITHERS shared_dithers gauss.Gaussian.levels shared_dithers_loop
  simp only [bind_tc_ok]
  refine loop.spec_decr_nat (fun x => 64 - x.2.val) (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 64 ∧
    ∀ k < x.2.val - 1, (x.1.val[k]!).val.map chainOf = [(thin (k + 1)).d1, (thin (k + 1)).d2]) _ _ _ ?_ ⟨by simp, by simp, by simp⟩
  rintro ⟨a, f⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold shared_dithers_loop.body widths.MOST_F
  dsimp only
  split
  · have hf : 1 ≤ f.val ∧ f.val ≤ 63 := ⟨h1, by scalar_tac⟩
    simp only [ew, bind_tc_ok]
    step with at_spec as ⟨x, ex⟩
    obtain rfl : x = l := by rw [ex, hw]; rfl
    step with narrowed_spec x f hf.2 d1.1 d1.2 (c1 ▸ (ends hf).1) as ⟨n1, e1⟩
    step with at_spec as ⟨x', ex'⟩
    obtain rfl : x' = l' := by rw [ex', hw]; rfl
    step with narrowed_spec x' f hf.2 d2.1 d2.2 (c2 ▸ (ends hf).2) as ⟨n2, e2⟩
    step as ⟨i, ei⟩
    step with set_spec as ⟨b, eb⟩
    step as ⟨j, ej⟩
    refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
    rw [eb]
    split
    · rw [show k + 1 = f.val by omega, ← e1, ← e2]; rfl
    · exact h3 k (by omega)
  · exact (spec_ok _).2 fun k hk => h3 k (by scalar_tac)
@[step] theorem dither_dist_spec (no part : Usize) {f : ℕ} (hk : no.val = f) (hf : 1 ≤ f ∧ f ≤ 63) (hp : part.val = 1 ∨ part.val = 2) :
    shared_dither no part ⦃ law => chainOf law = if part.val = 1 then (thin f).d1 else (thin f).d2 ⦄ := by
  have read : (do
      let a ← SHARED_DITHERS
      let a1 ← core.hint.black_box a
      let i ← no - 1#usize
      let i1 ← part - 1#usize
      let a2 ← Array.index_usize a1 i
      Array.index_usize a2 i1) ⦃ law => chainOf law = if part.val = 1 then (thin f).d1 else (thin f).d2 ⦄ := by
    step with laws_spec as ⟨a, ha⟩
    simp only [core.hint.black_box, bind_tc_ok]
    have p1 : 1 ≤ part.val ∧ part.val - 1 < 2 := by omega
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with at_spec as ⟨b, hb⟩
    step as ⟨law, hl⟩
    have := congrArg (·[j.val]?) (ha i.val (by omega))
    rw [← hb, show i.val + 1 = f by omega, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega), ← hl] at this
    rcases hp with h | h <;> rw [hj, h] at this <;> rw [h] <;> exact Option.some.inj this
  unfold shared_dither widths.MOST_F
  rw [massert, if_pos (by scalar_tac), bind_tc_ok, massert, if_pos (by scalar_tac), bind_tc_ok, massert,
    if_pos (by rcases hp with h | h <;> simp [UScalar.eq_equiv, h]), bind_tc_ok]
  split <;> exact read
end Refine.MoulinMajorityFull.Draw
