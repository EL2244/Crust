import Refine.GraupelKeygen.Proof.DrawsChain
import Refine.Graupel.Proof.Residues
/-! # src/draws.rs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset Draw
open Refine.Graupel.Sampler (cast64)
attribute [local irreducible] chain upTo

theorem coins_lines {c C} (h : CoinsIs c C) : LinesAre moulin_mpc.coins.Coins.Insts.Graupel_keygenDrawsStreams c
    ((lines calls ·) <$> due (C.key .early)) := by
  intro step n l _ hs
  have : moulin_mpc.coins.Coins.impl.early c step n ⦃ r => Ends Yields r (due (C.key .early) >>= fun k => pure (lines calls k l n.val)) ⦄ := by
    simp only [moulin_mpc.coins.Coins.impl.early, plumb]
    refine h.guard h.2.1 (fun y e => ?_) (residual_err _)
    simp only [answers.prf_eq, bind_tc_ok]
    refine spec.ret ?_
    have : calls.prf (bytes (alloc.vec.Vec.deref c.early).val) (bytes moulin_mpc.labels.DRAW.val)
        (parts (Array.make 2#usize [step, (core.num.U16.to_le_bytes n).to_slice]).to_slice.val) = lines calls y l n.val := by
      simp [parts, e, hs, draw_label, u16_le, lines]
    rw [this]
    exact yields_opened _
  refine spec_mono this fun r hr => ?_
  cases e : C.key .early <;> rw [e] at hr <;> cases r <;> exact hr
theorem key_lines (k : late.ErrorKey) : LinesAre late.ErrorKey.Insts.Graupel_keygenDrawsStreams k
    (.ok (lines calls (bytes (alloc.vec.Vec.val k)))) := by
  intro step n l _ hs
  simp only [late.ErrorKey.Insts.Graupel_keygenDrawsStreams.stream, plumb, answers.prf_eq]
  refine spec.ret ?_
  have : calls.prf (bytes (alloc.vec.Vec.deref k).val) (bytes moulin_mpc.labels.DRAW.val)
      (parts (Array.make 2#usize [step, (core.num.U16.to_le_bytes n).to_slice]).to_slice.val) =
        lines calls (bytes (alloc.vec.Vec.val k)) l n.val := by
    simp [parts, hs, draw_label, u16_le, lines]
  rw [this]
  exact yields_opened _

namespace Draw
omit X in
theorem line_bytes (l : U8) : bytes (Array.make 2#usize [117#u8, l]).to_slice.val = Wire.ascii "u" ++ Wire.le 1 l.val := by
  rw [le_eq]
  simp [bytes, Rust.le, Wire.ascii, byte, Fin.ext_iff]
omit X in
theorem number_cast (n : Usize) (h : n.val < 2 ^ 16) : (UScalar.cast .U16 n).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
/-- The weights of one line of Table 3 of specs/graupel-keygen.md. -/
def Weighted (first : Usize) (named : Slice I128) (i : ℕ) (ns : List ℕ) : Prop :=
  first.val = i ∧ i ≤ 26 ∧ ints named.val = ns.map (↑) ∧ (weightsOf i ns).sum ≤ 2 ^ 100

section
variable {S : Type} {I : draws.Streams S} {s : S} {first : Usize} {named : Slice I128} {i : ℕ} {ns : List ℕ}
theorem add_draws_loop_spec (w : Weighted first named i ns) {t f} (ht : Yields t f) (out : alloc.vec.Vec I128) (n : Usize)
    (room : out.val.length + n.val < 2 ^ 31) : draws.add_draws_loop ⟨0#usize, n⟩ out first named t ⦃ v =>
      ints v.val = ints out.val ++ upTo n.val (chain i ns f) ⦄ := by
  obtain ⟨rfl, h26, hn, hw⟩ := w
  have := usize_big
  unfold draws.add_draws_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec I128 × moulin_core.hash.Stream) => Yields x.2 (past f ((first.val + ns.length) * k)) ∧
    ints x.1.val = ints out.val ++ upTo k (chain first.val ns f)) _ _ _ _ (by simp) ⟨by simpa [past_zero] using ht, by simp [upTo]⟩ ?_ ?_
  · rintro k it it' ⟨v, t⟩ hk en ⟨ht, hv⟩
    have lv : v.val.length = out.val.length + k.val := by simpa using congrArg List.length hv
    unfold draws.add_draws_loop.body
    simp only [en, bind_tc_ok]
    step with chain_spec ht first named ns h26 hn hw as ⟨g, t', hg, ht'⟩
    step as ⟨v', hv'⟩
    rw [past_past] at ht'
    refine ⟨_, rfl, ht', ?_⟩
    rw [chain_past] at hg
    dsimp only at hv ⊢
    rw [hv', upTo_succ, ← List.append_assoc, ← hv, ← hg]
    simp [ints]
  · rintro it it' ⟨v, t⟩ en ⟨_, hv⟩
    unfold draws.add_draws_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem add_draws_ok {f} (h : LinesAre I s (.ok f)) (w : Weighted first named i ns) (out : alloc.vec.Vec I128) (l : U8) (m n : Usize)
    (hm : m.val < 2 ^ 16) (room : out.val.length + n.val < 2 ^ 31) : draws.add_draws I (.Ok ()) out s l m n first named ⦃ r =>
      r.1 = .Ok () ∧ ints r.2.val = ints out.val ++ upTo n.val (chain i ns (f l.val m.val)) ⦄ := by
  simp only [draws.add_draws, draws.line, branch_ok, plumb]
  refine spec_bind (h _ _ l.val (by scalar_tac) (line_bytes l)) fun r hr => ?_
  match r, hr with
  | .Ok t, hr =>
    rw [number_cast m hm] at hr
    simp only [branch_ok, bind_tc_ok]
    exact spec_bind (add_draws_loop_spec w hr out n room) fun v hv => (spec_ok _).2 ⟨rfl, hv⟩
omit X in
theorem draws_err {a} (h : LinesAre I s (.error a)) (l : U8) (m n first : Usize) (named) :
    draws.draws I s l m n first named ⦃ r => r = .Err a ⦄ := by
  simp only [draws.draws, draws.add_draws, draws.line, branch_ok, plumb, Refine.Graupel.Residues.zz_new, Refine.Graupel.Residues.zz_mut,
    LawfulMonad.bind_assoc]
  refine spec_bind (h _ _ l.val (by scalar_tac) (line_bytes l)) fun r hr => ?_
  match r, hr with
  | .Err _, rfl => simp only [branch_err, residual_err, plumb]; exact (spec_ok _).2 rfl
theorem draws_ok {f} (h : LinesAre I s (.ok f)) (w : Weighted first named i ns) (l : U8) (m n : Usize) (hm : m.val < 2 ^ 16)
    (room : n.val < 2 ^ 31) : draws.draws I s l m n first named ⦃ r =>
      ∃ v, r = .Ok v ∧ ints v.val.val = upTo n.val (chain i ns (f l.val m.val)) ⦄ := by
  simp only [draws.draws, plumb, Refine.Graupel.Residues.zz_new, Refine.Graupel.Residues.zz_mut]
  refine spec_bind (add_draws_ok h w _ l m n hm (by simpa using room)) ?_
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  simp only [branch_ok, plumb]
  exact (spec_ok _).2 ⟨_, rfl, by simpa [ints] using hv⟩
theorem add_groups_ok {f} (h : LinesAre I s (.ok f)) (w : Weighted first named i ns) (out : alloc.vec.Vec I128) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ 54) (hout : ints out.val = upTo (512 * a.val) (projectionMask f))
    (hi : ∀ n, a.val ≤ n / 512 → n / 512 < b.val → projectionMask f n = chain i ns (f 3 (n / 512)) (n % 512)) :
    draws.add_groups I (.Ok ()) out s (Array.make 2#usize [a, b]) first named ⦃ r =>
      r.1 = .Ok () ∧ ints r.2.val = upTo (512 * b.val) (projectionMask f) ⦄ := by
  unfold draws.add_groups draws.add_groups_loop
  step as ⟨a', ha⟩
  step as ⟨b', hb'⟩
  obtain rfl : a' = a := by simpa using ha
  obtain rfl : b' = b := by simpa using hb'
  refine index_loop _ (fun k (x : core.result.Result Unit Abort × alloc.vec.Vec I128) => a'.val ≤ k ∧ x.1 = .Ok () ∧
    ints x.2.val = upTo (512 * k) (projectionMask f)) _ _ _ _ hab ⟨le_rfl, rfl, hout⟩ ?_ ?_
  · rintro k it it' ⟨_, v⟩ hk en ⟨ak, rfl, hv⟩
    have lv : v.val.length = 512 * k.val := by simpa using congrArg List.length hv
    have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
    unfold draws.add_groups_loop.body
    simp only [en, bind_tc_ok]
    refine spec_bind (add_draws_ok h w v 3#u8 k _ (by omega) (by omega)) ?_
    rintro ⟨_, v'⟩ ⟨rfl, hv'⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, rfl, ?_⟩
    dsimp only at hv hv' ⊢
    rw [hv', hv, p, Nat.mul_succ, upTo_add]
    refine congrArg _ (upTo_congr fun r hr => ?_)
    rw [hi _ (by omega) (by omega), show (512 * k.val + r) / 512 = k.val by omega, show (512 * k.val + r) % 512 = r by omega]
    rfl
  · rintro it it' ⟨_, v⟩ en ⟨_, e, hv⟩
    unfold draws.add_groups_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e, hv⟩
theorem projection_masks_ok {f} (h : LinesAre I s (.ok f)) : draws.projection_masks I s ⦃ r =>
    ∃ v, r = .Ok v ∧ ints v.val.val = upTo 28672 (projectionMask f) ⦄ := by
  have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
  have g : draws.places.LONG_GROUPS.val = 51 := by simp [draws.places.LONG_GROUPS]
  unfold draws.projection_masks draws.weights.PROJECTION_LONG draws.weights.PROJECTION_SEED draws.weights.TIE_LOW draws.weights.TIE_HIGH
  step as ⟨r, _, _⟩
  simp only [plumb, Refine.Graupel.Residues.zz_new, Refine.Graupel.Residues.zz_mut]
  refine spec_bind (add_groups_ok h (i := 3) (ns := [60, 6]) ⟨rfl, by omega, by decide, by decide +kernel⟩ _ _ _ (by simp) (by omega)
    (by simp [ints, upTo]) fun n _ hn => by unfold projectionMask; exact if_pos (by omega)) ?_
  rintro ⟨_, v1⟩ ⟨rfl, h1⟩
  simp only [plumb]
  step as ⟨G, hG⟩
  refine spec_bind (add_groups_ok h (i := 5) (ns := [4218]) ⟨rfl, by omega, by decide, by decide +kernel⟩ _ _ _ (by omega) (by omega)
    h1 fun n h0 hn => by unfold projectionMask; dsimp only; rw [if_neg (by omega), if_pos (by omega)]) ?_
  rintro ⟨_, v2⟩ ⟨rfl, h2⟩
  have l2 : v2.val.length = 512 * 54 := by simpa [hG] using congrArg List.length h2
  simp only [plumb]
  refine spec_bind (add_draws_ok h (i := 6) (ns := [6962]) ⟨rfl, by omega, by decide, by decide +kernel⟩ v2 4#u8 0#usize _ (by simp)
    (by omega)) ?_
  rintro ⟨_, v3⟩ ⟨rfl, h3⟩
  have l3 : v3.val.length = 512 * 55 := by simpa [l2, p] using congrArg List.length h3
  simp only [plumb]
  refine spec_bind (add_draws_ok h (i := 5) (ns := [6747]) ⟨rfl, by omega, by decide, by decide +kernel⟩ v3 4#u8 1#usize _ (by simp)
    (by omega)) ?_
  rintro ⟨_, v4⟩ ⟨rfl, h4⟩
  simp only [branch_ok, plumb]
  refine (spec_ok _).2 ⟨_, rfl, ?_⟩
  dsimp only at h2 h3 h4 ⊢
  rw [h4, h3, h2, hG, p, show 28672 = 512 * 54 + 512 + 512 by norm_num, upTo_add, upTo_add]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (upTo_congr fun r hr => ?_)) (upTo_congr fun r hr => ?_)
  · unfold projectionMask
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (512 * 54 + r) % 512 = r by omega]
    rfl
  · unfold projectionMask
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (512 * 54 + 512 + r) % 512 = r by omega]
    rfl
omit X in
theorem firstDigit_next (c) : firstDigit (c + 1) = firstDigit c + (target c).digits := sum_range_succ ..
omit X in
theorem firstDigit_most {c} (hc : c ≤ 248) : firstDigit c ≤ 4364 :=
  firstDigit_end.2 ▸ sum_le_sum_of_subset (range_subset_range.2 hc)
theorem masks_loop_ok {f} (h : LinesAre I s (.ok f)) (a : Array I128 1#usize) (w : Weighted first a.to_slice 12 [5018819977])
    (d : Slice Usize) (hd : nats d.val = upTo 248 fun c => (target c).digits) (z) (hz : z.val.val = []) :
    draws.masks_loop I ⟨0#usize, d.len⟩ s d first a z (.Ok ()) ⦃ r => r.2 = .Ok () ∧
      ints r.1.val.val = upTo 4364 fun d => drawnDigit f (ofDigit d).1 (ofDigit d).2 ⦄ := by
  have ld : d.val.length = 248 := by simpa using congrArg List.length hd
  have ll : d.len.val = 248 := by simpa using ld
  unfold draws.masks_loop
  refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec I128) × core.result.Result Unit Abort) => x.2 = .Ok () ∧
    ints x.1.val.val = upTo (firstDigit k) fun d => drawnDigit f (ofDigit d).1 (ofDigit d).2) _ _ _ _ (by simp)
    ⟨rfl, by simp [hz, ints, upTo, firstDigit]⟩ ?_ ?_
  · rintro k it it' ⟨v, _⟩ hk en ⟨rfl, hv⟩
    have lv : v.val.val.length = firstDigit k.val := by simpa using congrArg List.length hv
    have := firstDigit_most (c := k.val) (by omega)
    have := (target_fine k.val (by omega)).2.2.1
    unfold draws.masks_loop.body
    simp only [en, plumb, Refine.Graupel.Residues.zz_mut]
    step as ⟨n, hn⟩
    have en' : n.val = (target k.val).digits := by
      have := congrArg (·[k.val]?) hd
      simpa [nats, upTo, ld, hn, show k.val < 248 by omega] using this
    refine spec_bind (add_draws_ok h w _ 6#u8 k n (by omega) (by omega)) ?_
    rintro ⟨_, v'⟩ ⟨rfl, hv'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    dsimp only at hv hv' ⊢
    rw [hv', hv, firstDigit_next, upTo_add, en']
    refine congrArg _ (upTo_congr fun j hj => ?_)
    rw [ofDigit_first (by omega) hj]
    rfl
  · rintro it it' ⟨v, _⟩ en ⟨e, hv⟩
    unfold draws.masks_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e, by rw [hv, ll, firstDigit_end.2]⟩
end

omit X in
theorem gamma_noise_spec : draws.weights.GAMMA_NOISE ⦃ x => Weighted x.1 x.2.to_slice 19 [650 * 2 ^ 43] ⦄ := by
  unfold draws.weights.GAMMA_NOISE
  step as ⟨x, hx⟩
  exact ⟨rfl, by omega, by simp [ints, hx, I128.size, I128.numBits]; decide, by decide +kernel⟩
end Draw
theorem masks_spec {S : Type} (I : draws.Streams S) (s : S) (x) (h : LinesAre I s x) (d : Slice Usize)
    (hd : nats d.val = upTo 248 fun c => (target c).digits) : draws.masks I s d ⦃ r => Ends MasksAre r x ⦄ := by
  have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
  have g : draws.places.GAMMA.val = 128 := by simp [draws.places.GAMMA]
  unfold draws.masks draws.weights.MASK draws.weights.M2 draws.weights.M3
  refine spec_bind gamma_noise_spec ?_
  rintro ⟨i2, a1⟩ noise
  simp only [plumb]
  step as ⟨n, hn⟩
  cases x with
  | error a =>
    refine spec_bind (draws_err h ..) ?_
    rintro _ rfl
    simp only [branch_err, residual_err, plumb]
    exact (spec_ok _).2 rfl
  | ok f =>
    have mask : Weighted 12#usize (Array.make 1#usize [5018819977#i128]).to_slice 12 [5018819977] :=
      ⟨rfl, by omega, by decide, by decide +kernel⟩
    refine spec_bind (draws_ok h mask _ _ _ (by simp) (by omega)) ?_
    rintro _ ⟨v1, rfl, h1⟩
    simp only [branch_ok, plumb]
    refine spec_bind (draws_ok h noise _ _ _ (by simp) (by omega)) ?_
    rintro _ ⟨v2, rfl, h2⟩
    simp only [branch_ok, plumb]
    refine spec_bind (projection_masks_ok h) ?_
    rintro _ ⟨v3, rfl, h3⟩
    simp only [branch_ok, plumb]
    refine spec_bind (draws_ok h (i := 9) (ns := [5764803]) ⟨rfl, by omega, by decide, by decide +kernel⟩ _ _ _ (by simp) (by omega)) ?_
    rintro _ ⟨v4, rfl, h4⟩
    simp only [branch_ok, plumb]
    refine spec_bind (draws_ok h (i := 10) (ns := [49407927]) ⟨rfl, by omega, by decide, by decide +kernel⟩ _ _ _ (by simp) (by omega)) ?_
    rintro _ ⟨v5, rfl, h5⟩
    simp only [branch_ok, plumb, Refine.Graupel.Residues.zz_new]
    refine spec_bind (masks_loop_ok h _ mask d hd _ rfl) ?_
    rintro ⟨v6, _⟩ ⟨rfl, h6⟩
    simp only [branch_ok, plumb]
    rw [hn] at h1
    rw [g] at h2
    rw [p] at h4 h5
    exact (spec_ok _).2 ⟨h1, h2, h3, h4, h5, h6⟩

namespace Draw
theorem seed_errors_spec {t f} (ht : Yields t f) (n : Usize) (room : n.val < 2 ^ 31) {first named} (w : Weighted first named 2 [22, 8]) :
    draws.seed_errors t n first named ⦃ v => ints v.val.val = upTo n.val (chain 2 [22, 8] f) ⦄ := by
  obtain ⟨e, h26, hn, hw⟩ := w
  have := usize_big
  unfold draws.seed_errors draws.seed_errors_loop
  simp only [plumb, Refine.Graupel.Residues.zz_new]
  refine index_loop _ (fun k (x : moulin_core.hash.Stream × zeroize.Zeroizing (alloc.vec.Vec I64)) => Yields x.1 (past f ((2 + [22, 8].length) * k)) ∧
    ints x.2.val.val = upTo k (chain 2 [22, 8] f)) _ _ _ _ (by simp) ⟨by simpa [past_zero] using ht, by simp [upTo, ints]⟩ ?_ ?_
  · rintro k it it' ⟨t, v⟩ hk en ⟨ht, hv⟩
    have lv : v.val.val.length = k.val := by simpa using congrArg List.length hv
    unfold draws.seed_errors_loop.body
    simp only [en, plumb, Refine.Graupel.Residues.zz_mut]
    step with chain_spec ht first named _ (by omega) hn (e ▸ hw) as ⟨g, t', hg, ht'⟩
    step as ⟨v', hv'⟩
    rw [past_past, e] at ht'
    refine ⟨_, rfl, ht', ?_⟩
    rw [e, chain_past 2 [22, 8]] at hg
    have small := abs_lt.1 (chain_lt (i := 2) (named := [22, 8]) (B := 2 ^ 13) (by decide +kernel) f k.val)
    dsimp only at hv ⊢
    rw [hv', upTo_succ, ← hv, ← hg, ← cast64 g (by omega) (by omega)]
    simp [ints]
  · rintro it it' ⟨t, v⟩ en ⟨_, hv⟩
    unfold draws.seed_errors_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem table_errors_spec {t f} (ht : Yields t f) (n : Usize) (room : n.val < 2 ^ 31) :
    draws.table_errors t n ⦃ v => ints v.val.val = upTo n.val (rowDraw f) ⦄ := by
  have := usize_big
  unfold draws.table_errors draws.table_errors_loop
  simp only [plumb, Refine.Graupel.Residues.zz_new]
  refine index_loop _ (fun k (x : moulin_core.hash.Stream × zeroize.Zeroizing (alloc.vec.Vec I64)) => Yields x.1 (past f k) ∧
    ints x.2.val.val = upTo k (rowDraw f)) _ _ _ _ (by simp) ⟨by simpa [past_zero] using ht, by simp [upTo, ints]⟩ ?_ ?_
  · rintro k it it' ⟨t, v⟩ hk en ⟨ht, hv⟩
    have lv : v.val.val.length = k.val := by simpa using congrArg List.length hv
    unfold draws.table_errors_loop.body
    simp only [en, plumb, Refine.Graupel.Residues.zz_mut]
    step with row_error_spec ht as ⟨g, t', hg, ht'⟩
    step as ⟨v', hv'⟩
    rw [past_past] at ht'
    refine ⟨_, rfl, ht', ?_⟩
    rw [rowDraw_past] at hg
    dsimp only at hv ⊢
    rw [hv', upTo_succ, ← hv, ← hg]
    simp [ints]
  · rintro it it' ⟨t, v⟩ en ⟨_, hv⟩
    unfold draws.table_errors_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
end Draw
theorem row_errors_spec {S : Type} (I : draws.Streams S) (s : S) (f) (h : LinesAre I s (.ok f)) (r n : Usize) (b : Bool) (hr : r.val < 72)
    (hn : n.val = (shape r.val).count) (hb : b ↔ (shape r.val).kind = .Seed) :
    draws.row_errors I s r n b ⦃ o => ∃ v, o = .Ok v ∧ ints v.val.val = upTo n.val (rowError f r.val) ⦄ := by
  have room : n.val < 2 ^ 31 := by rw [hn, (seed_rows _ hr).2.2]; split <;> norm_num
  unfold draws.row_errors draws.weights.SEED_ERROR rowError
  split
  · rename_i hb'
    simp only [draws.line, plumb, if_pos (hb.1 hb')]
    refine spec_bind (h _ _ 8 (by norm_num) (line_bytes 8#u8)) fun o ho => ?_
    match o, ho with
    | .Ok t, ho =>
      rw [number_cast r (by omega)] at ho
      simp only [branch_ok, plumb]
      exact spec_bind (seed_errors_spec ho n room ⟨rfl, by omega, by decide, by decide +kernel⟩) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · rename_i hb'
    simp only [draws.line, plumb, if_neg fun e => hb' (hb.2 e)]
    refine spec_bind (h _ _ 7 (by norm_num) (line_bytes 7#u8)) fun o ho => ?_
    match o, ho with
    | .Ok t, ho =>
      rw [number_cast r (by omega)] at ho
      simp only [branch_ok, plumb]
      exact spec_bind (table_errors_spec ho n room) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
/-! ## Sizes -/
omit X in theorem mask_sizes (f : Lines) (k c : ℕ) : |secretMask f k| < 2 ^ 40 ∧ |gammaNoise f k| < 2 ^ 60 ∧ |projectionMask f k| < 2 ^ 30 ∧
    |secondMask f k| < 2 ^ 40 ∧ |thirdMask f k| < 2 ^ 40 ∧ |drawnDigit f c k| < 2 ^ 40 ∧ |digitMask f c k| ≤ 2 ^ 40 ∧
    |gammaShare f k| < 2 ^ 48 ∧ |own f k| < 2 ^ 48 ∧ |rowError f c k| < 2 ^ 13 ∧ |error f k| < 2 ^ 13 := mask_sizes' f k c
omit X in theorem error_at (f : Lines) {r k} (hr : r < 72) (hk : k < (shape r).count) : error f (offset r + k) = rowError f r k :=
  error_at' f hr hk
end Refine.GraupelKeygen
