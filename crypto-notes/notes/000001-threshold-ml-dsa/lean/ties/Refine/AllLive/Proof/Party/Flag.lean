import Refine.AllLive.Proof.Padded
import Refine.AllLive.Proof.Piece
import Refine.AllLive.Proof.Accept
import Refine.AllLive.Proof.Party.Keys
import AllLive.Proof.Facts.Short
/-! # Signer::flag: steering, pads, coins and the local test -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open AllLive (Code Filter whole wt)
open Rime (gaussianSample)

/-! ## The local test -/
theorem le_number {n : ℕ} (x : B n) : Rime.le x = Rust.number (bs x) := by
  induction n with
  | zero => simp [Rime.le, Rust.number]
  | succ n ih =>
    rw [bs, List.ofFn_succ, number_cons, ← bs, ← ih, Rime.le, Fin.sum_univ_succ, Rime.le, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
theorem room_pos {b V W S : ℤ} (hb : 1 ≤ b) (hW : 0 < W) (h : S ≤ 32 * b ^ 2 * (V - W)) : S < b ^ 2 * (32 * V) := by
  have : 0 < b ^ 2 * W := by positivity
  linarith
variable {φ : Fns} {O : Oracles} {r : Row}
/-- The code's test is Accept of the model, for a piece that passes, a nonce in the sampler's range and a challenge that
passes the filter. -/
theorem test_spec [all_live.Ext] (hr : r ∈ rows) {x : party.Signer} {a : Signer r} (hx : IsSigner φ O x a) (y : piece.Pair) {n : Pair}
    (hy : IsPair y n) (hn : (∀ j, |n.1 j| ≤ 2 ^ 21) ∧ ∀ j, |n.2 j| ≤ 2 ^ 21) (c : Poly) {o : Out} (hc : Red c)
    (ec : chal c = sampleInBall o) (hf : Filter (sampleInBall o)) (pad : I64) (g : Fin 3 → ℤ)
    (hp : pad.val = g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2) (coin : Slice U8) {u : B 8} (hu : bytes coin.val = bs u) :
    party.Signer.test x y c pad coin ⦃ b => b.val = (r.accept a.x n (sampleInBall o) g u).toNat ⦄ := by
  have ⟨s1, s2⟩ := size_of_passes hr hx.passes
  have n1 : Refine.Mldsa.norm1 (Refine.Mldsa.centre1 (Refine.Mldsa.rq c)) ≤ 1 := (Refine.Mldsa.norm1_le _ _).2 fun j => by
    have := congrFun ((chal_get c hc).trans ec) j
    rw [Vector.get_eq_getElem] at this
    have k := abs_le.1 (Regularity.abs_sampleInBall_le o j)
    rw [Fin.getElem_fin, this]; omega
  have w49 : ∑ k, (sampleInBall o k).natAbs ≤ 49 := by
    have k := Regularity.sum_abs_sampleInBall o
    simp only [← Int.natCast_natAbs, ← Nat.cast_sum] at k
    exact_mod_cast k
  generalize hv : AllLive.shift (sampleInBall o) a.x = v
  have small {m : ℕ} (z : Vec m ℤ) (hz : size z ≤ 7) (j) : |scale (sampleInBall o) z j| ≤ 392 := by
    have := (size_scale (sampleInBall o) z).trans (Nat.mul_le_mul w49 hz)
    exact (abs_le_size _ j).trans (by exact_mod_cast this.trans (by norm_num))
  have hv' : (∀ j, |v.1 j| ≤ 392) ∧ ∀ j, |v.2 j| ≤ 392 := hv ▸ ⟨small _ s1, small _ s2⟩
  have p1 := wt_small hn hv'
  have p2 := wt_le hv' hv'
  have room := AllLive.Proof.shortShift r a.x o hx.passes hf
  rw [hv] at room
  have hl : coin.val.length = 8 := by rw [← bytes_length, hu, List.length_ofFn]
  unfold party.Signer.test
  refine spec_bind (shift_spec c hc n1 x.piece a.x hx.piece (by omega) (by omega)) fun s hs => ?_
  rw [ec, hv] at hs
  refine spec_bind (weighed_spec y s hy hs (p1.trans_lt (by norm_num))) fun i ei =>
    spec_bind (weighed_spec s s hs hs (p2.trans_lt (by norm_num))) fun i1 e1 => ?_
  have b1 : (1 : ℤ) ≤ r.bnd := by exact_mod_cast (tame hr).bnd.1
  refine spec_bind (entry_spec x.g.row r hx.row hr i i1 pad (e1 ▸ wt_self_nonneg v) ?_ (ei ▸ p1)) fun e ⟨ee, e63⟩ => ?_
  · rw [e1]; exact room_pos b1 (by unfold AllLive.V₀; norm_num) room
  refine spec_bind (cut_spec _ coin _ (by simp [hl])) fun w ⟨w1, _⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (accept_spec e _ e63) fun b eb => spec_mono (ct.open_spec _ b) fun b' e' => ?_
  have ew : bytes w.val = bs u := by
    rw [w1, ← hu]; exact congrArg _ (List.take_of_length_le hl.le)
  have ec' : (core.num.U64.from_le_bytes w).val = Rime.le u := by rw [u64_from_le, ew, le_number]
  rw [e', eb, ec', ee, ei, e1, hp, ← reached_eq]
  unfold Row.accept
  rw [hv]
  split_ifs with k
  · rw [decide_eq_true k]; rfl
  · rw [decide_eq_false k]; rfl

/-! ## The hashes of the picks -/
theorem splice_head {T : Type} (A h : List T) (z one : T) (m : ℕ) :
    ((A ++ List.replicate (49 + m) z).set A.length one).take (A.length + 1) ++ h ++
      ((A ++ List.replicate (49 + m) z).set A.length one).drop (A.length + 1 + 48) = A ++ (one :: h) ++ List.replicate m z := by
  rw [show 49 + m = 48 + m + 1 by omega, List.replicate_succ, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
    List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, add_assoc,
    List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, show 1 + 48 = 48 + 1 from rfl, List.drop_succ_cons,
    List.drop_replicate, Nat.add_sub_cancel_left]
  simp
theorem hashes_spec [all_live.Ext] (picks : Slice (Option steer.Pick)) {K : ℕ} (hK : K ≤ 805) (hl : picks.val.length = K)
    {cts : Fin K → Option Bytes} (h : ∀ k : Fin K, (picks.val[k.val]!).map (fun p => bytes p.hash.val) = cts k) :
    party.hashes picks ⦃ v => bytes v.val = hashesBytes cts ⦄ := by
  have eH : params.HASH = 48#usize := by unfold params.HASH; rfl
  generalize hF : (fun k : ℕ => (picks.val[k]!).elim (List.replicate 49 0#u8) fun p => 1#u8 :: p.hash.val) = F
  have lF (n : ℕ) : ((List.range n).flatMap F).length = 49 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, ← hF]
      dsimp only; cases picks.val[n]! <;> simp <;> omega
  unfold party.hashes party.hashes_loop
  rw [eH]
  step as ⟨i, ei⟩
  step as ⟨i2, e2⟩
  step as ⟨out, eo, _⟩
  have e2' : i2.val = 49 * K := by rw [e2, ei]; simp [hl]
  refine index_loop _ (fun n (y : alloc.vec.Vec U8) => y.val = (List.range n).flatMap F ++ List.replicate (49 * (K - n)) 0#u8)
    _ _ _ out (by simp) (by simp [eo, e2']) ?_ ?_
  · intro k it it' y hk e I
    have hk' : k.val < K := by simpa [hl] using hk
    have two : 49 * (K - k.val) = 49 + 49 * (K - (k.val + 1)) := by omega
    unfold party.hashes_loop.body
    simp only [e, bind_tc_ok, eH, lift]
    refine spec_bind (slice_index picks k (by omega)) fun o ho => ?_
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hF]
    dsimp only
    rw [hF, ← ho]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, by rw [I, two, List.replicate_add, List.append_assoc]; rfl⟩
    | some p =>
      have ly : y.val.length = 49 * K := by rw [I, List.length_append, lF, List.length_replicate]; omega
      dsimp only
      step as ⟨j, ej⟩
      step as ⟨a, ea⟩
      rw [show j.val = 49 from ej] at ea
      refine spec_bind (Steer.vec_put' y a (by omega)) ?_
      rintro ⟨_, back⟩ ⟨-, hb⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      refine spec_bind (vec_range_mut (back 1#u8) i1 i3 (by omega) (by rw [hb, List.length_set]; omega)) ?_
      rintro ⟨s, back1⟩ ⟨b1, b2⟩
      have ls : s.val.length = 48 := by rw [b1, hb, List.length_take, List.length_drop, List.length_set]; omega
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s _ (by simp [ls])) fun s2 es => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have ea' : a.val = ((List.range k.val).flatMap F).length := by rw [lF]; omega
      rw [b2 s2 (by rw [es]; simp; omega), hb, es, to_slice_val, e3, e2, e1, ea', I, two]
      exact splice_head _ _ _ _ _
  · intro it it' y e I
    unfold party.hashes_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : (Slice.len picks).val = K := by simp [hl]
    rw [I, this, Nat.sub_self, mul_zero, List.replicate_zero, List.append_nil, hashesBytes, bytes, List.map_flatMap,
      ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    rw [← h k, ← hF]
    dsimp only; cases picks.val[k.val]! <;> simp [bytes] <;> rfl

/-! ## The pads of the scores -/
theorem value_spec [all_live.Ext] (v : Slice SignedPoly) (p : Usize) (h : p.val < 256 * v.val.length) :
    party.value v p ⦃ x => x.val = int v.val p.val ⦄ := by
  unfold party.value
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  refine spec_bind (slice_index v i (by omega)) fun a ha => spec_mono (Refine.Mldsa.read_spec a j (by simp; omega)) fun x hx => ?_
  rw [hx, ha, ei, ej, int]
variable [X : all_live.Ext] (hX : Computes φ O) (hr : r ∈ rows)
include hX hr
theorem pads_spec (x : party.Signer) (hrow : IsRow x.g.row r) (hs : Refine.Gauss.IsShape x.g.pad (2 ^ 31, 1) (1, 1) 5 6)
    (token label : Array U8 64#usize) : party.Signer.pads x token label ⦃ out good =>
      let G := fun n : Fin r.padDraws => gaussianSample (2 ^ 31, 1) (1, 1)
        (run (κ := φ) O (H (.scorePad (dig token) (dig label) n) : Code r φ.kem _))
      out.val.length = 5 * r.padDraws ∧ (good = true ↔ ∀ n, (G n).isSome) ∧
        ∀ n y, G n = some y → ∀ p : Fin (5 * 256), int out.val (1280 * n.val + p.val) = y.1 p ⦄ := by
  have ⟨_, hK⟩ := (tame hr).K
  have eK := hrow.attempts
  have hD : r.padDraws ≤ 2 := by unfold Row.padDraws; omega
  generalize hG : (fun n : Fin r.padDraws => gaussianSample (2 ^ 31, 1) (1, 1)
    (run (κ := φ) O (H (.scorePad (dig token) (dig label) n) : Code r φ.kem _))) = G
  unfold party.Signer.pads
  rw [L_val, K_val]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨d, ed⟩
  have ed' : d.val = r.padDraws := by rw [ed, ei, e1, eK, Row.padDraws]; omega
  step as ⟨i2, e2⟩
  refine spec_bind (Steer.rows_spec _ (fun _ => rfl) _ _) fun v lv => spec_bind (wiped_new_spec _ _) fun out eo =>
    spec_bind (Steer.rows_spec _ (fun _ => rfl) _ _) fun v1 l1 => spec_bind (wiped_new_spec _ _) fun spare es => ?_
  unfold party.Signer.pads_loop
  refine index_loop _ (fun t (s : alloc.vec.Vec SignedPoly × alloc.vec.Vec SignedPoly × Bool) => s.1.val.length = 5 * r.padDraws ∧
    s.2.1.val.length = 6 ∧ (s.2.2 = true ↔ ∀ n : Fin r.padDraws, n.val < t → (G n).isSome) ∧
    ∀ n : Fin r.padDraws, n.val < t → ∀ y, G n = some y → ∀ p : Fin (5 * 256), int s.1.val (1280 * n.val + p.val) = y.1 p)
    _ _ _ (out, spare, true) (by simp) ⟨by rw [eo, lv]; omega, by rw [es, l1]; rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro n it it' ⟨o, sp, good⟩ hn e ⟨I1, I2, I3, I4⟩
    dsimp only at I1 I2 I3 I4
    unfold party.Signer.pads_loop.body
    simp only [e, bind_tc_ok, lift, L_val, alloc.vec.Vec.deref_mut]
    refine spec_bind (Refine.Gauss.blocks_spec hs) fun c ec => spec_bind (hX.pad token label _ c (by omega)) fun bl hb => ?_
    have c1 : (UScalar.cast .U16 n).val = n.val := by scalar_tac
    rw [c1, show c.val = 320 from ec, ← dig_bytes token, ← dig_bytes label] at hb
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    refine spec_bind (vec_range_mut o j2 j4 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨b1, b2⟩
    have ls : s.val.length = 5 := by rw [b1, List.length_take, List.length_drop]; omega
    refine spec_bind (sample_stream hs bl.deref _ (by rw [deref_val]; exact hb) s sp.slice ls I2) ?_
    rintro ⟨b, one, two⟩ ⟨z1, z2, z3, -⟩
    have hn' : n.val < r.padDraws := by omega
    have eG : G ⟨n.val, hn'⟩ = if b then some (Refine.Gauss.flat 5 one.val, Refine.Gauss.flat 6 two.val) else none := by
      rw [← hG]; exact z3
    have get (l : ℕ) : (back one).val[l]! = if j2.val ≤ l ∧ l < j4.val then one.val[l - j2.val]! else o.val[l]! := by
      rw [b2 one (by omega)]; exact splice_get _ _ (by omega) (by omega) l
    refine (spec_ok _).2 ⟨_, rfl, ?_, z2, ?_, fun m hm y hy p => ?_⟩
    · show (back one).val.length = _
      rw [b2 one (by omega)]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · show (good && b) = true ↔ _
      rw [Bool.and_eq_true, I3]
      refine ⟨fun ⟨u, w⟩ m hm => ?_, fun u => ⟨fun m hm => u m (by omega), ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
        · exact u m a
        · rw [show m = ⟨n.val, hn'⟩ from Fin.ext a, eG, if_pos w]; rfl
      · have := u ⟨n.val, hn'⟩ (Nat.lt_succ_self _)
        rw [eG] at this
        cases b
        · cases this
        · rfl
    · have hp := p.isLt
      show int (back one).val _ = _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
      · rw [← I4 m a y hy p, int, int, get, if_neg (by omega)]
      · rw [show m = ⟨n.val, hn'⟩ from Fin.ext a, eG] at hy
        obtain rfl : (Refine.Gauss.flat 5 one.val, Refine.Gauss.flat 6 two.val) = y := by
          cases b
          · cases hy
          · exact Option.some.inj hy
        rw [int, get, if_pos (by omega), show (1280 * m.val + p.val) / 256 - j2.val = p.val / 256 by omega,
          show (1280 * m.val + p.val) % 256 = p.val % 256 by omega]
        rfl
  · rintro it it' ⟨o, sp, good⟩ e ⟨I1, -, I3, I4⟩
    unfold party.Signer.pads_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, I3.trans (forall_congr' fun n => by simp [ed']), fun n => I4 n (by rw [ed']; exact n.isLt)⟩

/-! ## The two loops -/
theorem picks_spec (mu : Array U8 64#usize) (t : steer.Table) (hidden : U64) (w : alloc.vec.Vec Poly) (n : Usize) {A : Mat} {key : Vec 6 Fq}
    (ht : Steer.IsTable t A key) (hh : hidden.val = r.hid) (hn : n.val = r.K) (hw : AllRed w.val (6 * r.K)) :
    party.Signer.flag_body_loop0 ⟨0#usize, n⟩ mu t hidden w (alloc.vec.Vec.new _) ⦃ v => v.val.length = r.K ∧ ∀ k < r.K,
      Option.Rel IsPick v.val[k]! (steerAt O.fips r A key (bytes mu.val) (fqs 6 (w.val.drop (6 * k)))) ⦄ := by
  have ⟨_, hK⟩ := (tame hr).K
  have := (tame hr).hid
  have := hw.1
  unfold party.Signer.flag_body_loop0
  refine index_loop _ (fun m (v : alloc.vec.Vec (Option steer.Pick)) => v.val.length = m ∧ ∀ k < m,
    Option.Rel IsPick v.val[k]! (steerAt O.fips r A key (bytes mu.val) (fqs 6 (w.val.drop (6 * k))))) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' v hk e ⟨I1, I2⟩
    unfold party.Signer.flag_body_loop0.body
    simp only [e, bind_tc_ok, K_val]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (vec_range w i1 i3 (by omega) (by omega)) fun s hs => ?_
    rw [show i3.val - i1.val = 6 by omega, e1] at hs
    have ls : s.val.length = 6 := by rw [hs, List.length_take, List.length_drop]; omega
    have ef : fqs 6 s.val = fqs 6 (w.val.drop (6 * k.val)) := funext fun p => by
      have := p.isLt
      rw [fqs, fqs, word, word, hs, range_get _ _ _ _ (by omega), drop_get]
    refine spec_bind (steer_spec hX t hidden mu s ht hh (by omega) ls ⟨ls.ge, fun l hl => ?_⟩) fun o ho => ?_
    · rw [hs, range_get _ _ _ _ hl]; exact hw.2 _ (by omega)
    have := usize_big
    refine spec_bind (alloc.vec.Vec.push_spec v o (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, by simp [hv, I1], fun j hj => ?_⟩
    rw [hv, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | a
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact I2 j a
    · rw [a, ← I1, List.getElem?_concat_length, I1, ← ef]; exact ho
  · rintro it it' v e I
    unfold party.Signer.flag_body_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I⟩
omit hX in
theorem bits_spec {x : party.Signer} {a : Signer r} (hx : IsSigner φ O x a) (nonces : alloc.vec.Vec piece.Pair) {y : Fin r.K → Pair}
    (hy : Nonces nonces.val y) (picks : alloc.vec.Vec (Option steer.Pick)) {P : Fin r.K → Option Picked} (lp : picks.val.length = r.K)
    (hp : ∀ k : Fin r.K, Option.Rel IsPick picks.val[k.val]! (P k)) (hP : ∀ k, ∀ p ∈ P k, (∃ o, p.c = sampleInBall o) ∧ Filter p.c)
    (pads : alloc.vec.Vec SignedPoly) {g : Fin r.K → Fin 3 → ℤ} (lg : 3 * r.K ≤ 256 * pads.val.length)
    (hg : ∀ k e, int pads.val (3 * k.val + e.val) = g k e) (coins : alloc.vec.Vec U8) {u : Fin r.K → B 8}
    (hu : bytes coins.val = each u) (bits : alloc.vec.Vec U8) (hb : bits.val = List.replicate r.K 0#u8) :
    party.Signer.flag_body_loop1 ⟨0#usize, x.g.row.attempts⟩ x.g.row.kind x.g.row.t x.g.row.n x.g.row.weights x.g.row.dense
      x.g.row.variance x.g.row.bound x.g.row.bits x.g.row.hidden x.g.row.attempts x.g.row.cells x.g.row.table x.g.gid x.g.pk
      x.g.key x.g.digests x.g.steer x.g.nonce x.g.pad x.i x.piece x.keys nonces picks pads coins bits
      ⦃ v => IsBits v.val fun k => (P k).any fun p => r.accept a.x (y k) p.c (g k) (u k) ⦄ := by
  have ⟨_, hK⟩ := (tame hr).K
  have eK := hx.row.attempts
  have lc : coins.val.length = 8 * r.K := by rw [← bytes_length, hu, each_length]
  unfold party.Signer.flag_body_loop1
  refine index_loop _ (fun m (s : alloc.vec.Vec SignedPoly × alloc.vec.Vec U8 × alloc.vec.Vec U8) => s.1 = pads ∧ s.2.1 = coins ∧
    s.2.2.val.length = r.K ∧ ∀ k : Fin r.K, (s.2.2.val[k.val]!).val =
      if k.val < m then ((P k).any fun p => r.accept a.x (y k) p.c (g k) (u k)).toNat else 0) _ _ _ (pads, coins, bits) (by simp)
    ⟨rfl, rfl, by simp [hb], fun k => by rw [hb, replicate_get _ _ _ k.isLt]; rfl⟩ ?_ ?_
  · rintro k it it' ⟨pd, cn, v⟩ hk e ⟨J1, J2, I1, I2⟩
    dsimp only at J1 J2 I1 I2
    subst J1 J2
    have hk' : k.val < r.K := by omega
    unfold party.Signer.flag_body_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index picks k (by omega)) fun o ho => ?_
    have rel := hp ⟨k.val, hk'⟩
    rw [← ho] at rel
    generalize eP : P ⟨k.val, hk'⟩ = z at rel
    cases rel with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, I1, fun j => (I2 j).trans ?_⟩
      by_cases c : j.val = k.val
      · rw [show j = ⟨k.val, hk'⟩ from Fin.ext c, eP]; simp
      · exact if_congr (by omega) rfl rfl
    | @some p p' rel =>
      obtain ⟨⟨out, eo⟩, fil⟩ := hP _ p' eP
      obtain ⟨⟨n, hn, hn'⟩, small⟩ := hy.2 ⟨k.val, hk'⟩
      dsimp only
      step as ⟨j0, e0⟩
      refine spec_bind (value_spec _ j0 (by rw [deref_val]; omega)) fun a0 f0 => ?_
      step as ⟨j1, e1⟩
      step as ⟨j2, e2⟩
      refine spec_bind (value_spec _ j2 (by rw [deref_val]; omega)) fun a1 f1 => ?_
      step as ⟨j3, e3⟩
      step as ⟨j4, e4⟩
      refine spec_bind (value_spec _ j4 (by rw [deref_val]; omega)) fun a2 f2 => spec_bind (pad_spec a0 a1 a2) fun pad ep => ?_
      rw [deref_val, e0] at f0
      rw [deref_val, e2, e1] at f1
      rw [deref_val, e4, e3] at f2
      rw [f0.trans (hg ⟨k.val, hk'⟩ 0), f1.trans (hg ⟨k.val, hk'⟩ 1), f2.trans (hg ⟨k.val, hk'⟩ 2)] at ep
      have lt : k.val < nonces.val.length := by rw [hy.1]; exact hk'
      refine spec_bind (alloc.vec.Vec.index_usize_spec nonces k lt) fun n' en => ?_
      obtain rfl : n = n' := by rw [List.getElem?_eq_getElem lt] at hn; exact (Option.some.inj hn).symm.trans en.symm
      step as ⟨j5, e5⟩
      step as ⟨j6, e6⟩
      step as ⟨j7, e7⟩
      refine spec_bind (vec_range _ j5 j7 (by omega) (by omega)) fun s hs => ?_
      rw [show j7.val - j5.val = 8 by omega, e5] at hs
      refine spec_bind (test_spec hr hx n hn' small p.c rel.c.1 (rel.c.2.trans eo) (eo ▸ fil) pad _ ep s
        (hs ▸ each_range hu ⟨k.val, hk'⟩)) fun b eb => spec_bind (Steer.vec_put' v k (by omega)) ?_
      rintro ⟨_, back⟩ ⟨-, hback⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [hback, I1], fun j => ?_⟩
      show ((back b).val[j.val]!).val = _
      rw [hback, get_set _ _ _ _ (by omega)]
      split_ifs with c c' c'
      · rw [show j = ⟨k.val, hk'⟩ from Fin.ext c, eP, eb, Option.any_some, eo]
      · omega
      · rw [I2, if_pos (by omega)]
      · rw [I2, if_neg (by omega)]
  · rintro it it' ⟨_, _, v⟩ e ⟨-, -, I1, I2⟩
    unfold party.Signer.flag_body_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, fun k => (I2 k).trans (if_pos (by rw [eK]; exact k.isLt))⟩

/-! ## Flag -/
omit X hX hr in
theorem run_flag (a : Signer r) (m : Committed r) (e : Session r) (sds : r.Party → Seed)
    (h : firstFalseSeed φ O a.g.gid sds e.cms = none) {P : Fin r.K → Option Picked} {lb : Dig}
    (hP : P = fun k => steerAt O.fips r a.g.pk.A a.g.t e.mu
      (r.opened (e.sum k - ∑ j, run (κ := φ) O (H (.commitPad a.g.gid j (sds j) k) : Code r φ.kem _))))
    (hl : lb = run (κ := φ) O (H (.label e.ssid fun k => (P k).map (·.ct)) : Code r φ.kem Dig)) :
    run (κ := φ) O (flag a m e sds) = (whole fun n => gaussianSample (2 ^ 31, 1) (1, 1)
      (run (κ := φ) O (H (.scorePad m.tk lb n) : Code r φ.kem _))).map fun g =>
        ⟨lb, m.y, fun k => (P k).map fun p => ⟨p.ct, p.c⟩, fun k => (P k).any fun p => r.accept a.x (m.y k) p.c (r.padValues g k)
          (run (κ := φ) O (H (.coin m.tk lb) : Code r φ.kem _) k)⟩ := by
  have c : (fun j => value (oracle (κ := φ) O) (H (.commit a.g.gid j (sds j)) : Code r φ.kem Dig)) = e.cms :=
    funext fun j => by simpa using List.find?_eq_none.1 h j (List.mem_finRange j)
  have e2 : (fun k => Option.map (fun x : AllLive.Pick => x.ctilde) (value (oracle (κ := φ) (r := r) O) (Common.each r.K fun k =>
      r.steer AllLive.fips a.g.pk.A a.g.t e.mu (r.opened (e.sum k -
        ∑ j, value (oracle (κ := φ) O) (H (.commitPad a.g.gid j (sds j) k) : Code r φ.kem _)))) k)) = fun k => (P k).map (·.ct) := by
    funext k
    rw [value_each]
    dsimp only
    rw [value_steer, Option.map_map, hP]; rfl
  have e3 (k : Fin r.K) : steerAt (fun y => value (oracle (κ := φ) (r := r) O) (AllLive.fips y)) r a.g.pk.A a.g.t e.mu
      (r.opened (e.sum k - ∑ j, value (oracle (κ := φ) O) (H (.commitPad a.g.gid j (sds j) k) : Code r φ.kem _))) = P k := by
    rw [hP]; rfl
  subst hl
  simp only [flag, run, value_bind, value_each, value_map, value_pure, value_steer, c, if_true, Function.comp_def, Option.any_map, e3]
  rw [e2]
omit hr in
theorem flag_claim : ∀ r ∈ rows, ∀ x a v a' m e, (links φ O r).signer x a → (links φ O r).revealed v a' (m, e) →
    ∀ sds : Slice U8, party.Signer.flag x v sds ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    if sds.length ≠ 48 * r.N then Refuses res .malformed else
    match firstFalseSeed φ O a.g.gid (seedsOf r (bytes sds.val)) e.cms with
    | some _ => Refuses res .coordinator
    | none => match run (κ := φ) O (flag a m e (seedsOf r (bytes sds.val))) with
      | none => Refuses res .nobody
      | some f => Gives res fun y => (links φ O r).flagged y.1 a f ∧ bytes y.2.val = bitsBytes f.bits ⦄ := by
  intro r hr x a v a' m e (hx : IsSigner φ O x a) (hv : IsRevealed v a' (m, e)) sds
  obtain ⟨rec, hg, ea⟩ := hx.group
  have ⟨_, _, hN⟩ := (tame hr).sizes
  have ⟨_, hK⟩ := (tame hr).K
  have eK := hg.row.attempts
  have eN := hg.row.n
  unfold party.Signer.flag party.Signer.flag_body
  refine spec_bind (owns_spec hx hv.c.owner) fun res hres => ?_
  by_cases c0 : Foreign a' a
  · rw [if_pos (foreign_iff.2 c0)] at hres
    subst hres
    simp only [if_pos c0, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rw [if_neg (mt foreign_iff.1 c0)] at hres
  subst hres
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg c0]
  have own : Owns v.c.owner a := by
    have := hv.c.owner
    rw [Foreign, not_or, not_not, not_not] at c0
    exact ⟨c0.1 ▸ this.1, c0.2 ▸ this.2⟩
  step as ⟨n, en⟩
  step as ⟨n2, en2⟩
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_pos fun h => by scalar_tac]; exact ⟨_, rfl, rfl⟩
  rename_i c
  have ls : sds.val.length = 48 * r.N := by scalar_tac
  simp only [if_neg (not_not.2 (show sds.length = 48 * r.N from ls))]
  have hd : bytes sds.val = seedsBytes (seedsOf r (bytes sds.val)) := by
    have k := each_part (n := r.N) (m := 48) (bytes sds.val) 0 (by simp [ls])
    simp only [zero_add, List.drop_zero] at k
    exact (k.trans (List.take_of_length_le (by simp [ls]))).symm
  generalize seedsOf r (bytes sds.val) = sd at hd ⊢
  refine spec_bind (unopened_spec hX hr hg _ sds (cms := e.cms) (by rw [deref_val]; exact hv.digests) hd) fun f hf => ?_
  rw [hx.gid] at hf
  cases ef : firstFalseSeed φ O a.g.gid sd e.cms with
  | some j =>
    rw [ef] at hf
    have hf' : f.val = j.val + 1 := hf
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  | none =>
    rw [ef] at hf
    have hf' : f.val = 0 := hf
    rw [if_neg (by scalar_tac)]
    refine spec_bind (open_spec hX hr hg _ sds (x := e.sum) (by rw [deref_val]; exact hv.sum) hd 0#usize _ (by simp [eK])) fun w ⟨w1, w2, w3⟩ => ?_
    rw [eK] at w2 w3
    refine spec_bind (picks_spec hX hr v.mu x.g.steer x.g.row.hidden w _ hg.steer hg.row.hidden eK w2) fun picks ⟨p1, p2⟩ => ?_
    generalize hP : (fun k => steerAt O.fips r a.g.pk.A a.g.t e.mu
      (r.opened (e.sum k - ∑ j, run (κ := φ) O (H (.commitPad a.g.gid j (sd j) k) : Code r φ.kem _)))) = P
    have p3 (k : Fin r.K) : Option.Rel IsPick picks.val[k.val]! (P k) := by
      have := p2 k.val k.isLt
      rw [w3 k k.val k.isLt (by simp), hv.mu, hx.gid] at this
      rw [← hP, ea]; rw [ea] at this; exact this
    refine spec_bind (hashes_spec _ hK (by rw [deref_val, p1]) (cts := fun k => (P k).map (·.ct)) fun k => ?_) fun hs eh => ?_
    · have := p3 k
      rw [deref_val]
      generalize picks.val[k.val]! = o, P k = z at this
      cases this with
      | none => rfl
      | some h => exact congrArg some h.hash
    have lh : hs.val.length ≤ 2 ^ 30 := by
      have : hs.val.length ≤ (List.finRange r.K).length * 49 := by
        rw [← bytes_length, eh, hashesBytes, List.length_flatMap, ← smul_eq_mul, ← List.length_map]
        refine List.sum_le_card_nsmul _ _ fun l hl => ?_
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
        cases ek : P k with
        | none => simp
        | some p => have := (steerAt_some (hP ▸ ek :)).2.1; simp [this]
      rw [List.length_finRange] at this; omega
    refine spec_bind (hX.label v.session _ (by simpa using lh)) fun lb el => ?_
    rw [deref_val, eh, ← dig_bytes v.session, hv.session] at el
    have el' : dig lb = run (κ := φ) O (H (.label e.ssid fun k => (P k).map (·.ct)) : Code r φ.kem Dig) := fixed_first el
    rw [run_flag a m e sd ef hP.symm el']
    refine spec_bind (pads_spec hX hr x hg.row hg.pad v.c.token lb) ?_
    rintro ⟨pads, good⟩ ⟨g1, g2, g3⟩
    rw [hv.c.token] at g2 g3
    generalize hG : (fun n => gaussianSample (2 ^ 31, 1) (1, 1) (run (κ := φ) O (H (.scorePad m.tk (dig lb) n) : Code r φ.kem _))) = G
    replace g2 : good = true ↔ ∀ n, (G n).isSome := hG ▸ g2
    replace g3 : ∀ n y, G n = some y → ∀ p : Fin (5 * 256), int pads.val (1280 * n.val + p.val) = y.1 p := hG ▸ g3
    dsimp only at g1 ⊢
    refine spec_bind (ct.open_spec _ good) fun b eb => ?_
    subst eb
    split
    swap
    · rename_i c1
      rw [whole_none (mt g2.2 c1)]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rename_i c1
    rw [whole_some (g2.1 c1)]
    step as ⟨i3, e3⟩
    refine spec_bind (hX.coins v.c.token lb i3 (by omega)) fun coins ec => ?_
    rw [← dig_bytes v.c.token, ← dig_bytes lb, hv.c.token, e3, eK] at ec
    have ec' : bytes coins.val = each (run (κ := φ) O (H (.coin m.tk (dig lb)) : Code r φ.kem _)) := by
      have k := each_part (n := r.K) (m := 8) (bytes coins.val) 0 (by rw [ec, first, List.length_ofFn]; omega)
      rw [List.drop_zero, List.take_of_length_le (by rw [ec, first, List.length_ofFn])] at k
      refine k.symm.trans (congrArg each (funext fun j => ?_))
      have := j.isLt
      rw [ec, zero_add, part_first _ (by omega)]; rfl
    step as ⟨bits, b1, _⟩
    simp only [wipe.Wiped.new, bind_tc_ok]
    have hD : 3 * r.K ≤ 1280 * r.padDraws := by unfold Row.padDraws; omega
    refine spec_bind (bits_spec hr hx v.c.nonces hv.c.nonces picks p1 p3 (fun k p hp => ?_) pads
      (g := r.padValues fun n => (G n).getD 0) (by omega) (fun k j => ?_) coins ec' bits (by rw [b1, eK])) fun out ho => ?_
    · have := steerAt_some (hP ▸ hp :)
      exact ⟨⟨_, this.2.2.1⟩, this.2.2.2⟩
    · have := k.isLt; have := j.isLt
      obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (g2.1 c1 ⟨(3 * k.val + j.val) / 1280, by omega⟩)
      rw [Row.padValues, ey, Option.getD_some, ← g3 _ y ey]
      exact congrArg _ (Nat.div_add_mod _ _).symm
    refine spec_bind (put_bits_spec _) fun z hz => (spec_ok _).2 ⟨_, rfl, ⟨own, rfl, hv.c.nonces, ⟨p1, fun k => ?_⟩, ho, fun k hk => ?_⟩,
      hz _ _ (by rw [deref_val]; exact ho)⟩
    · refine ⟨picks.val[k.val]!, by
        rw [getElem!_pos picks.val k.val (by rw [p1]; exact k.isLt)]; exact List.getElem?_eq_getElem _, ?_⟩
      have := p3 k
      dsimp only
      generalize ek : P k = z at this
      generalize picks.val[k.val]! = o at this
      cases this with
      | none => exact .none
      | some h => exact .some ⟨h.c.1, h.c.2, (steerAt_short (hP ▸ ek :)).1⟩
    · dsimp only at hk ⊢
      cases ek : P k with
      | none => rw [ek] at hk; cases hk
      | some p => rfl
end AllLive.Tie
