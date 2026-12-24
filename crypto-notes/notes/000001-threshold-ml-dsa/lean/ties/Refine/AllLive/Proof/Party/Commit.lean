import Refine.AllLive.Proof.Padded
import Refine.AllLive.Proof.Piece
import Refine.AllLive.Proof.Party.Keys
/-! # Signer::commit -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open AllLive (Code whole)
open Rime (gaussianSample)

theorem vec_upto_mut {T : Type} (v : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨b⟩
      ⦃ y back => y.val.length = b.val ∧ ∀ z : Slice T, z.val.length = b.val → (back z).val = z.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ v.slice hb) ?_
  rintro ⟨y, back⟩ ⟨-, h1, h2⟩
  refine (spec_ok _).2 ⟨h1, fun z hz => ?_⟩
  show (back z).val = _
  have e : min z.val.length (v.val.length - 0) = z.val.length := by omega
  rw [h2 z, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - 0)) _ ++
    List.drop (0 + min z.val.length (v.val.length - 0)) v.val = _
  rw [e, List.take_length, List.take_zero, List.nil_append, zero_add, hz]
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} {r : Row}
/-- The inner loop takes the cells of an image. -/
theorem cells_spec (hr : r ∈ rows) (bits : U32) (hb : bits.val = r.bits) (w : alloc.vec.Vec Poly) (hl : w.val.length = 6)
    (hw : AllRed w.val 6) : party.Signer.commit_body_loop0_loop0 ⟨0#usize, 6#usize⟩ bits w ⦃ v => v.val.length = 6 ∧
      ∀ p : Fin (6 * 256), (word v.val p.val : ZMod (2 ^ r.bits)) = r.cell (fqs 6 w.val) p ⦄ := by
  have := (tame hr).bits
  unfold party.Signer.commit_body_loop0_loop0
  refine spec_mono (fill_list (·.val) _ (fun l (a : Poly) => ∀ j < 256, (a.val[j]!).val =
    (((w.val[l]!).val[j]!).val + ((w.val[l]!).val[j]!).val / 2 ^ 10) / 2 ^ (23 - r.bits)) _ _ w (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e hs _ h2
    have hi' : l.val < 6 := hi
    unfold party.Signer.commit_body_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Steer.vec_put s l (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hback⟩
    rw [← getElem!_pos s.val l.val, h2 _ (.inr le_rfl)] at ha
    refine spec_bind (high_spec bits a (by omega) (ha ▸ hw.2 _ hi')) fun z hz => ?_
    exact (spec_ok _).2 ⟨_, z, fun j hj => by rw [hz j hj, hb, ha], hback z, rfl⟩
  · intro it it' s e
    simp [party.Signer.commit_body_loop0_loop0.body, e]
  · rintro z ⟨z1, z2, -⟩
    refine ⟨z1.trans hl, fun p => ?_⟩
    have hp := p.isLt
    rw [word, z2 _ (by simp) (by show _ < 6; omega) _ (by omega), Row.cell, fqs, ZMod.val_natCast_of_lt (word_lt hw hp)]
    rfl
variable (hX : Computes φ O)
include hX
theorem commit_loop_spec (hr : r ∈ rows) (x : party.Signer) {rec : Record r} (hg : IsGroup φ O x.g rec) (i : r.Party)
    (hi : x.i.val = i.val + 1) (token : Array U8 64#usize) (sd : Array U8 48#usize) (cells : alloc.vec.Vec Poly)
    (hc : cells.val.length = 6 * r.K) {Y : Fin r.K → Option Pair} {P : Fin r.K → Pad r.bits}
    (hY : Y = fun k => gaussianSample (32 * r.V, 1) (r.V, 1) (run (κ := φ) O (H (.nonce (dig token) k) : Code r φ.kem _)))
    (hP : P = fun k => run (κ := φ) O (H (.commitPad (dig x.g.gid) i (seed sd) k) : Code r φ.kem _)) :
    party.Signer.commit_body_loop0 ⟨0#usize, x.g.row.attempts⟩ x.i x.g.gid x.g.key x.g.nonce x.g.row.kind x.g.row.t x.g.row.n
      x.g.row.weights x.g.row.dense x.g.row.variance x.g.row.bound x.g.row.bits x.g.row.hidden x.g.row.attempts x.g.row.cells
      x.g.row.table token sd cells (alloc.vec.Vec.new _) true ⦃ sd' v nonces good =>
        sd' = sd ∧ v.val.length = 6 * r.K ∧ AllUnder (2 ^ r.bits) v.val (6 * r.K) ∧ (good = true ↔ ∀ k, (Y k).isSome) ∧
        ∃ y, Nonces nonces.val y ∧ ∀ k, (∀ z, Y k = some z → z = y k) ∧ ∀ p : Fin (6 * 256),
          (word v.val (1536 * k.val + p.val) : ZMod (2 ^ r.bits)) = (r.cell (image (O.mat rec.rho) (y k)) + P k) p ⦄ := by
  have ⟨_, hK⟩ := (tame hr).K
  have hb := (tame hr).bits
  have eK := hg.row.attempts
  have eb := hg.row.bits
  obtain ⟨B, hB, eB⟩ := hg.mat
  unfold party.Signer.commit_body_loop0
  refine index_loop _ (fun t (s : Array U8 48#usize × alloc.vec.Vec Poly × alloc.vec.Vec piece.Pair × Bool) => s.1 = sd ∧
    s.2.1.val.length = 6 * r.K ∧ (∀ l < 6 * t, Refine.Mldsa.Under (2 ^ r.bits) s.2.1.val[l]!) ∧ s.2.2.1.val.length = t ∧
    (s.2.2.2 = true ↔ ∀ k : Fin r.K, k.val < t → (Y k).isSome) ∧ ∀ k : Fin r.K, k.val < t → ∃ y : Pair,
      ((∃ p, s.2.2.1.val[k.val]? = some p ∧ IsPair p y) ∧ (∀ j, |y.1 j| ≤ 2 ^ 21) ∧ ∀ j, |y.2 j| ≤ 2 ^ 21) ∧
      (∀ z, Y k = some z → z = y) ∧ ∀ p : Fin (6 * 256),
        (word s.2.1.val (1536 * k.val + p.val) : ZMod (2 ^ r.bits)) = (r.cell (image (O.mat rec.rho) y) + P k) p)
    _ _ _ (sd, cells, alloc.vec.Vec.new _, true) (by simp)
    ⟨rfl, hc, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' ⟨s, c, ns, good⟩ hk e ⟨I0, I1, I2, I3, I4, I5⟩
    dsimp only at I0 I1 I2 I3 I4 I5
    subst I0
    have hk' : k.val < r.K := by omega
    have c1 : (UScalar.cast .U16 k).val = k.val := by scalar_tac
    unfold party.Signer.commit_body_loop0.body
    simp only [e, bind_tc_ok, lift, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref_mut]
    refine spec_bind (cells_len_spec hg.row hr) fun len hlen => spec_bind (commit_pad_spec hX hr x.g.gid x.i i hi _
      (sd := seed s) (by rw [to_slice_val, seed_bytes]) _ ⟨k.val, hk'⟩ c1 len hlen _ eb) fun pad hp =>
      spec_bind hp fun v ⟨v1, v2, v3⟩ => spec_bind (wiped_new_spec _ _) fun pc ep => ?_
    subst ep
    rw [K_val]
    step as ⟨j2, e2⟩
    step as ⟨j3, e3⟩
    step as ⟨j4, e4⟩
    refine spec_bind (vec_range_mut c j2 j4 (by omega) (by omega)) ?_
    rintro ⟨s3, back⟩ ⟨b1, b2⟩
    have l3 : s3.val.length = 6 := by rw [b1, List.length_take, List.length_drop]; omega
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s3 _ (by simp [l3, v1])) fun s5 e5 =>
      spec_bind zero_spec fun y0 hy0 => spec_bind (Refine.Gauss.blocks_spec hg.nonce) fun n en =>
      spec_bind (hX.nonce token _ n (by omega)) fun bl hbl => ?_
    rw [c1, show n.val = 320 from en, ← dig_bytes token] at hbl
    refine spec_bind (sample_stream hg.nonce bl.deref _ (by rw [deref_val]; exact hbl) y0.one.slice y0.two.slice hy0.one hy0.two) ?_
    rintro ⟨b, one, two⟩ ⟨z1, z2, z3, z4, z5⟩
    have eY : Y ⟨k.val, hk'⟩ = if b then some (Refine.Gauss.flat 5 one.val, Refine.Gauss.flat 6 two.val) else none := by
      rw [hY]; exact z3
    generalize hy : ((Refine.Gauss.flat 5 one.val, Refine.Gauss.flat 6 two.val) : Pair) = y at eY
    have pair : IsPair ⟨⟨one⟩, ⟨two⟩⟩ y := hy ▸ ⟨z1, z2, rfl, rfl⟩
    have small : (∀ j, |y.1 j| ≤ 2 ^ 21) ∧ ∀ j, |y.2 j| ≤ 2 ^ 21 := hy ▸ ⟨z4, z5⟩
    have sz {m : ℕ} (u : Vec m ℤ) (h : ∀ j, |u j| ≤ 2 ^ 21) : size u < q :=
      (size_le_iff_abs (b := 2 ^ 21)).2 (by exact_mod_cast h) |>.trans_lt (by norm_num)
    refine spec_bind (image_spec x.g.key.a B hB _ y pair (sz _ small.1) (sz _ small.2)) fun w ⟨w1, w2, w3⟩ =>
      spec_bind (cells_spec hr _ eb w w1 w2) fun u ⟨u1, u2⟩ => ?_
    rw [w3, eB] at u2
    have l5 : s5.val = pc.val := by rw [e5, deref_val]
    have lb : (back s5).val = c.val.take j2.val ++ pc.val ++ c.val.drop j4.val := by rw [b2 s5 (by rw [l5]; omega), l5]
    have get0 (l : ℕ) : (back s5).val[l]! = if j2.val ≤ l ∧ l < j4.val then pc.val[l - j2.val]! else c.val[l]! := by
      rw [lb]; exact splice_get _ _ (by omega) (by omega) l
    have len0 : (back s5).val.length = 6 * r.K := by
      rw [lb]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    step as ⟨j7, e7⟩
    step as ⟨j8, e8⟩
    step as ⟨j9, e9⟩
    refine spec_bind (vec_range_mut (back s5) j7 j9 (by omega) (by omega)) ?_
    rintro ⟨s12, back1⟩ ⟨d1, d2⟩
    have l12 : s12.val.length = 6 := by rw [d1, List.length_take, List.length_drop]; omega
    refine spec_bind (padded_add_spec u.deref _ s12 (by omega) (by simp [u1, l12])) fun z ⟨a1, a2, a3⟩ => ?_
    have a1' : z.val.length = 6 := a1.trans l12
    rw [eb] at a2 a3
    have get (l : ℕ) : (back1 z).val[l]! = if j7.val ≤ l ∧ l < j9.val then z.val[l - j7.val]! else (back s5).val[l]! := by
      rw [d2 z (by omega)]; exact splice_get _ _ (by omega) (by omega) l
    have := usize_big
    refine spec_bind (alloc.vec.Vec.push_spec ns _ (by omega)) fun ns' hns => (spec_ok _).2 ⟨_, rfl, rfl, ?_, fun l hl => ?_,
      by simp [hns, I3], ?_, fun m hm => ?_⟩
    · show (back1 z).val.length = _
      rw [d2 z (by omega)]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · show Refine.Mldsa.Under _ (back1 z).val[l]!
      rw [get]; split_ifs
      · exact a2.2 _ (by show _ < z.val.length; omega)
      · rw [get0, if_neg (by omega)]; exact I2 l (by omega)
    · show (good && b) = true ↔ _
      rw [Bool.and_eq_true, I4]
      refine ⟨fun ⟨g1, g2⟩ m hm => ?_, fun g => ⟨fun m hm => g m (by omega), ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
        · exact g1 m a
        · rw [show m = ⟨k.val, hk'⟩ from Fin.ext a, eY, if_pos g2]; rfl
      · have := g ⟨k.val, hk'⟩ (Nat.lt_succ_self _)
        rw [eY] at this
        cases b
        · cases this
        · rfl
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
      · obtain ⟨y', ⟨⟨p, p1, p2⟩, p3⟩, p4, p5⟩ := I5 m a
        refine ⟨y', ⟨p, by rw [hns, List.getElem?_append_left (by omega), p1], p2⟩, p3.1, p3.2, p4, fun p => ?_⟩
        have := p.isLt
        rw [← p5 p, word, word, get, if_neg (by omega), get0, if_neg (by omega)]
      · obtain rfl : m = ⟨k.val, hk'⟩ := Fin.ext a
        refine ⟨y, ⟨_, by rw [hns, show (⟨k.val, hk'⟩ : Fin r.K).val = ns.val.length from I3.symm, List.getElem?_concat_length], pair⟩, small.1, small.2, fun z' ez => ?_, fun p => ?_⟩
        · rw [eY] at ez
          cases b
          · cases ez
          · exact (Option.some.inj ez).symm
        · have hp := p.isLt
          have f1 : word (back1 z).val (1536 * k.val + p.val) = word z.val p.val := by
            rw [word_six, word, get, if_pos (by omega), show 6 * k.val + p.val / 256 - j7.val = p.val / 256 by omega]
          have f2 : word s12.val p.val = word pc.val p.val := by
            rw [word, word, d1, range_get _ _ _ _ (by omega), get0, if_pos (by omega),
              show j7.val + p.val / 256 - j2.val = p.val / 256 by omega]
          rw [f1, a3 _ (by show _ < 256 * s12.val.length; omega), ZMod.natCast_mod, Nat.cast_add, f2, v3, deref_val, u2, hP,
            Pi.add_apply, add_comm]
  · rintro it it' ⟨s, c, ns, good⟩ e ⟨I0, I1, I2, I3, I4, I5⟩
    unfold party.Signer.commit_body_loop0.body
    simp only [e, bind_tc_ok]
    rw [eK] at I2 I3 I4 I5
    choose y hy using fun k : Fin r.K => I5 k k.isLt
    exact (spec_ok _).2 ⟨_, rfl, I0, I1, ⟨I1.ge, I2⟩, I4.trans (forall_congr' fun k => by simp), y, ⟨I3, fun k => (hy k).1⟩,
      fun k => (hy k).2⟩
theorem commit_claim : ∀ r ∈ rows, ∀ x a, (links φ O r).signer x a → ∀ fresh, party.Signer.commit x fresh ⦃ res =>
    match run (κ := φ) O (commit a (seed fresh)) with
    | none => Refuses res .nobody
    | some (m, w) => Gives res fun y => (links φ O r).committed y.1 a m ∧ bytes y.2.val = commitBytes (m.cm, w) ⦄ := by
  intro r hr x a (hx : IsSigner φ O x a) fresh
  obtain ⟨rec, hg, ea⟩ := hx.group
  have ⟨_, hK⟩ := (tame hr).K
  have hb := (tame hr).bits
  have eK := hg.row.attempts
  have eb := hg.row.bits
  unfold party.Signer.commit party.Signer.commit_body
  refine spec_bind (key_spec hr x hx.keys x.i a.i hx.i) fun s hs => ?_
  have ls : s.val.length = 32 := by rw [← bytes_length, hs, List.length_ofFn]
  refine spec_bind (cut_spec _ s _ (by simp [ls])) fun w ⟨w1, _⟩ => spec_bind (hX.token x.g.gid x.i w fresh) fun tk et =>
    spec_bind (hX.seed tk) fun sd es => ?_
  have ew : bytes w.val = bs (a.keys a.i) := by rw [w1, ← hs]; exact congrArg _ (List.take_of_length_le ls.le)
  rw [ew, hx.i, ← dig_bytes x.g.gid, ← seed_bytes fresh, hx.gid] at et
  rw [← dig_bytes tk] at es
  have et' : dig tk = run (κ := φ) O (H (.token a.g.gid a.i (a.keys a.i) (seed fresh)) : Code r φ.kem Dig) := fixed_first et
  have es' : seed sd = run (κ := φ) O (H (.seed (dig tk)) : Code r φ.kem Seed) := fixed_first es
  have model : run (κ := φ) O (commit a (seed fresh)) = (whole fun k => gaussianSample (32 * r.V, 1) (r.V, 1)
      (run (κ := φ) O (H (.nonce (dig tk) k) : Code r φ.kem _))).map fun y =>
        (⟨dig tk, y, seed sd, run (κ := φ) O (H (.commit a.g.gid a.i (seed sd)) : Code r φ.kem Dig)⟩, fun k => r.cell (image a.g.pk.A (y k)) +
          run (κ := φ) O (H (.commitPad a.g.gid a.i (seed sd) k) : Code r φ.kem _)) := by
    rw [es', et']
    simp only [commit, run, value_bind, value_each, value_map, value_pure]
  rw [model, K_val]
  step as ⟨n, en⟩
  refine spec_bind (Steer.rows_spec _ (fun _ => rfl) _ _) fun v lv => spec_bind (wiped_new_spec _ _) fun cells ec =>
    spec_bind (commit_loop_spec hX hr x hg a.i hx.i tk sd cells (by rw [ec, lv]; omega) rfl rfl) ?_
  rintro ⟨sd', c, ns, good⟩ ⟨rfl, c1, c2, g, y, hy, c3⟩
  generalize hY : (fun k => gaussianSample (32 * r.V, 1) (r.V, 1) (run (κ := φ) O (H (.nonce (dig tk) k) : Code r φ.kem _))) = Y
  replace g : good = true ↔ ∀ k, (Y k).isSome := hY ▸ g
  have c4 : ∀ k z, Y k = some z → z = y k := hY ▸ fun k => (c3 k).1
  refine spec_bind (ct.open_spec _ good) fun b eb' => ?_
  subst eb'
  split
  swap
  · rename_i c0
    rw [whole_none (mt g.2 c0)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rename_i c0
  have ey : (fun k => (Y k).getD 0) = y := funext fun k => by
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (g.1 c0 k)
    rw [ez, Option.getD_some, c4 k z ez]
  rw [whole_some (g.1 c0), ey]
  simp only [lift, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref_mut, Option.map_some]
  refine spec_bind (commit_spec hX x.g.gid x.i a.i hx.i _ (sd := seed sd') (by rw [to_slice_val, seed_bytes])) fun d ed =>
    spec_bind (ct.open_spec _ d) fun d' e' => spec_bind (cells_len_spec hg.row hr) fun len hlen => ?_
  subst e'
  rw [hx.gid] at ed c3
  have m1 : x.g.row.attempts.val * len.val ≤ 805 * 2112 := Nat.mul_le_mul (by omega) (by omega)
  have := usize_big
  refine spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by show 64 + _ ≤ _; omega)) fun i3 e3 =>
    spec_bind (alloc.vec.from_elem_spec _ 0#u8 i3 rfl) fun out ⟨o1, _⟩ => ?_
  replace e3 : i3.val = 64 + i2.val := e3
  have lo : out.val.length = 64 + 32 * r.bits * (6 * r.K) := by rw [o1, List.length_replicate, e3, e2, eK, hlen]; ring
  refine spec_bind (vec_upto_mut out 64#usize (by rw [lo]; simp)) ?_
  rintro ⟨s2, back⟩ ⟨b1, b2⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s2 _ (by simp [b1])) fun s4 e4 => ?_
  have l4 : s4.val = d'.val := by rw [e4, to_slice_val]
  have lb : (back s4).val = d'.val ++ out.val.drop 64 := by rw [b2 s4 (by rw [l4]; simp), l4]; rfl
  have lb' : (back s4).val.length = out.val.length := by rw [lb, List.length_append, List.length_drop, lo]; simp
  refine spec_bind (put_spec c.deref _ (back s4).slice 64#usize (by omega) (by omega) (by rw [deref_val, c1, eb]; exact c2)
    (by rw [deref_val, c1, eb]; exact (lb'.trans lo).ge)) fun z hz => ?_
  rw [deref_val, c1, eb, packed_wraps r (fun k => r.cell (image a.g.pk.A (y k)) +
    run (κ := φ) O (H (.commitPad a.g.gid a.i (seed sd') k) : Code r φ.kem _)) _ fun k p => by
      have := k.isLt; have := p.isLt
      have A : a.g.pk.A = O.mat rec.rho := by rw [ea]; rfl
      rw [A, ← (c3 k).2 p, ZMod.val_natCast_of_lt (word_lt c2 (by omega))]] at hz
  refine (spec_ok _).2 ⟨_, rfl, ⟨⟨hx.gid, hx.i⟩, rfl, hy, rfl, ed⟩, ?_⟩
  show bytes z.val = _
  have w64 : (bytes (back s4).val).take 64 = bytes d'.val := by rw [lb, bytes_append]; exact List.take_left' (by simp)
  rw [hz.1, commitBytes, ← ed, dig_bytes, List.drop_of_length_le, List.append_nil]
  · exact congrArg (· ++ _) w64
  · rw [bytes_length, wrapsBytes_length]; exact ((lb'.trans lo).trans (by show _ = 64 + _; ring)).le
end AllLive.Tie
