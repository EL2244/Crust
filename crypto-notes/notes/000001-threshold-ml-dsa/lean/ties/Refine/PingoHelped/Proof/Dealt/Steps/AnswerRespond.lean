import Refine.PingoHelped.Proof.Dealt.Steps.AnswerKeys
import Refine.Pingo.Proof.Steps.Answer.Respond
/-! # Answer on dealt masks: the response -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open AdjoinRoot (of)
open dealt.session.block
open Mldsa (AllRed Red Poly rq)
namespace An
open Refine.Pingo.An
abbrev Polys := zeroize.Zeroizing (alloc.vec.Vec Poly)

theorem shift_five (z : Polys) (T) (hz : Five z.val.val T) (s f) (hs : Gives s f 0) (up : Bool) :
    pingo.names.shift s up z.val.slice ⦃ _ s4 => Five s4.val (if up then T + vector f 0 else T - vector f 0) ⦄ := by
  refine spec_mono (shift_spec s up _ hs hz.1 hz.2.1) ?_
  rintro ⟨_, s4⟩ ⟨-, g1, g2, g3⟩
  exact ⟨g1, g2, by rw [← hz.2.2]; exact g3⟩
theorem product_loop (t : key.Turn) (u) (ht : Five t.share.val u) (n : Polys) (y) (hp : Five n.val.val y) (ch : Poly) (cy : Fin 256 → ℤ) (c1 : Red ch)
    (c2 : ∀ k : Fin 256, ((ch.val[k.val]!).val : Fq) = cy k) :
    respond_loop0 ⟨0#usize, 5#usize⟩ t n ch ⟨alloc.vec.Vec.with_capacity _ 5#usize⟩ ⦃ t' z => t' = t ∧ Five z.val.val (y + Common.scale cy u) ⦄ := by
  obtain ⟨t1, t2, t3⟩ := ht
  unfold respond_loop0
  refine index_loop _ (fun n (z : Polys) => z.val.val.length = n ∧ ∀ m : Fin 5, m.val < n → Red z.val.val[m.val]! ∧
    ∀ k : Fin 256, (((z.val.val[m.val]!).val[k.val]!).val : Fq) = (y + Common.scale cy u : Common.Vec 5 Fq) (finProdFinEquiv (m, k)))
    _ _ _ _ (by simp) ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' ⟨z⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 5 := hi
    have := hp.1
    dsimp only at h1 h2
    simp only [respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    rw [Nm.bang_eq] at ha
    step with Mldsa.multiply_spec ch a c1 (ha ▸ t2.2 _ hi) as ⟨a1, r1, e1⟩
    step as ⟨v1, hv1⟩
    step as ⟨a2, back, ha2, hb⟩
    have ea : a2 = a1 := by rw [ha2]; simp [hv1, ← h1]
    step as ⟨a3, ha3⟩
    rw [Nm.bang_eq] at ha3
    step with Mldsa.add_assign_spec a2 a3 (ea ▸ r1) (ha3 ▸ hp.2.1.2 _ hi) as ⟨a4, r4, e4⟩
    have ez : (back a4).val = z.val ++ [a4] := by rw [hb]; simp [hv1, ← h1]
    refine ⟨_, rfl, by simp [ez, h1], fun m hm => ?_⟩
    rw [ez]
    rcases Nat.lt_or_ge m.val i.val with lt | ge
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), Nm.bang_eq]; exact h2 m lt
    · obtain rfl : m = ⟨i.val, hi⟩ := Fin.ext (by dsimp only; omega)
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨r4, fun k => ?_⟩
      have := congrArg (·.get k) e4
      simp only [Mldsa.rq_get] at this
      rw [Pi.add_apply, ← hp.2.2, flat_at, ← t3, ← product_at ch a cy c2 _ ⟨i.val, hi⟩ ha k, ← e1, ← ea, ← ha3, add_comm]
      refine this.trans ?_
      show (Vector.zipWith _ _ _)[k.val] = _
      rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
  · rintro it it' z e ⟨h1, h2⟩
    simp only [respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, five_of h1 fun m => h2 m m.2⟩
theorem pack_loop (hw : Words64) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) (z : Polys) (T) (hz : Five z.val.val T) :
    respond_loop2 ⟨0#usize, 5#usize⟩ out z ⦃ w =>
      bytes w.val = bytes out.val ++ putBits (.replicate 1280 23) (List.ofFn fun i : Fin (5 * 256) => (T i).val) ⦄ := by
  let g (i : ℕ) : ℕ := ((z.val.val[i / 256]!).val[i % 256]!).val
  have gq (i) (hi : i < 1280) : g i < Fips204.q := hz.2.1.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
  have g23 (i) (hi : i < 1280) : g i < 2 ^ 23 := (gq i hi).trans (by decide)
  unfold respond_loop2
  refine index_loop _ (fun n (w : alloc.vec.Vec U8) => bytes w.val = bytes out.val ++ le (736 * n) (packed g (256 * n))) _ _ _ _ (by simp)
    (by simp [le]) ?_ ?_
  · intro i it it' w hi e h
    have hi : i.val < 5 := hi
    have := hz.1
    have wl : w.val.length = out.val.length + 736 * i.val := by simpa using congrArg List.length h
    simp only [respond_loop2.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
    step as ⟨a, ha⟩
    rw [Nm.bang_eq] at ha
    have ga (k) (hk : k < 256) : (a.val[k]!).val = g (256 * i.val + k) := by
      simp only [g]; rw [show (256 * i.val + k) / 256 = i.val by omega, show (256 * i.val + k) % 256 = k by omega, ha]
    step with pack_spec hw 23#u32 (by simp) a.to_slice w (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk' : k < 256 := by simpa using hk
      have := g23 (256 * i.val + k) (by omega)
      rw [← ga k hk'] at this
      simpa [Nm.bang_eq] using this) (by simp; scalar_tac) as ⟨w1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, h, packed_step g _ fun j hj => g23 j (by omega), List.append_assoc, show a.to_slice.length = 256 by simp,
      putBits_packed (fun k => g (256 * i.val + k)) 256 _ fun k hk => by
        rw [← ga k hk, to_slice_val, getElem!_pos (nats a.val) k (by simpa using hk), getElem!_pos a.val k (by simpa using hk)]; simp [nats]]
  · intro it it' w e h
    simp only [respond_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h, putBits_packed g 1280 _ fun i hi => by
      rw [ofFn_bang _ (⟨i, hi⟩ : Fin (5 * 256)), ← hz.2.2]; exact ZMod.val_cast_of_lt (gq i hi)]
    rfl
/-- A list of parts, or none of them. -/
theorem sum_fold {β : Type} [AddMonoid β] (f : ℕ → Option β) (l : List ℕ) (t : β) :
    l.foldlM (fun a q => (f q).map (a + ·)) t = (l.mapM f).map (t + ·.sum) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [h, ih]; cases l.mapM f <;> simp [add_assoc]

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c
theorem mask_loop (vw : Digest) (me : Usize) (hme : me.val = S.j) (z : Polys) (T) (hz : Five z.val.val T) :
    Runs (respond_loop1 ⟨0#usize, key.group.val.d.row.t⟩ key.group key.steering key.groups key.turn vw key.group.val.d.row.f me z ⟨(fp.Ext.ZERO, gf.Big.ZERO)⟩)
      (if S.j ≤ 12 then (S.others.mapM fun q => S.shared (bytes vw.val) S.j q q).map List.sum else some 0) fun r y => IsKL r.2.val y ∧ Five r.1.val.val
        (T + (S.others.map fun q => let m := vector (S.ofPair "pingo/mask" (bytes vw.val) q) 0; if S.j < q then m else -m).sum) := by
  have rt := row_t c
  set mask := fun q => let m := vector (S.ofPair "pingo/mask" (bytes vw.val) q) 0; if S.j < q then m else -m with hmask
  have e0 : (if S.j ≤ 12 then (S.others.mapM fun q => S.shared (bytes vw.val) S.j q q).map List.sum else some 0) =
      (List.range' (0#usize).val (key.group.val.d.row.t.val - (0#usize).val)).foldlM
        (fun a q => if q ≠ S.j then (if S.j ≤ 12 then S.shared (bytes vw.val) S.j q q else some 0).map (a + ·) else some a) 0 := by
    have := sum_fold (fun q => if S.j ≤ 12 then S.shared (bytes vw.val) S.j q q else some 0) S.others 0
    rw [Signer.others, List.foldlM_filter] at this
    simp only [decide_eq_true_eq, Option.pure_def] at this
    rw [rt.1, show List.range' (0#usize).val (25 - (0#usize).val) = List.range 25 from rfl, this, ← Signer.others]
    split
    · simp
    · generalize S.others = l
      have : l.mapM (fun _ => some (0 : K × L)) = some (l.map fun _ => 0) := List.mapM_pure
      simp [this]
  rw [e0]
  unfold respond_loop1
  refine Runs.index_loop _ _ (fun n (x : Polys × zeroize.Zeroizing (fp.Ext × gf.Big)) y => IsKL x.2.val y ∧
    Five x.1.val.val (T + (((List.range n).filter (· ≠ S.j)).map mask).sum)) _ 0#usize _ _ _ (by simp) ⟨zero_kl, by simpa using hz⟩ ?_ ?_
  · rintro q it it' ⟨z, ⟨⟨k1, k2⟩⟩⟩ y - hq e ⟨h1, h2⟩
    simp only [respond_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, alloc.vec.Vec.deref_mut]
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ← add_assoc]
    split
    · rename_i ne
      have ne : q.val ≠ S.j := fun e => by simp [UScalar.eq_of_val_eq (e.trans hme.symm)] at ne
      rw [if_pos ne]
      refine rs (pair_spec c q (by omega)) ?_
      rintro ⟨seed, pair⟩ ⟨p1, p2⟩
      refine rs (stream_spec "pingo/mask" (by simp) p1 p2 vw.to_slice) fun s hs => ?_
      rw [to_slice_val] at hs
      refine rs (shift_five z _ h2 s _ hs (decide (q > me))) ?_
      rintro ⟨_, s4⟩ h4
      replace h4 : Five s4.val _ := h4
      have h5 : Five s4.val (T + (((List.range q.val).filter (· ≠ S.j)).map mask).sum + (([q.val].filter (· ≠ S.j)).map mask).sum) := by
        rw [List.filter_singleton, show decide (q.val ≠ S.j) = true by simpa using ne]
        simp only [cond_true, List.map_singleton, List.sum_singleton]
        rw [show mask q.val = if S.j < q.val then _ else _ from rfl]
        by_cases up : q > me
        · rw [if_pos (show S.j < q.val from hme ▸ up)]
          simpa only [up, decide_true, if_true] using h4
        · rw [if_neg (show ¬ S.j < q.val from hme ▸ up), ← sub_eq_add_neg]
          simpa only [up, decide_false, Bool.false_eq_true, if_false] using h4
      simp only [uncurry_apply_pair]
      split
      · rename_i le
        rw [if_pos (show S.j ≤ 12 by rw [← hme, ← rt.2]; exact le), ← hme]
        refine (shared_runs c vw me q q (by omega)).map ?_
        rintro ⟨e1, b⟩ u - ⟨u1, u2⟩
        simp only [uncurry_apply_pair]
        step with kadd c.words h1.1 u1 as ⟨e2, he2⟩
        step with lplus c.words h1.2 u2 as ⟨b2, hb2⟩
        exact ⟨_, rfl, ⟨he2, hb2⟩, hme ▸ h5⟩
      · rename_i le
        rw [if_neg (show ¬ S.j ≤ 12 by rw [← hme, ← rt.2]; exact le)]
        exact Runs.ok ⟨_, rfl, by simpa using h1, h5⟩
    · rename_i eq
      have eq : q.val = S.j := by rw [← hme]; simpa using eq
      rw [if_neg (by simpa using eq)]
      exact Runs.ok ⟨_, rfl, h1, by simpa [eq] using h2⟩
  · rintro it it' ⟨z, k⟩ y e ⟨h1, h2⟩
    simp only [respond_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rwa [rt.1] at h2⟩

theorem respond_runs (p : session.block.Proved) (y : Proved) (hp : p.pick = y.pick) (hn : Five p.nonce.val.val y.nonce) (vw : Digest)
    (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) : Runs (respond key p vw out) (S.respond y (bytes vw.val)) fun w z =>
      bytes w.val = bytes out.val ++ putBits (.replicate 1280 23) (List.ofFn fun i : Fin (5 * 256) => (z i).val) := by
  have rt := row_t c
  unfold respond Signer.respond
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut]
  refine rs (party_spec c) fun me hme => ?_
  have h48 : pingo.names.HASH.val = 48 := by simp [pingo.names.HASH]
  refine Runs.step ?_; step as ⟨s, hs, hs'⟩
  refine rs (challenge_spec s (by scalar_tac)) ?_
  rintro ⟨ch, _⟩ ⟨c1, c2, -⟩
  have eh : (bytes s.val).take 48 = hashOf y.pick := by rw [hs, hashOf, ← hp, h48]; simp [bytes, List.slice, List.map_take]
  rw [eh] at c2
  refine rs (product_loop key.turn _ c.isKey.turn.1 p.nonce _ hn ch _ c1 c2) ?_
  rintro ⟨_, z1⟩ ⟨rfl, hz1⟩
  have := mask_loop c vw me hme z1 _ hz1
  simp only [uncurry_apply_pair]
  by_cases le : S.j ≤ 12
  · rw [if_pos le] at this ⊢
    rw [show ∀ (x : Option (List (K × L))) (T : Common.Vec 5 Fq), (x >>= fun l => some (T + vector (lockOf (bytes vw.val) S.j l.sum) 0)) =
      x.map List.sum >>= fun u => some (T + vector (lockOf (bytes vw.val) S.j u) 0) from fun x _ => by cases x <;> rfl]
    refine Runs.bind this ?_
    rintro ⟨z2, ⟨⟨k1, k2⟩⟩⟩ u - ⟨h1, h2⟩
    simp only [uncurry_apply_pair]
    rw [if_pos (show me ≤ key.group.val.d.row.f by show me.val ≤ _; omega)]
    simp only [bind_assoc]
    refine rs ((hashes' c.words vw vw (Slice.new _) (Slice.new _) me (Slice.new _) (by simp [Short]) (by simp [Short]) (by simp)).2.2.2.2.2.2.1
      k1 k2 _ _ h1.1 h1.2) fun s1 hs1 => rs (shift_five z2 _ h2 s1 _ hs1 true) ?_
    rintro ⟨_, s4⟩ h4
    simp only [uncurry_apply_pair, bind_tc_ok]
    rw [hme] at h4
    exact pack_loop c.words out ho ⟨⟨s4⟩⟩ _ h4
  · rw [if_neg le] at this ⊢
    refine Runs.step (spec_mono this ?_)
    rintro ⟨z2, k⟩ ⟨-, h2⟩
    simp only [uncurry_apply_pair]
    rw [if_neg (show ¬ me ≤ key.group.val.d.row.f by show ¬ me.val ≤ _; omega), bind_tc_ok]
    exact pack_loop c.words out ho z2 _ h2

end An

end Refine.PingoHelped.Dealt
