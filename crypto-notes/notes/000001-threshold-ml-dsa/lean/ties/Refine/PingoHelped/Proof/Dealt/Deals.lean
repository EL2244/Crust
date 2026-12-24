import Refine.PingoHelped.Proof.Dealt.DealsTree
/-! # The public side of deals -/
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

variable {d : deal.Deal} {D : Deal}
theorem run_pure' {β : Type} (a : β) (s : Bytes) : (StateT.pure a s : ExceptT Abort Option (β × Bytes)).run = some (.ok (a, s)) := rfl
theorem values_eq (n m : ℕ) : Deal.values n m = (do let x ← residues n; let y ← smalls m; pure (x, y)) := by
  simp only [Deal.values, smalls, bind_assoc]
/-- A reader that ends within the first k bytes reads the same from these alone. -/
theorem values_run (n m : ℕ) (b : Bytes) (h : 10 * n + (5 * m + 7) / 8 ≤ b.length) : (Deal.values n m b).run = some
    (((getAll n b).bind fun x => (getBits (.replicate m 5) ((b.drop (10 * n)).take ((5 * m + 7) / 8))).map (x, ·)).elim (.error .Malformed)
      fun v => .ok (v, b.drop (10 * n + (5 * m + 7) / 8))) := by
  simp only [Deal.values, residues, run_bind, run_take, run_orElse, if_pos (show 10 * n ≤ b.length by omega), Option.bind_eq_bind, Option.bind_some,
    getAll_take' b le_rfl]
  rcases getAll n b with _ | x
  · rfl
  simp only [Option.elim, List.length_drop, if_pos (show (5 * m + 7) / 8 ≤ b.length - 10 * n by omega), Option.bind_some]
  rcases getBits _ _ with _ | y
  · rfl
  simp [run_pure]

variable (hw : Words64) (h : DealFields d D) (h0 : 0 < D.residues)
include hw in
theorem path_is (x : Bytes) (ns : alloc.vec.Vec Digest) (hn : ns.length = 32)
    (hv : ∀ k, 1 ≤ k → k < 32 → bytes (ns.val[k]!).val = D.nodeAt x (4 - Nat.log 2 k) k) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (q a : Usize) (i : ℕ)
    (hi : i < 11) (ha : a.val = 16 + i) (hq : q.val < out.length) (hl : (out.val[q.val]!).length < 2 ^ 50) :
    deal.Deal.parts_loop0_loop0 ns out q a ⦃ r => r.length = out.length ∧ (∀ k, k ≠ q.val → r.val[k]! = out.val[k]!) ∧
      bytes (r.val[q.val]!).val = bytes (out.val[q.val]!).val ++ (List.range 4).flatMap fun s => D.nodeAt x s ((16 + i) / 2 ^ s ^^^ 1) ⦄ := by
  have m := hw.max
  have lg : ∀ i < 11, ∀ s < 5, (1 < (16 + i) / 2 ^ s ↔ s < 4) ∧ (s < 4 → let k := (16 + i) / 2 ^ s ^^^ 1; 1 ≤ k ∧ k < 32 ∧ 4 - Nat.log 2 k = s) := by
    decide +kernel
  unfold deal.Deal.parts_loop0_loop0
  refine loop.spec_decr_nat (fun r => r.2.val) (fun r => ∃ s ≤ 4, r.2.val = (16 + i) / 2 ^ s ∧ r.1.length = out.length ∧
    (∀ k, k ≠ q.val → r.1.val[k]! = out.val[k]!) ∧ (r.1.val[q.val]!).length = (out.val[q.val]!).length + 64 * s ∧
    bytes (r.1.val[q.val]!).val = bytes (out.val[q.val]!).val ++ (List.range s).flatMap fun s => D.nodeAt x s ((16 + i) / 2 ^ s ^^^ 1)) _ _ _ ?_
    ⟨0, by omega, by simpa using ha, rfl, fun _ _ => rfl, rfl, by simp⟩
  rintro ⟨o, k⟩ ⟨s, s4, g1, g2, g3, g4, g5⟩
  dsimp only at g1 g2 g3 g4 g5
  obtain ⟨l1, l2⟩ := lg i hi s (by omega)
  simp only [deal.Deal.parts_loop0_loop0.body]
  split
  · rename_i c
    have c : s < 4 := l1.1 (g1 ▸ c)
    obtain ⟨k1, k2, k3⟩ := l2 c
    step as ⟨v, put, hv', hput⟩
    rw [Nm.bang_eq] at hv'
    simp only [lift, bind_tc_ok]
    have vx : (k ^^^ 1#usize).val = (16 + i) / 2 ^ s ^^^ 1 := by rw [UScalar.val_xor, g1]; rfl
    step as ⟨y, hy⟩
    rw [Nm.bang_eq, vx] at hy
    have : v.val.length = (out.val[q.val]!).val.length + 64 * s := hv' ▸ g4
    have : (out.val[q.val]!).val.length < 2 ^ 50 := hl
    step as ⟨v', hv1⟩
    step as ⟨k', hk⟩
    have lo : q.val < o.val.length := by scalar_tac
    refine ⟨⟨s + 1, c, by rw [hk, g1, Nat.div_div_eq_div_mul, pow_succ], by simp [hput]; exact g2, fun j hj => ?_, ?_, ?_⟩, by omega⟩
    · simp only [hput, alloc.vec.Vec.set_val_eq]
      rw [Nm.bang_set _ _ _ _ lo, if_neg hj, g3 j hj]
    · simp only [hput, alloc.vec.Vec.set_val_eq]
      rw [Nm.bang_set _ _ _ _ lo, if_pos rfl]
      rw [alloc.vec.Vec.length, hv1, List.length_append, to_slice_val, y.property]
      scalar_tac
    · simp only [hput, alloc.vec.Vec.set_val_eq]
      rw [Nm.bang_set _ _ _ _ lo, if_pos rfl, hv1, bytes_append, hv', g5, to_slice_val, hy, hv _ k1 k2, k3, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
  · rename_i c
    have : s = 4 := by_contra fun z => c (show 1 < k.val from g1 ▸ l1.2 (by omega))
    subst this
    exact (spec_ok _).2 ⟨g2, g3, g5⟩
include hw h h0
theorem deal_parts_runs (x : Slice U8) : Runs (deal.Deal.parts d x) (D.parts (bytes x.val) []).run (Res fun r y => bytes r.1.val = y.1.1 ∧ owned r.2.val = y.1.2) := by
  have m := hw.max
  obtain ⟨c1, -, -, c4, c5⟩ := h.counts
  unfold deal.Deal.parts Deal.parts
  rw [run_bind, run_within, values_eq, run_bind]
  refine Runs.step ?_
  step with reader_new_spec as ⟨r, b0, l0⟩
  refine Runs.step ?_
  step with side_listed hw h.prime as ⟨n, hn, _⟩
  rw [← hn, read_residues_eq]
  simp only [Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  refine (residues_reads hw l0 n (by omega)).bind (fun u r1 v s1 b1 b2 l1 e1 => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.some ((spec_ok _).2 rfl)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp, run_bind]
  refine Runs.step ?_
  step with side_listed hw h.binary as ⟨k, hk, _⟩
  rw [← hk]
  simp only [Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  refine (small_reads hw l1 k (by omega)).bind (fun u' r2 v' s2 b3 b4 l2 e2 => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.some ((spec_ok _).2 rfl)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp, run_pure', Option.map_some, Option.bind_some]
  by_cases c : s2 = []
  swap
  · rw [if_neg c]
    refine Runs.some ?_
    step with done_spec l2 as ⟨z, hz⟩
    rw [hz, if_neg c]
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  rw [if_pos c]
  refine Runs.some ?_
  step with done_spec l2 as ⟨z, hz⟩
  rw [hz, if_pos c]
  have lx : x.length = D.listingLength := by
    rw [residues, run_bind, run_take] at e1
    rw [smalls, run_bind, run_take] at e2
    split at e1 <;> [skip; cases e1]
    split at e2 <;> [skip; cases e2]
    simp only [Option.bind_eq_bind, Option.bind_some, run_orElse, Option.some.injEq] at e1 e2
    rename_i t1 t2
    have q1 : s1 = (bytes x.val).drop (10 * n.val) := by generalize getAll _ _ = z at e1; cases z <;> cases e1; rfl
    have q2 : s2 = s1.drop ((5 * k.val + 7) / 8) := by generalize getBits _ _ = z at e2; cases z <;> cases e2; rfl
    rw [q2, List.drop_eq_nil_iff] at c
    rw [q1, List.length_drop, bytes_length] at c t2
    rw [bytes_length] at t1
    unfold Deal.listingLength
    rw [← hn, ← hk]
    scalar_tac
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (tree_is hw h h0 x lx) ?_
  rintro ⟨ps, ns⟩ ⟨⟨p1, p2⟩, n1, n2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ d.t (vec_clone _)) fun o ⟨eo, lo⟩ => ?_
  have lp : ps.val.length = 11 := by simpa [owned] using congrArg List.length p1
  rw [c4] at eo lo
  simp only [uncurry_apply_pair]
  let F (i : ℕ) := D.part (bytes x.val) i ++ (List.range 4).flatMap fun s => D.nodeAt (bytes x.val) s ((16 + i) / 2 ^ s ^^^ 1)
  refine spec_bind (Pₘ := fun r => r.length = 25 ∧ ∀ q < 25, bytes (r.val[q]!).val = (D.member q).elim [] F) ?_ fun r ⟨r1, r2⟩ => ?_
  · unfold deal.Deal.parts_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.length = 25 ∧
      ∀ q < 25, bytes (r.val[q]!).val = (D.member q).elim [] fun i => if i < j then F i else []) _ _ _ _ (by simp) ⟨lo, fun q hq => ?_⟩ ?_ ?_
    · rw [eo, getElem!_pos _ _ (by simpa using hq), List.getElem_replicate]
      cases D.member q <;> simp
    · intro j it it' r hj e ⟨r1, r2⟩
      have hj : j.val < 11 := by scalar_tac
      simp only [deal.Deal.parts_loop0.body, e, bind_tc_ok]
      refine spec_bind (readers_is h h0) fun s ⟨hs, ls', ls⟩ => ?_
      step as ⟨q, hq⟩
      have vq : q.val = (D.dealer + 1 + j.val) % 25 := by
        have := congrArg (·[j.val]?) hs
        simpa [nats, hq, show j.val < s.val.length by scalar_tac, hj] using this
      have mq := (member_iff c5).2 ⟨hj, vq⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨v, put, hv, hput⟩
      step as ⟨w, hw'⟩
      have e0 : v.val = [] := by
        have := r2 q.val (by omega)
        rw [mq, ← Nm.bang_eq _ _ (by scalar_tac), ← hv] at this
        simpa [bytes] using this
      have lw := p2 _ (hw' ▸ List.getElem_mem _)
      have ew : bytes w.val = D.part (bytes x.val) j.val := by
        have := congrArg (·[j.val]?) p1
        simpa [owned, hw', lp, hj] using this
      step as ⟨v', hv'⟩
      have lr : q.val < r.val.length := by scalar_tac
      have at' : (put v').val[q.val]! = v' := by rw [hput, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ lr, if_pos rfl]
      step with path_is hw (bytes x.val) ns n1 n2 (put v') q b j.val hj (by scalar_tac) (by simp [hput]; exact lr)
        (by rw [at']; simp [hv', e0]; scalar_tac) as ⟨r', t1, t2, t3⟩
      refine ⟨r', rfl, by simp [t1, hput]; exact r1, fun k hk => ?_⟩
      by_cases ck : k = q.val
      · rw [ck, t3, at', hv', e0, mq, List.nil_append, deref_val, ew]
        simp [F]
      · rw [t2 k ck, hput, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ lr, if_neg ck, r2 k hk]
        rcases mk : D.member k with _ | i
        · rfl
        · have := (member_iff c5).1 mk
          have : i ≠ j.val := fun z => ck (by rw [this.2, vq, z])
          simp only [Option.elim, show i < j.val + 1 ↔ i < j.val by omega]
    · intro it it' r e ⟨r1, r2⟩
      simp only [deal.Deal.parts_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨r, rfl, r1, fun q hq => ?_⟩
      rw [r2 q hq]
      rcases mk : D.member q with _ | i
      · rfl
      · exact if_pos (by have := ((member_iff c5).1 mk).1; scalar_tac)
  · step as ⟨a, ha⟩
    step with top_of hw h a as ⟨t, ht⟩
    refine ⟨by rw [ht, ha, Nm.bang_eq]; exact congrArg _ (n2 1 le_rfl (by omega)), List.ext_getElem (by simp [owned]; exact r1) fun q h1 h2 => ?_⟩
    simp only [owned, List.getElem_map, List.getElem_range]
    rw [Nm.bang_eq, r2 q (by simpa using h2)]

theorem rooted_is (q i : Usize) (hi : i.val < 11) (root : Digest) (x : Slice U8) (hx : 256 ≤ x.length) (hx' : x.length < 2 ^ 50) :
    deal.Deal.rooted d q i root x ⦃ b => (b = true ↔ D.top ((List.range 4).foldl (fun h s =>
      let (o, k) := (((bytes x.val).drop (x.length - 256 + 64 * s)).take 64, (16 + i.val) / 2 ^ s)
      if k % 2 = 0 then D.node (k / 2) h o else D.node (k / 2) o h) (D.leaf q.val ((bytes x.val).take (x.length - 256)))) = bytes root.val) ⦄ := by
  have m := hw.max
  have nb : UScalarTy.Usize.numBits = 64 := hw
  unfold deal.Deal.rooted
  step with readers_is h h0 as ⟨s, _, _, ls⟩
  step with depth11 hw _ ls as ⟨f, hf⟩
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  have vc : c.val = x.length - 256 := by scalar_tac
  step as ⟨t, ht, lt⟩
  step with leaf_of hw h q t (by scalar_tac) as ⟨l, hl⟩
  step as ⟨w, hw', _⟩
  have vw : w.val = 16 := by rw [hw', hf]; simp [Usize.size, Usize.numBits, show System.Platform.numBits = 64 from hw]
  step as ⟨k, hk⟩
  rw [← vc, ← bytes_take, show x.val.take c.val = t.val by rw [ht]; rfl, ← hl]
  generalize hg : (fun (h : Bytes) (s : ℕ) => let (o, k) := (((bytes x.val).drop (c.val + 64 * s)).take 64, (16 + i.val) / 2 ^ s)
      if k % 2 = 0 then D.node (k / 2) h o else D.node (k / 2) o h) = g
  refine spec_bind (Pₘ := fun r => bytes r.val = (List.range 4).foldl g (bytes l.val)) ?_ fun y hy => ?_
  · unfold deal.Deal.rooted_loop
    refine index_loop _ (fun j (r : Digest × Usize × Digest) => bytes r.1.val = (List.range j).foldl g (bytes l.val) ∧ r.2.1.val = (16 + i.val) / 2 ^ j)
      _ _ _ _ (by simp) ⟨rfl, by simp [hk, vw]⟩ ?_ ?_
    · rintro j it it' ⟨y, p, o⟩ hj e ⟨g1, g2⟩
      dsimp only at g1 g2
      simp only [deal.Deal.rooted_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨u, hu, lu⟩
      have l2 : o.to_slice.length = u.length := by simp at lu ⊢; omega
      step as ⟨u', hu'⟩
      have eo : bytes (o.from_slice u').val = ((bytes x.val).drop (c.val + 64 * j.val)).take 64 := by
        rw [back_val _ _ (by rw [hu']; simp at lu ⊢; omega), hu', hu, List.slice, bytes_take, bytes_drop, e2, e1]
        congr 1; omega
      step as ⟨z, hz⟩
      refine spec_bind (Pₘ := fun r => bytes r.2.val = g (bytes y.val) j.val) ?_ ?_
      · rw [← hg]
        dsimp only
        rw [← g2, ← eo]
        split
        · rename_i c
          rw [if_pos (by rw [← hz, c]; rfl)]
          step as ⟨b, hb⟩
          step with node_of hw h b y _ as ⟨n, hn⟩
          rw [hn, hb]
        · rename_i c
          rw [if_neg (show ¬ p.val % 2 = 0 from fun z' => c (UScalar.eq_of_val_eq (hz.trans z')))]
          step as ⟨b, hb⟩
          step with node_of hw h b _ y as ⟨n, hn⟩
          rw [hn, hb]
      · rintro ⟨o', y'⟩ hy'
        simp only [uncurry_apply_pair]
        step as ⟨p', hp⟩
        exact ⟨_, rfl, by rw [List.range_succ, List.foldl_append, ← g1]; exact hy', by rw [hp, g2, Nat.div_div_eq_div_mul, pow_succ]⟩
    · rintro it it' ⟨y, p, o⟩ e ⟨g1, -⟩
      simp only [deal.Deal.rooted_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hf ▸ g1⟩
  · step with top_of hw h y as ⟨a, ha⟩
    rw [← hy, ← ha, bytes_inj, array_eq]
    exact (spec_ok _).2 (decide_eq_true_iff.trans ⟨fun e => e ▸ rfl, fun e => (Std.Array.eq_iff _ _).2 e⟩)

omit hw h h0
theorem AreFp.modify {l w} (h : AreFp l w) (j : ℕ) (hj : j < l.length) {a} {f : Fp → Fp} (ha : IsFp a (f w[j]!)) : AreFp (l.set j a) (w.modify j f) := by
  induction h generalizing j with
  | nil => simp at hj
  | cons g t ih =>
    cases j with
    | zero => exact .cons (by simpa using ha) t
    | succ j => exact .cons g (ih j (by simpa using hj) (by simpa using ha))
theorem zip_take {α β : Type} [Inhabited β] (l : List α) (v : List β) (j : ℕ) (hj : j < l.length) (hv : v.length = l.length) :
    (l.zip v).take (j + 1) = (l.zip v).take j ++ [(l[j], v[j]!)] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_zip, getElem!_pos v j (by omega)]
theorem prime_loop (u : alloc.vec.Vec (Usize × Usize × Bool)) (v x : alloc.vec.Vec fp.Fp) (r) {a b} (hv : AreFp v.val a) (hx : AreFp x.val b)
    (lx : b.length = u.val.length) (hu : ∀ y ∈ u.val.map trip, y.1 < v.length) : deal.Deal.points_loop0 ⟨0#usize, u.len⟩ v u r x ⦃ z =>
      AreFp z.val (((u.val.map trip).zip b).foldl (fun x r => x.modify r.1.1 fun y => if r.1.2.2 then y + r.2 else y - r.2) a) ⦄ := by
  unfold deal.Deal.points_loop0
  refine index_loop _ (fun j (z : alloc.vec.Vec fp.Fp) => z.length = v.length ∧ AreFp z.val ((((u.val.map trip).zip b).take j).foldl
    (fun x r => x.modify r.1.1 fun y => if r.1.2.2 then y + r.2 else y - r.2) a)) _ _ _ _ (by simp) ⟨rfl, hv⟩ ?_ ?_
  · intro j it it' z hj e ⟨z1, z2⟩
    have hj : j.val < u.val.length := by simpa using hj
    obtain ⟨p1, p2, p3, ep, ix⟩ := index_trip u j hj
    have := hu _ (List.mem_map_of_mem (List.getElem_mem hj))
    rw [ep] at this
    simp only [trip] at this
    rw [zip_take _ _ _ (by simpa using hj) (by simpa using lx), List.foldl_append, List.getElem_map, ep]
    generalize List.foldl _ a _ = g at z2 ⊢
    simp only [deal.Deal.points_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ix]
    have lx' := hx.length
    refine spec_bind (Pₘ := fun f => IsFp f (if p3 then g[p1.val]! + b[j.val]! else g[p1.val]! - b[j.val]!)) ?_ fun f hf => ?_
    · split
      · exact spec_bind (z2.vindex p1 (by omega)) fun f1 h1 => spec_bind (hx.vindex j (by scalar_tac)) fun f2 h2 => add_spec h1 h2
      · exact spec_bind (z2.vindex p1 (by omega)) fun f1 h1 => spec_bind (hx.vindex j (by scalar_tac)) fun f2 h2 => sub_spec h1 h2
    · step as ⟨_, put, _, hp⟩
      refine ⟨_, rfl, by simp [hp]; exact z1, ?_⟩
      rw [hp, alloc.vec.Vec.set_val_eq]
      exact z2.modify _ (by scalar_tac) hf
  · intro it it' z e ⟨_, hz⟩
    simp only [deal.Deal.points_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hz
theorem small_loop (u : alloc.vec.Vec (Usize × Usize × Bool)) (v : alloc.vec.Vec U8) (x : alloc.vec.Vec U32) (hx : ∀ y ∈ nats x.val, y < 32)
    (lx : x.val.length = u.val.length) (hu : ∀ y ∈ u.val.map trip, y.1 < v.length) : deal.Deal.points_loop1 ⟨0#usize, u.len⟩ v u x ⦃ z =>
      nats z.val = ((u.val.map trip).zip (nats x.val)).foldl (fun x r => x.modify r.1.1 (· ^^^ r.2)) (nats v.val) ⦄ := by
  unfold deal.Deal.points_loop1
  refine index_loop _ (fun j (z : alloc.vec.Vec U8) => z.length = v.length ∧ nats z.val = (((u.val.map trip).zip (nats x.val)).take j).foldl
    (fun x r => x.modify r.1.1 (· ^^^ r.2)) (nats v.val)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · intro j it it' z hj e ⟨z1, z2⟩
    have hj : j.val < u.val.length := by simpa using hj
    obtain ⟨p1, p2, p3, ep, ix⟩ := index_trip u j hj
    have := hu _ (List.mem_map_of_mem (List.getElem_mem hj))
    rw [ep] at this
    simp only [trip] at this
    rw [zip_take _ _ _ (by simpa using hj) (by simpa using lx), List.foldl_append, List.getElem_map, ep, ← z2]
    simp only [deal.Deal.points_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, ix]
    step as ⟨y, hy⟩
    step as ⟨w, put, hw, hp⟩
    refine ⟨_, rfl, by simp [hp]; exact z1, ?_⟩
    have ey : (nats x.val)[j.val]! = y.val := by rw [getElem!_pos _ _ (by simp; omega), hy]; simp [nats]
    have y32 : y.val < 32 := hx _ (hy ▸ List.mem_map_of_mem (List.getElem_mem _))
    have cy : (UScalar.cast .U8 y).val = y.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (y32.trans (by decide))
    rw [hp, alloc.vec.Vec.set_val_eq, ey]
    simp only [List.foldl_cons, List.foldl_nil, trip, nats, List.map_set, UScalar.val_xor, cy, hw]
    rw [List.modify_eq_set_getElem?]
    simp [show p1.val < z.val.length by scalar_tac]
  · intro it it' z e ⟨_, hz⟩
    simp only [deal.Deal.points_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hz

include hw h h0 in
theorem deal_points_runs (r : deal.Drafts) (y) (root : Digest) (x : Slice U8) (hq : r.me.val < 25) (hy : IsPoints r.points y) :
    Runs (deal.Deal.points d r root x) (D.points r.me.val y (bytes root.val) (bytes x.val) []).run (Res fun a z => IsPoints a z.1) := by
  have m := hw.max
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.counts
  have y1 : r.points.residues.val.length = y.1.length := hy.1.length
  have y2 : r.points.small.val.length = y.2.length := by rw [← hy.2, nats_length]
  unfold deal.Deal.points Deal.points
  simp only [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  split
  · rw [if_neg (by scalar_tac)]; exact Runs.some ((spec_ok _).2 rfl)
  split
  · rw [if_neg (by scalar_tac)]; exact Runs.some ((spec_ok _).2 rfl)
  rw [if_pos (by scalar_tac)]
  rename_i t1 t2
  have t1 : y.1.length = D.residues := by scalar_tac
  have t2 : y.2.length = D.small := by scalar_tac
  refine Runs.step ?_
  step with part_len_is hw h h0 r.me hq as ⟨n, hn, bn⟩
  simp only [bytes_length]
  split
  · rw [if_neg (by scalar_tac)]; exact Runs.some ((spec_ok _).2 rfl)
  rw [if_pos (by scalar_tac)]
  rename_i t3
  have t3 : x.val.length = D.partLength r.me.val := by scalar_tac
  refine Runs.step ?_
  step with reader_is hw h h0 r.me hq as ⟨o, ho⟩
  unfold Deal.partLength at t3 hn
  rw [← ho] at t3 hn ⊢
  rcases o with _ | i
  · exact Runs.some ((spec_ok _).2 hy)
  obtain ⟨hi, e⟩ := (member_iff c5).1 ho.symm
  simp only [Option.map_some, Option.elim] at t3 hn ⊢
  refine Runs.step ?_
  step with side_reads hw h.prime r.me _ hi e as ⟨u, hu⟩
  refine Runs.step ?_
  step with side_reads hw h.binary r.me _ hi e as ⟨v, hv⟩
  obtain ⟨b1, f1⟩ := reads_facts h.prime.2.2.2.2.1 h.prime.2.2.2.2.2 hi
  obtain ⟨b2, f2⟩ := reads_facts h.binary.2.2.2.2.1 h.binary.2.2.2.2.2 hi
  rw [← hu] at b1 f1 t3 ⊢
  rw [← hv] at b2 f2 t3 ⊢
  simp only [List.length_map] at b1 b2 t3 ⊢
  have cut : x.val.length - 256 = 10 * u.val.length + (5 * v.val.length + 7) / 8 := by omega
  refine Runs.step ?_
  step with reader_new_spec as ⟨r0, b0, l0⟩
  have key : (within ((bytes x.val).take (x.val.length - 256)) (Deal.values u.val.length v.val.length) []).run =
      (Deal.values u.val.length v.val.length (bytes x.val)).run.map fun z => z.map fun w => (w.1, []) := by
    rw [run_within, values_run _ _ _ (by simp; omega), values_run _ _ _ (by simp; omega), getAll_take' _ (by omega), cut, List.drop_take,
      List.take_take, Nat.add_sub_cancel_left, min_self]
    rcases (getAll _ _).bind _ with _ | z
    · rfl
    · simp [Except.map]
  rw [run_bind, key, values_eq, run_bind]
  simp only [Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  rw [read_residues_eq, show u.val.length = u.len.val by simp]
  refine (residues_reads hw l0 u.len (by scalar_tac)).bind (fun a r1 a' s1 _ ⟨a1, a2⟩ l1 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.some ((spec_ok _).2 rfl)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp, run_bind, Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  rw [show v.val.length = v.len.val by simp]
  refine (small_reads hw l1 v.len (by scalar_tac)).bind (fun b r2 b' s2 _ ⟨g1, g2, g3⟩ l2 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.some ((spec_ok _).2 rfl)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure', Option.bind_some, Except.map, run_need]
  have rt := rooted_is hw h h0 r.me i hi root x (by scalar_tac) (by scalar_tac)
  simp only [Slice.length] at rt
  split
  · rename_i c
    refine Runs.some (spec_bind rt fun z hz => ?_)
    rw [if_pos (hz.2 c)]
    step with prime_loop u r.points.residues a r2 hy.1 a1 (by simpa using a2) (fun z hz => by have := (f1 z hz).1; scalar_tac) as ⟨p, hp⟩
    step with small_loop v r.points.small b (g1 ▸ g3) (by rw [← nats_length, g1]; simpa using g2) (fun z hz => by have := (f2 z hz).1; scalar_tac) as ⟨s, hs⟩
    exact ⟨hp, by rw [hs, g1, hy.2]⟩
  · rename_i c
    refine Runs.some (spec_bind rt fun z hz => ?_)
    rw [if_neg fun t => c (hz.1 t)]
    exact (spec_ok _).2 rfl

theorem deals : Deals := fun hw => ⟨fun a q n m pid use b h1 h2 h3 h4 h5 => spec_mono (new_is hw a q n m pid use b h1 h2 h3 h4 h5) fun _ _ => trivial,
  fun _ _ hd => have ⟨h, h0⟩ := hd.shaped hw
    ⟨listing_len_is hw h, part_len_is hw h h0, deal_parts_runs hw h h0, fun r y root x hq _ hy => deal_points_runs hw h h0 r y root x hq hy⟩⟩

end Refine.PingoHelped.Dealt
