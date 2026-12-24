import Refine.PingoHelped.Proof.Ahead.Block
import Refine.PingoHelped.Proof.Steps.Answer.Tail
/-! # Helpers ahead: the tests on a call -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Refine.Pingo.An (doing_bind fix_inj ball_small eats_num eats_test eats_many)
variable {Γ : Family}

/-- A loop that reads on after its first refusal, and changes nothing more. -/
theorem mapM_on {σ β γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : ℕ → P β) (I : List β → Bytes → σ → Prop) (E : Abort → σ → Prop)
    (post : γ → Except Abort (List β × Bytes) → Prop) (n : Usize) (x : σ) (s : Bytes) (h0 : I [] s x)
    (hs : ∀ (k : Usize) it it' x ys s, k.val < n.val → nextOf it = ok (some k, it') → ys.length = k.val → I ys s x →
      Runs (body (it, x)) (g k.val s).run fun r q => ∃ x', r = .cont (it', x') ∧ match q with
        | .ok v => I (ys ++ [v.1]) v.2 x'
        | .error e => E e x')
    (he : ∀ e x a, a.val ≤ n.val → E e x → loop body (⟨a, n⟩, x) ⦃ y => post y (.error e) ⦄)
    (hd : ∀ it it' x ys s, nextOf it = ok (none, it') → ys.length = n.val → I ys s x →
      body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y (.ok (ys, s)) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, x)) (((range n.val).mapM g) s).run post := by
  have key : ∀ m (it : Span) x ys s, it.end = n → it.start.val + m = n.val → ys.length = it.start.val → I ys s x →
      Runs (loop body (it, x)) (((ys ++ ·) <$> (List.range' it.start.val m).mapM g) s).run post := by
    intro m
    induction m with
    | zero =>
      intro it x ys s h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn]
      refine Runs.step (spec_mono (hd it it' x ys s e (by omega) h5) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok (y := Except.ok (ys ++ [], s)) (by simpa using h)
    | succ m ih =>
      intro it x ys s h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn, List.range'_succ, List.mapM_cons, map_bind, run_bind]
      refine Runs.bind (hs _ it it' x ys s (by omega) e h4 h5) ?_
      rintro _ (er | ⟨v, s'⟩) - ⟨x', rfl, h⟩
      · obtain ⟨a, b⟩ := it'
        obtain rfl : b = n := e2.trans h1
        exact Runs.some (he er x' a (by dsimp only at e1; omega) h)
      · have := ih it' x' (ys ++ [v]) s' (e2.trans h1) (by omega) (by simp; omega) h
        rw [e1] at this
        simpa using this
  have := key n.val ⟨0#usize, n⟩ x [] s rfl (by simp) rfl h0
  rwa [show (fun z : List β => [] ++ z) = id from rfl, id_map, show (0#usize).val = 0 from rfl, ← List.range_eq_range'] at this
theorem mapM_zipIdx {α β : Type} [Inhabited α] (l : List α) (f : α × ℕ → P β) : l.zipIdx.mapM f = (range l.length).mapM fun a => f (l[a]!, a) := by
  rw [show l.zipIdx = (range l.length).map fun a => (l[a]!, a) from List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h], List.mapM_map]; rfl

/-- The tests (D9) on the proof y of slot a. -/
def test (H : Holder Γ) (O : Outside) (r : Ready) (b k : ℕ) (y : Bytes) (a : ℕ) : P Proof := do
  let q ← within y (readProof H.Z Γ)
  let i := H.K.active[a]!; let s := b / H.Z.blocks
  need (climb (nodeOf (input r.x.pid [s, i])) (2 ^ H.Z.depth + (b % H.Z.blocks * H.Z.attempts + k))
    (fix 64 (leafName (input r.x.pid [b, i]) k q.salt (q.masked.take 258))) (q.path.map (fix 64)) = pure (fix 64 (r.roots[a]!).2[s]!)) .Test
  if a ≠ H.K.j then do let w ← ends (O.twist r.tr b k i); need (O.void w = false) .Test
  pure q
def Sound (H : Holder Γ) (O : Outside) (r : Ready) (b k a : ℕ) : Prop := a ≠ H.K.j → ∃ w, O.twist r.tr b k H.K.active[a]! = some w ∧ O.void w = false

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {z : Sizes} (hz : IsSizes z Γ H.Z)
  {r : Ready} {q} (hq : ReadyIs key H O z r q)
include c
theorem active_at (a : Usize) (ha : a.val < Γ.row.active) : key.active.index_usize a ⦃ i => i.val = H.K.active[a.val]! ⦄ := by
  have h := c.active
  have l : key.active.val.length = Γ.row.active := by rw [← h.2.1, ← h.1]; simp
  step as ⟨i, hi⟩
  rw [hi, ← h.1, getElem!_pos _ _ (by simp; omega)]; simp [nats]
include hz hq
theorem tested_runs (seen : blocks.Seen) (hb : seen.call.b.val < H.Z.series * H.Z.blocks) (hk : seen.call.k.val < H.Z.attempts) (hl : seen.proofs.length < 2 ^ 16)
    (a : Usize) (ha : a.val < Γ.row.active) (x : Slice U8) (s : Bytes) :
    Runs (blocks.tested key z q seen a x) (test H O r seen.call.b.val seen.call.k.val (bytes x.val) a.val s).run fun o y => match o.1, y with
      | .Ok _, .ok v => v.2 = s ∧ Sound H O r seen.call.b.val seen.call.k.val a.val ∧ ∃ u w, IsProof H.Z u v.1 ∧ o.2 = { seen with proofs := w } ∧
          w.val = seen.proofs.val ++ [u]
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  have hw := c.c.words; have big := hw.max
  obtain ⟨-, zs, zb, za, -, -, f1, f2, f3, f4, f5, f6⟩ := id hz
  obtain ⟨-, ⟨pid, -⟩, tr, m2, m1, m3, -⟩ := id hq
  have lf : params.LEAF.val = 258 := by simp [params.LEAF]
  have lp : r.x.pid.length = 64 := by rw [← pid]; simp
  have bp : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  have dp : H.Z.depth ≤ 16 := by obtain ⟨n, -, h1, h2⟩ := spec_imp_exists (sizes_spec hw c.row hz).2.2.2.2.1; omega
  generalize eb : seen.call.b.val = b at hb ⊢
  generalize ek : seen.call.k.val = k at hk ⊢
  unfold blocks.tested test
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index]
  refine Runs.step (spec_mono (active_at c a ha) fun pa hpa => ?_)
  rw [run_bind]
  refine doing_bind (R := IsProof H.Z) (fun s => read_proof_spec hw c.row hz x s) s (fun pr y hpr => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have ⟨y1, y2, y4, _, _, y3, y5, _⟩ := hpr
  have lm : pr.masked.val.length = 311 := by rw [← y5, ← y4]; simp
  have lq : pr.path.val.length = H.Z.depth := by rw [← y3, ← y2]; simp
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with input_spec hw q.pool.pid (Array.make 2#usize [seen.call.b, pa]).to_slice (by simp) as ⟨blk, hblk⟩
  replace hblk : bytes blk.val = input r.x.pid [b, H.K.active[a.val]!] := by rw [hblk, pid]; simp [nats, eb, hpa]
  have bl : blk.val.length = 68 := by rw [← bytes_length, hblk, input_length, lp]; rfl
  refine Runs.step ?_; step as ⟨lv, hlv, _⟩
  refine Runs.step ?_; step with leaf_spec c.c.laws hw blk.deref seen.call.k pr.salt lv (by simp [Short, bl]) (by scalar_tac) as ⟨leaf, hleaf⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  rw [eb, zb] at hn hi
  have ib : i.val < H.Z.blocks := hi ▸ Nat.mod_lt _ bp
  have nb : n.val < H.Z.series := hn ▸ (Nat.div_lt_iff_lt_mul bp).2 hb
  have at1 : i.val * H.Z.attempts + k < H.Z.blocks * H.Z.attempts := (Nat.add_lt_add_left hk _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ ib)
  have at2 : H.Z.blocks * H.Z.attempts ≤ 2 ^ 16 := le_trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)) f6
  refine Runs.step (spec_mono (Usize.mul_spec (x := i) (y := z.attempts) (by rw [za]; omega)) fun i1 h1 => ?_)
  rw [za] at h1
  refine Runs.step (spec_mono (Usize.add_spec (x := i1) (y := seen.call.k) (by omega)) fun i2 h2 => ?_)
  refine Runs.step ?_; step with input_spec hw q.pool.pid (Array.make 2#usize [n, pa]).to_slice (by simp) as ⟨nm, hnm⟩
  replace hnm : bytes nm.val = input r.x.pid [b / H.Z.blocks, H.K.active[a.val]!] := by rw [hnm, pid]; simp [nats, hn, hpa]
  have nl : nm.val.length = 68 := by rw [← bytes_length, hnm, input_length, lp]; rfl
  refine Runs.step ?_; step with root_spec c.c.laws hw nm.deref (by simp [Short, nl]) leaf i2 pr.path.deref (by simp [lq]; omega) (by omega) as ⟨rt, hrt⟩
  have rl : q.roots.val.length = Γ.row.active := by rw [← m1]; simpa using congrArg List.length m2
  refine Runs.step ?_; step as ⟨rs, hrs⟩
  have er : rs.val.map (bytes ·.val) = (r.roots[a.val]!).2 := by
    have := congrArg (·[a.val]?) m2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show a.val < q.roots.val.length by omega),
      List.getElem?_eq_getElem (show a.val < r.roots.length by omega), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos r.roots _ (by omega), ← this, hrs]
  have rb : rs.val.length = H.Z.series := by
    rw [← (m3 r.roots[a.val]! (by rw [getElem!_pos r.roots _ (by omega)]; exact List.getElem_mem _)).2, ← er, List.length_map]
  refine Runs.step ?_; step as ⟨top, htop⟩
  have ts : rt = top ↔ climb (nodeOf (input r.x.pid [b / H.Z.blocks, H.K.active[a.val]!])) (2 ^ H.Z.depth + (b % H.Z.blocks * H.Z.attempts + k))
      (fix 64 (leafName (input r.x.pid [b, H.K.active[a.val]!]) k y.salt (y.masked.take 258))) (y.path.map (fix 64)) =
      Common.Prog.ret (fix 64 (r.roots[a.val]!).2[b / H.Z.blocks]!) := by
    have e1 : Pingo.dig leaf = fix 64 (leafName (input r.x.pid [b, H.K.active[a.val]!]) k y.salt (y.masked.take 258)) := by
      rw [Pingo.dig, fixed, hleaf, deref_val, hblk, ek, y1, hlv, ← y4, lf]; simp [ints, List.map_take]
    have e2 : pr.path.val.map Pingo.dig = y.path.map (fix 64) := by rw [← y2, List.map_map]; rfl
    have e3 : (r.roots[a.val]!).2[b / H.Z.blocks]! = bytes top.val := by
      rw [← er, getElem!_pos _ _ (by simp; omega), List.getElem_map, htop]; simp [hn]
    rw [deref_val, deref_val, hnm, e1, e2, h2, h1, hi, ek, Slice.length, deref_val, lq] at hrt
    rw [e3, ← fix_inj]
    exact ⟨fun h => hrt.trans (congrArg Common.Prog.ret h), fun h => Common.Prog.ret.inj (hrt.symm.trans h)⟩
  rw [Rust.array_ne, bind_tc_ok, run_bind, run_need]
  by_cases t : rt = top
  swap
  · rw [if_pos (by simpa using t), if_neg (mt ts.2 t)]; exact Runs.ok rfl
  rw [if_neg (by simpa using t), if_pos (ts.1 t)]
  refine Runs.step ?_; step as ⟨w, hw'⟩
  simp only [Option.bind_eq_bind, Option.bind_some]
  by_cases me : a = key.place
  · have : a.val = H.K.j := by rw [me, c.place]
    rw [if_pos me, if_neg (by simpa using this)]
    exact Runs.ok ⟨rfl, fun n => (n this).elim, pr, w, hpr, rfl, hw'⟩
  have ne : a.val ≠ H.K.j := fun e => me (UScalar.eq_of_val_eq (by rw [e, c.place]))
  rw [if_neg me, if_pos ne]
  have tw := c.c.meets.twist q.tr seen.call.b seen.call.k pa
  rw [tr, eb, ek, hpa] at tw
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind tw ?_
  rintro t _ ht ⟨rfl, -, hvoid, -⟩
  simp only [hvoid, bind_tc_ok, Function.comp, Option.bind_some]
  rw [run_bind, run_need]
  by_cases vo : O.void t = true
  · rw [if_pos vo, if_neg (by simp [vo])]; exact Runs.ok rfl
  rw [if_neg vo, if_pos (by simpa using vo)]
  exact Runs.ok ⟨rfl, fun _ => ⟨t, ht, by simpa using vo⟩, pr, w, hpr, rfl, hw'⟩
theorem test_all_runs (seen : blocks.Seen) (hb : seen.call.b.val < H.Z.series * H.Z.blocks) (hk : seen.call.k.val < H.Z.attempts) (h0 : seen.proofs.val = [])
    (all : Slice (alloc.vec.Vec U8)) (hl : all.val.length = Γ.row.active) (s : Bytes) :
    Runs (blocks.test_all key z q seen all) (((owned all.val).zipIdx.mapM fun (y, a) => test H O r seen.call.b.val seen.call.k.val y a) s).run
      fun o y => match o.1, y with
      | .Ok _, .ok v => v.2 = s ∧ v.1.length = Γ.row.active ∧ (∀ a < Γ.row.active, Sound H O r seen.call.b.val seen.call.k.val a) ∧
          ∃ w, o.2 = { seen with proofs := w } ∧ List.Forall₂ (IsProof H.Z) w.val v.1
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  have f := c.c.facts
  unfold blocks.test_all blocks.test_all_loop
  rw [mapM_zipIdx, show (owned all.val).length = all.len.val by simp [owned]]
  refine mapM_on _ _ (fun ys s' (x : blocks.Seen × core.result.Result Unit Abort) => s' = s ∧ x.2 = .Ok () ∧
    (∀ a < ys.length, Sound H O r seen.call.b.val seen.call.k.val a) ∧ ∃ w, x.1 = { seen with proofs := w } ∧ List.Forall₂ (IsProof H.Z) w.val ys)
    (fun e x => x.2 = .Err e) _ _ _ _ ⟨rfl, rfl, by simp, seen.proofs, rfl, by rw [h0]; exact .nil⟩ ?_ ?_ ?_
  · rintro a it it' ⟨_, _⟩ ys s ha e ly ⟨rfl, rfl, h1, w, rfl, h2⟩
    have ha : a.val < all.val.length := by simpa using ha
    simp only [blocks.test_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    refine Runs.step ?_; step as ⟨v, hv⟩
    have run := tested_runs c hz hq { seen with proofs := w } hb hk (by have := h2.length_eq; simp; omega) a (by omega) v.deref s
    rw [deref_val, show bytes v.val = (owned all.val)[a.val]! by rw [hv, getElem!_pos _ _ (by simpa [owned] using ha)]; simp [owned]] at run
    rw [← Refine.Pingo.An.bind_some (test H O r _ _ _ _ s).run]
    refine Runs.bind run ?_
    rintro ⟨o | o, sn⟩ (y | y) - ho <;> first | exact ho.elim | refine Runs.ok ⟨_, rfl, ?_⟩
    · obtain ⟨g1, g2, u, w', g3, g4, g5⟩ := ho
      refine ⟨g1, rfl, fun i hi => ?_, w', g4, by rw [g5]; exact List.rel_append h2 (.cons g3 .nil)⟩
      by_cases e : i = a.val
      · exact e ▸ g2
      · exact h1 i (by simp at hi; omega)
    · exact congrArg _ ho
  · rintro e ⟨sn, _⟩ a ha rfl
    refine index_loop _ (fun _ x => x = (sn, .Err e)) _ _ _ _ ha rfl ?_ ?_
    · rintro i it it' _ - e rfl
      simp [blocks.test_all_loop.body, e, core.result.Result.is_ok]
    · rintro it it' _ e rfl
      simp [blocks.test_all_loop.body, e]
  · rintro it it' ⟨_, _⟩ ys _ e ly ⟨rfl, rfl, h1, w, rfl, h2⟩
    simp only [blocks.test_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have ly : ys.length = Γ.row.active := by simpa [hl] using ly
    exact ⟨_, rfl, rfl, ly, ly ▸ h1, w, rfl, h2⟩

end Refine.PingoHelped.Ahead
