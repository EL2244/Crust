import Refine.PingoHelped.Proof.Ahead.Block
import Refine.PingoHelped.Proof.Steps.Commit
/-! # Helpers ahead: Commit -/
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
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live}
open Refine.Pingo.Cm

omit [glaze_helped.Ext] in
theorem cells_eq : @blocks.Pool.commit_loop0_loop0 = @glaze_helped.session.Pool.commit_loop0_loop0 := rfl
omit [glaze_helped.Ext] in
theorem first_eq : @blocks.Pool.commit_loop0_loop1 = @glaze_helped.session.Pool.commit_loop0_loop1 := rfl
theorem main_loop {K : Signer Γ} (c : PingoHelped.Ctx key K O live) (tr : Digest) (b party n : Usize) (hp : party.val = K.party K.j) (t : glaze_helped.key.Turn) (m : ℕ)
    (ht : key.turns.val[m]? = some (some t)) (l : List (latent.Fixed × Bytes)) (hn : n.val = l.length) (hl : l.length < 2 ^ 16)
    (fixed : alloc.vec.Vec latent.Fixed) (hf : fixed.val = l.map (·.1)) (hi : ∀ z ∈ l, ∃ f i j, O.fix f i = some (z.1, j)) (f : Flow) (d) (hd : Gives d f 48)
    (pad : ℕ → ℕ) (hpad : ∀ i, pad i < 1024) (cells) (latents) (h0 : PingoHelped.Cm.After K O (bytes tr.val) b.val l pad 0 cells.val [] [] latents.val []) :
    Runs (blocks.Pool.commit_loop0 ⟨0#usize, n⟩ tr b key.group.val party t fixed d cells (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) latents)
      (l.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
        let w ← O.twist (bytes tr.val) b.val z.2 (K.party K.j)
        let x ← O.latent z.1.1 w f y.2
        let n ← O.nonce m x.1 f x.2
        pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, x.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
      fun r y => PingoHelped.Cm.After K O (bytes tr.val) b.val l pad l.length r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val y.1 := by
  unfold blocks.Pool.commit_loop0
  refine Runs.zip_loop l _ _ (fun k s y => Gives s.1 f y.2 ∧
    PingoHelped.Cm.After K O (bytes tr.val) b.val l pad k s.2.1.val s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.val y.1) _ n hn _ _ ⟨hd, h0⟩ ?_ ?_
  · rintro k it it' ⟨d, cells, void, nonces, latents⟩ ⟨y, i⟩ hk e ⟨g, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    dsimp only at g a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
    simp only [blocks.Pool.commit_loop0.body, e, bind_tc_ok, cells_eq, first_eq]
    refine Runs.bind (hp ▸ c.meets.twist tr b k party) ?_
    rintro w _ hw ⟨rfl, -, s2, -⟩
    have big := @usize_big
    refine Runs.step ?_
    have lf : k.val < fixed.val.length := by simpa [hf] using hk
    step as ⟨x, ex⟩
    obtain rfl : x = l[k.val].1 := by simp [ex, hf]
    have dw : O.Drew l[k.val].1 w := ⟨hi _ (List.getElem_mem hk), _, _, _, _, hw⟩
    refine Runs.bind (c.meets.latent d f i _ w g dw) ?_
    rintro ⟨x, d1⟩ ⟨_, i1⟩ hx ⟨rfl, g1, l1, l2, l3, l4, l5⟩
    dsimp only at g1 l1 l2 l3 l4 l5 ⊢
    refine Runs.step ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice I128) x.g ⟨256#usize⟩ ⦃ s => s.val = x.g.val.take 256 ⦄ := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [if_pos (by simp only [alloc.vec.Vec.length] at l1; show 256 ≤ x.g.val.length; omega)]
      simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
    refine spec_mono cut fun s es => ?_
    refine Runs.bind (c.meets.nonce d1 f i1 m t x s g1 ht es ⟨_, w, f, i, i1, dw, hx⟩) ?_
    rintro ⟨z, d2⟩ ⟨⟨y1, y2⟩, i2⟩ - ⟨g2, n1, n2, n3, n4, n5⟩
    dsimp only at g2 n1 n2 n3 n4 n5 ⊢
    refine Runs.some ?_
    step with Nm.cells_val as ⟨q, eq⟩
    have small : ∀ i < cells.val.length, (cells.val.val[i]!).val < 1024 := fun i hi => by
      rw [a8 i (a6 ▸ hi)]; split
      · exact Nat.mod_lt _ (by norm_num)
      · exact hpad i
    step with PingoHelped.Cm.cells_loop c.words q eq cells k z n2 (by omega) (by rw [a6]; exact Nat.mul_le_mul_right _ hk) small as ⟨cells1, z', b0, b1, b2⟩
    subst b0
    step as ⟨first, e1⟩
    step with PingoHelped.Cm.first_loop z' n1 n3 first (by rw [e1]; rfl) as ⟨first1, e2⟩
    rw [s2, bind_tc_ok]
    have lv : void.val.length = k.val := by simp [a3, a1]
    have ll : latents.val.length = k.val := by simp [a4, a1]
    have ln : nonces.val.length = k.val := a5.length_eq.trans a1
    step as ⟨void1, v1⟩
    step as ⟨latents1, v2⟩
    step as ⟨nonces1, v3⟩
    have l6 : y2.length = 1536 := by rw [← n4, Refine.Pingo.Cm.flat_length]; simp only [alloc.vec.Vec.length] at n2; omega
    refine ⟨_, rfl, g2, by simp [a1], ?_, by simp [v1, a3], by simp [v2, a4], ?_, b1.trans a6, by simp [a7, l6]; omega, fun j hj => ?_, fun j u hu => ?_⟩
    · rw [List.map_append, a2, List.take_succ_eq_append_getElem hk]; rfl
    · rw [v3]; exact List.rel_append a5 (.cons (n5 ▸ e2) .nil)
    · rw [b2 j (a6 ▸ hj), a8 j hj, List.flatMap_append, List.flatMap_singleton, n4]
      by_cases c1 : j < k.val * 1536
      · rw [if_neg (by omega), if_pos c1, if_pos (c1.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [a7]; exact c1),
          ← List.getElem!_eq_getElem?_getD]
      by_cases c2 : j < (k.val + 1) * 1536
      · rw [if_pos ⟨by omega, c2⟩, if_neg c1, if_pos c2, List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega),
          ← List.getElem!_eq_getElem?_getD, a7]
      · rw [if_neg (by omega), if_neg c1, if_neg c2]
    · by_cases c1 : j < y.length
      · exact a9 j u (by rwa [List.getElem?_append_left c1] at hu)
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
        split_ifs at hu with c2
        cases hu
        obtain rfl : j = k.val := by omega
        exact ⟨w, f, i, i1, hp ▸ hw, trivial, l2, l3, l4, rfl, l1, l5⟩
  · rintro it it' ⟨d, cells, void, nonces, latents⟩ y e h
    simp only [blocks.Pool.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

variable (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
theorem commit_step (x : Slice U8) (fresh) : Runs (blocks.Pool.commit p x fresh)
    (Holder.blocking (fun r _ => r) (H.commit O · · (bytes fresh.val)) (bytes x.val) s) (Gave (Stands key H O live)) := by
  unfold blocks.Pool.commit
  rw [Cm.arc, bind_tc_ok, h.1]
  obtain ⟨ready, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have := unready h e (fun r _ => r) (H.commit O · · (bytes fresh.val)) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hs⟩ := h.ready e
  rw [e]
  refine block_frame h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r s hb l es ls hu hr hused
  have hq : bytes q.pool.pid.val = y.x.pid := hr.2.1.1
  have ht : bytes q.tr.val = y.tr := hr.2.2.1
  have lq : q.pool.blocks.val.length = H.Z.series * H.Z.blocks := hr.lengths.1
  have sg : H.K.j.val < Γ.row.active := hr.1
  obtain ⟨-, -, -, z4, -, z6, -⟩ := h.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.x.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok rfl | skip
  rename_i seed _
  obtain rfl := hu
  have hw := c.c.words
  have mx := hw.max
  simp only [Holder.commit, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  simp only [branch_ok, bind_tc_ok, Cm.arc, Option.bind_eq_bind, Option.bind_some, run_bind, run_orElse]
  refine Runs.step (spec_mono c.c.party_spec fun party hp => ?_)
  replace hp : party.val = H.party := hp
  refine Runs.step (spec_mono (turn_zero c) fun r4 h4 => ?_)
  rcases hp4 : H.K.part 0 with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | a <;> first | exact h4.elim | skip
  · cases h4
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.elim_some, Option.bind_some, run_bind, run_orElse, run_ends, Option.bind_eq_bind]
  refine Runs.step ?_
  step as ⟨a, ha⟩
  subst ha
  rw [Option.bind_map]
  refine Runs.bind (hq ▸ fix_runs c.c q.pool.pid b seed.val p.z.attempts z4) ?_
  rintro ⟨fixed, salts⟩ l hfx ⟨f1, f2, f3, f4⟩
  dsimp only at f1 f2
  simp only [Function.comp, run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
  rw [show glaze_helped.session.DRAW_COMMIT = 5#u8 by simp [glaze_helped.session.DRAW_COMMIT]]
  refine Runs.step (spec_mono (draws_spec c.c q.pool.pid b 5#u8 fresh) fun d hd => ?_)
  rw [hq, show byte 5#u8 = 5 from rfl] at hd
  simp only [zeroize.Zeroizing.new, Cm.deref_mut, bind_tc_ok, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, ct.open]
  refine Runs.step (spec_mono (Glaze.fill_spec d _ hd) ?_)
  rintro ⟨d1, s1⟩ ⟨g1, g2, g3⟩
  have l48 : (Array.repeat 48#usize 0#u8).to_slice.length = 48 := by simp
  rw [l48] at g1 g2 g3
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (input_spec hw q.pool.pid _ (by simp)) fun v hv => ?_)
  have hv : bytes (alloc.vec.Vec.deref v).val = input y.x.pid [b.val, H.party] := by simpa [nats, hq, hp] using hv
  have lp : y.x.pid.length = 64 := by rw [← hq]; simp
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input, lp, two] using congrArg List.length hv
  have na : p.z.attempts.val = l.length := z4.trans f3.symm
  have ll : l.length < 2 ^ 16 := f3 ▸ c.c.size
  refine Runs.step (spec_mono (commit_spec c.c.laws hw _ _ p.z.attempts (by unfold Short; omega) (by omega)) ?_)
  rintro ⟨cm, cells⟩ ⟨c1, c2⟩
  have sd : bytes ((Array.repeat 48#usize 0#u8).from_slice s1).val = read (H.key.draws y.x.pid b.val 5 (bytes fresh.val)) 0 48 := by
    rw [Glaze.back_val _ _ g1, g2]
  simp only [uncurry_apply_pair]
  rw [hv, sd] at c1 c2
  generalize read (H.key.draws y.x.pid b.val 5 (bytes fresh.val)) 0 48 = sdv at *
  generalize hnm : input y.x.pid [b.val, H.party] = nm at *
  have lc : cells.val.length = l.length * 1536 := by simpa [nats, na] using congrArg List.length c2
  rw [← ht]
  refine Runs.bind (main_loop c.c q.tr b party _ hp t _ h4 l na ll fixed f1 (PingoHelped.Cm.fixes_mem (K := H.key) hfx) _ d1 g3 (cellPad nm sdv) (fun i => Nat.mod_lt _ (by norm_num))
    ⟨cells⟩ _ ⟨rfl, rfl, rfl, rfl, .nil, lc, rfl, fun i hi => ?_, by simp⟩) ?_
  · have := congrArg (·[i]?) c2
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (lc ▸ hi), List.getElem?_range (na ▸ hi), Option.map_some] at this
    rw [if_neg (by omega), getElem!_pos cells.val i (lc ▸ hi)]
    exact Option.some.inj this
  rintro ⟨cells2, void, nonces, latents⟩ ⟨z, iz⟩ - ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
  refine Runs.some ?_
  step with input_spec hw q.pool.pid as ⟨w, hw1⟩
  have hw1 : bytes (alloc.vec.Vec.deref w).val = input y.x.pid [b.val] := by simpa [nats, hq] using hw1
  have lw : (alloc.vec.Vec.deref w).length = 66 := by simpa [input, lp, two] using congrArg List.length hw1
  have a17 : Γ.row.active ≤ 17 := c.c.facts.2.1.trans c.c.facts.2.2.2.1
  step with ((locks c.c.laws hw _ _ _ _ _ _ _ c.c.isKey.group.row.2.2 c.c.isKey.seeds).2 (alloc.vec.Vec.deref w) (by omega)).1 p.z.signers key.place p.z.attempts
    (by rw [z6, c.place]; exact sg) (by omega) (by omega) as ⟨sums, hsums⟩
  step with Nm.cell_bytes_val as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i4) cm.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨out1, ho1⟩
  have cs : nats cells2.val.val = (z.flatMap (·.2)).mapIdx fun i c => (cellPad nm sdv i + c) % 1024 := by
    refine List.ext_getElem (by simpa [nats, a7] using a6) fun i h1 h2 => ?_
    have hi : i < l.length * 1536 := by simpa [a7] using h2
    have := a8 i hi
    rw [if_pos hi, getElem!_pos cells2.val.val i (by simpa [nats] using h1), getElem!_pos _ i (by omega)] at this
    simpa [nats] using this
  have l2 : (alloc.vec.Vec.deref cells2.val).length = l.length * 1536 := by simpa using a6
  have sm : ∀ u ∈ (alloc.vec.Vec.deref cells2.val).val, u.val < 2 ^ (10#u32 : U32).val := fun u hu => by
    have : u.val ∈ nats cells2.val.val := List.mem_map_of_mem (by simpa using hu)
    rw [cs, List.mem_mapIdx] at this
    obtain ⟨i, _, e⟩ := this
    rw [← e]; exact Nat.mod_lt _ (by norm_num)
  step with pack_spec hw 10#u32 (by simp) (alloc.vec.Vec.deref cells2.val) out1 sm
    (by rw [l2]; simp [ho1, alloc.vec.Vec.with_capacity]; omega) as ⟨out2, ho2⟩
  step as ⟨_, back, _, hb1⟩
  subst hb1
  refine ⟨out2, _, _, rfl, ?_, alloc.vec.Vec.set_val_eq .., ?_⟩
  · rw [ho2, ho1, l2, List.length_mapIdx, a7, ← cs]; simp [c1, alloc.vec.Vec.with_capacity]
  refine ⟨⟨by simp [a1, f3], ?_, ?_, by simp [a3], by simp [a4], ?_, ?_, ?_⟩, sd, c1⟩
  · rw [f1, ← List.take_length (l := l), ← a2]; simp
  · rw [f2, ← List.take_length (l := l), ← a2]; simp
  · exact List.forall₂_map_right_iff.2 a5
  · rw [hsums, hw1, z6, c.place, na, f3]; rfl
  · intro k u hu
    rw [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨w, -, -, -, g1, -, g2⟩ := a9 k u hu
    refine ⟨f4 (u.1.fixed, u.1.salt) ?_, w, ht ▸ g1, g2⟩
    rw [← List.take_length (l := l), ← a2]
    exact List.mem_map_of_mem (f := fun z : Attempt × List ℕ => (z.1.fixed, z.1.salt)) (List.mem_of_getElem? hu)

end Refine.PingoHelped.Ahead
