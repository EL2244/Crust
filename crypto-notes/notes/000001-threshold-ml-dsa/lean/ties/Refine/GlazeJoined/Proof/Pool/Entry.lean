import Refine.GlazeJoined.Proof.Pool.List
/-! # The entry of List, and Toss -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

variable [X : glaze_joined.Ext] (w : Wide) {a : Ask} (ok' : Sane a) {x : listing.Lister} {m : Member}
/-- List after the pads. -/
def after (a : Ask) (m : Member) (sid : Bytes) (e : List F) (mu : List Four) : Option Member := do
  let f := stream cshake "glaze-joined/list" [m.coins, sid, two m.key.id]
  let (nu, i) ← drawF f 4 (a.secret + 32)
  let r := { m.pool with sid, e, mu, nu := four nu, seeds := (List.range a.blocks).map fun b => read f (i + 32 * b) 32 }
  let (nodes, caps, leaves) := (← (List.range a.blocks).mapM (m.block cshake a r)).unzip.map id List.unzip
  let m := { m with secret := read f 0 a.secret, keySeed := read f a.secret 32, pool := { r with caps, leaves } }
  pure { m with entry := nodes.flatten ++ (← commitKey cshake a.L m.keyBlock) ++ tossCommit cshake sid m.key.id m.secret }
omit X in
theorem listing_eq (sid e mu) : m.listing cshake a sid e mu = m.padded cshake a sid e mu >>= fun y => after a m sid y.1 y.2 := rfl
omit X in
theorem digest_length (l : String) (p : List Bytes) : (digest cshake l p).length = 64 := Glaze.Argument.read_length ..
theorem key_block : listing.KEY_BLOCK.val = 2 ^ 32 - 1 := by unfold listing.KEY_BLOCK; rfl
theorem open_slice_eq {T} (i : core.marker.Copy T) (s : Slice T) : ct.open_slice i s = ok () := rfl
include w ok'
/-- The loop over the blocks. -/
theorem blocks_runs (h : Base a x m) (le : x.pool.e.val.length = 4 * a.quartets ∧ x.pool.mu.val.length = a.quartets)
    (none' : x.pool.caps.val = [] ∧ x.pool.leaves.val = []) (r : Ready)
    (hr : (r.sid, r.party, r.seeds, r.nu, r.e, r.mu) = let p := readyOf x.pool; (p.sid, p.party, p.seeds, p.nu, p.e, p.mu)) (v : alloc.vec.Vec U8) (hv : v.val = []) :
    let s := x.setting
    Runs (listing.Lister.impl.list_loop ⟨0#usize, s.blocks⟩ s.set s.group s.«name» s.blocks s.per_block s.threshold s.layout s.secret s.tossed x.place x.turn
      x.kappa x.coins x.secret x.key_seed x.early x.roots x.entry x.list x.digest x.pool v) ((List.range a.blocks).mapM (m.block cshake a r)) fun y z =>
      ∃ c l e, y = (s.set, s.group, s.«name», s.blocks, s.per_block, s.threshold, s.layout, s.secret, s.tossed, x.place, x.kappa, x.coins, x.secret,
        x.key_seed, x.early, x.roots, x.list, x.digest, { x.pool with caps := c, leaves := l }, e) ∧ text e = (z.map (·.1)).flatten ∧
        e.val.length = a.L.block.hash * a.blocks ∧ owned c.val = z.map (·.2.1) ∧ owned l.val = z.map (·.2.2) ∧ z.length = a.blocks ∧
        ∀ y ∈ z, y.2.2.length = a.per * a.L.block.hash := by
  intro s
  have big : Usize.max = 2 ^ 64 - 1 := w
  have eh := h.setting.layout.block.hash; have := ok'.entry; have := ok'.blocks; have := ok'.hash.1
  unfold listing.Lister.impl.list_loop
  rw [List.range_eq_range']
  refine runs_each _ _ (fun y z => ∃ c l e, y = (s.set, s.group, s.«name», s.blocks, s.per_block, s.threshold, s.layout, s.secret, s.tossed, x.place, x.turn,
    x.kappa, x.coins, x.secret, x.key_seed, x.early, x.roots, x.entry, x.list, x.digest, ({ x.pool with caps := c, leaves := l } : pool.Ready), e) ∧
    text e = (z.map (·.1)).flatten ∧ e.val.length = a.L.block.hash * z.length ∧ owned c.val = z.map (·.2.1) ∧ owned l.val = z.map (·.2.2) ∧
    ∀ y ∈ z, y.2.2.length = a.per * a.L.block.hash) _ 0#usize s.blocks _ (by simpa using h.setting.blocks.symm) _
    ⟨_, _, _, rfl, by simp [text, hv], by simp [hv], by simp [owned, none'.1], by simp [owned, none'.2], nofun⟩ ?_ ?_
  · rintro i it it' _ t hi ht e ⟨c, l, y, rfl, p1, p2, p3, p4, p5⟩
    have lc : c.val.length = t.length := by simpa [owned] using congrArg List.length p3
    have ll : l.val.length = t.length := by simpa [owned] using congrArg List.length p4
    simp only [listing.Lister.impl.list_loop.body, e, bind_tc_ok]
    rw [← Option.map_id' (x := m.block ..)]
    refine Runs.map (block_runs w ok' (x := { x with pool := { x.pool with caps := c, leaves := l } }) { h with kept := { h.kept with } } le
      (by dsimp only; omega) i (by simp at hi; omega) r hr) ?_
    rintro ⟨d, _⟩ z - ⟨q1, q2, q3, c', l', rfl, q4, q5⟩
    have room : a.L.block.hash * (t.length + 1) ≤ a.L.block.hash * a.blocks := Nat.mul_le_mul_left _ ht
    dsimp only [Std.uncurry_apply_pair]
    refine spec_bind (head_spec q1 (n := x.setting.layout.block.digest) (q2.trans eh.symm) (by omega)) fun u ⟨u1, u2⟩ => spec_bind (extend_spec y u (by rw [mul_add] at room; omega)) fun y' hy' => ?_
    refine (spec_ok _).2 ⟨_, rfl, c', l', y', rfl, by simp [text, hy', ← p1, u1], by simp [hy', p2, u2, eh, mul_add], by simp [q4, p3], by simp [q5, p4], fun k hk => ?_⟩
    exact (List.mem_append.1 hk).elim (p5 k) fun q => List.mem_singleton.1 q ▸ q3
  · rintro it it' _ t e ht ⟨c, l, y, rfl, p1, p2, p3, p4, p5⟩
    simp only [listing.Lister.impl.list_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, c, l, y, rfl, p1, ht ▸ p2, p3, p4, ht, p5⟩
theorem list_runs (h : Fresh a x m) (sid : Digest) (y : listing.Shares) (le : y.e.val.length = 4 * a.quartets ∧ y.mu.val.length = a.quartets)
    (hw : Words y.e.val ∧ Quads y.mu.val) : Runs (listing.Lister.impl.list x sid y) (after a m (bytes sid.val) (y.e.val.map fp) (y.mu.val.map fourOf)) fun r m' =>
      ∃ v, r.1 = .Ok v ∧ text v = m'.entry ∧ m'.entry.length = a.entry ∧ AtToss a r.2 m' ∧ m'.key = m.key := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have s := h.base.setting; have := ok'.quartets; have := ok'.entry; have := ok'.hash.2; have := ok'.secret
  have ep := h.base.kept.party; have ek := s.layout.key.hash
  unfold listing.Lister.impl.list after
  simp only [take_eq x h.turn, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (quartets_spec w ok' s) fun q hq => ?_)
  rw [if_pos (UScalar.eq_of_val_eq (by simp [le.2, hq]))]
  refine Runs.step (spec_mono (P₀ := fun b : Bool => b = true) (spec_bind (Usize.mul_spec (by simp; omega)) fun q4 h4 => (spec_ok _).2
    (decide_eq_true (UScalar.eq_of_val_eq (by simp [le.1, h4, hq])))) fun b eb => ?_)
  simp only [eb, decide_true, check_is, asks, bind_tc_ok, if_true, s.tossed, if_false, Std.lift, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, LawfulMonad.bind_assoc]
  refine Runs.step (spec_mono (Glaze.draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, h.coins, ep] at hd
  refine Runs.bind (draw_runs w ok' (x := { x with turn := .Over }) h.secret h.base.kept.seeds s.blocks sid d hd) ?_
  rintro _ ⟨nu, i⟩ - ⟨c, sc, k, v, n, rfl, p1, p2, p3, p4, p5⟩
  simp only [core.mem.swap, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (entry_spec w ok' s) fun en hen => ?_)
  let x' : listing.Lister := { x with turn := .Over, coins := c, secret := sc, key_seed := k, pool := { x.pool with sid := sid, seeds := v, nu := n, e := y.e, mu := y.mu } }
  have lv : v.val.length = a.blocks := by simpa [strs] using congrArg List.length p5
  have hx' : Base a x' m := { h.base with kept := { h.base.kept with seeds := lv, nu := p3, e := hw.1, mu := hw.2 } }
  have pl := h.pool
  simp only [readyOf, Ready.mk.injEq] at pl
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, -, f17, f18, f19⟩ := pl
  refine Runs.bind (blocks_runs w ok' hx' le ⟨h.empty.1, h.empty.2.1⟩ _ (by simp only [readyOf, x', p4, p5, f5]) _ rfl) ?_
  rintro _ z - ⟨cs, ls, e, rfl, q1, q2, q3, q4, q5, q6⟩
  simp only [Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (context_spec _ _ _) fun ctx hc => ?_)
  let B : relation.Block := ⟨x.setting.layout, ctx, k, x.kappa, n⟩
  have c1 := ((keyBlocks (w64 w) a.L (Array.repeat 4#usize (Array.repeat 128#usize glaze_proof.field.Fp.ZERO)) (fun y hy => by
    simp only [Array.repeat_val, List.mem_flatMap] at hy
    obtain ⟨_, h1, h2⟩ := hy
    rw [List.eq_of_mem_replicate h1, Array.repeat_val] at h2
    exact List.eq_of_mem_replicate h2 ▸ Glaze.zero_canon)).1 B ⟨s.layout, p3⟩).1
  simp only [blockOf, B, hc, key_block, ep, p2, h.base.kappa, p4] at c1
  refine Runs.bind c1 fun dk y' ey hk => ?_
  have lk : y'.length = a.L.key.hash := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ey; exact short_length ..
  have ls' : sc.val.length = a.secret := by simpa [text, Mldsa.read] using congrArg List.length p1
  refine Runs.some (spec_bind (head_spec hk (n := x.setting.layout.key.digest) (lk.trans ek.symm) (by omega)) fun u ⟨u1, u2⟩ => spec_bind (extend_spec e u (by omega)) fun e2 he2 => ?_)
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  refine spec_bind (commitment_spec sid _ _ (by show sc.val.length < _; omega)) fun cm hcm => spec_bind (extend_spec e2 _ (by simp [he2]; omega)) fun e3 he3 => ?_
  simp only [open_slice_eq, bind_tc_ok, Rust.vec_clone]
  have t3 : text e3 = (z.map (·.1)).flatten ++ y' ++ tossCommit cshake (bytes sid.val) m.key.id (text sc) := by
    rw [text, he3, he2, bytes_append, bytes_append, to_slice_val, hcm, ep, u1, ← q1]; rfl
  rw [p1] at t3
  have lc : cs.val.length = a.blocks := by simpa [owned, q5] using congrArg List.length q3
  have ll : ls.val.length = a.blocks := by simpa [owned, q5] using congrArg List.length q4
  refine (spec_ok _).2 ⟨_, rfl, by simpa using t3, ?_, ⟨⟨{ hx' with kept := { hx'.kept with } }, ⟨lc, ⟨ll, fun t ht => ?_⟩, le.1, le.2⟩, rfl, ?_, h.empty.2.2.2⟩,
    h.empty.2.2.1, p2, by simpa using t3, p1, by simp [Mldsa.read]⟩, trivial⟩
  · have := congrArg List.length t3
    simp only [List.unzip_fst, Prod.map_fst, id] at this ⊢
    rw [← this, text, bytes_length, he3, he2]; simp [q2, u2, ek, Ask.entry, add_assoc]
  · have mem : bytes t.val ∈ owned ls.val := List.mem_map_of_mem ht
    rw [q4] at mem
    obtain ⟨b, hb, e⟩ := List.mem_map.1 mem
    rw [← q6 b hb, e, bytes_length]
  · simp only [readyOf, x', f2, f3, f4, f5, f6, f7, f8, f9, f12, f13, f14, f15, p4, p5, q3, q4, List.unzip_snd, Prod.map_snd, List.unzip_fst, List.map_map]
    rfl
theorem toss_spec (h : AtToss a x m) (y : Slice U8) (dg : Digest) : x.toss y dg ⦃ r => Ends (fun v m' => text v = m'.secret ∧ m'.secret.length = a.secret ∧
    AtLink a r.2 m' ∧ m'.key = m.key) r.1 (m.toss a (bytes y.val) (bytes dg.val)) ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := h
  have s := h.base.setting; have := ok'.entry; have := ok'.few; have seat := h.base.seat; have ls := s.len
  have room : a.set.length * a.entry ≤ 128 * 2 ^ 23 := Nat.mul_le_mul ok'.few.2 ok'.entry.2
  have room' : a.entry * (x.place.val + 1) ≤ a.set.length * a.entry := by rw [mul_comm]; exact Nat.mul_le_mul_right _ seat
  unfold listing.Lister.toss Member.toss
  simp only [take_eq x h.turn, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (entry_spec w ok' s) fun en hen => spec_bind (Usize.mul_spec (by simp [ls, hen]; omega)) fun t ht => ?_
  have ht : t.val = a.set.length * a.entry := by simpa [ls, hen] using ht
  by_cases c : y.length = a.set.length * a.entry
  swap
  · have : ¬ y.len = t := fun e => c (by rw [← ht, ← e]; simp)
    simp only [this, decide_false, check_is, asks, bind_tc_ok, if_false, demand, MoulinUnaided.Wire.check, bytes_length, c, err_bind]
    exact (spec_ok _).2 rfl
  have : y.len = t := UScalar.eq_of_val_eq (by simp [ht, ← c])
  simp only [this, decide_true, check_is, asks, bind_tc_ok, if_true, demand, MoulinUnaided.Wire.check, bytes_length, c, ok_bind]
  rw [mul_add] at room'
  refine spec_bind (Usize.mul_spec (by rw [hen]; omega)) fun i hi => spec_bind (Usize.add_spec (by simp; omega)) fun j hj =>
    spec_bind (Usize.mul_spec (by simp [hen, hj, mul_add]; omega)) fun k hk => ?_
  rw [hen] at hi; simp only [hen, hj, mul_add] at hk
  refine spec_bind (piece (by simp at hk; omega)) fun u ⟨hu, _⟩ => spec_bind (same_spec _ _) fun b hb => ?_
  rw [← bytes_inj, hu, deref_val, show bytes x.entry.val = m.entry from h3, show k.val - i.val = a.entry by simp at hk; omega, hi,
    ← cut_at _ _ _ seat, h.base.place] at hb
  cases b <;> simp only [asks, bind_tc_ok, if_true, if_false]
  · rw [if_neg fun q => absurd (hb.2 q) nofun]; exact (spec_ok _).2 rfl
  rw [if_pos (hb.1 rfl)]
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (to_vec_spec _) fun sc hsc => ?_
  simp only [open_slice_eq, bind_tc_ok]
  exact (spec_ok _).2 ⟨by rw [text, hsc, deref_val]; exact h4, h5, ⟨⟨{ h.base with }, h.full, rfl, h.pool, h.links⟩, h1, h2, congrArg bytes hv,
    by simpa using c, rfl⟩, rfl⟩

end Refine.GlazeJoined.Pooled.Sn
