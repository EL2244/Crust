import Refine.GlazeJoined.Proof.Pool.Pad
import Refine.GlazeJoined.Proof.Prove
import Refine.GlazeJoined.Proof.KeyBlock
/-! # List in src/listing.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

theorem fold_mapM {α β : Type} (f : α → Option β) (l : List α) (t : List β) :
    l.foldlM (fun t i => (f i).map fun y => t ++ [y]) t = (l.mapM f).map (t ++ ·) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    cases f a with
    | none => rfl
    | some y => refine (ih _).trans ?_; cases l.mapM f <;> simp
/-- A loop that adds one value at each number. -/
theorem runs_each {σ β γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (f : ℕ → Option β) (R : σ → List β → Prop) (post : γ → List β → Prop)
    (a b : Usize) (n : ℕ) (hn : a.val + n = b.val) (s : σ) (h0 : R s [])
    (hs : ∀ (i : Usize) it it' s t, i.val = a.val + t.length → t.length < n → nextOf it = ok (some i, it') → R s t →
      Runs (body (it, s)) (f i.val) fun r y => ∃ s', r = .cont (it', s') ∧ R s' (t ++ [y]))
    (hd : ∀ it it' s t, nextOf it = ok (none, it') → t.length = n → R s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y t ⦄) :
    Runs (loop body (⟨a, b⟩, s)) ((List.range' a.val n).mapM f) post := by
  have := Glaze.Runs.index_loop body (fun t i => (f i).map fun y => t ++ [y]) (fun k s t => k = a.val + t.length ∧ R s t) post a b s [] (by omega)
    ⟨rfl, h0⟩ (fun i it it' s t _ hi e h => ?_) fun it it' s t e h => hd it it' s t e (by omega) h.2
  · rwa [fold_mapM, show b.val - a.val = n by omega, show (fun x : List β => [] ++ x) = id from rfl, Option.map_id] at this
  · rw [← bind_pure (body _)]
    exact Runs.map (hs i it it' s t h.1 (by omega) e h.2) fun _ _ _ ⟨s', e, q⟩ => (spec_ok _).2 ⟨s', e, by simp [h.1]; omega, q⟩
theorem Quads.words {v : List Fours} (h : Quads v) : Words (v.flatMap (·.val)) := fun x hx => by
  obtain ⟨y, hy, m⟩ := List.mem_flatMap.1 hx; exact h y hy x m
theorem padded_used {n : ℕ} {v : List Digest} {l : List Bytes} (h : List.Forall₂ Padded v l) (hl : ∀ y ∈ l, y.length = n) :
    v.map (Glaze.Argument.used n) = l := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [List.map_cons, Padded.used' ⟨p, hl _ (.head _)⟩, ih fun y m => hl y (.tail _ m)]
theorem head_spec {d : Digest} {x : Bytes} (h : Padded d x) {n : Usize} (hn : x.length = n.val) (h64 : n.val ≤ 64) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) d ⟨n⟩ ⦃ s => bytes s.val = x ∧ s.val.length = n.val ⦄ := by
  step as ⟨s, hs, hl⟩
  exact ⟨(Glaze.Argument.head_of hs).trans (Padded.used' ⟨h, hn⟩), hl⟩
variable [X : glaze_joined.Ext] (w : Wide) {a : Ask} (ok' : Sane a) {x : listing.Lister} {m : Member}
include w ok'
theorem block_runs (h : Base a x m) (le : x.pool.e.val.length = 4 * a.quartets ∧ x.pool.mu.val.length = a.quartets)
    (few : x.pool.caps.val.length < 2 ^ 31 ∧ x.pool.leaves.val.length < 2 ^ 31) (b : Usize) (hb : b.val < a.blocks) (r : Ready)
    (hr : (r.sid, r.party, r.seeds, r.nu, r.e, r.mu) = let p := readyOf x.pool; (p.sid, p.party, p.seeds, p.nu, p.e, p.mu)) :
    Runs (x.block b) (m.block cshake a r b.val) fun y z => Padded y.1 z.1 ∧ z.1.length = a.L.block.hash ∧ z.2.2.length = a.per * a.L.block.hash ∧
      ∃ c l, y.2 = { x with pool := { x.pool with caps := c, leaves := l } } ∧ owned c.val = owned x.pool.caps.val ++ [z.2.1] ∧
        owned l.val = owned x.pool.leaves.val ++ [z.2.2] := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have s := h.setting; have hp := ok'.per; have := ok'.attempts; have := ok'.quartets; have hh := ok'.hash.1
  have room : (b.val + 1) * a.per ≤ a.blocks * a.per := Nat.mul_le_mul_right _ hb
  have eh := s.layout.block.hash
  have split : (b.val + 1) * a.per = b.val * a.per + a.per := by ring
  have := ok'.blocks
  simp only [readyOf, Prod.mk.injEq] at hr
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
  have swap {α β γ δ : Type} (A : Option α) (B : Option β) (C : β → Option γ) (f : α → γ → δ) :
      (A >>= fun p => B >>= fun q => C q >>= fun t => pure (f p t)) = B >>= fun q => C q >>= fun t => A.map (f · t) := by
    cases A <;> cases B <;> simp <;> (rename_i q; cases C q <;> rfl)
  unfold listing.Lister.block Member.block
  simp only [Std.lift, bind_tc_ok, s.tossed, Bool.false_eq_true, if_false]
  rw [swap _ _ _ fun (p : Bytes × Bytes) (l : List Bytes) => (blockNode cshake a.L.block.hash (context r.sid r.party b.val) p.1
    (Glaze.root (levels (leafNode cshake a.L.block.hash (context r.sid r.party b.val)) a.L.block.hash l)), p.2, l.flatten)]
  refine Runs.step (spec_mono (context_spec _ _ _) fun ctx hc => ?_)
  rw [context_cast, ← r1, ← r2] at hc
  rw [vec_at _ (by rw [h.kept.seeds]; exact hb), bind_tc_ok]
  have hseed : bytes (x.pool.seeds.val[b.val]!).val = r.seeds[b.val]! := by rw [r3, Glaze.strs_index _ _ (by rw [h.kept.seeds]; exact hb)]; simp [h.kept.seeds, hb]
  generalize x.pool.seeds.val[b.val]! = seed at hseed ⊢
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [s.per]; omega)) fun i1 h1 => Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun i2 h2 =>
    Runs.step (spec_mono (Usize.mul_spec (by rw [s.per, h2]; simp; omega)) fun i3 h3 => ?_)))
  rw [s.per] at h1 h3; rw [h2] at h3
  rw [← h1]
  refine Runs.bind (Q := fun (v : alloc.vec.Vec relation.Pre) t => v.val.map leafOf = t ∧ (∀ y ∈ v.val, LeafOk y) ∧ t.length = a.per) ?_ fun pre held _ ⟨q1, q2, q3⟩ => ?_
  · unfold listing.Lister.block_loop
    refine runs_each _ _ (fun (v : alloc.vec.Vec relation.Pre) t => v.val.map leafOf = t ∧ ∀ y ∈ v.val, LeafOk y) _ _ _ _ (by simp at h3; omega) _
      ⟨rfl, nofun⟩ (fun i it it' v t hi ht e ⟨p1, p2⟩ => ?_) fun it it' v t e ht p => ?_
    · simp only [listing.Lister.block_loop.body, e, bind_tc_ok, Std.lift]
      have lt : i.val < 4 * a.quartets := by simp at h3; omega
      have run := fixed_runs (w64 w) ctx.to_slice (by simp) seed i
      rw [to_slice_val, hc, hseed] at run
      refine Runs.map run fun f y _ ⟨f1, f2⟩ => ?_
      subst f1
      obtain ⟨-, -, g1, g2, g3, g4⟩ := f2
      refine spec_bind (pre_spec f ⟨by simpa [Glaze.fixedOf] using g1, fun v hv => g2 _ (List.mem_map_of_mem hv), g3, g4⟩ _ _ i
        (by simp [le.1, le.2]; omega) fun y hy => (List.mem_append.1 (by simpa using hy)).elim (h.kept.e y) (h.kept.mu.words y)) fun p hp' => ?_
      have : v.val.length = t.length := by rw [← p1, List.length_map]
      refine spec_bind (alloc.vec.Vec.push_spec v p (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hv', List.map_append, p1, List.map_singleton, hp'.1, r5, r6]; simp
      · intro y hy; rw [hv'] at hy
        exact (List.mem_append.1 hy).elim (p2 y) fun q => List.mem_singleton.1 q ▸ hp'.2
    · simp only [listing.Lister.block_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, p.1, p.2, ht⟩
  have lp : pre.val.length = a.per := by rw [← q3, ← q1, List.length_map]
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [s.per]; omega)) fun i4 h4 => ?_)
  rw [s.per, ← h1] at h4
  let B : relation.Block := ⟨x.setting.layout, ctx, seed, x.kappa, x.pool.nu⟩
  have eB : blockOf B = ⟨context r.sid r.party b.val, r.seeds[b.val]!, m.kappa, r.nu⟩ := by simp only [blockOf, B, hc, hseed, h.kappa, r4]
  obtain ⟨c1, c2⟩ := commits (w64 w) a.L B ⟨s.layout, h.kept.nu⟩
  have cast : (UScalar.cast .U64 i4).val = i1.val := by rw [UScalar.cast_val_eq, h4]; exact Nat.mod_eq_of_lt (by simp; omega)
  have c2 := c2 (UScalar.cast .U64 i4) (alloc.vec.Vec.deref pre) (by simp [cast, lp]; omega) (by simpa using q2)
  rw [eB] at c1; rw [eB, cast, deref_val, q1] at c2
  refine Runs.bind c2 fun lv l el hl => ?_
  have ll : l.length = a.per ∧ ∀ y ∈ l, y.length = a.L.block.hash := by
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 el
    exact ⟨by simp [q3], fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact short_length ..⟩
  have lv' : lv.val.length = a.per := hl.length_eq.trans ll.1
  have us := padded_used hl ll.2
  have hn : 1 ≤ x.setting.layout.block.digest.val ∧ x.setting.layout.block.digest.val ≤ 64 := eh ▸ hh
  refine Runs.step (spec_mono (root_and_path_spec _ hn ctx.to_slice (by simp) (w64 w) (alloc.vec.Vec.deref lv) 0#usize (by simp [lv']; omega)) fun ⟨o, _⟩ ⟨ho, _⟩ => ?_)
  refine Runs.step (spec_mono (packed_spec _ hn (w64 w) (alloc.vec.Vec.deref lv) (by simp [lv']; omega)) fun v hv => ?_)
  refine Runs.step (spec_mono (alloc.vec.Vec.push_spec _ v (by omega)) fun v1 hv1 => ?_)
  simp only [deref_val, to_slice_val, hc, eh, us] at ho hv
  refine Runs.map c1 fun ⟨d, cap⟩ y ey ⟨d1, d2⟩ => ?_
  have ld := ((lengths cshake a.L _ s.layout.known).1 y ey).1
  refine spec_bind (alloc.vec.Vec.push_spec _ cap (by omega)) fun v2 hv2 => spec_bind (node_spec _ hn ctx.to_slice (by simp) d o) fun nd hnd => ?_
  simp only [to_slice_val, hc, eh, ho, Padded.used' ⟨d1, ld⟩] at hnd
  have fl : text v = l.flatten := by rw [hv.1, List.flatMap_def, us]
  refine (spec_ok _).2 ⟨hnd, short_length .., ?_, _, _, rfl, by simp [hv2, owned, ← d2, text], by simp [hv1, owned, ← fl, text]⟩
  rw [← fl, text, bytes_length, mul_comm]; simpa [lv'] using hv.2
omit w ok' in
theorem zeroed {N} (y : Std.Array U8 N) : ∃ z, Array.Insts.ZeroizeZeroize.zeroize (glaze_joined.zeroize.Zeroize.Blanket glaze_joined.U8.Insts.ZeroizeDefaultIsZeroes) y = ok z :=
  ⟨_, Glaze.array_zeroize _ 0#u8 (fun _ => rfl) y⟩
theorem draw_runs (hs : x.secret.val.length = a.secret) (ls : x.pool.seeds.val.length = a.blocks) (eb : x.setting.blocks.val = a.blocks) (sid : Digest) {f} (d) (hd : Gives d f 0) : Runs (x.draw sid d) (drawF f 4 (a.secret + 32)) fun y z =>
    ∃ c s k v n, y = { x with coins := c, secret := s, key_seed := k, pool := { x.pool with sid := sid, seeds := v, nu := n } } ∧
      text s = read f 0 a.secret ∧ bytes k.val = read f a.secret 32 ∧ Words n.val ∧ fourOf n = four z.1 ∧
      strs v.val = (List.range a.blocks).map fun b => read f (z.2 + 32 * b) 32 := by
  obtain ⟨c, ec⟩ := zeroed x.coins
  unfold listing.Lister.draw
  simp only [ec, bind_tc_ok, alloc.vec.Vec.index_mut, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, Std.uncurry_apply_pair, pure]
  refine Runs.step (spec_mono (Glaze.fill_spec d _ hd) fun ⟨d1, s1⟩ ⟨l1, e1, g1⟩ => ?_)
  refine Runs.step (spec_mono (Glaze.fill_spec d1 _ g1) fun ⟨d2, s2⟩ ⟨l2, e2, g2⟩ => ?_)
  have a1 : x.secret.slice.length = a.secret := hs
  have a2 : x.key_seed.to_slice.length = 32 := by simp
  simp only [a1, a2, zero_add] at l1 e1 l2 e2 g2
  rw [← Option.map_id' (x := drawF ..)]
  refine Runs.map (Q := fun (r : Fours × _) y => Gives r.2 f y.2 ∧ Holds r.1.val y.1) ?_ fun ⟨n, d3⟩ z _ ⟨g3, hn⟩ => ?_
  · unfold listing.Lister.draw_loop0
    rw [drawF_eq]
    refine Runs.draws_loop _ _ (fun xs j (s : Fours × _) => Gives s.2 f j ∧ Holds (s.1.val.take xs.length) xs) _ 4#usize _ _ ⟨g2, by simp [Holds]⟩ ?_ ?_
    · rintro k it it' ⟨o, s⟩ xs j hk e hx ⟨h1, h3⟩
      have hk : k.val < 4 := hk
      simp only [listing.Lister.draw_loop0.body, e, bind_tc_ok]
      rw [← Option.bind_fun_some (oneF f j)]
      refine one_runs s h1 _ _ _ fun y d1 j1 c g => ?_
      refine Runs.step ?_; step as ⟨b1, hb1⟩
      refine Runs.ok ⟨_, rfl, g, ?_⟩
      dsimp only at h3 ⊢
      rw [List.length_append, List.length_singleton, hx, hb1, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
        List.getElem?_set_self (by simpa using hk), ← hx]
      exact ⟨fun w m => (List.mem_append.1 m).elim (h3.1 w) fun m => by simpa [List.mem_singleton.1 m] using c, by rw [List.map_append, h3.2]; rfl⟩
    · rintro it it' ⟨o, s⟩ xs j e hx ⟨h1, h3⟩
      simp only [listing.Lister.draw_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [hx])] at h3⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Bytes32 => strs v.val = (List.range a.blocks).map fun b => read f (z.2 + 32 * b) 32) ?_ fun v hv =>
    (spec_ok _).2 ⟨_, _, _, _, _, rfl, e1, by rw [Glaze.back_val _ _ l2, e2], hn.1, congrArg four hn.2, hv⟩
  unfold listing.Lister.draw_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec Bytes32 × _) => Gives s.2 f (z.2 + 32 * k) ∧ s.1.val.length = a.blocks ∧
    strs (s.1.val.take k) = (List.range k).map fun b => read f (z.2 + 32 * b) 32) _ _ _ _ (by simp) ⟨g3, ls, rfl⟩ ?_ ?_
  · rintro k it it' ⟨v, d⟩ hk e ⟨p1, p2, p3⟩
    dsimp only at p1 p2 p3
    simp only [listing.Lister.draw_loop1.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
    simp only [lend v (i := k) (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Glaze.fill_spec d _ p1) fun ⟨d', t⟩ ⟨l3, e3, g4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by simp [p2], ?_⟩
    · simpa [mul_add, add_assoc] using g4
    · simp only [alloc.vec.Vec.set_val_eq]
      rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), List.range_succ, List.map_append, ← p3]
      simp only [strs, List.map_append, Option.toList_some, List.map_singleton]
      rw [Glaze.back_val _ _ (by simpa using l3), e3]; simp
  · rintro it it' ⟨v, d⟩ e ⟨p1, p2, p3⟩
    simp only [listing.Lister.draw_loop1.body, e, bind_tc_ok]
    rw [eb, List.take_of_length_le p2.le] at p3
    exact (spec_ok _).2 ⟨_, rfl, p3⟩

end Refine.GlazeJoined.Pooled.Sn
