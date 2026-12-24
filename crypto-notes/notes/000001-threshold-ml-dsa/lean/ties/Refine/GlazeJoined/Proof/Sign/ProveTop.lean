import Refine.GlazeJoined.Proof.Sign.Prove
/-! # Prove, as a whole -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem Runs.two {α β γ δ ε : Type} {x : Result α} {f : α → Result ε} {s : Option β} {t : β → Option γ} {k : β → γ → Option δ} {Q : α → β × γ → Prop}
    {S : ε → δ → Prop} (h : Runs x (s >>= fun a => (t a).map (a, ·)) Q) (h' : ∀ r a c, Q r (a, c) → Runs (f r) (k a c) S) :
    Runs (x >>= f) (s >>= fun a => t a >>= k a) S := by
  have := Glaze.Runs.bind (g := fun y => k y.1 y.2) h fun r y _ q => h' r y.1 y.2 q
  convert this using 1
  cases s with
  | none => rfl
  | some a => show t a >>= _ = (t a).map _ >>= _; cases t a <;> rfl
theorem keep_three {α σ : Type} (s : σ) (a : Except Abort Unit) (b : Except Abort α) (c : α → Except Abort Unit) (f : Unit → Run (Bytes × σ)) :
    keep s ((liftM a : Run Unit) >>= fun _ => (liftM b : Run α) >>= fun x => (liftM (c x) : Run Unit) >>= f) =
      after s (a >>= fun _ => b >>= c) fun u => keep s (f u) := by
  cases a with
  | error => rfl
  | ok => cases b with
    | error => rfl
    | ok x => show keep s (liftM (c x) >>= f) = after s (c x) _; cases c x <;> rfl
theorem most_small {L : Layout} (h : L = narrow ∨ L = wide) : L.mostProof < 2 ^ 20 := by rcases h with rfl | rfl <;> decide +kernel

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem open_leaf_runs {p} (G : Good (setting g A Φ) K p) (P : Pool) (hP : P.ready = readyOf p.ready) (b k : Usize) (hb : b.val < p.state.val.length)
    (hk : k.val < (setting g A Φ).per) (c bd sc) (hs : BlockGood (setting g A Φ) (.Scored c bd sc)) (seed : Slice U8) (hl : seed.length < 2 ^ 32) :
    let Γ := setting g A Φ; let κ := keyOf g A K; let a := b.val * Γ.per + k.val; let n := Γ.L.block.hash
    Runs (p.open_leaf g K b k c bd sc seed) (P.statement cshake Γ κ.id b.val k.val (bytes bd.content.val) (strs sc.c_tilde.val)[k.val]!
      (sc.scores.val.val.map fp)[k.val]! P.ready.own[a / 4]! P.ready.ties[p.place.val]! >>= fun st =>
      (prove cshake Γ.L ⟨P.ctx κ.id b.val, P.ready.seeds[b.val]!, κ.kappa.toList.take 128, P.ready.nu⟩ st P.ready.caps[b.val]!
        (leafAt (drawnOf c)[k.val]!.fixed P.ready.e P.ready.mu a) (drawnOf c)[k.val]!.radius (bytes seed.val)).map (st, ·)) fun r y =>
      outcome text r = (orElse y.2.toOption .nobody).map fun π => packF (List.ofFn y.1.link) ++
        (Glaze.path (levels (leafNode cshake n (P.ctx κ.id b.val)) n (cut n Γ.per P.ready.leaves[b.val]!)) k.val).flatten ++ π := by
  intro Γ κ a n
  have w := E.max
  have hL := LINK_val
  have hd := E.depth
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨b1, b2⟩ := G.lt hb
  obtain ⟨q1, q2, q3, -⟩ := E.shares G hb
  obtain ⟨w1, w2, w3, w4⟩ := G.words
  obtain ⟨⟨c1, c2⟩, s1, -, s3, s4⟩ := hs
  obtain ⟨-, k1, k2, k3⟩ := G.shaped.blocks
  obtain ⟨h1, h2⟩ := E.hash
  have k4 := G.shaped.places.2.1
  have pl := G.place.2
  have known := E.made.follows.numbers.2
  have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul b2.le p2
  simp only [alloc.vec.Vec.length, per_eq, Nat.succ_mul] at c1 s1 s3 k1 k2 k3 k4 pl q1 hk
  unfold sign.Pool.open_leaf sign.held sign.add_radius
  simp only [gd, kd, zd, zn, bind_tc_ok, lift, bind_assoc, (late_off E.made).1, (late_off E.made).2.2.1, Bool.false_eq_true, if_false]
  refine rb (Usize.mul_spec (by scalar_tac)) fun u eu => rb (Usize.add_spec (by scalar_tac)) fun t et => rb (vec_at _ k (by omega)) fun cw e1 =>
    rb (vec_at _ k (by omega)) fun o e2 => rb (Usize.div_spec t (by simp)) fun q eq => ?_
  have ea : a = t.val := by rw [et, eu]; rfl
  have eq : q.val = t.val / 4 := eq
  refine rb (vec_at _ q (by omega)) fun lk e3 => rb (vec_at _ p.place (by omega)) fun ti e4 => ?_
  have r1 : P.ready.own[a / 4]! = fourOf lk := by rw [hP, ea, ← eq, e3]; exact at_map _ _ (by omega)
  have r2 : P.ready.ties[p.place.val]! = fourOf ti := by rw [hP, e4]; exact at_map _ _ (by omega)
  rw [r1, r2, Glaze.strs_index _ _ (by omega), ← e1, at_map fp _ (by omega), ← e2]
  have wl := w4 lk (.inl (e3 ▸ List.getElem_mem _))
  refine Glaze.Runs.bind (statement_runs E p.ready P hP b k ⟨b2, hk⟩ ⟨K.id, bd.content, cw, o, lk, ti⟩
    ⟨s4 _ (e2 ▸ List.getElem_mem _), wl, w4 ti (.inr (.inr (e4 ▸ List.getElem_mem _)))⟩) fun st y _ ⟨f1, f2, f3, f4, f5⟩ => ?_
  subst f1
  refine rb (vec_at _ k (by omega)) fun x e5 => rb (pre_spec x.fixed (c2 _ (e5 ▸ List.getElem_mem _)).2.1 _ _ t (by simp; omega) fun z hz => ?_) fun pre ⟨e6, o6⟩ => ?_
  · simp only [deref_val, List.mem_append] at hz
    exact hz.elim (w1 z) (w3 z)
  refine rb (vec_at _ b (by omega)) fun sd e7 => rb (kappa_spec K fun v hv => (E.tested.kappa v hv).trans (by norm_num)) fun kp e8 =>
    rb (vec_at _ b (by omega)) fun cap e9 => ?_
  have pv := E.given.proves E.w64 Γ.L Γ.L st ⟨st.numbers.layout, st.context, sd, kp, p.ready.nu⟩ pre f2 ⟨f2.1, w2⟩ o6 cap.deref seed x.radius hl
  have bl : blockOf ⟨st.numbers.layout, st.context, sd, kp, p.ready.nu⟩ = ⟨P.ctx κ.id b.val, P.ready.seeds[b.val]!, κ.kappa.toList.take 128, P.ready.nu⟩ := by
    rw [blockOf, f4, e8, hP, show (readyOf p.ready).seeds[b.val]! = bytes sd.val from e7 ▸ Glaze.strs_index _ _ (by omega)]; rfl
  have dr : (drawnOf c)[k.val]! = oneOf x := by rw [e5]; exact at_map _ _ (by omega)
  rw [if_pos rfl, bl, e6, deref_val, deref_val, deref_val] at pv
  rw [dr, ea, hP, show (readyOf p.ready).caps[b.val]! = bytes cap.val from e9 ▸ at_map _ _ (by omega)]
  rw [hP] at pv
  refine Glaze.Runs.map pv fun r y hq er => spec_bind (pre_wipe pre) fun _ _ => ?_
  cases r with
  | Err e =>
    cases er
    simp only [core.result.Result.map_err, sign.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once, bind_tc_ok, branch_err, residual]
    exact (spec_ok _).2 rfl
  | Ok π =>
    cases er
    have lπ := ((E.given.lengths cshake Γ.L _ known.known).2.1 _ _ _ _ _ _ hq (by simp) (by
      simpa [leafAt, fixedOf, oneOf] using (c2 _ (e5 ▸ List.getElem_mem _)).2.1.1)).trans_lt (most_small known.known)
    simp only [text, bytes_length] at lπ
    simp only [core.result.Result.map_err, bind_tc_ok, branch_ok]
    refine spec_bind (depth_spec E.w64 _ (by omega)) fun d ed => spec_bind (Usize.mul_spec (by scalar_tac)) fun _ _ =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun _ _ => spec_bind (Usize.add_spec (by scalar_tac)) fun _ _ => spec_bind (Usize.add_spec (by scalar_tac)) fun _ _ =>
      spec_bind (put_fps_spec _ (lk.val.map fp) ⟨by rw [to_slice_val]; exact wl, by rw [to_slice_val]⟩ (by simp)) fun v ⟨g1, l1⟩ =>
      spec_bind (extend_spec _ _ (by simp)) fun o1 g2 => spec_bind (vec_at _ b (by omega)) fun lv g3 => ?_
    have ll : lv.val.length = g.row.core.per_block.val * n := G.shaped.leaves _ (g3 ▸ List.getElem_mem _)
    have hn : 1 ≤ g.follows.numbers.layout.block.digest.val ∧ g.follows.numbers.layout.block.digest.val ≤ 64 := by omega
    refine spec_bind (shorts_spec _ hn _) fun ds g4 => ?_
    rw [show lv.deref.length = _ from (congrArg List.length (deref_val lv)).trans ll, h1, Nat.mul_div_cancel _ (show 0 < n from hn.1.trans_eq h1), deref_val] at g4
    have l4 : ds.val.length = g.row.core.per_block.val := by simpa [cut] using g4.length_eq
    refine spec_bind (root_and_path_spec _ hn _ (by simp) E.w64 _ k (by simp [l4]; omega)) ?_
    rintro ⟨_, path⟩ ⟨-, g5, l5⟩
    simp only [deref_val, h1, used_cut g4 (by simp [ll]; rfl), to_slice_val, f4, Slice.length, alloc.vec.Vec.length, l4] at g5 l5
    simp only [uncurry_apply_pair, ct.open_slice, bind_tc_ok]
    refine spec_bind (packed_spec _ hn E.w64 _ (by simp; omega)) fun pk ⟨g6, l6⟩ => ?_
    have : pk.val.length ≤ 64 * 9 := by
      simp only [alloc.vec.Vec.length, Slice.length, deref_val] at l6
      rw [l6]; exact Nat.mul_le_mul hn.2 (by omega)
    refine spec_bind (extend_spec _ _ (by simp [g2] at l1 ⊢; omega)) fun o2 g7 => spec_bind (extend_spec _ _ (by simp [g2, g7] at l1 ⊢; omega)) fun o3 g8 =>
      (spec_ok _).2 (congrArg Except.ok ?_)
    rw [deref_val, h1, List.flatMap_def, g5] at g6
    rw [text, g8, g7, g2, with_capacity_val, List.nil_append, bytes_append, bytes_append, deref_val, deref_val, deref_val, show bytes v.val = _ from g1,
      show bytes pk.val = _ from g6, show (input st).link = fourOf lk from congrArg fourOf f5, four_list,
      show (readyOf p.ready).leaves[b.val]! = bytes lv.val from g3 ▸ at_map _ _ (by omega)]
    rfl

theorem prove_runs {p} (G : Good (setting g A Φ) K p) (msg u : Slice U8) (hm : msg.length < 2 ^ 32 ∧ u.length < 2 ^ 32) :
    Runs (p.prove g K msg u) ((poolOf p).prove cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val)) (Gave (setting g A Φ) K) := by
  unfold sign.Pool.prove Pool.prove
  refine on_fresh (fun he => ?_) (fun e he => ?_) fun b he hb => ?_
  · simp only [he, error_bind, after_error]; exact refused G .Bytes
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind, after_error]; exact refused G e
  simp only [he, branch_ok, bind_tc_ok, ok_bind, gd]
  refine rb (read_call_spec E msg hm.1) fun o ⟨eo, ho⟩ => ?_
  rw [← eo]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact refused G .Malformed
  | some x =>
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, orElse, Option.elim_some, ok_bind]
  split
  · rw [need_neg (by simp only [callOf, per_eq]; scalar_tac)]; exact refused G .Coordinator
  have hk : x.k.val < (setting g A Φ).per := by rw [per_eq]; scalar_tac
  rw [need_pos (by exact hk), ok_bind, state_at p hb]
  refine rb (vec_at _ b hb) fun y ey => ?_
  have gx := G.state _ (List.getElem_mem hb)
  rw [← ey] at gx ⊢
  obtain ⟨b1, b2⟩ := G.lt hb
  cases y with
  | Scored c bd sc =>
    simp only [bind_tc_ok, if_true, phaseOf]
    refine rb (vec_mut _ b hb) ?_
    rintro ⟨y, back⟩ ⟨e1, hv⟩
    rw [← ey] at e1; subst e1
    simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, kd, zd, zn]
    refine rb (ctx_spec p K.id b (by omega)) fun ctx ec => rb (hedged_spec E G _ b.val _ msg u (by rw [to_slice_val, ec]) ⟨by simp, hm⟩) fun z ⟨ez, lz⟩ => ?_
    rw [show sign.PROVE.val = 4 by simp [sign.PROVE]] at ez
    have G' := G.put _ _ .Spent (hv _) trivial
    have hb' : b.val < (back .Spent).val.length := by simp [hv, hb]
    have wiped := wipe_spec E G' b hb'
    rw [put_eq p _ _ _ (hv _)] at wiped
    refine rb (called_spec E G' b b2 c bd sc gx x ⟨hk, ho _ rfl⟩) fun r hr => ?_
    show Runs _ (keep _ _) _
    rw [keep_three]
    change Res _ r ?x at hr
    change Runs _ (after _ ?x _) _
    generalize ?x = res at hr ⊢
    cases res <;> cases r <;> simp only [Res] at hr
    · subst hr
      simp only [bind_tc_ok, after_error, branch_err, residual]
      exact rb wiped fun q ⟨r1, r2, _⟩ => Glaze.Runs.ok ⟨rfl, r1, r2⟩
    simp only [after_ok, keep_option, ← ez]
    have ol := open_leaf_runs E G' (poolOf p) rfl b x.k hb' hk c bd sc gx z.val.deref (by simp at lz ⊢; omega)
    rw [deref_val] at ol
    refine Runs.two ol fun r st made hr => rb wiped fun q ⟨r1, r2, r3⟩ => ?_
    obtain ⟨⟨c1, c2⟩, s1, -⟩ := gx
    cases made with
    | error f =>
      cases r with
      | Ok => cases hr
      | Err e =>
        simp only [branch_err, residual, bind_tc_ok]
        exact Glaze.Runs.ok ⟨hr, r1, r2⟩
    | ok π =>
      cases r with
      | Err => cases hr
      | Ok out =>
        simp only [alloc.vec.Vec.length] at c1 s1
        simp only [branch_ok, bind_tc_ok]
        refine rb (vec_mut _ x.k (by omega)) ?_
        rintro ⟨d, _⟩ ⟨ed, -⟩
        simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
        refine rb (vec_at _ x.k (by omega)) fun cw ecw => rb (vec_mut _ b (r3 ▸ hb')) ?_
        rintro ⟨_, back'⟩ ⟨-, hv'⟩
        refine Glaze.Runs.ok ⟨hr, ?_, r2.put _ _ _ (hv' _) ⟨hk, (c2 _ (ed ▸ List.getElem_mem _)).1, (ho _ rfl).2.2⟩⟩
        rw [put_eq q _ _ _ (hv' _), r1, phaseOf, ecw, ed, ← Glaze.strs_index _ _ (by omega),
          show c.drawn.val[x.k.val].y.val.map ip = (drawnOf c)[x.k.val]!.y by rw [drawnOf, at_map _ _ (by omega)]]
        rfl
  | _ => simp only [bind_tc_ok]; exact refused G .Coordinator

end Refine.GlazeJoined.Sign
