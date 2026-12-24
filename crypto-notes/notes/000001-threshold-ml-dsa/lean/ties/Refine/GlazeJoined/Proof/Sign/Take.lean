import Refine.GlazeJoined.Proof.Sign.Wipe
/-! # Take, retire and reveal -/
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

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key}
theorem nats_inj {ty} {a b : List (UScalar ty)} : nats a = nats b ↔ a = b :=
  List.map_inj_right fun _ _ => UScalar.eq_of_val_eq
theorem usize_eq (x y : Usize) : core.cmp.PartialEqUsize.eq x y = ok (decide (x = y)) := by simp [core.cmp.impls.PartialEqUsize.eq]
theorem sizes_eq (a b : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize a b = ok (decide (a.val = b.val)) := by
  obtain ⟨x, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a b fun x y => by simp)
  refine e.trans (congrArg ok ?_)
  rw [Bool.eq_iff_iff, h, decide_eq_true_eq]
  exact ⟨fun e => congrArg (·.val) e, fun e => Slice.ext _ _ e⟩
theorem chain {α : Type} {n : α} {a b c d e f h q : Prop} {_ : Decidable a} {_ : Decidable b} {_ : Decidable c} {_ : Decidable d} {_ : Decidable e}
    {_ : Decidable f} {_ : Decidable h} {_ : Decidable q} : (if a then if b then if c then if d then
      (if e then if f then if h then ok (!decide q) else ok false else ok false else ok false : Result Bool) >>= fun x => ok (n, x)
      else ok (n, false) else ok (n, false) else ok (n, false) else ok (n, false) : Result (α × Bool)) ⦃ x =>
    x.1 = n ∧ (x.2 = true ↔ a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ h ∧ ¬ q) ⦄ := by
  split_ifs <;> simp [*]
theorem place_spec (K : keys.Key) (v : Vec Usize) : sign.Signer.accept_loop0 ⟨0#usize, v.len⟩ K v v.len ⦃ r =>
    (r.val < v.val.length ↔ K.id ∈ v.val) ∧ ∀ h : r.val < v.val.length, v.val[r.val] = K.id ⦄ := by
  unfold sign.Signer.accept_loop0
  refine index_loop _ (fun k r => (r.val < v.val.length ↔ K.id ∈ v.val.take k) ∧ ∀ h : r.val < v.val.length, v.val[r.val] = K.id) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [sign.Signer.accept_loop0.body, nx, bind_tc_ok, kd]
    refine spec_bind (vec_at v i hi) fun x ex => ?_
    rw [List.take_succ_eq_append_getElem hi, ← ex]
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by simp [hi, c], fun _ => ex ▸ c⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by simp [h1, Ne.symm c], h2⟩
  · rintro it it' r nx ⟨h1, h2⟩
    simp only [sign.Signer.accept_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2⟩
theorem fresh_spec (n : Usize) : sign.Signer.accept_loop1 ⟨0#usize, n⟩ (alloc.vec.Vec.with_capacity sign.Block n) ⦃ r =>
    r.val = .replicate n.val .Fresh ⦄ := by
  unfold sign.Signer.accept_loop1
  refine index_loop _ (fun k r => r.val = .replicate k .Fresh) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx h
    simp only [sign.Signer.accept_loop1.body, nx, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec r _ (by rw [h]; scalar_tac)) fun x ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ex, h, List.replicate_succ']
  · rintro it it' r nx h
    simp only [sign.Signer.accept_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- What each signer that calls reach meets. -/
structure Held (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File) (K : keys.Key) (s : sign.Signer) : Prop where
  (group : s.group = ⟨g⟩) (key : s.key = K) (pool : ∀ p ∈ s.pool, Env g A Φ K ∧ Good (setting g A Φ) K p)
def Told {α : Type} (f : α → Bytes) (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File) (K : keys.Key)
    (r : core.result.Result α sign.Abort × sign.Signer)
    (y : Except Abort Bytes × Signer) : Prop := outcome f r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Held g A Φ K r.2

theorem take_spec (B : Given) (P : Premises g A Φ K) {s} (I : Held g A Φ K s) (r : pool.Ready) (hr : (Ask.take r).Ok (setting g A Φ)) :
    Runs (s.take r) ((signerOf s).step cshake (setting g A Φ) (keyOf g A K) (.take (readyOf r))) (Told (fun _ => []) g A Φ K) := by
  obtain ⟨w, M, T⟩ := P
  obtain ⟨sg, sk, sp, sl⟩ := s
  obtain ⟨rfl, rfl, I3⟩ : sg = ⟨g⟩ ∧ sk = K ∧ _ := ⟨I.group, I.key, I.pool⟩
  have no (h : ¬ ((keyOf g A sk).Serves (setting g A Φ) ∧ r.party = sk.id ∧ r.set.val = sk.set.val ∧ sk.id ∈ r.set.val ∧ r.group = sk.group ∧
      r.name = g.name ∧ r.per_block = g.row.core.per_block ∧ sl ≠ some r.sid)) :
      Runs (ok (.Err .Key, (⟨⟨g⟩, sk, sp, sl⟩ : sign.Signer))) ((signerOf ⟨⟨g⟩, sk, sp, sl⟩).step cshake (setting g A Φ) (keyOf g A sk)
        (.take (readyOf r))) (Told (fun _ : Unit => []) g A Φ sk) := by
    simp only [Signer.step]
    rw [if_neg]
    · exact Glaze.Runs.ok ⟨rfl, rfl, I⟩
    · rintro ⟨-, a, b, c, d, e, f, i, j⟩
      refine h ⟨a, UScalar.eq_of_val_eq b, nats_inj.1 c, ?_, Std.Array.ext _ _ (bytes_inj.1 e), Std.Array.ext _ _ (bytes_inj.1 f),
        UScalar.eq_of_val_eq i, fun x => j (by simp [signerOf, x, readyOf])⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 d
      exact UScalar.eq_of_val_eq e ▸ hx
  unfold sign.Signer.take
  simp only [kd, bind_tc_ok]
  refine rb (bare_spec _) fun b hb => ?_
  split
  swap
  · rename_i c
    refine no fun h => c (hb.2 (.inl ?_))
    have := congrArg Prod.fst h.1.2.1
    exact this.trans M.row.2.1
  unfold sign.Signer.accept
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, gd, kd, bind_tc_ok]
  refine rb (place_spec _ _) fun i ⟨h1, h2⟩ => rb (serves_spec M _) fun b1 hb1 => ?_
  refine rb (?_ : WP.spec _ fun x : _ × Bool => x.1 = r.name ∧ (x.2 = true ↔ (keyOf g A sk).Serves (setting g A Φ) ∧ r.party = sk.id ∧ r.set.val = sk.set.val ∧
    sk.id ∈ r.set.val ∧ r.group = sk.group ∧ r.name = g.name ∧ r.per_block = g.row.core.per_block ∧ sl ≠ some r.sid)) fun ⟨nm, fits⟩ ⟨hn, hf⟩ => ?_
  · have ve : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize r.set sk.set = ok (decide (r.set.val = sk.set.val)) := by
      exact Eq.trans (b := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize r.set.deref sk.set.deref)
        (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]) (by simpa using sizes_eq r.set.deref sk.set.deref)
    have oe : core.cmp.PartialEq.ne.trait_default (glaze_joined.core.option.Option.Insts.CoreCmpPartialEqOption
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) sl (some r.sid) = ok (!decide (sl = some r.sid)) := by
      obtain ⟨x, e, h⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) (fun x y => by convert array_eq x y) sl (some r.sid))
      exact ne_of_eq _ (e.trans (by rw [h]))
    have lt : i < r.set.len ↔ sk.id ∈ r.set.val := by rw [← h1]; scalar_tac
    simp only [ve, oe, array_eq, bind_tc_ok, lt, decide_eq_true_eq, ← hb1]
    exact chain
  obtain rfl : nm = r.name := hn
  simp only [Std.uncurry_apply_pair] at hf ⊢
  split
  swap
  · rename_i c; exact no fun h => c (hf.2 h)
  rename_i c
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf.1 c
  have E : Env g A Φ sk := ⟨w, M, a1, T a1, B⟩
  have lt := h1.2 a4
  have nd : (nats r.set.val).Nodup := a3 ▸ E.tested.set.1.imp fun h => h.ne
  have ix : i.val = (nats r.set.val).idxOf sk.id.val := by
    rw [← h2 lt, show r.set.val[i.val].val = (nats r.set.val)[i.val]'(by simpa using lt) by simp [nats], nd.idxOf_getElem]
  have last : (signerOf ⟨⟨g⟩, sk, sp, sl⟩).last ≠ some (readyOf r).sid := fun h => by
    cases sl with
    | none => cases h
    | some x => exact a8 (congrArg some (Std.Array.ext _ _ (bytes_inj.1 (Option.some.inj h))))
  refine rb (fresh_spec _) fun v hv => ?_
  simp only [Signer.step]
  rw [if_pos ⟨by rw [show (keyOf g A sk).form.1 = sk.form.kind.val from rfl, E.form]; exact M.row.2.1, a1, congrArg (·.val) a2, congrArg nats a3,
    List.mem_map_of_mem a4, by simp [readyOf, a5, keyOf, keyWith], by simp [readyOf, a6, setting], congrArg (·.val) a7, last⟩]
  · refine Glaze.Runs.ok ⟨rfl, ?_, rfl, rfl, ?_⟩
    · simp [signerOf, hv, ix, phaseOf, readyOf, keyOf, keyWith]
    · rintro _ ⟨⟩
      refine ⟨E, hr (by simp [a6, setting]) (congrArg (·.val) a7), by simp [hv], a3, a2, ⟨by rw [a2]; exact ix, lt⟩, fun x hx => ?_⟩
      rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; trivial

theorem reveal_loop_spec (v : Vec Usize) (h : v.val.length < 2 ^ 30) (n : Usize) : sign.Pool.reveal_loop ⟨0#usize, v.len⟩ v
    (alloc.vec.Vec.with_capacity U8 n) ⦃ r => text r = (nats v.val).flatMap two ∧ r.val.length = 2 * v.val.length ⦄ := by
  have := usize_big
  unfold sign.Pool.reveal_loop
  refine index_loop _ (fun k r => text r = ((nats v.val).take k).flatMap two ∧ r.val.length = 2 * k) _ _ _ _ (by simp) (by simp [text]) ?_ ?_
  · rintro i it it' r hi nx ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [sign.Pool.reveal_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (vec_at v i hi) fun x ex => spec_bind (extend_spec r _ (by simp; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_, by simp [ey]; omega⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ← h1, text, ey, bytes_append, to_slice_val, Glaze.two_bytes, ex]
    simp [nats, text]
  · rintro it it' r nx ⟨h1, h2⟩
    simp only [sign.Pool.reveal_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], by simpa using h2⟩

/-- A step begins by reading the block from the head. -/
theorem on_block {β : Type} {p : sign.Pool} {msg : Slice U8} {k : core.result.Result Usize sign.Abort → Result β} {δ : Type} {t : Option δ}
    {Q : β → δ → Prop} (bad : ∀ e, (poolOf p).block (bytes msg.val) = .error (abortOf e) → Runs (k (.Err e)) t Q)
    (good : ∀ b : Usize, (poolOf p).block (bytes msg.val) = .ok b.val → b.val < p.state.val.length → Runs (k (.Ok b)) t Q) :
    Runs (p.block msg >>= k) t Q := by
  refine rb (block_spec p msg) fun r hr => ?_
  cases e : (poolOf p).block (bytes msg.val) <;> cases r <;> simp only [e, Res] at hr
  · exact bad _ (hr ▸ e)
  · exact good _ (hr.1 ▸ e) (hr.1 ▸ hr.2)

theorem reveal_runs {p} (E : Env g A Φ K) (G : Good (setting g A Φ) K p) (msg M : Slice U8) (hM : M.length < 2 ^ 32) :
    Runs (p.reveal g msg M) ((poolOf p).reveal cshake (setting g A Φ) (bytes msg.val) (bytes M.val)) (Gave (setting g A Φ) K) := by
  have w := E.max
  have := HEAD_val
  have ls := (E.id G).2
  have := E.sizes.signers
  simp only [alloc.vec.Vec.length] at ls
  unfold sign.Pool.reveal Pool.reveal
  refine on_block (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, lift_error, keep_throw]; exact refused G e
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine rb (Usize.add_spec (by scalar_tac)) fun i ei => ?_
  split
  · rw [need_neg (by simp; scalar_tac)]; exact refused G .Malformed
  have hl : msg.val.length = 76 := by scalar_tac
  rw [need_pos (by simpa using hl), lift_ok, state_at p hb]
  refine rb (vec_at _ b hb) fun x ex => ?_
  have gx := G.state _ (List.getElem_mem hb)
  rw [← ex] at gx ⊢
  cases x with
  | Committed c =>
    simp only [bind_tc_ok, if_true, phaseOf]
    refine rb (vec_mut _ b hb) ?_
    rintro ⟨y, back⟩ ⟨ey, hk⟩
    rw [← ex] at ey; subst ey
    simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, Array.to_slice_mut, gd, zd, to_vec_eq]
    refine rb (slice_from msg _ (by omega)) fun s es => ?_
    refine rb (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [es]; omega)) fun s' es' => ?_
    subst es'
    refine rb (mu_spec E.made M hM) fun mu em => rb (Usize.mul_spec (by scalar_tac)) fun j _ => ?_
    refine rb (reveal_loop_spec _ (by omega) j) fun set ⟨e1, e2⟩ => ?_
    have ed : bytes ((Array.repeat 64#usize 0#u8).from_slice s').val = (bytes msg.val).drop 12 := by
      rw [Glaze.back_val _ _ (by simp [es]; omega), es, bytes_drop, HEAD_val]
    refine rb (digest_spec (named "glaze-joined/content" (by simp)) _ (by simp; omega)) fun d hd => ?_
    refine rb (vec_mut _ b (by simp [hk, hb])) ?_
    rintro ⟨_, back'⟩ ⟨-, hk'⟩
    have hv (x) : (back' x).val = p.state.val.set b.val x := by simp [hk', hk]
    rw [keep_pure]
    refine Glaze.Runs.ok ⟨by simp [outcome, text], ?_, G.put _ _ _ (hv _) gx⟩
    rw [put_eq p _ _ _ (hv _)]
    simp only [phaseOf, boundOf, ed, em, hd, parts, to_slice_val, Array.make, Array.from_val, List.map_cons, List.map_nil, deref_val, u32_to_le,
      u32_cast b (by have := G.lt hb; omega), show bytes set.val = _ from e1]
    rfl
  | _ => simp only [bind_tc_ok]; exact refused G .Coordinator

end Refine.GlazeJoined.Sign
