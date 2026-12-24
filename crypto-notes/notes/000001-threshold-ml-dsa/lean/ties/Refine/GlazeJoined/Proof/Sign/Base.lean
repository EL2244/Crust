import Refine.GlazeJoined.Proof.Group
import Refine.GlazeJoined.Statement.Nonce
/-! # The signer: what a held pool meets, and rules for steps -/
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

/-- The claims on the calls below the signer. -/
structure Given : Prop where
  (rotates : Rotates) (nonces : Nonces) (rows : RowsHold) (verifies : Verifies) (proves : Proves) (lengths : Lengths)
/-- The group is made, and the key serves it and meets Tested. -/
structure Env [Ext] (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File) (K : keys.Key) : Prop where
  (w64 : Words64) (made : Made g A Φ) (serves : (keyOf g A K).Serves (setting g A Φ)) (tested : Tested g.row K) (given : Given)
def DrawnOk (l : ℕ) (live : Prop) (x : sign.Drawn) : Prop := (x.y.length = l ∧ ∀ v ∈ x.y.val, Small 45 (ip v)) ∧
  (x.fixed.a.length = 257 ∧ (∀ v ∈ x.fixed.a.val, |v.val| < 2 ^ 31) ∧ x.fixed.j.val < 32 ∧ x.fixed.j2.val < 32) ∧ (live → ranges.latent (latentOf x.latent))
def ComOk (Γ : Setting) (live : Prop) (c : sign.Committed) : Prop := c.drawn.length = Γ.per ∧ ∀ x ∈ c.drawn.val, DrawnOk Γ.l live x
def BlockGood (Γ : Setting) : sign.Block → Prop
  | .Fresh | .Spent => True
  | .Committed c | .Bound c _ => ComOk Γ True c
  | .Scored c _ s => ComOk Γ False c ∧ s.c_tilde.length = Γ.per ∧ s.live.length = Γ.per ∧ s.scores.val.length = Γ.per ∧ Words s.scores.val.val
  | .Proved c => c.attempt.val < Γ.per ∧ (c.y.val.length = Γ.l ∧ ∀ v ∈ c.y.val.val, Small 45 (ip v)) ∧ c.scores.length = Γ.signers ∧ Words c.scores.val
  | .Tossed _ => False
structure Good (Γ : Setting) (K : keys.Key) (p : sign.Pool) : Prop where
  (shaped : Shaped Γ p.ready) (len : p.state.length = p.ready.blocks.val) (set : p.ready.set.val = K.set.val) (party : p.ready.party = K.id)
  (place : p.place.val = (nats p.ready.set.val).idxOf p.ready.party.val ∧ p.place.val < p.ready.set.length) (state : ∀ x ∈ p.state.val, BlockGood Γ x)
def poolOf (p : sign.Pool) : Pool := ⟨readyOf p.ready, p.place.val, p.state.val.map phaseOf⟩
def Gave (Γ : Setting) (K : keys.Key) (r : core.result.Result (Vec U8) sign.Abort × sign.Pool) (y : Except Abort Bytes × Pool) : Prop :=
  outcome text r.1 = y.1 ∧ poolOf r.2 = y.2 ∧ Good Γ K r.2
/-- A result of the code stands for a result of the text. -/
def Res {α β : Type} (S : α → β → Prop) : core.result.Result α sign.Abort → Except Abort β → Prop
  | .Ok a, .ok b => S a b
  | .Err e, .error e' => abortOf e = e'
  | _, _ => False

/-! ## Rules -/
section
variable {α β σ : Type}
@[simp] theorem lift_ok (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
@[simp] theorem lift_error (e : Abort) (f : α → Run β) : ((liftM (Except.error e : Except Abort α) : Run α) >>= f) = throw e := rfl
@[simp] theorem keep_throw (s : σ) (e : Abort) : keep s (throw e) = some (.error e, s) := rfl
@[simp] theorem keep_pure (s : σ) (x : Bytes × σ) : keep s (pure x) = some (.ok x.1, x.2) := rfl
theorem keep_option (s : σ) (x : Option β) (f : β → Run (Bytes × σ)) : keep s ((liftM x : Run β) >>= f) = x >>= fun y => keep s (f y) := by
  cases x <;> rfl
theorem keep_bind (s : σ) (x : Run β) (f : β → Run (Bytes × σ)) :
    keep s (x >>= f) = x.run >>= fun y => match y with | .ok y => keep s (f y) | .error e => some (.error e, s) := by
  rcases x with _ | _ | _ <;> rfl
theorem run_option (x : Option α) (f : α → Run β) : ((liftM x : Run α) >>= f).run = x >>= fun y => (f y).run := by cases x <;> rfl
theorem rb {γ δ : Type} {x : Result α} {P : α → Prop} {f : α → Result γ} {t : Option δ} {Q : γ → δ → Prop} (h : x ⦃ a => P a ⦄)
    (k : ∀ a, P a → Runs (f a) t Q) : Runs (x >>= f) t Q := Glaze.Runs.step (spec_mono h k)
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
@[simp] theorem ok_bind (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind (e : Abort) (f : α → Except Abort β) : ((Except.error e : Except Abort α) >>= f) = .error e := rfl
@[simp] theorem after_ok (s : σ) (a : α) (f : α → Step σ) : after s (.ok a) f = f a := rfl
@[simp] theorem after_error (s : σ) (e : Abort) (f : α → Step σ) : after s (.error e) f = some (.error e, s) := rfl
@[simp] theorem branch_ok {E : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α E) = ok (.Continue a) := rfl
@[simp] theorem branch_err {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α E) = ok (.Break (.Err e)) := rfl
@[simp] theorem residual (T : Type) (e : sign.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame sign.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
@[simp] theorem kd (K : keys.Key) : keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref K = ok K := rfl
@[simp] theorem gd (g : keys.Group) : keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g = ok g := rfl
@[simp] theorem zd {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
@[simp] theorem zn {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
@[simp] theorem zm {Z : Type} (i : zeroize.Zeroize Z) (x) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem HEAD_val : wire.HEAD.val = 12 := by simp [wire.HEAD]
theorem LINK_val : wire.LINK.val = 22 := by simp [wire.LINK]
theorem each_ok {Z : Type} (f : Z → Result Z) (d : Z) (h : ∀ x, f x = ok d) (l : List Z) :
    zeroize.each f l = ok ⟨.replicate l.length d, by simp⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [zeroize.each, h, ih, List.replicate_succ]
theorem vec_zero {Z : Type} (i : zeroize.Zeroize Z) (d : Z) (h : ∀ x, i.zeroize x = ok d) (v : Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok (alloc.vec.Vec.new Z) := by
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, each_ok _ d h]
theorem array_zero {Z : Type} {N : Usize} (i : zeroize.Zeroize Z) (d : Z) (h : ∀ x, i.zeroize x = ok d) (v : Std.Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize i v ⦃ r => r.val = .replicate N.val d ⦄ := by
  simp [Array.Insts.ZeroizeZeroize.zeroize, each_ok _ d h]
theorem named (l : String) (h : l ∈ ["glaze-joined/commit", "glaze-joined/content", "glaze-joined/score", "glaze-joined/statement",
    "glaze-joined/label", "glaze-joined/mask"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem at_map {α β : Type} [Inhabited β] (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i] := by simp [h]
section
variable {T : Type} {N : Usize}
theorem slice_range (s : Slice T) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.val.length) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => r.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem slice_from (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r => r.val = s.val.drop a.val ⦄ := by
  step as ⟨r, e, _⟩
  exact e
theorem slice_to (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨a⟩ ⦃ r => r.val = s.val.take a.val ⦄ := by
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem vec_range (s : Vec T) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.val.length) : alloc.vec.Vec.index
    (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => r.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem vec_to (s : Vec T) (a : Usize) (h : a.val ≤ s.val.length) : alloc.vec.Vec.index
    (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨a⟩ ⦃ r => r.val = s.val.take a.val ⦄ := by
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem vec_full (s : Vec T) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) s () ⦃ r => r.val = s.val ⦄ := by
  exact (spec_ok _).2 rfl
theorem array_to (s : Std.Array T N) (a : Usize) (h : a.val ≤ N.val) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice T)) s ⟨a⟩ ⦃ r => r.val = s.val.take a.val ⦄ := by
  have : a.val ≤ s.to_slice.length := by simpa using h
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem vec_range_mut (s : Vec T) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.val.length) : alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back => r.val.length = b.val - a.val ∧
      ∀ x : Slice T, (back x).val = s.val.setSlice! a.val x.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s.slice h.1 h.2) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  exact (spec_ok _).2 ⟨e, fun x => by simp only [vec_mk_val, e', Slice.setSlice!, Slice.from_val]; rfl⟩
theorem vec_to_mut (s : Vec T) (a : Usize) (h : a.val = s.val.length) : alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨a⟩ ⦃ r back => r.val.length = a.val ∧
      ∀ x : Slice T, x.val.length = a.val → (back x).val = x.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨a⟩ s.slice h.le) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  refine (spec_ok _).2 ⟨e, fun x hx => ?_⟩
  have : s.slice.val = s.val := rfl
  simp only [vec_mk_val, e', List.setSlice!, this, ← h, hx]
  simp [← hx, hx ▸ h]
theorem array_to_mut (s : Std.Array T N) (a : Usize) (h : a.val ≤ N.val) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice T)) s ⟨a⟩ ⦃ r back => r.val.length = a.val ∧
      ∀ x : Slice T, x.val.length = a.val → (back x).val = x.val ++ s.val.drop a.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨a⟩ s.to_slice (by simpa using h)) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  refine (spec_ok _).2 ⟨e, fun x hx => ?_⟩
  have k : (back x).val = x.val ++ s.val.drop a.val := by
    simp only [e', List.setSlice!, to_slice_val, hx]
    simp [Nat.min_eq_left h, List.take_of_length_le hx.le]
  simp only [Array.from_slice]
  rw [dif_pos (by rw [k]; simp [hx]; omega), Array.from_val]; exact k
theorem vec_at (s : Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ r => r = s.val[i.val] ⦄ := by
  step as ⟨r, e⟩
  exact e
theorem vec_mut (s : Vec T) (i : Usize) (h : i.val < s.val.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) s i
    ⦃ r back => r = s.val[i.val] ∧ ∀ x, (back x).val = s.val.set i.val x ⦄ := by
  step as ⟨r, back, e, e'⟩
  exact ⟨e, fun x => by simp [e']⟩
theorem vec_at' (s : Vec T) (i : Usize) (h : i.val < s.val.length) : alloc.vec.Vec.index_usize s i ⦃ r => r = s.val[i.val] ⦄ := by
  simpa using vec_at s i h
theorem vec_mut' (s : Vec T) (i : Usize) (h : i.val < s.val.length) : alloc.vec.Vec.index_mut_usize s i
    ⦃ r back => r = s.val[i.val] ∧ ∀ x, (back x).val = s.val.set i.val x ⦄ := by
  simpa only [alloc.vec.Vec.index_mut_slice_index] using vec_mut s i h
end
theorem zero_u8 (v : Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v =
    ok (alloc.vec.Vec.new U8) := vec_zero _ 0#u8 (fun _ => rfl) v
theorem zero_i128 (v : Vec I128) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes) v =
    ok (alloc.vec.Vec.new I128) := vec_zero _ 0#i128 (fun _ => rfl) v
theorem u32_cast (b : Usize) (h : b.val < 2 ^ 32) : (UScalar.cast .U32 b).val = b.val := by scalar_tac
end

/-! ## States -/
section
variable {Γ : Setting} {K : keys.Key} {p : sign.Pool}
theorem state_at (p : sign.Pool) {b : ℕ} (h : b < p.state.val.length) : (poolOf p).state[b]! = phaseOf p.state.val[b] := at_map _ _ h
theorem put_eq (p : sign.Pool) (v : Vec sign.Block) (b : ℕ) (x) (h : v.val = p.state.val.set b x) :
    poolOf { p with state := v } = (poolOf p).put b (phaseOf x) := by simp [poolOf, Pool.put, h, List.map_set]
theorem Good.put (G : Good Γ K p) (v : Vec sign.Block) (b : ℕ) (x) (h : v.val = p.state.val.set b x) (hx : BlockGood Γ x) :
    Good Γ K { p with state := v } :=
  ⟨G.shaped, by simpa [h] using G.len, G.set, G.party, G.place, fun y hy => by
    rw [h] at hy
    rcases List.mem_or_eq_of_mem_set hy with c | rfl
    · exact G.state y c
    · exact hx⟩
theorem refused (G : Good Γ K p) (e : sign.Abort) : Runs (ok (.Err e, p)) (some (.error (abortOf e), poolOf p)) (Gave Γ K) :=
  Glaze.Runs.ok ⟨rfl, rfl, G⟩
theorem Good.lt (G : Good Γ K p) {b : ℕ} (h : b < p.state.val.length) : b < p.ready.blocks.val ∧ b < 2 ^ 16 := by
  have := G.len; have := G.shaped.blocks.1; simp only [alloc.vec.Vec.length] at *; omega
end

/-! ## What the premises give -/
section
variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
theorem per_eq : (setting g A Φ).per = g.row.core.per_block.val := rfl
theorem l_eq : (setting g A Φ).l = (par (setOf g.row.core.format)).l := rfl
theorem signers_eq : (setting g A Φ).signers = g.row.core.signers.val := rfl
include E
theorem Env.sizes : RowSizes g.row := row_sizes E.made.row.1
theorem Env.max : Usize.max = 2 ^ 64 - 1 := E.w64.max
theorem Env.format : g.public.format = g.row.core.format := E.made.key.2.1
theorem Env.kl : (setting g A Φ).S.P = par (setOf g.row.core.format) ∧
    ((par (setOf g.row.core.format)).k = 6 ∧ (par (setOf g.row.core.format)).l = 5 ∨
      (par (setOf g.row.core.format)).k = 8 ∧ (par (setOf g.row.core.format)).l = 7) := by
  refine ⟨by rw [← E.format]; rfl, ?_⟩
  cases g.row.core.format
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
theorem Env.form : K.form = g.row.form := by
  have := E.serves.2.1
  simp only [keyOf, keyWith, setting, formOf, Prod.mk.injEq] at this
  cases h : K.form; cases h' : g.row.form
  simp only [h, h'] at this
  rw [UScalar.eq_of_val_eq this.1, UScalar.eq_of_val_eq this.2]
theorem Env.lengths : K.set.length = g.row.core.signers.val ∧ K.pairs.length = g.row.core.n.val := by
  have := E.serves.2.2.2.2
  simp only [keyOf, keyWith, setting, nats_length, strs, List.length_map] at this
  exact ⟨this.1, this.2.1⟩
theorem Env.secret : (setting g A Φ).secret = 32 ∨ (setting g A Φ).secret = 64 := by
  show secretOf _ = 32 ∨ secretOf _ = 64
  unfold secretOf; split <;> simp
theorem Env.hash : g.follows.numbers.layout.block.digest.val = (setting g A Φ).L.block.hash ∧
    ((setting g A Φ).L.block.hash = 48 ∨ (setting g A Φ).L.block.hash = 64) := by
  have h := E.made.follows.numbers.2
  refine ⟨h.block.hash, ?_⟩
  show (layoutOf _).block.hash = 48 ∨ (layoutOf _).block.hash = 64
  rcases h.known with e | e <;> rw [e] <;> simp [narrow, wide]
theorem Env.id {p} (G : Good (setting g A Φ) K p) : K.id.val < K.pairs.length ∧ p.ready.set.length = g.row.core.signers.val := by
  have h := G.place
  have : p.ready.party.val ∈ nats p.ready.set.val := List.idxOf_lt_length_iff.1 (by simpa [h.1] using h.2)
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  have := E.tested.set.2 x (G.set ▸ hx)
  refine ⟨by rw [E.lengths.2, ← G.party, ← e]; exact this, ?_⟩
  rw [← E.lengths.1]; simp only [alloc.vec.Vec.length, G.set]
end

theorem digest_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    wire.digest s x ⦃ r => bytes r.val = digest cshake l (parts x.val) ⦄ := by
  unfold wire.digest
  step with Glaze.draw_new_spec h x hx as ⟨d, hd⟩
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step with Glaze.fill_spec d _ hd as ⟨d', y, l1, e, _⟩
  simp at l1
  rw [Glaze.back_val _ _ (by simpa using l1), e]; simp [digest]

theorem block_spec [Ext] (p : sign.Pool) (msg : Slice U8) : p.block msg ⦃ r =>
    Res (fun a b => a.val = b ∧ b < p.state.val.length) r ((poolOf p).block (bytes msg.val)) ⦄ := by
  have := HEAD_val
  unfold sign.Pool.block Pool.block
  dsimp only
  split
  · rename_i c
    rw [need_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  rename_i c
  have hl : 12 ≤ msg.val.length := by scalar_tac
  rw [need_pos (by simpa using hl)]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  simp only [lift, bind_tc_ok, ok_bind]
  have eb : (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]))).val = number (((bytes msg.val).drop 8).take 4) := by
    rw [show (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]))).val =
      (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).val by scalar_tac, u32_from_le, ← bytes_drop, ← bytes_take]
    congr 2
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h1
    interval_cases i <;> simp [ea, eb, ec, ed]
  generalize UScalar.cast .Usize _ = bb at eb
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  rw [ne_of_eq _ (slice_eq s s1), bind_tc_ok, ← eb]
  have key : (bytes msg.val).take 8 = (poolOf p).ready.sid.take 8 ↔ s.val = s1.val := by
    rw [es, es1, ← bytes_inj]; simp [poolOf, readyOf, List.slice, bytes_take]
  have hs : (poolOf p).state.length = p.state.val.length := by simp [poolOf]
  by_cases e : s.val = s1.val
  · simp only [e, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · rw [need_neg (by rw [hs]; scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [need_pos ⟨key.2 e, by rw [hs]; scalar_tac⟩]; exact (spec_ok _).2 ⟨rfl, by scalar_tac⟩
  · simp only [e, decide_false, Bool.not_false, if_true]
    rw [need_neg fun x => e (key.1 x.1)]; exact (spec_ok _).2 rfl

theorem hedged_spec [Ext] {g A Φ K p} (E : Env g A Φ K) (G : Good (setting g A Φ) K p) (step : U8) (b : ℕ) (c msg fresh : Slice U8)
    (hc : bytes c.val = (poolOf p).ctx K.id.val b) (hl : c.length = 70 ∧ msg.length < 2 ^ 32 ∧ fresh.length < 2 ^ 32) :
    sign.hedged K step c msg fresh ⦃ z => text z.val =
      (poolOf p).bytesOf cshake (setting g A Φ) (keyOf g A K) step.val b (bytes msg.val) (bytes fresh.val) ∧ z.val.length ≤ 64 ⦄ := by
  have := E.max
  have hs := E.secret
  unfold sign.hedged
  simp only [to_vec_eq, bind_tc_ok, zn, zd, kd]
  refine spec_bind (extend_spec ⟨c⟩ msg (by simp only [vec_mk_val]; scalar_tac)) fun r er => ?_
  step with hedge_spec K (keyOf g A K).nonce (E.id G).1 step r.deref fresh (by simp [er]; scalar_tac) as ⟨a, ea⟩
  step with secret_spec (E.form ▸ E.made.row.2) as ⟨i, ei⟩
  have ei : i.val = (setting g A Φ).secret := by rw [ei, E.form]; rfl
  refine spec_bind (array_to a i (by simp; omega)) fun s es => (spec_ok _).2 ?_
  refine ⟨?_, by simp [es]⟩
  rw [Pool.bytesOf, ← ei, show (keyOf g A K).id = K.id.val from rfl, ← hc, ← bytes_append]
  simp only [deref_val, er, vec_mk_val] at ea
  simp only [text, vec_mk_val, es, bytes_take]
  rw [ea]; rfl

end Refine.GlazeJoined.Sign
