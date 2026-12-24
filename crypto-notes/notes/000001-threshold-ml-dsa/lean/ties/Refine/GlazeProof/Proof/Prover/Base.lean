import Refine.GlazeProof.Proof.Top
/-! # Calls that do not panic: loops, the field and the hashes

x ⦃ r => p r ⦄div says that x does not panic, and that what it returns, if it ends, meets p. The lemmas follow lengths alone, since
the calls of the field return on all words. -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {σ β : Type}

theorem dloop (body : σ → Result (ControlFlow σ β)) (I : σ → Prop) (post : β → Prop) (x : σ) (hx : I x)
    (h : ∀ x, I x → body x ⦃ r => match r with | cont x' => I x' | done y => post y ⦄div) : loop body x ⦃ post ⦄div := by
  have : ∀ x, I x → dspec (loop body x) post := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) post) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y post) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      refine dspec_bind' (h x hx) ?_
      rintro (x' | y) hr
      exacts [ih x' hr, .ret hr]
  exact this x hx
/-- A turn goes on with the range it and a state that meets J, or it ends the loop. -/
def Turn (it : Span) (J : σ → Prop) (post : β → Prop) : ControlFlow (Span × σ) β → Prop
  | cont x => x.1 = it ∧ J x.2
  | done y => post y
theorem turn_cont {it J} {post : β → Prop} {s : σ} : Turn it J post (cont (it, s)) ↔ J s := by simp [Turn]
@[simp] theorem turn_done {it} {J : σ → Prop} {post} {y : β} : Turn it J post (done y) ↔ post y := Iff.rfl
/-- A loop on a..b. I k s holds before the turn k. -/
theorem dspan (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ Turn it' (I (i.val + 1)) post ⦄div)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ Turn it' (fun _ => False) post ⦄div) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄div := by
  refine dloop body (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ ⟨rfl, le_rfl, hab, h0⟩ ?_
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine dspec_mono' (hs _ it it' s h2 ‹_› e h4) ?_
    rintro (⟨it2, s'⟩ | y) h
    · obtain ⟨e3, h⟩ := h
      obtain rfl : it2 = it' := e3
      exact ⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine dspec_mono' (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro (x | y) h
    exacts [h.2.elim, h]
@[simp, grind =, scalar_tac_simps] theorem slice_val {α : Type} (v : alloc.vec.Vec α) : v.slice.val = v.val := rfl
theorem deref_eq {α : Type} (v : alloc.vec.Vec α) : v.deref = v.slice := (Slice.eq_iff _ _).2 (deref_val v)
attribute [grind =, scalar_tac_simps] with_capacity_val deref_val vec_mk_val
/-- What unfolds the body of a call: binds of values, pairs, the wrappers that wipe, and vectors read as slices. -/
theorem plain : (∀ {α β : Type} (x : α) (f : α → Result β), (ok x >>= f) = f x) ∧ (∀ {α : Type} (x : α), lift x = ok x) ∧
    (∀ {α β γ : Type} (f : α → β → γ) a b, uncurry f (a, b) = f a b) ∧ (∀ {α β : Type} (p : α → β → Prop) a b, uncurry' p (a, b) = p a b) ∧
    (∀ {α : Type} i (x : α), zeroize.Zeroizing.new i x = ok ⟨x⟩) ∧
    (∀ {α : Type} i (x : zeroize.Zeroizing α), zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val) ∧
    (∀ {α : Type} i (x : zeroize.Zeroizing α), zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩)) ∧
    (∀ {α : Type} (v : alloc.vec.Vec α), v.deref = v.slice) ∧ (∀ {α : Type} (v : alloc.vec.Vec α), v.deref_mut = (v.slice, fun s => ⟨s⟩)) ∧
    (∀ {α : Type} (x : α) p, dspec (ok x) p ↔ p x) ∧ ∀ {σ β : Type} it (J : σ → Prop) post (y : β), Turn it J post (done y) ↔ post y :=
  ⟨fun x f => bind_tc_ok x f, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, deref_eq,
    fun _ => rfl, fun x _ => dspec_ok x, fun _ _ _ _ => Iff.rfl⟩
theorem pair {α : Type} {f : α → σ → Result β} {x : α × σ} {p} (h : f x.1 x.2 ⦃ p ⦄div) : uncurry f x ⦃ p ⦄div := h
/-- Closes goals on lengths. -/
macro "sizes" : tactic => `(tactic| all_goals ((try dsimp only); all_goals first
  | trivial | assumption | omega | scalar_tac | (refine ⟨?_, ?_⟩ <;> assumption) | (simp_all; done) | (simp_all; omega) | grind))
/-- Takes all calls in turn, up to the value. -/
macro "onward" : tactic => `(tactic| ((step* <;> repeat' (apply pair; beta_reduce; step*)) <;>
  (try simp only [plain, turn_cont]) <;> try sizes))
theorem total {x : Result β} {p q : β → Prop} (h : x ⦃ p ⦄) (e : ∀ r, p r → q r) : x ⦃ q ⦄div := spec_dspec _ _ _ (spec_mono h e)
theorem partly {γ} {x : Result β} {s : Option γ} {R} {q : β → Prop} (h : Runs x s R) (e : ∀ r, ∀ y ∈ s, R r y → q r) : x ⦃ q ⦄div :=
  dspec_mono' h.dspec fun r ⟨y, m, h⟩ => e r y m h

/-! ## Lists -/
@[step] theorem slice_at {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val] ∧ x ∈ v.val ⦄div := total (Slice.index_usize_spec v i h) fun _ e => ⟨e, e ▸ List.getElem_mem _⟩
@[step] theorem vec_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val] ∧ x ∈ v.val ⦄div := total (alloc.vec.Vec.index_usize_spec v i h) fun _ e => ⟨e, e ▸ List.getElem_mem _⟩
@[step] theorem slice_at_mut {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val] ∧ x ∈ v.val ∧ ∀ y, (back y).val = v.val.set i.val y ⦄div :=
  total (Slice.index_mut_usize_spec v i h) fun _ e => ⟨e.1, e.1 ▸ List.getElem_mem _, fun y => by rw [e.2]; simp⟩
@[step] theorem vec_at_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val] ∧ x ∈ v.val ∧ ∀ y, (back y).val = v.val.set i.val y ⦄div :=
  total (alloc.vec.Vec.index_mut_usize_spec v i h) fun _ e => ⟨e.1, e.1 ▸ List.getElem_mem _, fun y => by rw [e.2]; simp⟩
/-- r rows of c words. -/
def Mx (l : List Fps) (r c : ℕ) : Prop := l.length = r ∧ ∀ v ∈ l, v.val.length = c
theorem Mx.set {l r c} (h : Mx l r c) (i : ℕ) {v : Fps} (e : v.val.length = c) : Mx (l.set i v) r c :=
  ⟨by simpa using h.1, fun x m => (List.mem_or_eq_of_mem_set m).elim (h.2 x) (· ▸ e)⟩
theorem Mx.push {l r c} (h : Mx l r c) {v : Fps} (e : v.val.length = c) : Mx (l ++ [v]) (r + 1) c :=
  ⟨by simpa using h.1, fun x m => (List.mem_append.1 m).elim (h.2 x) fun m => List.mem_singleton.1 m ▸ e⟩
theorem Mx.nil (c) : Mx [] 0 c := ⟨rfl, nofun⟩
theorem clone_row (v : Fps) : alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
@[step] theorem clone_row_safe (v : Fps) : alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v ⦃ r => r = v ⦄div := by
  rw [clone_row]; exact .ret rfl
@[step] theorem words_safe (x : field.Fp) (n : Usize) : alloc.vec.from_elem field.Fp.Insts.CoreCloneClone x n ⦃ v =>
    v.val.length = n.val ∧ ∀ w ∈ v.val, w = x ⦄div :=
  total (alloc.vec.from_elem_spec _ x n rfl) fun _ e => ⟨e.2, fun _ m => List.eq_of_mem_replicate (e.1 ▸ m)⟩
@[step] theorem rows_safe (x : Fps) (n : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone) x n ⦃ v =>
    Mx v.val n.val x.val.length ∧ ∀ w ∈ v.val, w = x ⦄div :=
  total (alloc.vec.from_elem_spec _ x n (clone_row x)) fun _ e =>
    have (w) (m : w ∈ _) : w = x := List.eq_of_mem_replicate (e.1 ▸ m)
    ⟨⟨e.2, fun w m => this w m ▸ rfl⟩, this⟩
@[step] theorem extend_words (v : Fps) (s : Slice field.Fp) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄div :=
  total (extend_spec' _ (fun _ => rfl) v s h) fun _ e => e
@[step] theorem resize_words (v : Fps) (n : Usize) (x) :
    alloc.vec.Vec.resize field.Fp.Insts.CoreCloneClone v n x ⦃ r => r.val.length = n.val ⦄div :=
  total (alloc.vec.Vec.resize_spec _ v n x rfl) fun _ e => by simp [e]
@[step] theorem to_vec_words (s : Slice field.Fp) : alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄div :=
  total (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun _ e => by rw [e]; rfl

@[step] theorem shr_one (x : Usize) : (x >>> 1#i32 : Result Usize) ⦃ r => r.val = x.val / 2 ⦄div :=
  total (Usize.ShiftRight_IScalar_spec x 1#i32 (by simp) (by cases System.Platform.numBits_eq <;> simp [*])) fun _ h => by
    rw [h.1]; exact Nat.shiftRight_eq_div_pow _ 1
@[step] theorem shl_one (x : Usize) (hx : x.val ≤ 2 ^ 20) : (x <<< 1#i32 : Result Usize) ⦃ r => r.val = 2 * x.val ⦄div :=
  total (Usize.ShiftLeft_IScalar_spec x 1#i32 (by simp) (by cases System.Platform.numBits_eq <;> simp [*])) fun _ h => by
    have : 2 ^ 32 ≤ Usize.size := by rw [Usize.size, Usize.numBits]; cases System.Platform.numBits_eq <;> simp [*]
    rw [h.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp; omega

/-! ## The field -/
theorem reduce_once_safe (u : U64) : field.reduce_once u ⦃ _ => True ⦄div := by
  unfold field.reduce_once
  generalize core.num.U64.overflowing_sub u field.P = p
  obtain ⟨t, b⟩ := p
  simp only [lift, bind_tc_ok]
  onward
theorem redc_safe (t : U128) : field.redc t ⦃ _ => True ⦄div := by
  unfold field.redc
  have := P_val
  step; step; step; step; step
  step; step; step
  exact reduce_once_safe _
@[step] theorem add_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ _ => True ⦄div := by
  unfold field.Fp.Insts.CoreOpsArithAddFpFp.add
  step; step with reduce_once_safe; onward
@[step] theorem sub_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => Canon a → Canon b → Canon r ⦄div := by
  by_cases c : Canon a ∧ Canon b
  · exact total (sub_spec a b c.1 c.2) fun _ h _ _ => h.1
  refine dspec_mono' (P₀ := fun _ => True) ?_ fun _ _ x y => (c ⟨x, y⟩).elim
  unfold field.Fp.Insts.CoreOpsArithSubFpFp.sub
  generalize core.num.U64.overflowing_sub a b = p
  obtain ⟨t, b⟩ := p
  simp only [lift, bind_tc_ok]
  onward
@[step] theorem mul_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ _ => True ⦄div := by
  unfold field.Fp.Insts.CoreOpsArithMulFpFp.mul
  step; step; step
  step with redc_safe; onward
@[step] theorem add_assign_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign a b ⦃ _ => True ⦄div := add_safe a b
@[step] theorem sub_assign_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign a b ⦃ _ => True ⦄div :=
  dspec_mono' (sub_safe a b) fun _ _ => trivial
@[step] theorem mul_assign_safe (a b : field.Fp) : field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign a b ⦃ _ => True ⦄div := mul_safe a b
@[step] theorem new_safe (x : U64) : field.Fp.new x ⦃ r => Canon r ⦄div := total (new_spec x) fun _ h => h.1
@[step] theorem from_i64_safe (x : I64) : field.Fp.from_i64 x ⦃ r => Canon r ⦄div := by
  unfold field.Fp.from_i64
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v : i.val = x.val := by rw [hi]; simp
  have v1 : i1.val = 16476570255361 := by rw [hi1, UScalar.hcast_val_eq, P_val]; rfl
  step as ⟨i2, hi2⟩
  have v2 : i2.val = 16476570255361 * 2 ^ 19 := by rw [hi2, v1]; simp only [I128.size, I128.numBits]; decide +kernel
  onward
@[step] theorem to_u64_safe (x : field.Fp) : field.Fp.to_u64 x ⦃ r => r.val < 16476570255361 ⦄div := by
  unfold field.Fp.to_u64
  step
  exact total (redc_spec _ (by scalar_tac)) fun _ h => h.1
@[step] theorem pow_safe (a : field.Fp) (e : U64) : field.Fp.pow a e ⦃ _ => True ⦄div := by
  unfold field.Fp.pow field.Fp.pow_loop
  refine dloop _ (fun _ => True) _ _ trivial ?_
  rintro ⟨e, b, c⟩ -
  unfold field.Fp.pow_loop.body
  dsimp only
  split
  · step; split <;> step*
  · exact .ret trivial
@[step] theorem inverse_safe (a : field.Fp) : field.Fp.inverse a ⦃ _ => True ⦄div := by
  unfold field.Fp.inverse
  have := P_val
  step*
@[step] theorem centered_safe (x : field.Fp) : field.Fp.centered x ⦃ r => |r.val| < 2 ^ 45 ⦄div := by
  unfold field.Fp.centered
  have hP := P_val
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have vv : v.val = i.val := by
    rw [hv, UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨i1, hi1⟩
  have v1 : i1.val = 16476570255361 := by rw [hi1, UScalar.hcast_val_eq, hP]; rfl
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have v3 : i3.val = 8238285127680 := by rw [hi3, UScalar.hcast_val_eq, hi2, hP]; rfl
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have v6 : i6.val = if i4.val < 0 then 16476570255361 else 0 := by rw [hi6, (Scalar.sign_and hi5 i1).2, v1]
  have b6 : 0 ≤ i6.val ∧ i6.val ≤ 16476570255361 := by rw [v6]; split <;> omega
  step as ⟨r, hr⟩
  rw [abs_lt]; omega
@[step] theorem root_safe (n : Usize) (hn : n.val.isPowerOfTwo) (h : n.val ≤ 2 ^ 17) : field.Fp.root_of_unity n ⦃ _ => True ⦄div :=
  total (root_of_unity_spec n hn h) fun _ _ => trivial

/-! ## Hashes -/
/-- A sponge that takes input. -/
def Takes (x : mldsa.keccak.Xof) : Prop := ∃ r n d M, Took x r n d M
/-- A stream that gives output. -/
def Live (s : mldsa.keccak.Stream) : Prop := ∃ f i, Gives s f i
@[step] theorem labelled_safe (S : Slice U8) (h : 0 < S.val.length) (hS : S.val.length < 2 ^ 32) : mldsa.keccak.Xof.labelled S ⦃ Takes ⦄div :=
  total (Mldsa.labelled_spec S (List.ne_nil_of_length_pos h) (by omega)) fun _ h => ⟨_, _, _, _, h⟩
@[step] theorem absorb_safe (x) (s : Slice U8) (h : Takes x) : mldsa.keccak.Xof.absorb x s ⦃ Takes ⦄div :=
  let ⟨_, _, _, _, h⟩ := h; total (Mldsa.absorb_spec x s h) fun _ h => ⟨_, _, _, _, h⟩
@[step] theorem absorb_string_safe (x) (s : Slice U8) (h : Takes x) (hs : s.val.length < 2 ^ 32) : mldsa.keccak.Xof.absorb_string x s ⦃ Takes ⦄div :=
  let ⟨_, _, _, _, h⟩ := h; total (Mldsa.absorb_string_spec x s h (by omega)) fun _ h => ⟨_, _, _, _, h⟩
@[step] theorem absorb_number_safe (x) (n : U64) (h : Takes x) : mldsa.keccak.Xof.absorb_number x n ⦃ Takes ⦄div :=
  let ⟨_, _, _, _, h⟩ := h; total (Mldsa.absorb_number_spec x n h) fun _ h => ⟨_, _, _, _, h⟩
@[step] theorem finish_safe (x) (h : Takes x) : mldsa.keccak.Xof.finish x ⦃ Live ⦄div :=
  let ⟨_, _, _, _, h⟩ := h; total (Mldsa.finish_spec x h) fun _ h => ⟨_, _, h⟩
@[step] theorem squeeze_safe (s) (out : Slice U8) (h : Live s) :
    mldsa.keccak.Stream.squeeze s out ⦃ t y => Live t ∧ y.val.length = out.val.length ⦄div :=
  let ⟨_, _, h⟩ := h; total (Mldsa.squeeze_spec s out h) fun _ h => ⟨⟨_, _, h.2.2⟩, h.1⟩
@[step] theorem sample_fp_safe (s) (h : Live s) : hash.sample_fp s ⦃ x t => Canon x ∧ Live t ⦄div :=
  let ⟨_, _, h⟩ := h; partly (sample_fp_runs s h) fun _ _ _ h => ⟨h.1, _, _, h.2.2⟩
@[step] theorem sample_fps_safe (s) (n : Usize) (h : Live s) : hash.sample_fps s n ⦃ v t => v.val.length = n.val ∧ Live t ⦄div :=
  let ⟨_, _, h⟩ := h; partly (sample_fps_runs s h n) fun _ _ m h => ⟨h.1.length.trans (draws_length m), _, _, h.2⟩
@[step] theorem to_bytes_safe (x : field.Fp) : field.Fp.to_bytes x ⦃ _ => True ⦄div := by
  unfold field.Fp.to_bytes
  step*
@[step] theorem absorb_elements_safe (x) (v : Slice field.Fp) (h : Takes x) : hash.absorb_elements x v ⦃ Takes ⦄div := by
  unfold hash.absorb_elements hash.absorb_elements_loop
  refine dspan _ (fun _ y => Takes y) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' y _ hi e hy
    simp only [hash.absorb_elements_loop.body, e, plain]
    onward
  · intro it it' y e hy
    simp only [hash.absorb_elements_loop.body, e, plain]
    exact hy
/-- A hash with digests of at most 64 bytes. -/
def Fit (h : hash.Hasher) : Prop := Takes h.base ∧ h.out.val ≤ 64
@[step] theorem start_safe (h : hash.Hasher) (f : Fit h) : hash.Hasher.start h ⦃ Takes ⦄div := total (start_spec h) fun _ e => e ▸ f.1
@[step] theorem end_safe (h : hash.Hasher) (x) (f : Fit h) (t : Takes x) : hash.Hasher.end h x ⦃ _ => True ⦄div := by
  unfold hash.Hasher.end
  have := f.2
  onward
@[step] theorem node_safe (h : hash.Hasher) (f : Fit h) (a b : Digest) : hash.Hasher.node h a b ⦃ _ => True ⦄div := by
  unfold hash.Hasher.node
  have := f.2
  step*
@[step] theorem leaf_hash_safe (h : pcs.Hashers) (f : Fit h.leaf) (p v salt) : pcs.leaf h p v salt ⦃ _ => True ⦄div := by
  unfold pcs.leaf
  step*
theorem After.takes {x l T} (h : After x l T) : Takes x := ⟨_, _, _, _, h.2⟩
@[step] theorem hashers_safe (su : proof.Setup) (L : Level) (h : ParamsIs su.p L) (hL : Small L) (c : Slice U8) (hc : c.length < 2 ^ 30) :
    proof.Setup.hashers su c ⦃ r => Fit r.leaf ∧ Fit r.node ∧ r.salt.val = L.salt ⦄div :=
  total (hashers_spec su L h c hc) fun _ h =>
    ⟨⟨After.takes h.leaf.1, h.leaf.2 ▸ hL.hash⟩, ⟨After.takes h.node.1, h.node.2 ▸ hL.hash⟩, h.salt⟩

end Refine.Glaze.Safe
