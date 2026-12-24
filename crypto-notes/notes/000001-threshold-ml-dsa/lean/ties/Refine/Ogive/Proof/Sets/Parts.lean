import Refine.Ogive.Proof.Sets.Params
import Refine.Ogive.Proof.Sets.Level
import Refine.Rime.Proof.Sample
import Refine.Rime.Proof.Accept
import Refine.Rime.Proof.Keycheck
import Refine.Rime.Proof.Steer
import Refine.Rime.Proof.Frame
/-! # The calls into the crate rime -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly AllRed AllUnder read)
open AllLive.Tie (word fqs)
open Rime.Tie (Sized pair In In1 vz vq pz coef co1 Chal Is65 TrialsAre key dig array_index slice_index vec_index)
open AllLive (shift)
variable [X : ogive.Ext] {φ : Fns}

/-! ## Vectors -/
omit X in
theorem IsVec.pair {b : ℕ} {x : rime.arith.Pair} {y : Pair} : IsVec b x y ↔ Rime.Tie.IsPair b x y := Iff.rfl
omit X in
theorem IsVec.mono {a b : ℕ} {x : rime.arith.Pair} {y : Pair} (h : IsVec a x y) (hab : a ≤ b) : IsVec b x y :=
  ⟨h.1, h.2.1, fun p hp k hk => by have := h.2.2.1 p hp k hk; omega, fun p hp k hk => by have := h.2.2.2 p hp k hk; omega⟩
omit X in
/-- The coefficients of a vector, by place. -/
theorem IsVec.coefs {b : ℕ} {x : rime.arith.Pair} {y : Pair} (h : IsVec b x y) :
    (∀ p : Fin (5 * 256), coef x.one.val p.val = y.1 p ∧ |y.1 p| ≤ b) ∧ ∀ p : Fin (6 * 256), coef x.two.val p.val = y.2 p ∧ |y.2 p| ≤ b := by
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := h
  refine ⟨fun p => ⟨rfl, ?_⟩, fun p => ⟨rfl, ?_⟩⟩
  · have := Rime.Tie.in_iff.1 b1 p.val (by have := p.isLt; omega)
    exact abs_le.2 ⟨this.1, by have := this.2; show coef _ _ ≤ _; omega⟩
  · have := Rime.Tie.in_iff.1 b2 p.val (by have := p.isLt; omega)
    exact abs_le.2 ⟨this.1, by have := this.2; show coef _ _ ≤ _; omega⟩
omit X in
theorem isVec_of {b : ℕ} {x : rime.arith.Pair} {y : Pair} (hs : Sized x) (hp : pair x = y) (h1 : ∀ p, |y.1 p| ≤ b) (h2 : ∀ p, |y.2 p| ≤ b) :
    IsVec b x y := by
  subst hp
  exact ⟨hs, rfl, Rime.Tie.in_of_abs fun i hi => h1 ⟨i, by rw [hs.1] at hi; omega⟩,
    Rime.Tie.in_of_abs fun i hi => h2 ⟨i, by rw [hs.2] at hi; omega⟩⟩
omit X in
theorem IsVec.both {b : ℕ} {x : rime.arith.Pair} {y : Pair} (h : IsVec b x y) : Rime.Tie.Both b y :=
  ⟨fun p => by have := (h.coefs.1 p).2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this,
    fun p => by have := (h.coefs.2 p).2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
omit X in
theorem one_eq (x : rime.arith.Pair) : rime.parts.Vector.one x = ok (alloc.vec.Vec.deref x.one) := rfl
omit X in
theorem two_eq (x : rime.arith.Pair) : rime.parts.Vector.two x = ok (alloc.vec.Vec.deref x.two) := rfl
@[step] theorem vector_zero_spec : rime.parts.Vector.zero 65#u8 ⦃ r => IsVec 0 r 0 ⦄ := by
  unfold rime.parts.Vector.zero
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.zero_spec l) fun z ⟨z1, z2⟩ => (spec_ok _).2 ?_
  have cu (i : ℕ) : coef (rime.arith.Pair.one z).val i = 0 := by rw [z1, Rime.Tie.coef_zeros]
  have cv (i : ℕ) : coef (rime.arith.Pair.two z).val i = 0 := by rw [z2, Rime.Tie.coef_zeros]
  exact isVec_of ⟨by simp [z1, hl.l'], by simp [z2, hl.k]⟩ (Prod.ext (funext fun i => cu i) (funext fun i => cv i))
    (fun _ => by simp) fun _ => by simp
/-- Both parts, and the vector that two slices give back. -/
theorem parts_spec (x : rime.arith.Pair) : rime.parts.Vector.parts x ⦃ r => r.1.1.val = x.one.val ∧ r.1.2.val = x.two.val ∧
    ∀ a b, rime.arith.Pair.one (r.2 (a, b)) = ⟨a⟩ ∧ rime.arith.Pair.two (r.2 (a, b)) = ⟨b⟩ ⦄ := by
  unfold rime.parts.Vector.parts
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
@[step] theorem times_spec (c : SignedPoly) (s : rime.arith.Pair) {B : ℕ} {N : Pair} (hc : Chal 49 c) (hs : IsVec B s N) (hB : B ≤ 2 ^ 20) :
    rime.parts.times 65#u8 c s ⦃ r => IsVec (49 * B) r (shift (pz c) N) ⦄ := by
  unfold rime.parts.times
  exact spec_bind level_spec fun l hl => spec_bind (Rime.Tie.times_spec hl c s hc hs (by omega) (by omega))
    fun r h => (spec_ok _).2 h
theorem parts_scaled_spec (x : rime.arith.Pair) {B : ℕ} {y : Pair} (h : IsVec B x y) (hB : B ≤ 2 ^ 21) :
    rime.parts.scaled 65#u8 x ⦃ r => IsVec (4 * B) r (Rime.scaled y) ⦄ := by
  unfold rime.parts.scaled
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.zeros_eq _) fun u hu => spec_bind (Rime.Tie.zeros_eq _) fun v hv => ?_
  have cu (i : ℕ) : coef u.val i = 0 := by rw [hu, Rime.Tie.coef_zeros]
  have cv (i : ℕ) : coef v.val i = 0 := by rw [hv, Rime.Tie.coef_zeros]
  have z : IsVec 0 ⟨u, v⟩ 0 := isVec_of ⟨by simp [hu, hl.l'], by simp [hv, hl.k]⟩
    (Prod.ext (funext fun i => cu i) (funext fun i => cv i)) (fun _ => by simp) fun _ => by simp
  refine spec_bind (Rime.Tie.add_scaled_spec 1#i32 x _ h z (by simp; omega) (by decide)) fun r hr => ?_
  simpa [rime.wipe.Wiped.new, IsVec.pair] using hr

/-! ## Rime's test and key check -/
theorem trials_spec {ρ : Row} (h : ρ ∈ rows) (z : U64) (hz : z.val = 64 * ρ.V) : rime.parts.trials z ⦃ t => TrialsAre t (64 * ρ.V) ⦄ := by
  have := (tame h).V
  exact hz ▸ Rime.Tie.trials_spec z (by omega) (by omega)
theorem IsGroup.trials {x : group.Group} {g : Group} (h : IsGroup x g) : TrialsAre x.trials (64 * g.τ.row.V) := by
  obtain ⟨z, hz, e⟩ := h.tables.2.2
  have := trials_spec h.terms.row.1 z hz
  rwa [e, spec_ok] at this
theorem energy_spec (w : rime.arith.Pair) {c : Rime.Challenge} {N : Pair} (hw : IsVec (2 ^ 15) w (shift c N)) :
    rime.parts.energy w ⦃ r => r.val = Rime.energy c N ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 43 ⦄ := by
  exact Rime.Tie.energy_spec w hw.1 hw.2.1 (hw.2.1 ▸ hw.both)
theorem exponent_spec (l : U64) (x w : rime.arith.Pair) (Q : I64) {c : Rime.Challenge} {N y : Pair} (hw : IsVec (2 ^ 15) w (shift c N))
    (hx : IsVec (2 ^ 21) x y) (hl : l.val < 2 ^ 40) (hQ : Q.val = Rime.energy c N) (hQ' : 0 ≤ Q.val ∧ Q.val ≤ 2 ^ 43) :
    rime.parts.exponent 1#u64 l x w Q ⦃ r => r.val = 2 * ((1 : ℕ) : ℤ) * Rime.cross c N y + Rime.energy c N + l.val ⦄ := by
  exact spec_mono (Rime.Tie.exponent_spec 1#u64 l x w Q hw.1 hx.1 hw.2.1 (hw.2.1 ▸ hw.both)
    (hx.2.1 ▸ (hx.mono (b := 2 ^ 23) (by norm_num)).both) (by decide) hl hQ (by omega)) fun r h => hx.2.1 ▸ h.1
theorem accept_spec (t words : Array U64 64#usize) (e : I64) {Z D L : ℕ} {c : Rime.Challenge} {N x : Pair} (u : Fin 64 → Rime.B 8)
    (ht : TrialsAre t Z) (hu : ∀ j : Fin 64, (words.val[j.val]!).val = Rime.le (u j))
    (he : e.val = 2 * (D : ℤ) * Rime.cross c N x + Rime.energy c N + L) :
    rime.parts.accept t e words ⦃ r => r = Rime.accept Z D L c N x u ⦄ := by
  exact Rime.Tie.accept_spec t words e u ht hu he
theorem key_check_spec {r : params.Row} {ρ : Row} (hr : IsRow r ρ) (hn : ρ.n = 0) (x : rime.arith.Pair) (hx : Sized x) :
    rime.parts.key_check 65#u8 r.nb r.nom r.tilt r.off x ⦃ b => b = Rime.keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (pair x) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, e1, e2, e3, e4⟩ := hr.fields
  have t : ∀ ρ ∈ rows, ρ.n = 0 → Rime.Tie.Tame ρ.nb ρ.nom ρ.tilt ρ.off := by unfold Rime.Tie.Tame; decide +kernel
  unfold rime.parts.key_check
  refine spec_bind level_spec fun l hl => ?_
  have := Rime.Tie.key_check_spec l hl r.nb r.nom r.tilt r.off ρ.tilt e2 (by rw [e4, e1, e3]; exact t ρ hr.1 hn) x hx
  rwa [e4, e1, e3] at this

/-! ## Draws and hashes -/
theorem parts_f_spec (hX : Computes φ) (k : Array U8 32#usize) (purpose : U8) (first : U32) (label : Array U8 64#usize)
    (out : Slice (Array U8 136#usize)) (h : out.val.length = 1) : ogive.rime.parts.f k purpose first label out ⦃ r =>
      r.val.length = 1 ∧ bytes (r.val[0]!).val = List.ofFn (φ.block (bytes k.val) purpose.val first.val (bytes label.val)) ⦄ := by
  unfold ogive.rime.parts.f
  have := first.hBounds
  refine spec_bind (Rime.Tie.blocks_of hX.rime k purpose first _ label (by simp [h]; scalar_tac) (by simp [h])) fun w ⟨h1, h2⟩ => ?_
  have h1 : w.val.length = 1 := by simpa [h] using h1
  step as ⟨s, hs⟩
  · simp [h, h1]
  rw [hs, deref_val]
  refine ⟨h1, ?_⟩
  rw [← ofFn_fixed 136 _ (w.val[0]!).property, h2 0 (by simp [h])]; rfl
theorem gaussian_spec (hX : Computes φ) {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ} (hs : Refine.Gauss.IsShape s v₁ v₂ 5 6) (k purpose label) :
    ogive.rime.parts.gaussian 65#u8 s k purpose label ⦃ x good =>
      let y := Rime.gaussianSample v₁ v₂ fun i => φ.block (bytes k.val) purpose.val i (bytes label.val)
      good = y.isSome ∧ IsVec (2 ^ 21) x (y.getD 0) ⦄ := by
  unfold ogive.rime.parts.gaussian
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.gaussian_spec hX.rime hl hs k purpose label) ?_
  rintro ⟨x, good⟩ h
  exact (spec_ok _).2 h
theorem bounded_spec (hX : Computes φ) (k label) : ogive.rime.parts.bounded 65#u8 k label ⦃ x good =>
    let y := Rime.stockPiece fun i => φ.block (bytes k.val) 7 i (bytes label.val)
    good = y.isSome ∧ Sized x ∧ ∀ v ∈ y, IsVec 4 x v ⦄ := by
  unfold ogive.rime.parts.bounded
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.bounded_spec hX.rime hl k label) ?_
  rintro ⟨x, good⟩ h
  exact (spec_ok _).2 h
/-- The message hash and the operator ? after it, which passes on a context of at most 255 bytes. -/
theorem message_hash_then (hX : Computes φ) {β : Type} {post : β → Prop} {f} {e : ogive.Abort} (tr : Array U8 64#usize)
    (ctx msg : Slice U8) (hc : ctx.length < 256) (hm : 66 + ctx.length + msg.length ≤ Usize.max)
    (k : ∀ r : Array U8 64#usize, bytes r.val = muOf (bytes tr.val) (bytes ctx.val) (bytes msg.val) → f (.Continue r) ⦃ post ⦄) :
    (ogive.rime.parts.message_hash tr ctx msg >>= fun o => core.option.Option.ok_or o e >>= fun r =>
      core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ post ⦄ := by
  refine spec_bind (Pₘ := fun o => ∃ r, o = some r ∧ bytes r.val = muOf (bytes tr.val) (bytes ctx.val) (bytes msg.val)) ?_ ?_
  · unfold ogive.rime.parts.message_hash
    dsimp only
    rw [if_pos (by scalar_tac)]
    exact spec_bind (Rime.Tie.message_hash_spec hX.rime tr ctx msg hc hm) fun r h => (spec_ok _).2 ⟨r, rfl, h⟩
  · rintro _ ⟨r, rfl, h⟩
    simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] using k r h
theorem expand_a_spec (hX : Computes φ) (rho : Array U8 32#usize) :
    ogive.rime.parts.expand_a 65#u8 rho ⦃ a => Rime.Tie.IsMat a ((shakes φ).matrix (key rho)) ⦄ := by
  unfold ogive.rime.parts.expand_a
  exact spec_bind level_spec fun l hl => spec_bind (Rime.Tie.expand_a_spec hX.rime hl rho) fun r h => (spec_ok _).2 h
theorem offset_spec (shift : U32) {κ : Fin 4096} (h : shift.val = κ.val) : ogive.rime.parts.offset 65#u8 shift ⦃ r =>
    r.val.length = 5 ∧ In (-1) 2 r.val ∧ vq 5 r.val = Rime.shiftOf κ ⦄ := by
  unfold ogive.rime.parts.offset
  exact spec_bind level_spec fun l hl => Rime.Tie.offset_spec l shift hl h

/-! ## ext.rs -/
@[step] theorem identity_spec (hX : Computes φ) (k : Array U8 32#usize) : ext.identity k ⦃ r =>
    bytes r.val = if φ.rime.made (fix 32 (bytes k.val)) then List.ofFn (φ.rime.pub (fix 32 (bytes k.val))) else [] ⦄ :=
  hX.rime.identity k
@[step] theorem sign_spec (hX : Computes φ) (k : Array U8 32#usize) (ctx msg : Slice U8) (rnd : Array U8 32#usize) (h : ctx.length < 256) :
    ext.sign k ctx msg rnd ⦃ r => r.map (bytes ·.val) =
      (φ.rime.sign (fix 32 (bytes k.val)) (bytes ctx.val) (bytes msg.val) (fix 32 (bytes rnd.val))).map List.ofFn ⦄ :=
  hX.rime.sign k ctx msg rnd h
@[step] theorem verify_spec (hX : Computes φ) (vk ctx msg sig : Slice U8) : ext.verify vk ctx msg sig ⦃ r => (r = true ↔
    vk.length = 2592 ∧ sig.length = 4627 ∧
      φ.rime.verify (fix 2592 (bytes vk.val)) (bytes ctx.val) (bytes msg.val) (fix 4627 (bytes sig.val)) = true) ⦄ :=
  hX.rime.verify vk ctx msg sig
@[step] theorem verify_stock_spec (hX : Computes φ) (pk ctx msg sig : Slice U8) : ext.verify_stock pk ctx msg sig ⦃ r => (r = true ↔
    Fips204.verify Fips204.ml65 Fips204.real Mldsa.used (bytes pk.val) (bytes msg.val) (bytes sig.val) (bytes ctx.val) =
      some (some true)) ⦄ := hX.rime.stock .MlDsa65 pk ctx msg sig
@[step] theorem kem_public_spec (hX : Computes φ) (d : Array U8 64#usize) :
    ext.kem_public d ⦃ r => bytes r.val = List.ofFn (φ.rime.ek (fix 64 (bytes d.val))) ⦄ := hX.rime.ek d
@[step] theorem kem_valid_spec (hX : Computes φ) (ek : Slice U8) (h : ek.length = 1568) :
    ext.kem_valid ek ⦃ r => r = φ.rime.valid (fix 1568 (bytes ek.val)) ⦄ := hX.rime.valid ek h
@[step] theorem encaps_spec (hX : Computes φ) (ek : Slice U8) (m : Array U8 32#usize) (h : ek.length = 1568)
    (hv : φ.rime.valid (fix 1568 (bytes ek.val))) : ext.encaps ek m ⦃ ct k =>
      bytes ct.val = List.ofFn (φ.rime.enc (fix 1568 (bytes ek.val)) (fix 32 (bytes m.val))).1 ∧
      bytes k.val = List.ofFn (φ.rime.enc (fix 1568 (bytes ek.val)) (fix 32 (bytes m.val))).2 ⦄ := by
  unfold ext.encaps ogive.rime.parts.encaps
  simp only [wiped_new, bind_tc_ok]
  obtain ⟨⟨ct, k⟩, e, h1, h2⟩ := spec_imp_exists (hX.rime.enc ek m h hv)
  rw [e]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  exact ⟨h1, by rw [← ofFn_fixed 32 _ k.property]; exact congrArg _ h2⟩
@[step] theorem decaps_spec (hX : Computes φ) (d : Array U8 64#usize) (ct : Slice U8) (h : ct.length = 1568) :
    ext.decaps d ct ⦃ k => bytes k.val = List.ofFn (φ.rime.dec (fix 64 (bytes d.val)) (fix 1568 (bytes ct.val))) ⦄ := by
  unfold ext.decaps ogive.rime.parts.decaps
  simp only [wiped_new, bind_tc_ok]
  obtain ⟨k, e, h1⟩ := spec_imp_exists (hX.rime.dec d ct h)
  rw [e]
  simp only [bind_tc_ok, spec_ok]
  rw [← ofFn_fixed 32 _ k.property]; exact congrArg _ h1
end Refine.Ogive
