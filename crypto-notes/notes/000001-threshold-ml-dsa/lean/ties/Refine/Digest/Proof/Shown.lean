import Aggregate.Proof.Tabled
import Digest.Proof.Pack
import Fips204.Proof.Sample
import Refine.Digest.Proof.Hides
import Refine.Digest.Proof.Signatures

/-! # Constants, the round trip of a signature, and the form that shows the digest -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Common Classical
open Aggregate (moduleDigest ProofSystem Shown Signed)

theorem constants : Constants :=
  ⟨P_spec, lambda_spec, remainder_val, by unfold trapdoor.MAX_SIGNATURES; rfl, digest_bytes_spec,
    by unfold matrix.STREAM_BYTES; rfl, bound_eq⟩

open Fips204 Refine.Mldsa

/-- The verifier accepts only keys and signatures of the right lengths, under a key that expands. -/
theorem accepted_facts {b : Bound} {pk M sig : Bytes} (h : verifyInternal ml65 real b pk M sig = some true) :
    pk.length = 1952 ∧ sig.length = 3309 ∧ (expandA ml65 real b (pkDecode ml65 pk).1).isSome := by
  simp only [verifyInternal, verifyMu, Bind.bind, Pure.pure] at h
  split_ifs at h with hl
  · cases h
  rcases hd : sigDecode ml65 sig with ⟨ct, z, oh⟩
  rcases hp : pkDecode ml65 pk with ⟨rho, t1⟩
  simp only [hd, hp] at h
  cases oh with
  | none => cases h
  | some _ =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, -⟩ := h
    have e1 : ml65.pkLen = 1952 := by decide
    have e2 : ml65.sigLen = 3309 := by decide
    exact ⟨by omega, by omega, by rw [hA]; rfl⟩

/-- Where the model's unpack gives a signature, the code's unpack returns it. -/
theorem unpack_gives (pk M : Slice U8) (x : RustDigits) {sig : Bytes} (hp : pk.val.length = 1952)
    (hx : InRange (digits x)) (hs : sig.length = 3309)
    (e : unpack real used (Rust.bytes pk.val) (Rust.bytes M.val) (digits x) = sig) :
    digits.unpack pk M x ⦃ s => (s.map fun s => Rust.bytes s.val) = some sig ⦄ := by
  refine spec_mono (signatures.2.2.2.2 pk M x hp hx) fun r hr => ?_
  rw [e] at hr
  cases r with
  | none => rw [← show [] = sig from hr] at hs; cases hs
  | some s => exact congrArg some hr

/-- An accepted signature packs into digits in range, which the model unpacks to it. -/
theorem pack_gives {pk M : Bytes} (sig : Slice U8)
    (hv : verifyInternal ml65 real used pk M (Rust.bytes sig.val) = some true) :
    digits.pack sig ⦃ r => ∃ x ∈ r, InRange (digits x) ∧ unpack real used pk M (digits x) = Rust.bytes sig.val ⦄ := by
  obtain ⟨X, hX, hin, hun⟩ := packing real used _ _ _ hv
  refine spec_mono (signatures.2.2.1 sig) fun r hr => ?_
  obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 (hr.trans hX)
  exact ⟨x, rfl, hin, hun⟩

theorem roundTrip : RoundTrip := fun pk M' sig hv =>
  spec_mono (pack_gives sig hv) fun _ ⟨x, hx, hin, hun⟩ =>
    ⟨x, hx, unpack_gives pk M' x (by simpa using (accepted_facts hv).1) hin (accepted_facts hv).2.1 hun⟩

/-- Rust digits for the model's digits. -/
def rustDigits (Y : Digits) : RustDigits :=
  Array.make 11#usize (List.ofFn fun i : Fin 11 => Array.make 256#usize
    (List.ofFn fun u : Fin 256 => (⟨BitVec.ofNat 16 (digit Y i u).toNat⟩ : U16)) (by rw [List.length_ofFn]; rfl))
    (by rw [List.length_ofFn]; rfl)

theorem digits_rust {Y : Digits} (h : InRange Y) : digits (rustDigits Y) = Y := by
  refine digits_ext (fun i hi => ?_) ?_ ?_
  · ext u
    rw [digit_cell _ i hi u]
    simp only [cell, rustDigits]
    rw [make_get _ _ _ _ hi, make_get _ _ _ _ u.isLt]
    have hb := h (.ofNat _ (i / 6)) (.ofNat _ i) u
    have h2 : ∀ c g, bound c g ≤ 1654 := fun c g => by fin_cases c <;> fin_cases g <;> simp [bound]
    have h2 := h2 (.ofNat _ (i / 6)) (.ofNat _ i)
    show (((digit Y i u).toNat % 2 ^ 16 : ℕ) : ℤ) = digit Y i u
    unfold digit
    omega
  · ext u; rfl
  · ext u
    have := h 1 5 u
    rw [show bound 1 5 = 0 from rfl] at this
    show Y 1 5 u = 0
    omega

/-- Each opening in the model is one that the code accepts. -/
theorem opens_code {Addr : Type} [Fintype Addr] {T : Addr → StreamBytes} {s : Finset Addr} {d : digest.Digest}
    {Y : Addr → Digits} (hs : s.card ≤ 4096) (h : (moduleDigest Addr).Opens (tableOf T) s (ofWords (words d)) Y) :
    (codeDigest Addr).Opens T s d fun α => rustDigits (Y α) := by
  obtain ⟨h1, h2, τ, h3⟩ := h
  have e : ∑ α ∈ s, Aggregate.matrices (tableOf T) α * red (digits (rustDigits (Y α))) =
      ∑ α ∈ s, Aggregate.matrices (tableOf T) α * red (Y α) := sum_congr rfl fun α hα => by rw [digits_rust (h2 α hα)]
  refine (tests T s d _ hs).2 ⟨h1, fun α hα => ?_, τ, fun t g hu => ?_⟩
  · exact (congrArg InRange (digits_rust (h2 α hα))).mpr (h2 α hα)
  · exact ⟨(h3 t g hu).1, (h3 t g hu).2.trans (congrFun (congrFun e t) g).symm⟩

theorem slice_val {α : Type} (p : Slice α) : slice p.val = .ok p := by
  rw [slice, dif_pos (by simp)]
  exact congrArg _ (Slice.ext _ _ (by simp))

/-- Two bounds under which ExpandA ends give one signature. -/
theorem unpack_reach {b : Bound} {pk : Bytes} (M : Bytes) (Y : Digits)
    (h : (expandA ml65 real b (pkDecode ml65 pk).1).isSome) : unpack real b pk M Y = Aggregate.signatureOf real pk M Y := by
  have ex : ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := ⟨b, h⟩
  have h' : (expandA ml65 real (Aggregate.reach real pk) (pkDecode ml65 pk).1).isSome := by
    rw [Aggregate.reach, dif_pos ex]; exact ex.choose_spec
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 h'
  obtain rfl : A = A' := (expandA_keeps _).unique hA hA'
  simp only [Aggregate.signatureOf, unpack, hA, hA']

theorem unpacked_eq (pk M : Slice U8) (x : RustDigits) (hp : pk.val.length = 1952)
    (hx : InRange (digits x)) : unpacked (Rust.bytes pk.val) (Rust.bytes M.val) x =
      unpack real used (Rust.bytes pk.val) (Rust.bytes M.val) (digits x) := by
  unfold unpacked
  simp only [Rust.unbytes_bytes, slice_val, bind_tc_ok]
  exact okOr_spec (p := fun r : Option (Array U8 3309#usize) => (r.map fun s => Rust.bytes s.val).getD [] = _)
    (signatures.2.2.2.2 pk M x hp hx) _

theorem matrix_some {x : Array U8 57936#usize} : (∃ m, matrix.matrix_of x = .ok (some m)) ↔ (matrixOf (draws x)).isSome := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (matrix_of_spec x)
  rw [e]
  rcases hr with ⟨rfl, h⟩ | ⟨m, G, rfl, h, -⟩ <;> simp [h]

theorem expand_some {p : Slice U8} : (∃ key, mldsa.verify.PublicKey.expand .MlDsa65 p = .ok (some key)) ↔
    p.val.length = 1952 ∧ (expandA ml65 real used (pkDecode ml65 (Rust.bytes p.val)).1).isSome := by
  obtain ⟨r, e, hr, -⟩ := spec_imp_exists (public_expand_spec .MlDsa65 p)
  rw [e]
  refine Iff.trans ?_ hr
  cases r <;> simp

variable (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ)

theorem codeShown_faithful (S : ProofSystem Shown)
    (hrel : ∀ x w, S.rel x w → ∃ digits, Signed Fips204.real b x digits) : (codeShown b S).Faithful := by
  rintro T s₀ lists ⟨l, d⟩ w e ⟨hl, hn, hall⟩ hr he
  let o : List (Bytes × Bytes) × Value :=
    (l.map fun e : Slice U8 × Slice U8 => (Rust.bytes e.1.val, Rust.bytes e.2.val), ofWords (words d))
  have cover : (Aggregate.shownForm real b addressOf S).cover o e = (codeShown b S).cover (l, d) e :=
    Finset.ext fun _ => (@List.mem_toFinset _ (_) _ _).trans (@List.mem_toFinset _ (_) _ _).symm
  obtain ⟨h1, h2, Y, h3, h4⟩ := Aggregate.shownForm_faithful real b addressOf S hrel (tableOf T) s₀ lists o w e
    ⟨(List.length_map _).trans_le hl, hn, fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact matrix_some.1 (hall p hp).1⟩ hr he
  rw [cover] at h1 h2 h3
  refine ⟨h1, h2, _, opens_code h2 h3, ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨hlen, hexp⟩ := expand_some.1 (hall p hp).2
  have hY := h3.2.1 _ h1
  have hd := digits_rust hY
  have e := (unpacked_eq p.1 p.2 _ hlen ((congrArg InRange hd).mpr hY)).trans
    ((congrArg _ hd).trans (unpack_reach _ _ hexp))
  exact (congrArg (Aggregate.Valid (Aggregate.mldsa65 real b) _ _) e).mpr h4

open Aggregate Aggregate.Form in
theorem flatDigestBound : FlatDigestBound b U n ε := by
  intro S A hrel hsnd hA
  have h1 := (Proof.flatDigest A.machine : FlatDigest (mldsa65 real b) _ (codeDigest _) (codeShown b S) U A.machine)
    addressOf (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤ binds (codeShown_faithful b S hrel)
  simp only [wide_top, add_zero] at h1 ⊢
  refine h1.trans ?_
  calc _ ≤ ∑ u : Fin U, (mlweOnBytes (tester A.machine (fun pk => addressOf (pk u)) (· = u) ⊤) +
          (mldsa65 real b).euf .closed (forger A.machine (fun pk => addressOf (pk u)) (· = u) u) + ε n) := by
        refine sum_le_sum fun u _ => ?_
        gcongr
        · exact hides _
        · exact hsnd.elim
            (fun h => (Proof.soundness : Soundness (mldsa65 real b) _ (codeDigest _) (codeShown b S) U) A n ε _ h hA)
            fun h => (tabled (F := codeShown b S) A n ε h hA).2 _
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]; rfl

theorem frames : Frames := by
  intro a a' j j' _ _ hj hj' h
  have len (x : ℕ) : (Fips204.integerToBytes x 4).length = 4 := by simp [Fips204.integerToBytes]
  unfold frame at h
  rw [List.append_assoc, List.append_assoc, List.append_assoc (cs := a'), List.append_assoc (bs := Fips204.integerToBytes j' 4)] at h
  obtain ⟨h1, h2⟩ := List.append_inj (List.append_cancel_left h) ((len j).trans (len j').symm)
  refine ⟨List.append_cancel_left h2, ?_⟩
  have e0 := congrArg (fun l : Bytes => (l.getD 0 0).val) h1
  have e1 := congrArg (fun l : Bytes => (l.getD 1 0).val) h1
  simp [Fips204.integerToBytes, List.range_succ] at e0 e1
  omega

theorem games : Games :=
  ⟨frames, flatDigestBound, fun _ _ => ⟨tests, marks, binds, hides, fun X b =>
    ⟨innerBound X b, fun U n ε => ⟨twoLayerBound X b U n ε, byPositionBound X b U n ε⟩⟩⟩⟩

end Refine.Digest
