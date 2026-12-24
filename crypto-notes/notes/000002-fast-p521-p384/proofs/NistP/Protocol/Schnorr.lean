import NistP.Protocol.Encoding
import NistP.Protocol.SchnorrExec

/-!
# The Schnorr signature, on the group of points

The executable functions of `NistP.Protocol.SchnorrExec` decide the equation `s G = R + c A` on
`C.Point`. The hash function is arbitrary here: nothing below rests on a property of it.
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr
variable (C : Curve) (S : Suite)

/-- The challenge of the points `R` and `A` and the message. -/
def chal (R A : C.Point) (ctx m : Bytes) : C.S :=
  challenge C.toParams S (C.encodeC R) (C.encodeC A) ctx m

/-- The bytes of the signature `(R, s)`. -/
def encodeSig (R : C.Point) (s : C.S) : Bytes := C.encodeC R ++ beBytes C.bytes s.val

/-- `pk` and `sig` are the encodings of finite points `A`, `R` and of the scalar `s`. -/
structure Parsed (pk sig : Bytes) (A R : C.Point) (s : C.S) : Prop where
  A_ne : A ≠ 0
  R_ne : R ≠ 0
  pk_eq : pk = C.encodeC A
  sig_eq : sig = encodeSig C R s

/-- The definition of a valid signature. -/
def Valid (pk ctx m sig : Bytes) : Prop :=
  ∃ A R s, Parsed C pk sig A R s ∧ s • C.G = R + chal C S R A ctx m • A

/-- The secret scalar of a seed. -/
def secret (seed : Bytes) : C.S := secretScalar C.toParams S seed

variable {C S}

theorem challenge_lt (R pk ctx m : Bytes) : challenge C.toParams S R pk ctx m < C.n :=
  Nat.mod_lt _ C.n_prime.pos

theorem nz_cast_ne_zero (h : Bytes) : ((nz (scalar C.toParams h) : ℕ) : C.S) ≠ 0 := by
  unfold nz
  split
  · simp
  · rename_i h0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact h0 (Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ C.n_prime.pos))

theorem secret_ne_zero (seed : Bytes) : secret C S seed ≠ 0 := nz_cast_ne_zero _

theorem mul_g (k : ℕ) : C.mul k C.g = C.toExec ((k : C.S) • C.G) := by
  rw [← toExec_G, toExec_mul, natCast_smul]

theorem take_encodeSig {R : C.Point} (h : R ≠ 0) (s : C.S) :
    (encodeSig C R s).take (C.bytes + 1) = C.encodeC R :=
  List.take_left' (length_encodeC h)

theorem drop_encodeSig {R : C.Point} (h : R ≠ 0) (s : C.S) :
    beNat ((encodeSig C R s).drop (C.bytes + 1)) = s.val := by
  rw [encodeSig, List.drop_left' (length_encodeC h), beNat_beBytes (val_lt_bytes_S s)]

theorem length_encodeSig {R : C.Point} (h : R ≠ 0) (s : C.S) :
    (encodeSig C R s).length = 2 * C.bytes + 1 := by
  simp [encodeSig, length_encodeC h]; omega

/-- STATUS: A key and a signature have at most one reading as points and a scalar. -/
theorem Parsed.unique {pk sig : Bytes} {A R A' R' : C.Point} {s s' : C.S}
    (h : Parsed C pk sig A R s) (h' : Parsed C pk sig A' R' s') : A = A' ∧ R = R' ∧ s = s' := by
  have e := h.sig_eq.symm.trans h'.sig_eq
  refine ⟨encodeC_injective (h.pk_eq.symm.trans h'.pk_eq), encodeC_injective ?_,
    ZMod.val_injective _ ?_⟩
  · rw [← take_encodeSig h.R_ne s, e, take_encodeSig h'.R_ne]
  · rw [← drop_encodeSig h.R_ne s, e, drop_encodeSig h'.R_ne]

/-- A string of the right length with `s` in range is the signature made of its parts. -/
private theorem sig_eq_of {sig : Bytes} {R : C.Point} (hl : sig.length = 2 * C.bytes + 1)
    (hs : beNat (sig.drop (C.bytes + 1)) < C.n) (hR : sig.take (C.bytes + 1) = C.encodeC R) :
    sig = encodeSig C R (beNat (sig.drop (C.bytes + 1)) : ℕ) := by
  rw [encodeSig, ZMod.val_cast_of_lt hs, beBytes_beNat' (by simp; omega), ← hR,
    List.take_append_drop]

private theorem ne_zero_of {P : C.Point} {A : ℕ × ℕ} (h : C.toExec P = some A) : P ≠ 0 := by
  rintro rfl; cases h

private theorem exists_some {P : C.Point} (h : P ≠ 0) : ∃ A, C.toExec P = some A :=
  Option.ne_none_iff_exists'.1 fun e => h (toExec_eq_none_iff.1 e)

/-- The executable statement `t` stands for the points `A`, `R` and the scalars `s`, `c`. -/
structure Stands (t : Statement) (A R : C.Point) (s c : C.S) : Prop where
  A_eq : C.toExec A = some t.A
  R_eq : C.toExec R = some t.R
  s_eq : t.s = s.val
  c_eq : t.c = c.val

theorem parse_of_parsed {pk sig : Bytes} {A R : C.Point} {s : C.S} (h : Parsed C pk sig A R s)
    (ctx m : Bytes) :
    ∃ t, parse C.toParams S pk ctx m sig = some t ∧ Stands t A R s (chal C S R A ctx m) := by
  obtain ⟨hA, hR, rfl, rfl⟩ := h
  obtain ⟨a, ha⟩ := exists_some hA
  obtain ⟨r, hr⟩ := exists_some hR
  refine ⟨⟨s.val, challenge C.toParams S (C.encodeC R) (C.encodeC A) ctx m, a, r⟩, ?_, ha, hr, rfl,
    (ZMod.val_cast_of_lt (challenge_lt ..)).symm⟩
  simp only [parse, take_encodeSig hR, drop_encodeSig hR, length_encodeSig hR, ZMod.val_lt,
    exec_decodeC_iff.2 ⟨A, ha, rfl⟩, exec_decodeC_iff.2 ⟨R, hr, rfl⟩, and_self, ite_true]

theorem parsed_of_parse {pk ctx m sig : Bytes} {t : Statement}
    (h : parse C.toParams S pk ctx m sig = some t) :
    ∃ A R s, Parsed C pk sig A R s ∧ Stands t A R s (chal C S R A ctx m) := by
  have h0 := h
  simp only [parse] at h
  split at h
  · rename_i hc
    split at h
    · rename_i a r ha hr
      obtain ⟨A, hA, eA⟩ := exec_decodeC_iff.1 ha
      obtain ⟨R, hR, eR⟩ := exec_decodeC_iff.1 hr
      have hp : Parsed C pk sig A R _ := ⟨ne_zero_of hA, ne_zero_of hR, eA, sig_eq_of hc.1 hc.2 eR⟩
      obtain ⟨t', e, ht⟩ := parse_of_parsed (S := S) hp ctx m
      obtain rfl : t' = t := Option.some.inj (e.symm.trans h0)
      exact ⟨A, R, _, hp, ht⟩
    · cases h
  · cases h

/-- STATUS: The verifier that decodes `R` accepts exactly the valid signatures: `pk` and `sig` encode
finite points `A`, `R` and a reduced scalar `s` with `s G = R + c A`. -/
theorem verifyDecoded_iff {pk ctx m sig : Bytes} :
    verifyDecoded C.toParams S pk ctx m sig = true ↔ Valid C S pk ctx m sig := by
  have key : ∀ {t : Statement} {A R : C.Point} {s c : C.S}, Stands t A R s c →
      ((C.mul t.s C.g == C.add (some t.R) (C.mul t.c (some t.A))) = true ↔ s • C.G = R + c • A) := by
    intro t A R s c h
    rw [beq_iff_eq, mul_g, ← h.A_eq, ← h.R_eq, toExec_mul, toExec_add, toExec_injective.eq_iff,
      h.s_eq, h.c_eq, val_smul, ZMod.natCast_zmod_val]
  unfold verifyDecoded
  constructor
  · intro h
    split at h
    · cases h
    · rename_i t ht
      obtain ⟨A, R, s, hp, hs⟩ := parsed_of_parse ht
      exact ⟨A, R, s, hp, (key hs).1 h⟩
  · rintro ⟨A, R, s, hp, he⟩
    obtain ⟨t, e, ht⟩ := parse_of_parsed (S := S) hp ctx m
    rw [e]; exact (key ht).2 he

/-- STATUS: The verifier that does not decode `R`, but encodes `s G - c A` and compares bytes,
accepts exactly the valid signatures. -/
theorem verify_iff {pk ctx m sig : Bytes} :
    verify C.toParams S pk ctx m sig = true ↔ Valid C S pk ctx m sig := by
  have key : ∀ (A : C.Point) (s c : ℕ), C.add (C.mul s C.g) (C.neg (C.mul c (C.toExec A))) =
      C.toExec ((s : C.S) • C.G - (c : C.S) • A) := by
    intro A s c
    rw [mul_g, toExec_mul, toExec_neg, toExec_add, natCast_smul c, sub_eq_add_neg]
  constructor
  · intro h
    simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hs⟩, h⟩ := h
    split at h
    · cases h
    · rename_i a ha
      obtain ⟨A, hA, rfl⟩ := exec_decodeC_iff.1 ha
      rw [← hA, key] at h
      split at h
      · cases h
      · rename_i q hq
        rw [beq_iff_eq, ← hq] at h
        change C.encodeC _ = _ at h
        refine ⟨A, _, _, ⟨ne_zero_of hA, ne_zero_of hq, rfl, sig_eq_of hl hs h.symm⟩, ?_⟩
        rw [chal, h, sub_add_cancel]
  · rintro ⟨A, R, s, ⟨hA, hR, rfl, rfl⟩, he⟩
    obtain ⟨a, ha⟩ := exists_some hA
    obtain ⟨r, hr⟩ := exists_some hR
    have hQ : C.add (C.mul s.val C.g) (C.neg (C.mul
        (challenge C.toParams S (C.encodeC R) (C.encodeC A) ctx m) (some a))) = some r := by
      rw [← ha, key, ZMod.natCast_zmod_val, he, chal, add_sub_cancel_right, hr]
    simp only [verify, take_encodeSig hR, drop_encodeSig hR, length_encodeSig hR, ZMod.val_lt,
      exec_decodeC_iff.2 ⟨A, ha, rfl⟩, hQ]
    simp [← hr, encodeC]

/-- STATUS: `R` need not be decoded: the two verifiers give the same answer on every input. -/
theorem verify_eq_verifyDecoded (pk ctx m sig : Bytes) :
    verify C.toParams S pk ctx m sig = verifyDecoded C.toParams S pk ctx m sig := by
  rw [Bool.eq_iff_iff, verify_iff, verifyDecoded_iff]

theorem publicKey_eq (seed : Bytes) :
    publicKey C.toParams S seed = C.encodeC (secret C S seed • C.G) := by
  rw [publicKey, mul_g]; rfl

/-- STATUS: Signing gives `(R, s) = (r G, r + c a)`, where the nonce `r` is not zero. -/
theorem sign_eq (seed pk ctx m : Bytes) :
    ∃ r : C.S, r ≠ 0 ∧ r = nonce C.toParams S seed pk ctx m ∧ sign C.toParams S seed pk ctx m =
      encodeSig C (r • C.G)
        (r + challenge C.toParams S (C.encodeC (r • C.G)) pk ctx m * secret C S seed) := by
  refine ⟨_, nz_cast_ne_zero _, rfl, ?_⟩
  rw [sign, mul_g, encodeSig, secret, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
  rfl

/-- STATUS: Completeness: every signature made under a seed and its own public key is accepted, for
every hash function. -/
theorem verify_sign (seed ctx m : Bytes) :
    verify C.toParams S (publicKey C.toParams S seed) ctx m
      (sign C.toParams S seed (publicKey C.toParams S seed) ctx m) = true := by
  obtain ⟨r, hr, -, e⟩ := sign_eq (C := C) (S := S) seed (publicKey C.toParams S seed) ctx m
  rw [verify_iff, e, publicKey_eq]
  refine ⟨_, _, _, ⟨smul_ne_zero (secret_ne_zero seed) C.G_ne_zero, smul_ne_zero hr C.G_ne_zero,
    rfl, rfl⟩, ?_⟩
  rw [add_smul, mul_smul, chal]

/-- STATUS: Two valid signatures of one message under one key that have the same `R` are equal. -/
theorem Valid.eq_of_take_eq {pk ctx m sig sig' : Bytes} (h : Valid C S pk ctx m sig)
    (h' : Valid C S pk ctx m sig') (e : sig.take (C.bytes + 1) = sig'.take (C.bytes + 1)) :
    sig = sig' := by
  obtain ⟨A, R, s, ⟨-, hR, hA, rfl⟩, he⟩ := h
  obtain ⟨A', R', s', ⟨-, hR', hA', rfl⟩, he'⟩ := h'
  rw [take_encodeSig hR, take_encodeSig hR'] at e
  obtain rfl := encodeC_injective e
  obtain rfl := encodeC_injective (hA.symm.trans hA')
  rw [(smul_left_inj C.G_ne_zero).1 (he.trans he'.symm)]

/-! ## Domain separation -/

/-- STATUS: For contexts of at most 255 bytes, the hashed string determines the role, the context and
the data. -/
theorem hashInput_inj {role role' : UInt8} {ctx ctx' data data' : Bytes} (h : ctx.length < 256)
    (h' : ctx'.length < 256) (e : hashInput S role ctx data = hashInput S role' ctx' data') :
    role = role' ∧ ctx = ctx' ∧ data = data' := by
  simp only [hashInput, List.cons.injEq, List.append_cancel_left_eq, true_and] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hl : ctx.length = ctx'.length := by
    have := congrArg UInt8.toNat e2
    simp only [UInt8.toNat_ofNat'] at this
    omega
  exact ⟨e1, List.append_inj e3 hl⟩

/-- STATUS: Key prefixing: for finite points and contexts of at most 255 bytes, the string hashed for a
challenge determines `R`, the key, the context and the message. -/
theorem challenge_input_inj {R A R' A' : C.Point} (hR : R ≠ 0) (hA : A ≠ 0) (hR' : R' ≠ 0)
    (hA' : A' ≠ 0) {ctx ctx' m m' : Bytes} (h : ctx.length < 256) (h' : ctx'.length < 256)
    (e : hashInput S 2 ctx (C.encodeC R ++ C.encodeC A ++ m) =
      hashInput S 2 ctx' (C.encodeC R' ++ C.encodeC A' ++ m')) :
    R = R' ∧ A = A' ∧ ctx = ctx' ∧ m = m' := by
  obtain ⟨-, e1, e2⟩ := hashInput_inj h h' e
  obtain ⟨e3, e4⟩ := List.append_inj e2
    (by simp [length_encodeC hR, length_encodeC hA, length_encodeC hR', length_encodeC hA'])
  obtain ⟨e5, e6⟩ := List.append_inj e3 (by rw [length_encodeC hR, length_encodeC hR'])
  exact ⟨encodeC_injective e5, encodeC_injective e6, e1, e4⟩

/-- STATUS: A Schnorr signature that is valid for one message is valid for another under the same key
exactly if the two challenges are equal. -/
theorem chal_eq_of_valid {pk sig ctx ctx' m m' : Bytes} {A R : C.Point} {s : C.S}
    (hp : Parsed C pk sig A R s) (h : Valid C S pk ctx m sig) :
    Valid C S pk ctx' m' sig ↔ chal C S R A ctx m = chal C S R A ctx' m' := by
  obtain ⟨A₁, R₁, s₁, hp₁, he⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp₁
  constructor
  · rintro ⟨A₂, R₂, s₂, hp₂, he'⟩
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp₂
    exact (Curve.smul_left_inj hp.A_ne).1 (add_left_cancel (he.symm.trans he'))
  · intro e
    exact ⟨A, R, s, hp, e ▸ he⟩

/-! ## Batches -/

/-- What a statement lacks to hold: `s G - R - c A`. Coordinates that are no point count as the point
at infinity. -/
noncomputable def defect (t : Statement) : C.Point :=
  (t.s : C.S) • C.G - ((C.ofExec (some t.R)).getD 0 + (t.c : C.S) • (C.ofExec (some t.A)).getD 0)

theorem Stands.defect_eq {t : Statement} {A R : C.Point} {s c : C.S} (h : Stands t A R s c) :
    defect t = s • C.G - (R + c • A) := by
  rw [defect, ofExec_eq_some_iff.2 h.A_eq, ofExec_eq_some_iff.2 h.R_eq, h.s_eq, h.c_eq,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Option.getD_some, Option.getD_some]

/-- STATUS: A signature is valid exactly if it parses and the defect `s G - R - c A` is zero. -/
theorem valid_iff_defect {pk ctx m sig : Bytes} : Valid C S pk ctx m sig ↔
    ∃ t, parse C.toParams S pk ctx m sig = some t ∧ defect (C := C) t = 0 := by
  constructor
  · rintro ⟨A, R, s, hp, he⟩
    obtain ⟨t, e, ht⟩ := parse_of_parsed (S := S) hp ctx m
    exact ⟨t, e, by rw [ht.defect_eq, he, sub_self]⟩
  · rintro ⟨t, e, h0⟩
    obtain ⟨A, R, s, hp, ht⟩ := parsed_of_parse e
    exact ⟨A, R, s, hp, sub_eq_zero.1 (ht.defect_eq ▸ h0)⟩

theorem parseAll_iff {ctx : Bytes} {items : List Item} {ts : List Statement} :
    parseAll C.toParams S ctx items = some ts ↔
      List.Forall₂ (fun i t => parse C.toParams S i.pk ctx i.m i.sig = some t) items ts := by
  induction items generalizing ts with
  | nil => simp [parseAll, eq_comm]
  | cons i is ih =>
    rw [parseAll, List.forall₂_cons_left_iff]
    constructor
    · intro h
      split at h
      · rename_i t us ht hus
        exact ⟨t, us, ht, ih.1 hus, (Option.some.inj h).symm⟩
      · cases h
    · rintro ⟨t, us, ht, hus, rfl⟩
      rw [ht, ih.2 hus]

/-- STATUS: On parsed signatures and for any weights, the batch equation holds exactly if the
weighted sum of the defects is zero. -/
theorem batchEquation_iff {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) (zs : List ℕ) :
    batchEquation C.toParams zs ts = true ↔
      ((zs.zip ts).map fun x => (x.1 : C.S) • defect (C := C) x.2).sum = 0 := by
  have hs : ∀ t ∈ ts, ∃ (A R : C.Point) (s c : C.S), Stands t A R s c := by
    have := parseAll_iff.1 h
    clear h
    induction this with
    | nil => simp
    | cons h _ ih =>
      obtain ⟨A, R, s, -, ht⟩ := parsed_of_parse h
      exact List.forall_mem_cons.2 ⟨⟨A, R, s, _, ht⟩, ih⟩
  have key : ∀ l : List (ℕ × Statement),
      (∀ x ∈ l, ∃ (A R : C.Point) (s c : C.S), Stands x.2 A R s c) →
      l.foldr (fun x acc => C.add (C.add (C.mul x.1 (some x.2.R))
        (C.mul (x.1 * x.2.c % C.n) (some x.2.A))) acc) none =
      C.toExec ((((l.map fun x => x.1 * x.2.s).sum : ℕ) : C.S) • C.G -
        (l.map fun x => (x.1 : C.S) • defect (C := C) x.2).sum) := by
    intro l hl
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, natCast_smul, zero_nsmul]; simp
    | cons x l ih =>
      obtain ⟨⟨A, R, s, c, ht⟩, hl⟩ := List.forall_mem_cons.1 hl
      rw [List.foldr_cons, ih hl, ← ht.A_eq, ← ht.R_eq, toExec_mul, toExec_mul, toExec_add,
        toExec_add, ← natCast_smul, ← natCast_smul, ZMod.natCast_mod]
      congr 1
      simp only [List.map_cons, List.sum_cons, ht.defect_eq, ht.s_eq, ht.c_eq, Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_zmod_val]
      module
  simp only [batchEquation]
  rw [beq_iff_eq, key _ fun x hx => hs _ (List.of_mem_zip hx).2, mul_g, ZMod.natCast_mod,
    toExec_injective.eq_iff, eq_comm, sub_eq_self]

/-- STATUS: Completeness of batches: a list of valid signatures is accepted, whatever the random
bytes are. -/
theorem verifyBatch_of_valid {ctx : Bytes} {items : List Item}
    (h : ∀ i ∈ items, Valid C S i.pk ctx i.m i.sig) (rnd : Bytes) :
    verifyBatch C.toParams S rnd ctx items = true := by
  have : ∃ ts, parseAll C.toParams S ctx items = some ts ∧ ∀ t ∈ ts, defect (C := C) t = 0 := by
    induction items with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons i is ih =>
      obtain ⟨hi, h⟩ := List.forall_mem_cons.1 h
      obtain ⟨t, e, h0⟩ := valid_iff_defect.1 hi
      obtain ⟨ts, es, hs⟩ := ih h
      exact ⟨t :: ts, by rw [parseAll, e, es], List.forall_mem_cons.2 ⟨h0, hs⟩⟩
  obtain ⟨ts, e, h0⟩ := this
  rw [verifyBatch, e]
  refine (batchEquation_iff e _).2 (List.sum_eq_zero fun P hP => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hP
  rw [h0 _ (List.of_mem_zip hx).2, smul_zero]

end NistP.Curve.Schnorr
