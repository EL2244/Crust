import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Verify
import Fips204.Witness.Main
/-! # Runs of the code

The keys that keygen writes expand, so IsPublic and IsSigning hold of them, and each verifier accepts what the matching signer
writes under them. At each parameter set the code gives NIST's published keys and a published signature. It accepts a published
signature, and refuses it on another message. assemble rebuilds each accepted signature, and so does assemble_for under a key
of with_matrix. -/
namespace Refine.Mldsa.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Fips204.Witness Rust

/-- keygen wrote pk and sk from the seed, and said true. -/
def Made (set : params.Set) (seed : Array U8 32#usize) (pk sk : Slice U8) : Prop :=
  ∃ pk0 sk0, sign.keygen set seed pk0 sk0 = ok (true, pk, sk)
/-- The published cases of each set. -/
def keyCase : params.Set → KeyCase | .MlDsa44 => key44 | .MlDsa65 => key65 | .MlDsa87 => key87
def signCase : params.Set → SignCase | .MlDsa44 => sign44 | .MlDsa65 => sign65 | .MlDsa87 => sign87

variable {set : params.Set} {seed : Array U8 32#usize} {pk sk : Slice U8}

private theorem post {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : x ⦃ P ⦄) (e : x = ok a) : P a := (spec_ok _).1 (e ▸ h)
private theorem gives {x : Result Bool} {p : Prop} (h : x ⦃ r => (r = true ↔ p) ⦄) (hp : p) : x = ok true := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e, h.2 hp]
private theorem joined {α : Type} {x : Option (Option α)} {a : α} (h : x.join = some a) : x = some (some a) :=
  Option.join_eq_some_iff.1 h
private theorem slice (x : Bytes) (h : x.length ≤ 5000) : ∃ s : Slice U8, bytes s.val = x :=
  ⟨.from (unbytes x) (by rw [unbytes_length]; scalar_tac), by simp⟩
private theorem array (x : Bytes) (h : x.length = 32) : ∃ a : Array U8 32#usize, bytes a.val = x :=
  ⟨.from (unbytes x) (by simpa using h), by simp⟩
private theorem buffer (n : ℕ) (h : n ≤ 5000) : ∃ s : Slice U8, s.val.length = n := by
  obtain ⟨s, e⟩ := slice (.replicate n 0) (by simpa)
  exact ⟨s, by simpa using congrArg List.length e⟩
private theorem short (set : params.Set) : (par set).pkLen ≤ 5000 ∧ (par set).skLen ≤ 5000 ∧ (par set).sigLen ≤ 5000 := by
  obtain ⟨h1, h2, h3⟩ := Main.lengths
  simp only [Prod.mk.injEq] at h1 h2 h3
  cases set <;> simp only [par] <;> omega
private theorem hex_length (n N : ℕ) : (hex n N).length = n := by simp [hex, integerToBytes]
private theorem more : Bound.least.Le used := by simp [Bound.Le, Bound.least, used]
private theorem Made.paired (h : Made set seed pk sk) : (bytes pk.val).length = (par set).pkLen ∧
    (bytes sk.val).length = (par set).skLen ∧ Paired (par set) real used (bytes pk.val) (bytes sk.val) := by
  obtain ⟨pk0, sk0, e⟩ := h
  exact (Main.correct _ (par_stock set) _ _ _ _).1 _ ((post (keygen_spec set seed pk0 sk0) e).2.2 rfl)
private theorem made_of {p s : Bytes} (e : keyGen (par set) real .least (bytes seed.val) = some (p, s)) :
    ∃ pk sk, Made set seed pk sk ∧ bytes pk.val = p ∧ bytes sk.val = s := by
  replace e := (Main.monotone _ _ _ [] [] [] []).1 _ _ more _ e
  beta_reduce at e
  obtain ⟨pk0, lp⟩ := buffer _ (short set).1
  obtain ⟨sk0, ls⟩ := buffer _ (short set).2.1
  obtain ⟨⟨made, pk, sk⟩, run, h1, -, h3⟩ := spec_imp_exists (keygen_spec set seed pk0 sk0)
  obtain rfl : made = true := h1.2 ⟨lp, ls, by rw [e]; rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans (h3 rfl)))
  exact ⟨pk, sk, ⟨pk0, sk0, run⟩, rfl, rfl⟩

/-- Both keys of keygen expand. -/
theorem expands (h : Made set seed pk sk) : ∃ vk key, verify.PublicKey.expand set pk = ok (some vk) ∧
    sign.SigningKey.expand set sk = ok (some key) ∧ IsPublic vk (bytes pk.val) ∧ IsSigning key (bytes sk.val) := by
  obtain ⟨lp, ls, A, hA, -, -, -, epk, -⟩ := h.paired
  replace hA : expandA _ _ _ _ = some A := hA
  have lr : (skDecode (par set) (bytes sk.val)).rho.length = 32 := by
    simp only [skDecode, part, List.drop_zero, List.length_take, ls, Params.skLen]; omega
  obtain ⟨vk, e1, h1, h1'⟩ := spec_imp_exists (public_expand_spec set pk)
  obtain ⟨key, e2, h2, h2'⟩ := spec_imp_exists (signing_expand_spec set sk)
  obtain ⟨vk, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨by simpa using lp, by
    rw [epk, pkDecode, pkEncode, part_append_left _ _ lr, hA]; rfl⟩)
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (h2.2 ⟨by simpa using ls, by rw [hA]; rfl⟩)
  exact ⟨vk, key, e1, e2, (h1' _ rfl).2, (h2' _ rfl).2⟩

/-- verify accepts whatever sign writes under a key of keygen. -/
theorem accepts (h : Made set seed pk sk) {ctx M sig0 sig : Slice U8} {rnd : Array U8 32#usize}
    (e : sign.sign set sk ctx M rnd sig0 = ok (true, sig)) : verify.verify set pk ctx M sig = ok true :=
  gives (verify_spec ..) <| ((Main.correct _ (par_stock set) _ _ _ _).2 h.paired.2.1 h.paired.2.2 _ _ _ [] _).2.2.1
    (joined ((post (sign_spec ..) e).2.2 rfl))

/-- The same under expanded keys, for messages, digests and mu. -/
theorem accepts_expanded (h : Made set seed pk sk) {vk key} (hv : verify.PublicKey.expand set pk = ok (some vk))
    (hk : sign.SigningKey.expand set sk = ok (some key)) (ctx M sig0 sig : Slice U8) (oid : Array U8 11#usize)
    (mu : Array U8 64#usize) (rnd : Array U8 32#usize) :
    (sign.SigningKey.sign key ctx M rnd sig0 = ok (true, sig) → verify.PublicKey.verify vk ctx M sig = ok true) ∧
    (sign.SigningKey.sign_hashed key ctx oid M rnd sig0 = ok (true, sig) → verify.verify_hashed set pk ctx oid M sig = ok true) ∧
    (sign.SigningKey.sign_mu key mu rnd sig0 = ok (true, sig) → verify.PublicKey.verify_mu vk mu sig = ok true) := by
  obtain ⟨e1, h1⟩ := (post (public_expand_spec set pk) hv).2 _ rfl
  obtain ⟨e2, h2⟩ := (post (signing_expand_spec set sk) hk).2 _ rfl
  have c := (Main.correct _ (par_stock set) _ _ _ _).2 h.paired.2.1 h.paired.2.2
  refine ⟨fun e => gives (public_verify_spec _ _ _ _ h1) ?_, fun e => gives (verify_hashed_spec ..) ?_,
    fun e => gives (verify_mu_spec _ _ _ h1) ?_⟩
  · rw [e1]; exact (c _ _ _ [] _).2.2.1 (joined (e2 ▸ (post (signing_sign_spec _ _ _ _ _ h2) e).2.2 rfl))
  · exact (c _ _ _ _ _).2.2.2 (joined (e2 ▸ (post (sign_hashed_spec _ _ _ _ _ _ h2) e).2.2 rfl))
  · rw [e1]; exact (c _ _ [] [] _).1 (e2 ▸ (post (sign_mu_spec _ _ _ _ h2) e).2.2 rfl)

/-- keygen writes the published keys from the published seed. -/
theorem published_keys (set : params.Set) : ∃ seed pk sk, bytes seed.val = (keyCase set).seed ∧ Made set seed pk sk ∧
    sha3 32 (bytes pk.val) = (keyCase set).pkSum ∧ sha3 32 (bytes sk.val) = (keyCase set).skSum := by
  obtain ⟨p, s, e, h1, h2⟩ : (keyCase set).Holds (par set) := by
    cases set; exacts [keyGens.1, keyGens.2.1, keyGens.2.2]
  obtain ⟨seed, es⟩ := array (keyCase set).seed (by cases set <;> exact hex_length ..)
  obtain ⟨pk, sk, h, rfl, rfl⟩ := made_of (es ▸ e)
  exact ⟨seed, pk, sk, es, h, h1, h2⟩

/-- IsPublic and IsSigning hold of a pair of keys at each set. -/
theorem keys_exist (set : params.Set) :
    ∃ vk key pk sk, vk.set = set ∧ key.set = set ∧ IsPublic vk pk ∧ IsSigning key sk := by
  obtain ⟨seed, pk, sk, -, h, -⟩ := published_keys set
  obtain ⟨vk, key, e1, e2, h1, h2⟩ := expands h
  exact ⟨vk, key, _, _, ((post (public_expand_spec ..) e1).2 _ rfl).1, ((post (signing_expand_spec ..) e2).2 _ rfl).1, h1, h2⟩

/-- One whole run: keygen, then sign writes the published signature, and verify accepts it. -/
theorem honest_run (set : params.Set) : ∃ seed pk sk ctx M rnd sig0 sig, bytes seed.val = (signCase set).seed ∧
    bytes M.val = (signCase set).msg ∧ Made set seed pk sk ∧ sign.sign set sk ctx M rnd sig0 = ok (true, sig) ∧
    sha3 32 (bytes sig.val) = (signCase set).sigSum ∧ verify.verify set pk ctx M sig = ok true := by
  obtain ⟨p, s, g, e, e', hg, -⟩ : (signCase set).Holds (par set) := by
    cases set; exacts [signs_published.1, signs_published.2.1, signs_published.2.2.1]
  obtain ⟨seed, es⟩ := array (signCase set).seed (by cases set <;> exact hex_length ..)
  obtain ⟨pk, sk, h, rfl, rfl⟩ := made_of (es ▸ e)
  obtain ⟨M, eM⟩ := slice (signCase set).msg (by cases set <;> exact (hex_length ..).trans_le (by omega))
  obtain ⟨ctx, ec⟩ := slice [] (by simp)
  obtain ⟨rnd, er⟩ := array (.replicate 32 0) (by simp)
  obtain ⟨sig0, l⟩ := buffer _ (short set).2.2
  replace e' := (Main.monotone _ _ _ _ _ _ []).2.1 _ _ more _ e'
  beta_reduce at e'
  obtain ⟨⟨signed, sig⟩, run, h1, -, h3⟩ := spec_imp_exists (sign_spec set sk ctx M rnd sig0)
  rw [eM, ec, er, e'] at h1 h3
  obtain rfl : signed = true := h1.2 ⟨by simpa using h.paired.2.1, l, rfl⟩
  obtain rfl : g = bytes sig.val := Option.some.inj (h3 rfl)
  exact ⟨seed, pk, sk, ctx, M, rnd, sig0, sig, es, eM, h, run, hg, accepts h run⟩

/-- verify accepts a published signature of ML-DSA-65, and refuses it on a message with one more byte. -/
theorem tells_apart : ∃ pk ctx M M' sig : Slice U8, bytes pk.val = verify65.pk ∧ bytes sig.val = verify65.sig ∧
    bytes M'.val = 0 :: bytes M.val ∧ verify.verify .MlDsa65 pk ctx M sig = ok true ∧
    verify.verify .MlDsa65 pk ctx M' sig = ok false := by
  obtain ⟨l1, l2, l3, l4⟩ : verify65.pk.length = 1952 ∧ verify65.ctx.length = 133 ∧ verify65.msg.length = 961 ∧
      verify65.sig.length = 3309 := by simp only [verify65, hex_length, and_self]
  obtain ⟨pk, e1⟩ := slice verify65.pk (by omega)
  obtain ⟨ctx, e2⟩ := slice verify65.ctx (by omega)
  obtain ⟨M, e3⟩ := slice verify65.msg (by omega)
  obtain ⟨M', e4⟩ := slice (0 :: verify65.msg) (by rw [List.length_cons]; omega)
  obtain ⟨sig, e5⟩ := slice verify65.sig (by omega)
  have yes := (Main.monotone _ _ _ _ _ _ []).2.2.1 _ _ more _ accepts_published.2.1
  have no := (Main.monotone _ _ _ _ _ _ []).2.2.1 _ _ more _ refuses.1
  beta_reduce at yes no
  refine ⟨pk, ctx, M, M', sig, e1, e5, by rw [e3, e4], gives (verify_spec ..) (by rw [e1, e2, e3, e5]; exact yes), ?_⟩
  obtain ⟨r, e, h⟩ := spec_imp_exists (verify_spec .MlDsa65 pk ctx M' sig)
  rw [e1, e2, e4, e5, show par .MlDsa65 = ml65 from rfl, no] at h
  cases r
  · exact e
  · simp at h

/-- From the response and the hint that sig_decode gives and the cells that recompute gives, assemble writes sig over sig0.
So does assemble_for, on the challenge of sig and a key that with_matrix builds from the matrix and tr of vk. -/
def Rebuilds (vk : verify.PublicKey) (pk sig sig0 : Slice U8) : Prop :=
  ∃ z0 h0 w0 z h w1 c key, encode.sig_decode vk.set sig z0 h0 = ok (true, z, h) ∧
    verify.PublicKey.recompute vk sig z h w0 = ok w1 ∧ verify.PublicKey.assemble vk sig z w1 sig0 = ok (true, sig) ∧
    sample.challenge vk.set sig = ok c ∧ verify.PublicKey.with_matrix vk.set pk vk.a vk.tr = ok (some key) ∧
    verify.PublicKey.assemble_for key c sig z w1 sig0 = ok (true, sig)

private theorem wrote {x : Result (Bool × Slice U8)} {sig0 sig : Slice U8} {p : Prop} {s : Option Bytes}
    (h : x ⦃ done r => (done = true ↔ p) ∧ (done = false → r = sig0) ∧ (done = true → s = some (bytes r.val)) ⦄) (hp : p)
    (e : s = some (bytes sig.val)) : x = ok (true, sig) := by
  obtain ⟨⟨done, r⟩, run, h1, -, h3⟩ := spec_imp_exists h
  obtain rfl : done = true := h1.2 hp
  rw [run, (Slice.eq_iff r sig).2 (bytes_inj.1 (Option.some.inj ((h3 rfl).symm.trans e)))]
private theorem rebuilt {vk} (hk : IsPublic vk (bytes pk.val)) {mu : Bytes} {sig sig0 : Slice U8}
    (h : verifyMu (par vk.set) real used (bytes pk.val) mu (bytes sig.val) = some true) (l0 : sig0.val.length = sig.val.length) :
    Rebuilds vk pk sig sig0 := by
  obtain ⟨lp, ls, hH, -⟩ := Verifier.verifyMu_needs h
  obtain ⟨A, hA, hm⟩ := hk.2.1
  obtain ⟨s8, s7, -, sl, -⟩ := Verifier.sizes vk.set
  let z0 : Slice Poly := (Array.repeat 8#usize (Array.repeat 256#usize 0#u32)).to_slice
  let h0 : Slice Hint := (Array.repeat 8#usize (Array.repeat 256#usize false)).to_slice
  have lz : z0.val.length = 8 := by simp [z0]
  have lh : h0.val.length = 8 := by simp [h0]
  have ls' : sig.val.length = (par vk.set).sigLen := by simpa using ls
  obtain ⟨⟨b, z, H⟩, run1, -, lH, hb, hz⟩ := spec_imp_exists (sig_decode_spec vk.set sig z0 h0 (by omega) (by omega))
  obtain rfl : b = true := hb.2 ⟨ls', hH⟩
  obtain ⟨rz, ez, eH⟩ := hz rfl
  obtain ⟨x, hx, small, -⟩ := (Verifier.verifyMu_iff lp ls hA eH).1 h
  obtain ⟨w1, run2, -, lw, ew⟩ := spec_imp_exists
    (recompute_spec vk A sig z H z0 hk hA (by omega) rz (by omega) (by omega))
  have kw : (par vk.set).k ≤ w1.val.length := by have := lw.1; omega
  have cz := (congrArg Fips204.centre ez).trans (Verifier.centre_decoded _ _)
  obtain ⟨enc, few⟩ := sigEncode_sigDecode (par_stock vk.set) ls (Prod.ext rfl (Prod.ext rfl eH.symm))
  have e : assembleOn (par vk.set) A x (bytes pk.val) ((bytes sig.val).take ((par vk.set).lambda / 4)) (vq z.val _) (vi w1.val _) =
      some (bytes sig.val) := by
    simp only [assembleOn, ew x hx, hint_unique (par_stock _), cz]
    rw [if_pos ⟨trivial, small, few⟩]
    have e : (bytes sig.val).take ((par vk.set).lambda / 4) = (sigDecode (par vk.set) (bytes sig.val)).1 := by
      rw [sigDecode]; rfl
    exact congrArg some ((congrArg (sigEncode _ · _ _) e).trans enc)
  obtain ⟨c, run3, hc, -, -, ec⟩ := spec_imp_exists (challenge_spec vk.set sig (by omega))
  obtain ⟨key, run4, some, is⟩ := spec_imp_exists (with_matrix_spec vk.set pk vk.a vk.tr)
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (some.2 ⟨by simpa using lp, hm.1, hm.2.1⟩)
  obtain ⟨es, -, on⟩ := is key rfl
  replace on := on A hm
  refine ⟨z0, h0, z0, z, H, w1, c, key, run1, run2, wrote (assemble_total vk sig z w1 sig0 hk) ?_ ?_, run3, run4, ?_⟩
  · exact ⟨by omega, by omega, rz, kw, by rw [assemble_on _ _ hA hx, e]; rfl⟩
  · rw [assemble_on _ _ hA hx, e]
  · obtain ⟨set, a, t, tr⟩ := key
    obtain rfl : set = vk.set := es
    rw [← assembleOn_centre1 A (ec x hx)] at e
    exact wrote (assemble_for_spec ⟨vk.set, a, t, tr⟩ A c sig z w1 sig0 on hc)
      ⟨ls' ▸ sl, l0.trans ls', rz, kw, Option.isSome_iff_exists.2 ⟨_, e⟩⟩ e

/-- assemble and assemble_for rebuild each signature that verify_mu accepts, in any buffer of its length. -/
theorem rebuilds {vk} (hk : IsPublic vk (bytes pk.val)) {mu : Array U8 64#usize} {sig sig0 : Slice U8}
    (e : verify.PublicKey.verify_mu vk mu sig = ok true) (l0 : sig0.val.length = sig.val.length) : Rebuilds vk pk sig sig0 :=
  rebuilt hk ((post (verify_mu_spec vk mu sig hk) e).1 rfl) l0

/-- They rebuild the published signature of ML-DSA-65, in any buffer of its length. -/
theorem rebuilds_published : ∃ (pk sig : Slice U8) (vk : verify.PublicKey), bytes pk.val = verify65.pk ∧
    bytes sig.val = verify65.sig ∧ verify.PublicKey.expand .MlDsa65 pk = ok (some vk) ∧
    ∀ sig0 : Slice U8, sig0.val.length = sig.val.length → Rebuilds vk pk sig sig0 := by
  obtain ⟨pk, ctx, M, -, sig, e1, e2, -, yes, -⟩ := tells_apart
  have h := (post (verify_spec .MlDsa65 pk ctx M sig) yes).1 rfl
  rw [Fips204.verify] at h
  split at h
  · cases h
  obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.1 h
  obtain rfl := Option.some.inj ev
  obtain ⟨lp, -, -, hA⟩ := Verifier.verifyMu_needs hv
  obtain ⟨vk, run, some, is⟩ := spec_imp_exists (public_expand_spec .MlDsa65 pk)
  obtain ⟨vk, rfl⟩ := Option.isSome_iff_exists.1 (some.2 ⟨by simpa using lp, hA⟩)
  obtain ⟨es, hk⟩ := is vk rfl
  exact ⟨pk, sig, vk, e1, e2, run, fun _ l0 => rebuilt hk (es ▸ hv) l0⟩

end Refine.Mldsa.Witness
