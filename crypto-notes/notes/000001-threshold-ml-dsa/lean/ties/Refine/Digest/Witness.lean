import Aggregate.Witness.Games
import Digest.Witness.Formats
import Fips204.Witness.Main
import Refine.Digest.Proof.Shown
import Refine.Digest.Proof.Binds
import Refine.Digest.Proof.Extraction
import Refine.Digest.Proof.Matrix
import Refine.Digest.Proof.Words
import Digest.Proof.Round
import Digest.Proof.Short
import Fips204.Proof.Correct
import Common.Tools.Mean

/-! # An honest run on the code

Any key matrix, its lower block replaced under a trapdoor with the key marked, and any digits in range: the
trapdoor's test passes, the party sums and rounds, and the decoder returns the digits. So the premises of
Extraction can all be met, and the decoder's answer is not vacuous. -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

/-- Under the trapdoor of any coins, the marked matrix decodes the digits of its own rounded product. -/
theorem marked_decodes (c : Array U8 2048#usize) (e : Array U8 1536#usize) (G : KeyMatrix) {X : Digits} (hX : InRange X) :
    let K : Trapdoor := .of fun r t => small (coins 1 c.val (16 * r.val + t.val))
    let G' : KeyMatrix := .fromRows G.toRows₁
      (red K * G.toRows₁ + red (.of fun r a => small (coins 6 e.val (2 * r.val + a.val))) + mark true)
    decode K G' (ofWords (toWords (G' * red X))) = X := by
  intro K G'
  have key := decoding (fun _ : Fin 1 => G') univ 0 K (ofWords (toWords (G' * red X))) (fun _ => X)
    ⟨mem_univ _, by simp, fun r t => by simpa [K] using small_within (coins 1 c.val (16 * r.val + t.val)), fun i _ =>
      ⟨.of fun r a => small (coins 6 e.val (2 * r.val + a.val)), fun r a => small_within (η := 6) _,
        by simp [G', mark, Subsingleton.elim i 0]⟩⟩
    (by simpa using rounding (fun _ : Fin 1 => G') univ (fun _ => X) fun _ _ => hX)
  simpa using key

theorem honest_run (c : Array U8 2048#usize) (e : Array U8 1536#usize) (m : matrix.KeyMatrix) (G : KeyMatrix)
    (x : RustDigits) (hm : HoldsMatrix m G) (hx : InRange (digits x)) :
    (do
      let k ← trapdoor.Trapdoor.from_coins c
      let m' ← trapdoor.Trapdoor.encrypt k m e true
      let b ← trapdoor.Trapdoor.fits k m' true
      let s ← digest.Sum.zero
      let s' ← digest.Sum.add s m' x
      let d ← digest.Sum.round s'
      let z ← matrix.KeyMatrix.zero
      let sum ← matrix.KeyMatrix.add z m'
      let y ← trapdoor.Trapdoor.decode k sum d
      Result.ok (b, y)) ⦃ r => r.1 = true ∧ digits r.2 = digits x ⦄ := by
  obtain ⟨h0, hadd, -, -⟩ := matrices
  obtain ⟨s0, sadd, sround, -⟩ := digests
  apply spec_bind (trapdoors.1 c); intro k hk
  apply spec_bind (trapdoors.2.1 k _ m G e true hk hm); intro m' hm'
  apply spec_bind (trapdoors.2.2.1 k _ m' _ true hk hm'); intro b hb
  apply spec_bind s0; intro s hs
  apply spec_bind (sadd s 0 m' _ x hs hm'); intro s' hs'
  apply spec_bind (sround s' _ hs'); intro d hd
  apply spec_bind h0; intro z hz
  apply spec_bind (hadd z m' 0 _ hz hm'); intro sum hsum
  apply spec_bind (trapdoors.2.2.2 k _ sum _ d hk hsum); intro y hy
  simp only [spec_ok]
  refine ⟨hb.2 ⟨.of fun r a => small (coins 6 e.val (2 * r.val + a.val)), fun r a => small_within (η := 6) _,
    by simp⟩, ?_⟩
  rw [hy, hd, zero_add, zero_add, marked_decodes c e G hx]

theorem add_all {Addr : Type} {M : Addr → KeyMatrix} (X : Addr → RustDigits) {l : List Addr} {ms : List matrix.KeyMatrix}
    (h : List.Forall₂ (fun α m => HoldsMatrix m (M α)) l ms) {v : digest.Sum} {V : Value} (hv : HoldsSum v V) :
    (ms.zip (l.map X)).foldlM (fun v p => digest.Sum.add v p.1 p.2) v ⦃ v' =>
      HoldsSum v' (V + (l.map fun α => M α * red (digits (X α))).sum) ⦄ := by
  induction h generalizing v V with
  | nil => exact (spec_ok _).2 (by simpa using hv)
  | cons hm _ ih =>
    rw [List.map_cons, List.zip_cons_cons, List.foldlM_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact spec_bind (digests.2.1 _ _ _ _ _ hv hm) fun _ h' => ih h'

/-- Digits in range, at up to 4,096 addresses that have a matrix, open the digest that the code computes from them. So
the openings that Binds speaks of exist. -/
theorem opens_honest {Addr : Type} [Fintype Addr] (T : Addr → StreamBytes) (s : Finset Addr) (X : Addr → RustDigits)
    (hs : s.card ≤ 4096) (hT : ∀ α ∈ s, (matrixOf (streamDraws (T α))).isSome) (hX : ∀ α ∈ s, InRange (digits (X α))) :
    (do
      let ms ← matricesAt T s
      let v ← digest.Sum.zero
      let v ← (ms.val.zip (s.toList.map X)).foldlM (fun v p => digest.Sum.add v p.1 p.2) v
      digest.Sum.round v) ⦃ d => (codeDigest Addr).Opens T s d X ⦄ := by
  have read : matricesAt T s ⦃ ms =>
      List.Forall₂ (fun α m => HoldsMatrix m (Aggregate.matrices (tableOf T) α)) s.toList ms.val ⦄ :=
    spec_bind (readAll_spec T _ fun α hα => hT α (mem_toList.1 hα)) fun l hl =>
      spec_mono (slice_spec l (by rw [← hl.length_eq, length_toList]; exact hs)) fun _ e => e ▸ hl
  refine spec_bind read fun ms hm => spec_bind digests.1 fun v hv => spec_bind (add_all X hm hv) fun v' hv' =>
    spec_mono (digests.2.2.1 v' _ hv') fun d hd => (tests T s d X hs).2 ⟨hT, ?_⟩
  rw [hd, zero_add, Finset.sum_map_toList]
  exact _root_.Digest.rounding _ s _ hX

/-! ## Runs on a published signature -/

open Fips204 Refine.Mldsa

/-- The verifier accepts one of NIST's published signatures, given as slices, under the code's bounds. -/
theorem accepted_exists : ∃ pk M' sig : Slice U8,
    verifyInternal ml65 real used (Rust.bytes pk.val) (Rust.bytes M'.val) (Rust.bytes sig.val) = some true := by
  have h := Witness.accepts_published.2.1
  rw [Witness.VerifyCase.Gives, verify, if_neg (by decide +kernel)] at h
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : v = true := Option.some.inj e
  have hv := verifyInternal_keeps _ _ _ .least used (by unfold Bound.Le; decide) _ hv
  have big := Rust.usize_big
  have fits (l : Common.Bytes) (h : l.length ≤ 2 ^ 32 - 1) : ∃ s : Slice U8, Rust.bytes s.val = l :=
    ⟨.from (Rust.unbytes l) (by simp; omega), by simp⟩
  obtain ⟨h1, h2, -⟩ := accepted_facts hv
  obtain ⟨pk, e1⟩ := fits _ (h1.trans_le (by decide))
  obtain ⟨sig, e2⟩ := fits _ (h2.trans_le (by decide))
  obtain ⟨M', e3⟩ := fits (integerToBytes 0 1 ++ integerToBytes Witness.verify65.ctx.length 1 ++ Witness.verify65.ctx ++
    Witness.verify65.msg) (by decide +kernel)
  exact ⟨pk, M', sig, by rw [e1, e2, e3]; exact hv⟩

/-- An accepted signature exists. Each one passes through the whole crate: it is packed, summed under a marked matrix,
rounded, written as bytes, read back, decoded and unpacked. -/
theorem signature_run :
    (∃ pk M' sig : Slice U8,
      verifyInternal ml65 real used (Rust.bytes pk.val) (Rust.bytes M'.val) (Rust.bytes sig.val) = some true) ∧
    ∀ (pk M' sig : Slice U8) (c : Array U8 2048#usize) (e : Array U8 1536#usize) (m : matrix.KeyMatrix) (G : KeyMatrix),
      verifyInternal ml65 real used (Rust.bytes pk.val) (Rust.bytes M'.val) (Rust.bytes sig.val) = some true →
      HoldsMatrix m G → (do
        let x ← digits.pack sig
        match x with
        | none => .ok none
        | some x => do
          let k ← trapdoor.Trapdoor.from_coins c
          let m' ← trapdoor.Trapdoor.encrypt k m e true
          let s ← digest.Sum.zero
          let s' ← digest.Sum.add s m' x
          let d ← digest.Sum.round s'
          let y ← digest.Digest.to_bytes d
          let d' ← digest.Digest.from_bytes y.deref
          match d' with
          | none => .ok none
          | some d' => do
            let x' ← trapdoor.Trapdoor.decode k m' d'
            digits.unpack pk M' x') ⦃ r => (r.map fun s => Rust.bytes s.val) = some (Rust.bytes sig.val) ⦄ := by
  refine ⟨accepted_exists, fun pk M' sig c e m G hv hm => ?_⟩
  obtain ⟨s0, sadd, sround, -, toB, fromB⟩ := digests
  apply spec_bind (pack_gives sig hv); rintro _ ⟨x, rfl, hx, hun⟩
  dsimp only
  apply spec_bind (trapdoors.1 c); intro k hk
  apply spec_bind (trapdoors.2.1 k _ m G e true hk hm); intro m' hm'
  apply spec_bind s0; intro s hs
  apply spec_bind (sadd s 0 m' _ x hs hm'); intro s' hs'
  apply spec_bind (sround s' _ hs'); intro d hd
  apply spec_bind (toB d); rintro y ⟨hl, hy⟩
  apply spec_bind (fromB y.deref); rintro r ⟨hr, hw⟩
  rw [show y.deref.val = y.val by simp [alloc.vec.Vec.deref]] at hr hw
  obtain ⟨d', rfl⟩ := Option.isSome_iff_exists.1 (hr.2 hl)
  have same : words d' = words d := funext fun i => BitVec.eq_of_toNat_eq ((hw d' rfl i).trans (hy i))
  dsimp only
  apply spec_bind (trapdoors.2.2.2 k _ m' _ d' hk hm'); intro x' hx'
  rw [same, hd, zero_add, marked_decodes c e G hx] at hx'
  exact unpack_gives pk M' x' (by simpa using (accepted_facts hv).1) (hx' ▸ hx) (accepted_facts hv).2.1 (hx' ▸ hun)

theorem signed_one {b : Bound} {pk M : Common.Bytes} {G : KeyMatrix} {V : Value} {X : Digits}
    (h : Opens (fun _ : Fin 1 => G) univ V fun _ => X)
    (hv : ∃ b', verifyInternal ml65 real b' pk M (Aggregate.signatureOf real pk M X) = some true) :
    Aggregate.Signed real b ([(pk, M, G)], V) fun _ => X := by
  refine ⟨(congrArg (fun M => Opens M univ V fun _ => X) (funext fun j => ?_)).mp h, fun j => ?_⟩ <;>
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exacts [rfl, hv]

/-- The premises of FlatDigestBound can be met. The proof system whose proof is the digits, and whose verifier checks
them, extracts at each table with no error. On some table, a submission with one pair is admitted and has a true statement. -/
theorem shown_run (b : Bound) :
    let S := Aggregate.Witness.plain (Aggregate.Signed real b)
    (∀ x w, S.rel x w → ∃ digits, Aggregate.Signed real b x digits) ∧
    (∀ T s, ((codeShown b S).at T s).Extracts 0) ∧
    ∃ T o w, o.1.length = 1 ∧ (codeShown b S).admitted T [] o ∧ S.rel ((codeShown b S).stmt T () o) w := by
  refine ⟨fun _ w hw => ⟨w, hw⟩, fun T s _ P _ => ?_, ?_⟩
  · rw [Aggregate.ProofSystem.cheats, Aggregate.chance_eq]
    refine (ENNReal.toReal_mono ENNReal.zero_ne_top ?_).trans_eq rfl
    simp only [Aggregate.bind_eq, Aggregate.wp_bind]
    exact (Aggregate.wp_mono _ fun _ => (Aggregate.ind_false fun h => h.2 fun _ => h.1).le).trans
      (Aggregate.wp_const _ 0).le
  obtain ⟨pk, M', sig, hv⟩ := accepted_exists
  obtain ⟨hp, -, hexp⟩ := accepted_facts hv
  obtain ⟨_, -, x, rfl, hx, hun⟩ := spec_imp_exists (pack_gives sig hv)
  let x₀ := streamDraws.symm (Digest.Witness.keeps 9216)
  have full : (matrixOf (draws (bytesOf x₀))).isSome :=
    (congrArg (fun y => (matrixOf y).isSome = true) (streamDraws.apply_symm_apply _)).mpr Digest.Witness.just_enough.1
  obtain ⟨_, -, ⟨-, e⟩ | ⟨m, G, -, hG, hm⟩⟩ := spec_imp_exists (matrix_of_spec (bytesOf x₀))
  · rw [e] at full; cases full
  obtain ⟨s, -, hs⟩ := spec_imp_exists digests.1
  obtain ⟨s', -, hs'⟩ := spec_imp_exists (digests.2.1 s 0 m G x hs hm)
  obtain ⟨d, -, hd⟩ := spec_imp_exists (digests.2.2.1 s' _ hs')
  have eG : Aggregate.matrices (tableOf fun _ : Fin 8 → Fin 256 => x₀) (addressOf (Rust.bytes pk.val)) = G :=
    congrArg (·.getD 0) hG
  have opens := rounding (fun _ : Fin 1 => G) univ (fun _ => digits x) fun _ _ => hx
  rw [Fin.sum_univ_one, ← zero_add (G * _), ← hd, ← eG] at opens
  refine ⟨fun _ => x₀, ([(pk, M')], d), fun _ => digits x, rfl, ⟨by simp, List.nodup_singleton _, fun e he => ?_⟩,
    signed_one opens ⟨used, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨matrix_some.2 full, expand_some.2 ⟨by simpa using hp, hexp⟩⟩
  · rw [← unpack_reach _ _ hexp, hun]
    exact hv

/-- A proof system whose verifier accepts every proof, while no statement is true. -/
abbrev lax : Aggregate.ProofSystem Aggregate.Shown :=
  { Aggregate.Witness.plain (Wit := Unit) fun _ _ => False with verify := fun _ _ => pure True }

/-- The same system with a verifier that checks the relation, and so refuses every proof. -/
abbrev strict : Aggregate.ProofSystem Aggregate.Shown := Aggregate.Witness.plain (Wit := Unit) fun _ _ => False

/-- The chance that key generation returns within the bounds of the crate mldsa on its loops. -/
noncomputable def returns : ℝ := Aggregate.chance do
  let ξ ← Common.sample (Common.unif (Fin 32 → Fin 256))
  pure ((keyGenInternal ml65 real used (List.ofFn ξ)).isSome = true)

theorem mean_ne_zero {β : Type} {_ : Fintype β} {_ : Nonempty β} (f : β → ENNReal) (b : β) (h : f b ≠ 0) :
    ∑' x, Common.unif β x * f x ≠ 0 := fun e =>
  mul_ne_zero (PMF.mem_support_uniformOfFintype b) h (ENNReal.tsum_eq_zero.1 e b)

/-- One entry of a uniform table is uniform. -/
theorem mean_entry {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {_ : Fintype (α → β)} {_ : Nonempty (α → β)} (a : α)
    {f : β → ENNReal} {g : (α → β) → ENNReal} (h : ∀ T, f (T a) ≤ g T) :
    ∑' x, Common.unif β x * f x ≤ ∑' T, Common.unif (α → β) T * g T := by
  classical
  have e := Common.mean_unif_congr (Equiv.funSplitAt a β) fun z => f z.1
  rw [Common.mean_unif_prod] at e
  simp only [Common.mean_const] at e
  exact le_trans (le_of_eq e.symm) (ENNReal.tsum_le_tsum fun T => mul_le_mul_right (h T) _)

/-- A uniform stream of bytes gives a matrix, but for a chance of 2^-240. -/
theorem mean_full : ENNReal.ofReal (1 - 2⁻¹ ^ 240) ≤
    ∑' x, Common.unif StreamBytes x * Aggregate.ind ((matrixOf (streamDraws x)).isSome = true) := by
  have e := Common.mean_unif_congr streamDraws fun y => Common.ind ((matrixOf y).isSome = true)
  have s := Common.mean_ind_add_not (Common.unif Stream) fun y => (matrixOf y).isSome = true
  have r : (Common.mean (Common.unif Stream) fun y => Common.ind (¬ (matrixOf y).isSome = true)).toReal ≤ 2⁻¹ ^ 240 := by
    refine le_trans (le_of_eq ?_) rarelyShort
    rw [Digest.chance, ← Common.mean_ind_eq, Common.mean_map]
    exact congrArg _ (congrArg _ (funext fun y => Common.ind_congr (by cases matrixOf y <;> simp)))
  have t := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (Common.mean_ind_ne_top _ _) (Common.mean_ind_ne_top _ _), ENNReal.toReal_one] at t
  refine le_trans ?_ (le_of_eq e.symm)
  exact ENNReal.ofReal_le_of_le_toReal (by linarith)

/-- A key that key generation returns is one that the crate mldsa expands. -/
theorem made_expands {ξ pk sk : Common.Bytes} (h : keyGenInternal ml65 real used ξ = some (pk, sk)) :
    pk.length = 1952 ∧ (expandA ml65 real used (pkDecode ml65 pk).1).isSome := by
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨s1, s2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨p1, p2⟩ := pk_trip (p := ml65) _ _ (part_h (X := real) _ (by omega : 0 + 32 ≤ 128)) fun i j => by
    rw [show ∀ t : Vector Rq ml65.k, (t.map (·.map fun r => (power2Round r).1))[i][j] = (power2Round t[i][j]).1 from
      fun t => by simp]
    exact ⟨(power2Round_spec _).2.1, (power2Round_spec _).2.2.1⟩
  rw [e] at p1 p2
  exact ⟨p1.trans (by decide), by rw [p2]; exact Option.isSome_iff_exists.2 ⟨A, hA⟩⟩

/-- NIST's published seed gives a key. -/
theorem returns_pos : 0 < returns := by
  have le : Bound.Le .least used := by unfold Bound.Le; decide
  obtain ⟨pk, sk, s, hk, -⟩ := Witness.signs_published.2.1
  have len : Witness.sign65.seed.length = 32 := by decide +kernel
  have e : List.ofFn (fun i : Fin 32 => Witness.sign65.seed[i.val]'(i.isLt.trans_eq len.symm)) = Witness.sign65.seed :=
    List.ext_getElem (by rw [List.length_ofFn, len]) fun i _ _ => List.getElem_ofFn _
  rw [returns, Aggregate.chance_eq]
  refine ENNReal.toReal_pos ?_ (Aggregate.wp_ind_ne_top _)
  refine mean_ne_zero _ (fun i : Fin 32 => Witness.sign65.seed[i.val]'(i.isLt.trans_eq len.symm)) ?_
  change Aggregate.ind _ ≠ 0
  have hk : keyGenInternal ml65 real used Witness.sign65.seed = some (pk, sk) := keyGenInternal_keeps _ .least used le _ hk
  rw [e, hk, Aggregate.ind_true (by rfl)]
  exact one_ne_zero

/-- Where no statement is true, each forgery is a failure of the extractor. -/
theorem unextracted_of_false {Γ : Aggregate.Scheme} {Place : Type} [Fintype Place] {D : Aggregate.DigestScheme Place}
    {F : Aggregate.Form Γ D} {U : ℕ} (M : F.Machine U) (h : ∀ x w, ¬ F.proof.rel x w) :
    Aggregate.Form.advantage M ≤ Aggregate.Form.unextracted M := by
  rw [Aggregate.advantage_eq, Aggregate.Form.unextracted, Aggregate.failure_eq]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Aggregate.onTables_le_one _ _ fun _ _ _ _ => Aggregate.ind_le_one _))
    (Aggregate.onTables_mono _ _ fun _ _ _ _ => Aggregate.ind_mono fun ⟨_, _, f⟩ => ⟨f.1, h _ _⟩)

/-- A control on the verifier. If it accepts every proof, an adversary that makes no call submits the honest key with an
empty message, and forges whenever key generation returns and the key's stream gives a matrix. If it refuses
every proof, no adversary forges. That key generation returns on most seeds is not shown. -/
theorem shown_control : 0 < returns ∧
    (∃ A : (codeShown used lax).Adversary 1, (∀ pk T s, (A pk T s).Calls (fun _ => true) 0) ∧
      returns * (1 - 2⁻¹ ^ 240) ≤ Aggregate.Form.advantage A.machine) ∧
    ∀ U (A : (codeShown used strict).Adversary U), Aggregate.Form.advantage A.machine = 0 := by
  refine ⟨returns_pos, ?_, fun U A => le_antisymm ?_ (by rw [Aggregate.advantage_eq]; exact ENNReal.toReal_nonneg)⟩
  swap
  · exact (unextracted_of_false A.machine fun _ _ => id).trans
      ((Aggregate.failure_le A _ _).trans (Aggregate.Witness.plain_cheats _ _))
  let empty : Slice U8 := .from [] (by simp)
  let A : (codeShown used lax).Adversary 1 := fun pk _ _ =>
    pure (([(okOr (slice (Rust.unbytes (pk 0))) empty, empty)], ⟨.repeat _ 0#u64⟩), ())
  refine ⟨A, fun _ _ _ => trivial, ?_⟩
  have c0 : (0 : ℝ) ≤ 1 - 2⁻¹ ^ 240 := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  rw [returns, Aggregate.Form.advantage, Aggregate.chance_eq, Aggregate.chance_eq, ← ENNReal.toReal_ofReal c0,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (Aggregate.wp_ind_ne_top _) ?_
  simp only [Common.each, Aggregate.mldsa65, Aggregate.bind_eq, Aggregate.pure_eq, Aggregate.map_eq, Aggregate.wp_bind,
    Aggregate.wp_sample, Aggregate.wp_ret]
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun ξ => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rcases hk : keyGenInternal ml65 real used (List.ofFn ξ) with _ | ⟨pk, sk⟩
  · rw [Aggregate.ind_false (by simp), zero_mul]; exact zero_le
  obtain ⟨hl, hexp⟩ := made_expands hk
  rw [Aggregate.ind_true (by rfl), one_mul]
  refine mean_full.trans (mean_entry (addressOf pk) fun T => ?_)
  refine Common.le_mean (Common.unif (codeShown used lax).Salt) fun _ _ => ?_
  have fits : (Rust.unbytes pk).length ≤ Usize.max := by
    have := Rust.usize_big
    rw [Rust.unbytes_length, hl]; omega
  have key : okOr (slice (Rust.unbytes pk)) empty = .from (Rust.unbytes pk) fits := by
    rw [slice, dif_pos fits, okOr_ok]
  have back : Rust.bytes (okOr (slice (Rust.unbytes pk)) empty).val = pk := by rw [key]; simp
  change Aggregate.ind _ ≤ Aggregate.ind _
  refine Aggregate.ind_mono fun full => ⟨0, (pk, []), ⟨True.intro, ?_⟩, ?_, rfl, List.not_mem_nil, List.not_mem_nil⟩
  · refine ⟨(by decide : 1 ≤ 4096), List.nodup_singleton _, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    refine ⟨matrix_some.2 ?_, expand_some.2 ?_⟩
    · change (matrixOf (draws (bytesOf (T (addressOf (Rust.bytes (okOr (slice (Rust.unbytes pk)) empty).val)))))).isSome
      rw [back]
      exact full
    · change (okOr (slice (Rust.unbytes pk)) empty).val.length = 1952 ∧
        (expandA ml65 real used (pkDecode ml65 (Rust.bytes (okOr (slice (Rust.unbytes pk)) empty).val)).1).isSome
      rw [key]
      simpa [hl] using hexp
  · change (pk, []) ∈ [(Rust.bytes (okOr (slice (Rust.unbytes pk)) empty).val, Rust.bytes empty.val)]
    rw [key]
    simp [empty]

end Refine.Digest
