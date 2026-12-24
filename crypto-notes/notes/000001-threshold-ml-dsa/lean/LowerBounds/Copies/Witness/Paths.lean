import Common.Tools.Ring
import Common.Tools.Verify
import LowerBounds.Copies.Proof.Paths
/-! # Paths under the verifier of ML-DSA-65

Under a key with `t₁ = 0` the response `z = 0` with no hint verifies on each string, for every hash function. So anyone is a
`Chooser` for the stock verifier, and `OneKey` applies to it. The same signatures give a run that meets the premises of
`SignsAfresh` and always passes. Three controls follow: a pinned key and a fixed outside responder stop the twins, and a
message that is known early needs no fresh signature. -/
noncomputable section
namespace LowerBounds.Copies.Witness.Paths
open Classical Common ColdRun
open scoped ENNReal

/-- The key `(ρ, t₁)` with each byte of `ρ` equal to `j` and with `t₁ = 0`. -/
def zeroKey (j : ℕ) : StockKey := (fun _ => Fin.ofNat 256 j, 0)
/-- The encoding of a key, which does not read the matrix. -/
def encode (k : StockKey) : Bytes := PK.encode ⟨k.1, 0, k.2⟩
/-- The point at which such a key signs: the digest and the high bits of 0. -/
def zeroPoint (H : Bytes → Out) (j : ℕ) (m : Bytes) : Bytes :=
  take 64 (H (take 64 (H (encode (zeroKey j))) ++ m)) ++ w1Encode fun _ => useHint false 0
def zeroSig (H : Bytes → Out) (j : ℕ) (m : Bytes) : Sig := ⟨take 48 (H (zeroPoint H j m)), 0, fun _ => false⟩

theorem encode_eq (k : StockKey) (A : Mat) : PK.encode ⟨k.1, A, k.2⟩ = encode k := by simp only [encode, PK.encode_form]
theorem zeroKey_ne {i j : ℕ} (h : Fin.ofNat 256 i ≠ Fin.ofNat 256 j) : zeroKey i ≠ zeroKey j :=
  fun e => h (congrFun (congrArg Prod.fst e) 0)

section Fixed
variable (H : Bytes → Out) (expandA : Rho → Mat)

theorem w1At_zero (A : Mat) (j : ℕ) (m : Bytes) (o : Out) :
    w1At ⟨(zeroKey j).1, A, (zeroKey j).2⟩ (zeroSig H j m) o = fun _ => useHint false 0 := by
  have : scaleUp (zeroKey j).2 = 0 := by funext i; simp [zeroKey, scaleUp]
  simp [w1At_eq, this, zeroSig, app_zero, scale_zero]

theorem verdict_zero (A : Mat) (j : ℕ) (m : Bytes) :
    let k : PK := ⟨(zeroKey j).1, A, (zeroKey j).2⟩
    let s := zeroSig H j m
    ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (take 64 (H (take 64 (H k.encode) ++ m)) ++
      w1Encode (w1At k s (H s.ct))))) ∧ weight s.h ≤ 55) = True := by
  intro k s
  refine eq_true ⟨⟨by simp [s, zeroSig, size, centred], ?_⟩, by simp [s, zeroSig, weight]⟩
  rw [w1At_zero, encode_eq]; simp only [s, zeroSig, zeroPoint]

/-- The stock verifier under a fixed hash function. -/
def Accepts (k : StockKey) (m : Bytes) (σ : Sig) : Prop := fixed H (accepts call 55 ⟨k.1, expandA k.1, k.2⟩ m σ) = .pure True

/-- Validation with the stock verifier. The fields are the names of issuer and subject, which must chain, and each certificate
needs an answer on its status that its issuer has signed. -/
def stockPaths : Validation (Fin 256 × Fin 256) StockKey Bytes Sig Sig where
  verify := Accepts H expandA
  signed x k := [0, x.1, x.2] ++ encode k
  tests := List.IsChain fun a b => a.2 = b.1
  status k x a := Accepts H expandA k ([1, x.1, x.2] ++ encode k) a
  good k x := [1, x.1, x.2] ++ encode k
  direct _ _ σ := σ
  issuer _ _ _ h := h

/-- **Witness.** Anyone is a chooser for the verifier of ML-DSA-65. -/
def anyone : Chooser (stockPaths H expandA) :=
  ⟨zeroKey, zeroSig H, fun j m => congrArg PMF.pure (verdict_zero H _ j m)⟩

/-- A certificate with the names `x` for the key `j + 1`, issued under the key `j`. -/
def cert (j : ℕ) (x : Fin 256 × Fin 256) : Cert (Fin 256 × Fin 256) StockKey Sig Sig :=
  ⟨x, zeroKey (j + 1), zeroSig H j ([0, x.1, x.2] ++ encode (zeroKey (j + 1))), zeroSig H j ([1, x.1, x.2] ++ encode (zeroKey j))⟩

/-- **Witness.** A path of three certificates meets all premises of `OneKey`, for the middle one. **Control.** The path of twins
ends in another key, so a verifier that pins the last key refuses it. -/
theorem path_met : ∃ σ, let V := stockPaths H expandA
    let A := anyone H expandA
    V.Passes (zeroKey 10) ([cert H 10 (1, 2)] ++ cert H 11 (2, 3) :: [cert H 12 (3, 4)]) ∧
    V.verify (lastKey (zeroKey 10) [cert H 10 (1, 2)]) (V.signed (2, 3) (A.key 0)) σ ∧
    Set.InjOn A.key (Set.Iic 1) ∧ (∀ j ≤ 1, ∀ d ∈ [cert H 10 (1, 2)], A.key j ≠ d.key) ∧
    lastKey (zeroKey 10) (A.twins [cert H 10 (1, 2)] (cert H 11 (2, 3)) [cert H 12 (3, 4)] σ) ≠
      lastKey (zeroKey 10) ([cert H 10 (1, 2)] ++ cert H 11 (2, 3) :: [cert H 12 (3, 4)]) := by
  refine ⟨_, ⟨by simp [stockPaths, cert], by simp [cert], ?_⟩, (anyone H expandA).valid 11 _, ?_, ?_,
    zeroKey_ne (by decide)⟩
  · exact below_valid (anyone H expandA) 10 [cert H 10 (1, 2), cert H 11 (2, 3), cert H 12 (3, 4)]
  · intro i hi j hj e
    by_contra hne
    have : i ≤ 1 := hi
    have : j ≤ 1 := hj
    interval_cases i <;> interval_cases j <;> first | exact hne rfl | exact zeroKey_ne (by decide) e
  · intro j hj d hd
    rw [List.mem_singleton.1 hd]
    interval_cases j <;> exact zeroKey_ne (by decide)
end Fixed

/-- A toy in which a signature is the pair of key and string. -/
def toyPaths : Validation ℕ ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  ⟨fun k m σ => σ = (k, m), fun x k => (x, k), fun _ => True, fun _ _ _ => True, fun k x => (x, k), fun _ _ σ => σ,
    fun _ _ _ _ => trivial⟩

/-- **Control.** Let each answer on status come from the fixed responder 99 and name the issuer's key. The old path has such
answers. The path of twins does not, and an answer for the lower twin needs a new signature of the responder. -/
theorem responder_stops : let A : Chooser toyPaths := ⟨id, fun j m => (j, m), fun _ _ => rfl⟩
    let c : Cert ℕ ℕ (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) := ⟨1, 11, (10, 1, 11), (99, 1, 10)⟩
    let d : Cert ℕ ℕ (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) := ⟨2, 12, (11, 2, 12), (99, 2, 11)⟩
    toyPaths.Passes 10 [c, d] ∧ (∀ p ∈ issued 10 [c, d], p.2.answer = (99, p.2.fields, p.1)) ∧
      ∃ p ∈ issued 10 (A.twins [] c [d] (10, 1, 0)), p.2.answer ≠ (99, p.2.fields, p.1) ∧
        (99, p.2.fields, p.1) ∉ [c.answer, d.answer] := by
  simp [toyPaths, Validation.Passes, issued, Chooser.twins, Chooser.below]

/-! ## Runs around a cold time -/
section Runs
variable {St Fld Ans α : Type}

/-- A run under the random oracle is a run under each function that agrees with its last table. -/
theorem mem_fixed {p : P α} {T : Asked} {r : α × Asked} (hr : r ∈ (lawWith oracle p T).support) {g : Bytes → Out}
    (hg : ∀ x o, r.2 x = some o → g x = o) : r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; simp [fixed]
  | draw l k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b hr⟩
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have : g x = y.1 := hg _ _ (grows hr _ _ (by rw [(mem_ro _ hy).1]; simp))
    rw [fixed, this]; exact ih _ hr

/-- A function that agrees with the table. -/
def fill (T : Asked) (x : Bytes) : Out := (T x).getD 0
theorem fill_eq {T T' : Asked} (h : Within T T') (x : Bytes) (o : Out) (e : T x = some o) : fill T' x = o := by
  simp [fill, h x o e]

theorem check_zero (R : ColdRun St Fld Ans) (g : Bytes → Out) (j : ℕ) (m : Bytes) :
    fixed g (R.check (zeroKey j) m (zeroSig g j m)) = .pure (zeroKey j, zeroPoint g j m, True) := by
  rw [← verdict_zero g (R.expandA (zeroKey j).1) j m, zeroPoint, ← encode_eq _ (R.expandA (zeroKey j).1),
    ← w1At_zero g (R.expandA (zeroKey j).1) j m (g (zeroSig g j m).ct)]
  rfl

/-- Signing under the key `j`, with three calls. -/
def signing (j : ℕ) (m : Bytes) : P Sig := do
  let mu ← digest call ⟨(zeroKey j).1, 0, (zeroKey j).2⟩ m
  pure ⟨take 48 (← call (mu ++ w1Encode fun _ => useHint false 0)), 0, fun _ => false⟩

theorem signing_calls (j : ℕ) (m : Bytes) : (signing j m).Calls (fun _ => true) 3 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩

theorem signing_spec {j m} {T T' : Asked} {r} (hr : r ∈ (lawWith oracle (signing j m) T).support) (h : Within r.2 T') :
    r.1 = zeroSig (fill T') j m ∧ r.2 (zeroPoint (fill T') j m) ≠ none := by
  refine ⟨(PMF.mem_support_pure_iff _ _).1 (mem_fixed hr (fill_eq h)), ?_⟩
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  have e := (PMF.mem_support_pure_iff _ _).1 (mem_fixed hd (fill_eq fun x o e => h x o (grows hr x o e)))
  obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr, zeroPoint, encode, ← e, called ho]; simp

theorem encode_injective : Function.Injective encode := fun _ _ h => Prod.ext (PK.encode_inj h).1 (PK.encode_inj h).2

/-- Up to `θ` the anchor's key 0 certifies the key 1, and signs the string `m₀`. After it, the key 1 signs the message if `late`
holds, and else the old signature on `m₀` is shown. -/
def cold (expandA : Rho → Mat) (m₀ : Bytes) (message : PMF Bytes) (late : Bool) : ColdRun (Sig × Sig) Unit Unit where
  expandA := expandA
  signed _ := encode
  keyIn := Function.invFun encode
  reads _ k := Function.leftInverse_invFun encode_injective k
  before := do pure (← signing 0 (encode (zeroKey 1)), ← signing 0 m₀)
  anchor _ := zeroKey 0
  message _ := message
  after st m := if late then do pure ([⟨(), zeroKey 1, st.1, ()⟩], ← signing 1 m) else pure ([], st.2)

variable (expandA : Rho → Mat) (m₀ : Bytes) (message : PMF Bytes)

theorem check_calls (R : ColdRun St Fld Ans) (k m σ) : (R.check k m σ).Calls (fun _ => true) 7 := by
  simp [check, recompute, accepts, verify, digest, call, bind, pure, Prog.bind, Prog.Calls]

theorem cold_calls (late : Bool) : (cold expandA m₀ message late).before.Calls (fun _ => true) 6 ∧
    ∀ st m, ((cold expandA m₀ message late).verified st m).Calls (fun _ => true) 17 := by
  refine ⟨(signing_calls ..).bind fun _ => (signing_calls ..).bind (b := 0) fun _ => .pure _ 0, fun st m => ?_⟩
  cases late
  · exact ((check_calls ..).bind (b := 0) fun _ => .pure _ 0).mono (by norm_num)
  · simp only [verified, cold, if_true, bind_assoc, pure_bind, issued, List.mapM_cons, List.mapM_nil]
    exact (signing_calls ..).bind fun _ => (check_calls ..).bind fun _ => (check_calls ..).bind (b := 0) fun _ => .pure _ 0

/-- What each run gives, with the hash function that its last table fills. -/
theorem cold_run {late : Bool} {z} (hz : z ∈ (cold expandA m₀ message late).law.support) :
    ∃ g, ∃ m ∈ message.support, z.1 = zeroKey 0 ∧ z.2.1 (zeroPoint g 0 m₀) ≠ none ∧
      (late = true → ∀ l ∈ z.2.2, l.2.2) ∧ (late = false → m = m₀ → z.2.2 = [(zeroKey 0, zeroPoint g 0 m₀, True)]) := by
  simp only [ColdRun.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨a, ha, m, hm, r, hr, rfl⟩ := hz
  obtain ⟨s₁, h₁, ha⟩ := mem_lawWith_seq.1 ha
  have g₁ := grows ha
  obtain ⟨s₂, h₂, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  have e₁ := (signing_spec h₁ fun x o e => grows hr x o (g₁ x o e)).1
  have e₂ := signing_spec h₂ (grows hr)
  refine ⟨fill r.2, m, hm, rfl, e₂.2, ?_, ?_⟩
  · rintro rfl
    simp only [verified, cold, if_true, bind_assoc, pure_bind, issued, List.mapM_cons, List.mapM_nil] at hr
    obtain ⟨σ, hσ, hr⟩ := mem_lawWith_seq.1 hr
    have e := (signing_spec hσ (grows hr)).1
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    have k₁ := mem_fixed hc (fill_eq (grows hr))
    have g₂ := grows hr
    obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
    have k₂ := mem_fixed hd (fill_eq (grows hr))
    rw [e₁, check_zero, PMF.mem_support_pure_iff] at k₁
    rw [e, lastKey, lastKey, check_zero, PMF.mem_support_pure_iff] at k₂
    rw [mem_lawWith_pure.1 hr, k₁, k₂]; simp
  · rintro rfl rfl
    simp only [verified, cold, Bool.false_eq_true, if_false, pure_bind, issued, List.mapM_nil] at hr
    obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
    have k := mem_fixed hd (fill_eq (grows hr))
    rw [e₂.1, lastKey, check_zero, PMF.mem_support_pure_iff] at k
    exact (congrArg Prod.fst (mem_lawWith_pure.1 hr)).trans (by rw [k]; rfl)

/-- **Witness.** With a message of 32 uniform bytes the premises of `SignsAfresh` hold at 6 and 17 calls and `ε = 2^-256`, and all
signatures verify in every run. -/
theorem fresh_met : let R := cold expandA m₀ ((unif (Fin 32 → Fin 256)).map List.ofFn) true
    R.before.Calls (fun _ => true) 6 ∧ (∀ st m, (R.verified st m).Calls (fun _ => true) 17) ∧
    (∀ st m, R.message st m ≤ 1 / 2 ^ 256) ∧ ∀ z ∈ R.law.support, ∀ l ∈ z.2.2, l.2.2 := by
  refine ⟨(cold_calls ..).1, (cold_calls ..).2, fun st m => ?_, fun z hz => ?_⟩
  · have := Common.mean_unif_set {v : Fin 32 → Fin 256 | List.ofFn v = m} 1
      (Set.encard_le_one_iff_subsingleton.2 fun a ha b hb => List.ofFn_injective (ha.trans hb.symm))
    rw [show (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 by simp; norm_num, Nat.cast_one] at this
    exact ((Common.mean_ind_eq _ m).symm.trans (Common.mean_map ..)).le.trans this
  · obtain ⟨g, m, -, -, -, h, -⟩ := cold_run _ _ _ hz
    exact h rfl

/-- **Control.** A message that is known before `θ` passes for certain with no fresh signature. -/
theorem entropy_needed : (cold expandA m₀ (.pure m₀) false).stale = 1 := by
  refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun z hz => ?_
  obtain ⟨g, m, hm, -, hT, -, h⟩ := cold_run _ _ _ hz
  have := h rfl ((PMF.mem_support_pure_iff _ _).1 hm)
  obtain ⟨a, T, links⟩ := z
  simp_all
end Runs
end LowerBounds.Copies.Witness.Paths
