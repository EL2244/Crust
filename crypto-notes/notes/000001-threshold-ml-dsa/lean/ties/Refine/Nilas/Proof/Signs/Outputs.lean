import Refine.Nilas.Proof.Signs.Bytes
import Refine.Nilas.Proof.Signs.Combine
import Refine.Nilas.Proof.All
/-! # What the coordinator gives passes the verifier -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas nilas.coordinator Refine.Nilas.Witness

theorem post_of {α : Type} {r : Result α} {p : α → Prop} {v : α} (h : r ⦃ x => p x ⦄) (e : r = ok v) : p v := by
  obtain ⟨w, e', hw⟩ := spec_imp_exists h
  obtain rfl : v = w := by simpa using e.symm.trans e'
  exact hw

open Fips204 in
theorem w1Encode_flat (W : Vector R 6) (w : Vec 6 (ZMod 16)) (h : ∀ i, flat W i = (w i).val) :
    Fips204.w1Encode ml65 W = Common.w1Encode w := by
  have f : (q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : bitlen 15 = 4 := bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
    ← Vector.ofFn_getElem (xs := W), Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : W[i.val][j].toNat = (w (finProdFinEquiv (i, j))).val := by
    have e := congrFun (elt_flat W i) j
    simp only [Ntt.elt] at e
    rw [h] at e
    exact (congrArg Int.toNat e.symm).trans (Int.toNat_natCast _)
  rw [simpleBitPack_eq _ _ fun j => by rw [g, f4]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext g)

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
theorem take_real (hH : RealH O) (y : Bytes) {m : ℕ} (hm : m ≤ 256) : take m (O.h y) = Fips204.real.h y m := by
  rw [← Fips204.take_out y hm]; exact congrArg _ (funext (hH y))

/-- The session `q` has the commitment hash of its high bits, on the message under the key vector `t`. -/
def Hashes (O : Oracles) {b : ℕ} (t : Vec 6 Fq) (M' : Bytes) (q : Nilas.Asked b) : Prop :=
  q.ct = take 48 (O.h (take 64 (O.h (take 64 (O.h (PK.of (aOf O) t).encode) ++ M')) ++ w1Encode q.w1))

theorem hashes_of {k k' : Nilas.KeyState} {cms salt ctx M s rq ops q ops'}
    (m1 : Nilas.KeyState.reveal P (ans O set P.b) (aOf O) k cms salt ctx M = .ok (s, rq))
    (m2 : Nilas.Session.answer P (ans O set P.b) (aOf O) k' s ops = .ok (q, ops')) :
    ctx.length ≤ 255 ∧ Hashes O k.t (Nilas.formatted ctx M) q ∧ q.g = ans O set P.b (.spin k.kid
      (take 64 (O.h (take 64 (O.h (PK.of (aOf O) k.t).encode) ++ Nilas.formatted ctx M))) salt (cms.map (·.1))) := by
  have a : q.g = s.g ∧ q.ct = take 48 (O.h (s.mu ++ w1Encode q.w1)) := by
    unfold Nilas.Session.answer at m2
    split_ifs at m2
    dsimp only at m2
    split at m2
    · cases m2
    · rw [← (Prod.mk.inj (Except.ok.inj m2)).1]; exact ⟨rfl, by simp only [hashOf_ans]⟩
  unfold Nilas.KeyState.reveal at m1
  split_ifs at m1 with c1 c2
  rw [← (Prod.mk.inj (Except.ok.inj m1)).1] at a
  simp only [hashOf_ans] at a
  exact ⟨by omega, by rw [Hashes, a.2], a.1⟩

variable (hX : Runs X O) (hg : GroupIs O grp P L set)
include hX hg
theorem asks_holds {k₁ k₂ ctx M a} {km : Nilas.KeyState} {l₁ l₂} (h₁ : HoldsKey O set P L k₁ { km with ledger := l₁ })
    (h₂ : HoldsKey O set P L k₂ { km with ledger := l₂ }) (h : @Asks X grp k₁ k₂ ctx M a) :
    ctx.val.length ≤ 255 ∧ ∃ q, HoldsAsked O P a q ∧ Hashes O km.t (Nilas.formatted (bytes ctx.val) (bytes M.val)) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hCR, hCA, -⟩ := (claim.2.2.2.2.2.2 O).2.2.2.2 set P L
  obtain ⟨fit, cms, salt, e, rq, ops, rq', e1, e2⟩ := h
  have p1 := post_of (hCR X grp k₁ _ cms salt ctx M hX hg h₁ fit) e1
  split at p1
  · obtain ⟨_, c, -⟩ := p1; cases c
  split at p1
  swap; · obtain ⟨_, c, -⟩ := p1; cases c
  next s _ _ _ m1 =>
  obtain ⟨_, _, c, hs, -⟩ := p1
  cases c
  by_cases kid : e.kid = k₂.kid
  swap; · cases post_of (claim.2.2.2.2.2.1.1.1 X grp k₂ e ops kid) e2
  have p2 := post_of (hCA X grp k₂ _ e s ops hX hg h₂ hs kid) e2
  split at p2
  · obtain ⟨_, c, -⟩ := p2; cases c
  split at p2
  swap; · obtain ⟨_, c, -⟩ := p2; cases c
  next q _ m2 =>
  obtain ⟨_, _, c, ha, -⟩ := p2
  cases c
  obtain ⟨c, h, -⟩ := hashes_of m1 m2
  exact ⟨by rwa [bytes_length] at c, q, ha, h⟩
omit hX in
/-- Combine returns and keeps the key, and stock Verify takes a signature that it gives. -/
theorem combine_verifies (hH : RealH O) {k a M'} {km : Nilas.KeyState} {l} {q : Nilas.Asked P.b}
    (hk : HoldsKey O set P L k { km with ledger := l }) (ha : HoldsAsked O P a q) (hq : Hashes O km.t M' q) (zs) :
    ∃ out k', Key.combine k grp a zs = ok (out, k') ∧ (∃ l', HoldsKey O set P L k' { km with ledger := l' }) ∧
      ∀ σ, out = .Ok (some σ) → Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of (aOf O) km.t).encode M'
        (bytes σ.val) = some true := by
  by_cases kid : a.kid = k.kid
  swap
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists ((claim.2.2.2.2.2.1.1.2 grp k a kid).1 zs)
    exact ⟨_, _, e, ⟨l, hk⟩, nofun⟩
  obtain ⟨⟨out, k'⟩, e, h1, h2⟩ := spec_imp_exists (combine_output grp k _ a q zs hg hk ha kid)
  refine ⟨out, k', e, h1, fun σ c => ?_⟩
  obtain ⟨Z, hZ⟩ := h2 σ c
  obtain ⟨-, -, -, -, -, -, -, w16, aw, -⟩ := ha
  rw [hk.2.2.2.2.2.2.2.2.2.2.1] at hZ
  refine Fips204.assembleSound _ (.inr (.inl rfl)) _ _ _ _ _ Z _ _ (encode_length _) ?_ hZ
  rw [w1Encode_flat _ q.w1 fun i => by
    rw [← aw, ZMod.val_natCast, Nat.mod_eq_of_lt (w16 i i.isLt)]
    simp only [Fips204.flat, Refine.Mldsa.vi, Refine.Mldsa.ri, nat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat,
      Fin.coe_modNat], hq, take_real hH _ (by norm_num), take_real hH _ (by norm_num), take_real hH _ (by norm_num)]
  rfl
theorem later_holds (hH : RealH O) {k k'} {km : Nilas.KeyState} (hk : HoldsKey O set P L k km) (h : @Later X grp k k') :
    ∃ l, HoldsKey O set P L k' { km with ledger := l } := by
  induction h with
  | now => exact ⟨km.ledger, hk⟩
  | next _ _ _ asks e i₁ i₂ i₃ =>
    obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩⟩ := And.intro i₁ (And.intro i₂ i₃)
    obtain ⟨-, q, ha, hq⟩ := asks_holds hX hg h₁ h₂ asks
    obtain ⟨_, _, e', h, -⟩ := combine_verifies hg hH h₃ ha hq _
    have := e.symm.trans e'
    simp only [ok.injEq, Prod.mk.injEq] at this
    exact this.2 ▸ h
/-- The test takes a certificate that the coordinator gives. -/
theorem certificate_passes {k vs cert} {km : Nilas.KeyState} (hk : HoldsKey O set P L k km) (fit : km.terms.Fit L) (nd : L.keys.Nodup)
    (e : @Key.certificate X k grp vs = ok (.Ok cert)) : ∃ key, @certificate.check X grp.list cert.deref = ok (.Ok key) ∧
      nats key.signers.val = km.S ∧ bytes key.pk.val = (PK.of (aOf O) km.t).encode ∧ terms key.terms = km.terms := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCC, -⟩ := (claim.2.2.2.2.2.2 O).2.2.2.2 set P L
  have p := post_of (hCC X grp k km vs hX hg hk) e
  split at p
  · obtain ⟨_, c, -⟩ := p; cases c
  next len =>
  split at p
  swap; · obtain ⟨_, c, -⟩ := p; cases c
  next c m =>
  obtain ⟨_, d, p⟩ := p
  cases d
  rw [lengthsOf, ← sigLen] at len
  split_ifs at len with n
  unfold Nilas.KeyState.certificate at m
  rw [if_neg n] at m
  dsimp only at m
  split at m <;> cases m
  next good =>
  split at len <;> cases len
  next long =>
  have hT : km.S.length = L.t := hk.1.trans hg.2.2.2.2.2.2.2.2.2.1
  have n' := not_not.1 n
  refine check_takes hX hg.list nd (by rw [deref_val, p]; rfl) hT hk.2.1 fit (encode_length _) (n'.trans hT) (fun σ hσ => ?_)
    fun j i σ h1 h2 => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hσ
    exact Nilas.firstBad_none.1 long j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj)
  · obtain ⟨key, k1, k2⟩ := Nilas.firstBad_none.1 good j i σ h1 h2
    rw [h1] at k1
    refine ⟨key, k1, ?_⟩
    rwa [Nilas.Vouch.bytes, ← hg.2.2.2.2.2.2.2.2.1, ofFn_fixed 64 _ (by simp), hT] at k2
omit hg in
/-- The verifier takes what stock Verify takes under the key, inside the terms. -/
theorem verify_takes (hR : Real65 O) {key : certificate.Certified} {τ : certificate.Terms} {ctx M σ : Slice U8} {now : U64}
    (ht : terms key.terms = terms τ) (h1 : τ.not_before.val ≤ now.val) (h2 : now.val ≤ τ.not_after.val) (hc : ctx.val.length ≤ 255)
    (hv : Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (bytes key.pk.val)
      (Nilas.formatted (bytes ctx.val) (bytes M.val)) (bytes σ.val) = some true) :
    @certificate.Certified.verify X key now ctx M σ = ok true := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (verifiesSignature O X key now ctx M σ hX)
  rw [e, h.2 ⟨⟨(congrArg (·.notBefore) ht).le.trans h1, h2.trans (congrArg (·.notAfter) ht).ge⟩, hc, (hR.2.2.2 ..).2 hv⟩]
omit hX hg

theorem outputs : Outputs := by
  intro O X x grp S offers salt τ o request ops k request' hX hR e0 e1 e2 vs cert e3
  obtain ⟨⟨-, nd⟩, -, hg⟩ := post_of ((claim.2.2.2.2.2.2 O).2.2.1.2.2 X x _ hX (fixed_arr 32#usize _)) e0
  replace hg := hg (pure 0) (pure 0)
  generalize paramsOf grp.row (listOf (bytes x.val)).1.t (pure 0) (pure 0) = P at hg
  generalize (listOf (bytes x.val)).1 = L, (listOf (bytes x.val)).2 = set at hg nd
  obtain ⟨-, -, -, -, -, -, -, -, -, hCO, hCF, -⟩ := (claim.2.2.2.2.2.2 O).2.2.2.2 set P L
  have p1 := post_of (hCO X grp S offers salt τ hX hg) e1
  dsimp only at p1
  split_ifs at p1 with c1 c2
  swap; · obtain ⟨_, c, -⟩ := p1; cases c
  swap; · obtain ⟨_, c, -⟩ := p1; cases c
  split at p1
  · obtain ⟨_, c, -⟩ := p1; cases c
  split at p1
  · obtain ⟨_, c, -⟩ := p1; cases c
  split at p1
  swap; · obtain ⟨_, c, -⟩ := p1; cases c
  next om _ _ _ _ m1 =>
  obtain ⟨_, _, c, ho, -⟩ := p1
  cases c
  have p2 := post_of (hCF X grp o om ops hX hR.2.2.1 hg ho) e2
  split at p2
  · obtain ⟨_, c, -⟩ := p2; cases c
  split at p2
  swap; · obtain ⟨_, c, -⟩ := p2; cases c
  next km _ m2 =>
  obtain ⟨_, _, c, hk, -⟩ := p2
  cases c
  have same : km.S = nats S.val ∧ km.terms = terms τ := by
    unfold Nilas.Opening.new at m1
    split_ifs at m1
    cases m1
    unfold Nilas.Opening.finish at m2
    split_ifs at m2
    dsimp only at m2
    split at m2 <;> cases m2
    exact ⟨rfl, rfl⟩
  obtain ⟨key, e4, k1, k2, k3⟩ := certificate_passes hX hg hk (same.2 ▸ c2) nd e3
  refine ⟨key, e4, bytes_inj.1 (by rw [← byteList_nats, k1, same.1, byteList_nats]),
    bytes_inj.1 (k2.trans hk.2.2.2.2.2.2.2.2.2.2.1.symm), k3.trans same.2, fun k₁ k₂ k₃ ctx M a zs l₁ l₂ l₃ asks => ?_⟩
  obtain ⟨_, h₁⟩ := later_holds hX hg hR.1 hk l₁
  obtain ⟨_, h₂⟩ := later_holds hX hg hR.1 hk l₂
  obtain ⟨_, h₃⟩ := later_holds hX hg hR.1 hk l₃
  obtain ⟨hc, q, ha, hq⟩ := asks_holds hX hg h₁ h₂ asks
  obtain ⟨out, k₄, e, -, h⟩ := combine_verifies hg hR.1 h₃ ha hq zs
  exact ⟨out, k₄, e, fun σ now c n1 n2 => verify_takes hX hR (k3.trans same.2) n1 n2 hc (by rw [k2, deref_val]; exact h σ c)⟩
end Refine.Nilas.Signs
