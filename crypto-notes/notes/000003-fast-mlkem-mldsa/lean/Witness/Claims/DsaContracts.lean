import Proof.Twin.DsaApi
import Proof.Math.DsaSign
import Witness.Claims.Determined
/-!
# The contracts of ML-DSA leave no room within the bounds of FIPS 204

Appendix C of the standard allows an implementation to give up after 894 bytes for an entry of the matrix, 481 for an entry of s₁ or s₂,
221 for the challenge, and 814 attempts. Within these bounds a call may not fail, and its results are those of the standard.
-/
namespace PQ.Dsa.Tight
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)

variable [Perm] {P : Params} {K : Keys}

omit [Perm] in
theorem take_add (s : Nat → Byte) (m n : Nat) : take s (m + n) = take s m ++ bytesAt s m n := by
  rw [← bytesAt_zero, ← bytesAt_zero, bytesAt_add, Nat.zero_add]

def SoonA (P : Params) (ρ : Bytes) : Prop :=
  ∀ r < P.k, ∀ s < P.l, 256 ≤ (triples (take (shake128 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)) 894)).length
def SoonS (P : Params) (ρ : Bytes) : Prop := ∀ n < P.l + P.k, 256 ≤ (halves P.η (take (shake256 (ρ ++ integerToBytes n 2)) 481)).length
def SoonC (P : Params) (c : Bytes) : Prop := (ballWalk P.τ (take (shake256 c) 221)).1 = 256

omit [Perm] in
theorem take_more (s : Nat → Byte) {m n : Nat} (h : m ≤ n) : ∃ r, take s n = take s m ++ r :=
  ⟨_, by rw [← take_add, Nat.add_sub_cancel' h]⟩

omit [Perm] in
theorem more_triples {s n} (h : 894 ≤ n) : (triples (take s 894)).length ≤ (triples (take s n)).length := by
  obtain ⟨r, e⟩ := take_more s h
  rw [e, triples_append 298 (by simp [take]), List.length_append]; omega

omit [Perm] in
theorem more_halves {η s m n} (h : m ≤ n) : (halves η (take s m)).length ≤ (halves η (take s n)).length := by
  obtain ⟨r, e⟩ := take_more s h
  rw [e, halves_append, List.length_append]; omega

omit [Perm] in
theorem more_ball {τ s n} (h : 221 ≤ n) (k : (ballWalk τ (take s 221)).1 = 256) : (ballWalk τ (take s n)).1 = 256 := by
  obtain ⟨r, e⟩ := take_more s h
  rw [ballWalk] at k
  rw [e, ballWalk, List.drop_append_of_le_length (by simp [take]), List.foldl_append]
  generalize List.foldl ballStep _ (List.drop 8 _) = s at k ⊢
  obtain ⟨_, p⟩ := s
  cases k
  rw [walk_done]

theorem SoonA.full {ρ} (h : SoonA P ρ) : FullA P ρ := fun r hr s hs => Nat.le_trans (h r hr s hs) (more_triples (by decide))
theorem SoonS.full {ρ} (h : SoonS P ρ) : FullS P ρ := fun n hn => Nat.le_trans (h n hn) (more_halves (by decide))
theorem SoonC.full {c} (h : SoonC P c) : FullC P c := more_ball (by decide) h

/-- The counts are those of Algorithms 30, 31 and 29: the samplers return the accepted values. -/
theorem counted {ρ n} :
    (256 ≤ (triples (take (shake128 ρ) (3 * n))).length → rejNTTPoly ρ = some (.ofList ((triples (take (shake128 ρ) (3 * n))).take 256))) ∧
    (256 ≤ (halves P.η (take (shake256 ρ) n)).length → rejBoundedPoly P ρ = some (.ofList ((halves P.η (take (shake256 ρ) n)).take 256))) ∧
    ∀ os, P.τ ≤ 256 → 8 ≤ n → challenge P.τ (take (shake256 ρ) n) = some os → sampleInBall P ρ = some (ofOffsets os) :=
  ⟨fun h => rejNTTPoly_eq ρ n (by rw [length_fill, List.length_nil]; omega),
   fun h => rejBoundedPoly_eq P ρ n (by rw [length_fill, List.length_nil]; omega), fun _ a b c => (sampleInBall_eq a b c).1⟩

/-! ## Keys -/

def SoonKey (P : Params) (ξ : Bytes) : Prop :=
  let x := H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128
  SoonA P (x.take 32) ∧ SoonS P ((x.drop 32).take 64)

theorem SoonKey.enough {ξ} (h : SoonKey P ξ) : ¬FallsShort P ξ := fun f => f ⟨h.1.full, h.2.full⟩

theorem keygen_standard {ξ pk sk s} (h : SoonKey P ξ) : (keygen P).pre [ξ] ∧ ¬(keygen P).fails [ξ] ∧
    ((keygen P).post [ξ] [pk, sk, s] ↔ little s = 1 ∧ keyGenInternal P ξ = some (pk, sk)) :=
  ⟨trivial, id, ⟨fun p => p.resolve_right fun f => h.enough f.2.1, .inl⟩⟩

/-- Key generation returns the keys of the standard, or 0 with the private key cleared. -/
theorem keygen_cases {ξ pk sk s} (h : (keygen P).post [ξ] [pk, sk, s]) :
    little s = 1 ∧ keyGenInternal P ξ = some (pk, sk) ∨ little s = 0 ∧ ∀ b ∈ sk, b = 0 :=
  h.imp id fun f => ⟨f.1, fun _ m => List.eq_of_mem_replicate ((show sk = _ from f.2.2) ▸ m)⟩

theorem generated {ξ pk parts s} (l : parts.length = signerCount P) (h : SoonKey P ξ) :
    (keygenPrepared P K).pre [ξ] ∧ ¬(keygenPrepared P K).fails [ξ] ∧ (keygenPrepared P K).seen [ξ] = (keygen P).seen [ξ] ∧
      ((keygenPrepared P K).post [ξ] (pk :: (parts ++ [s])) →
        little s = 1 ∧ ∃ sk, keyGenInternal P ξ = some (pk, sk) ∧ K.Signer P sk parts) := by
  refine ⟨trivial, h.enough, rfl, fun p => ?_⟩
  have e : (pk :: (parts ++ [s])).getLast! = s := by simp [List.getLast!_eq_getLast?_getD, List.getLast?_cons]
  simp only [keygenPrepared, e, Keys.Signs, List.drop_succ_cons, List.drop_zero, List.take_left' l] at p
  exact p.resolve_right fun f => h.enough f.2

theorem prepared_sk {sk parts s} (l : parts.length = signerCount P) (p : (prepareSk P K).post [sk] (parts ++ [s])) :
    ¬(prepareSk P K).fails [sk] ∧ (little s = 1 ∧ InRange P sk ∧ K.Signer P sk parts ∨ little s = 0 ∧ ¬(InRange P sk ∧ SoonA P (sk.take 32))) := by
  simp only [prepareSk, Keys.Signs, List.take_left' l, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some] at p
  exact ⟨id, p.imp id fun f => ⟨f.1, fun g => f.2.elim (· g.1) (· g.2.full)⟩⟩

theorem prepared_pk {pk parts s} (l : parts.length = verifierCount P) (p : (preparePk P K).post [pk] (parts ++ [s])) :
    ¬(preparePk P K).fails [pk] ∧ (little s = 1 ∧ K.Verifier P pk parts ∨ little s = 0 ∧ ¬SoonA P (pk.take 32)) := by
  simp only [preparePk, Keys.Verifies, List.take_left' l, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some] at p
  exact ⟨id, p.imp id fun f => ⟨f.1, fun g => f.2 g.full⟩⟩

omit [Perm] in
theorem pieces_at {α : Type} (n : Nat) : ∀ (c : Nat) (l : List α), pieces n c l = (List.range c).map fun i => part l (n * i) n
  | 0, _ => rfl
  | c + 1, l => by
    rw [pieces, pieces_at n c, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [part, Function.comp_def, Nat.mul_succ, Nat.add_comm]

omit [Perm] in
/-- `InRange` is the range of s₁ and s₂ as Algorithm 25 decodes them. -/
theorem inRange_iff {sk} : InRange P sk ↔ ∀ f ∈ (skDecode P sk).s1 ++ (skDecode P sk).s2, ∀ j < 256, (f.at j).natAbs ≤ P.η := by
  have : (skDecode P sk).s1 ++ (skDecode P sk).s2 = (List.range (P.l + P.k)).map (shortOf P sk) := by
    simp only [skDecode, pieces_at, List.range_add, List.map_append, List.map_map]
    refine congr (congrArg _ (List.map_congr_left fun i _ => ?_)) (List.map_congr_left fun i _ => ?_) <;>
      simp only [Function.comp, shortOf, part, sBytes, List.drop_drop, Nat.mul_add, Nat.add_assoc, Nat.mul_comm P.l]
  simp only [this, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, InRange, Below, Nat.lt_succ_iff]

/-! ## Signing -/

/-- The key is in range, and attempt n < 814 is the first to be accepted, with all samplers within their bounds. -/
def SignsSoon (P : Params) (sk μ rnd σ : Bytes) : Prop :=
  let s := skDecode P sk
  let ρ := H (s.K ++ rnd ++ μ) 64
  InRange P sk ∧ SoonA P s.ρ ∧ ∃ A n, n < 814 ∧ expandA P s.ρ = some A ∧ attempt P s A μ ρ (n * P.l) = some (some σ) ∧
    ∀ m ≤ n, SoonC P (H (μ ++ w1Encode P (each (highBits P.γ2) ((matrixVectorNTT A ((expandMask P ρ (m * P.l)).map ntt)).map nttInv))) (P.lam / 4))

theorem SignsSoon.goes {sk μ rnd σ} (h : SignsSoon P sk μ rnd σ) : ¬Refuses P sk μ rnd := by
  obtain ⟨a, b, A, n, hn, e, ok, c⟩ := h
  rintro (f | f | ⟨B, k, e', no, f⟩)
  · exact f a
  · exact f b.full
  obtain rfl : A = B := Option.some.inj (e.symm.trans e')
  by_cases h : n < k
  · cases ok.symm.trans (no n h)
  · exact f.elim (by omega) (· (c k (by omega)).full)

theorem signMu_standard {sk μ rnd σ σ' s} (h : SignsSoon P sk μ rnd σ) : (signMuC P).pre [sk, μ, rnd] ∧ ¬(signMuC P).fails [sk, μ, rnd] ∧
    ((signMuC P).post [sk, μ, rnd] [σ', s] ↔ little s = 1 ∧ signMu P sk μ rnd = some σ') :=
  ⟨trivial, h.goes, ⟨fun p => ⟨p.1, p.2.2⟩, fun p => ⟨p.1, h.1, p.2⟩⟩⟩

theorem sign_standard {sk M ctx a b rnd σ σ' s} (la : little a = M.length) (lb : little b = ctx.length) (lc : ctx.length ≤ 255)
    (h : SignsSoon P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd σ) : let i := [sk, M, a, ctx, b, rnd]
    (signC P).pre i ∧ ¬(signC P).fails i ∧ ((signC P).post i [σ', s] ↔ little s = 1 ∧ sign P sk M ctx rnd = some σ') :=
  ⟨⟨la, lb⟩, fun f => f.elim (fun g : 256 ≤ ctx.length => by omega) h.goes,
    ⟨fun p => ⟨p.2.1, p.2.2.2⟩, fun p => ⟨show ctx.length < 256 by omega, p.1, h.1, p.2⟩⟩⟩

/-- No signature is made with a key out of range or a context that is too long. -/
theorem unsigned {sk M ctx a b μ rnd o} : ((signMuC P).post [sk, μ, rnd] o → InRange P sk) ∧
    ((signC P).post [sk, M, a, ctx, b, rnd] o → InRange P sk ∧ ctx.length ≤ 255) :=
  ⟨(·.2.1), fun p => ⟨p.2.2.1, Nat.le_of_lt_succ p.1⟩⟩

omit [Perm] in
theorem after {parts : List Bytes} {n} (l : parts.length = n) (r : List Bytes) (j : Nat) : (parts ++ r)[n + j]! = r[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, ← l]

omit [Perm] in
theorem after0 {parts : List Bytes} {n} (l : parts.length = n) (r : List Bytes) : (parts ++ r)[n]! = r[0]! := after l r 0

/-- On a prepared key, results and failures are those of the encoded key. -/
theorem signing_prepared {sk parts M ctx a b μ rnd o} (l : parts.length = signerCount P) (h : K.Signer P sk parts) :
    (let i := parts ++ [μ, rnd]; (signPreparedMu P K).pre i ∧ ((signPreparedMu P K).post i o → (signMuC P).post [sk, μ, rnd] o) ∧
      ((signPreparedMu P K).fails i → (signMuC P).fails [sk, μ, rnd])) ∧
    let i := parts ++ [M, a, ctx, b, rnd]; let j := [sk, M, a, ctx, b, rnd]
    ((signC P).pre j → (signPrepared P K).pre i) ∧ ((signPrepared P K).post i o → (signC P).post j o) ∧
      ((signPrepared P K).fails i → (signC P).fails j) := by
  simp only [signPreparedMu, signPrepared, Lengths, Keys.Signs, List.take_left' l, after l, after0 l]
  exact ⟨⟨⟨sk, h⟩, (· sk h), (· sk h)⟩, (⟨⟨sk, h⟩, ·⟩), (· sk h), (· sk h)⟩

/-! ## Verification -/

theorem Returns.standard {v pk σ s} (h : Returns P v pk σ s) : (s = 0 ∨ s = 1) ∧ (s = 1 → v = some true) ∧
    (SoonA P (pk.take 32) → SoonC P (σ.take (P.lam / 4)) → v = some true → s = 1) := by
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact ⟨.inr rfl, fun _ => e, fun _ _ _ => rfl⟩
  · exact ⟨.inl rfl, nofun, fun a c t => (e.elim (· t) fun e => e.elim (· a.full) (· c.full)).elim⟩

theorem verify_standard {pk σ M ctx a b μ s} :
    (let i := [pk, σ, μ]; (verifyMuC P).pre i ∧ ¬(verifyMuC P).fails i ∧
      ((verifyMuC P).post i [s] → Returns P (verifyMu P pk μ σ) pk σ (little s))) ∧
    let i := [pk, σ, M, a, ctx, b]
    (little a = M.length → little b = ctx.length → (verifyMessage P).pre i) ∧ ¬(verifyMessage P).fails i ∧
      ((verifyMessage P).post i [s] → if ctx.length ≤ 255 then Returns P (verify P pk M σ ctx) pk σ (little s) else little s = 0) :=
  ⟨⟨trivial, id, id⟩, (⟨·, ·⟩), id, fun p => by simp only [← Nat.lt_succ_iff]; exact p⟩

theorem verifying_prepared {pk parts σ M ctx a b μ o} (l : parts.length = verifierCount P) (h : K.Verifier P pk parts) :
    (let i := parts ++ [σ, μ]; (verifyPreparedMu P K).pre i ∧ ¬(verifyPreparedMu P K).fails i ∧
      ((verifyPreparedMu P K).post i o → (verifyMuC P).post [pk, σ, μ] o)) ∧
    let i := parts ++ [σ, M, a, ctx, b]; let j := [pk, σ, M, a, ctx, b]
    ((verifyMessage P).pre j → (verifyPrepared P K).pre i) ∧ ¬(verifyPrepared P K).fails i ∧
      ((verifyPrepared P K).post i o → (verifyMessage P).post j o) := by
  simp only [verifyPreparedMu, verifyPrepared, Lengths, Keys.Verifies, List.take_left' l, Nat.add_assoc, after l, after0 l]
  exact ⟨⟨⟨pk, h⟩, id, (· pk h)⟩, (⟨⟨pk, h⟩, ·⟩), id, (· pk h)⟩

/-! ## μ -/

theorem mu_determined : muC.Determined := fun i o o' _ l l' h => ⟨fun f => f.elim (Nat.not_lt.2 h.1) (Nat.not_le.2 h.2.1), fun h' => by
  obtain ⟨a, s, rfl, -, ls⟩ := lengths2 l
  obtain ⟨a', s', rfl, -, ls'⟩ := lengths2 l'
  rw [same_word ls ls' h.2.2.1 h'.2.2.1, show a = a' from h.2.2.2.trans h'.2.2.2.symm]⟩

/-- With the domain 0, signing and verifying μ is signing and verifying the message. The leakage is the domain and the lengths. -/
theorem mu_standard {tr d ctx M a b μ s} (z : little d = 0) (la : little a = ctx.length) (lb : little b = M.length) :
    let i := [tr, d, ctx, a, M, b]
    muC.pre i ∧ (∀ x ∈ muC.seen i, x ∈ [d, a, b]) ∧ (muC.post i [μ, s] →
      (∀ sk rnd, (skDecode P sk).tr = tr → signMu P sk μ rnd = sign P sk M ctx rnd) ∧
      ∀ pk σ, H pk 64 = tr → verifyMu P pk μ σ = verify P pk M σ ctx) := by
  refine ⟨⟨show little d < _ by omega, la, lb⟩, show ∀ x ∈ [d, a, b, d, a, b], _ by simp, fun p => ?_⟩
  have e : μ = H (tr ++ formatted ctx M) 64 := p.2.2.2.trans (show H (tr ++ (integerToBytes (little d) 1 ++ _ ++ ctx ++ M)) 64 = _ by rw [z]; rfl)
  exact ⟨fun _ _ t => by rw [e, ← t]; rfl, fun _ _ t => by rw [e, ← t]; rfl⟩

theorem mu_domains {tr d ctx M a b μ s} (z : little d < 2 ^ 32) (la : little a = ctx.length) (lb : little b = M.length) :
    let i := [tr, d, ctx, a, M, b]
    muC.pre i ∧ (muC.post i [μ, s] ↔ little d ≤ 1 ∧ ctx.length ≤ 255 ∧ little s = 1 ∧
      μ = H (tr ++ ([.ofNat 8 (little d % 256), .ofNat 8 (ctx.length % 256)] ++ ctx ++ M)) 64) :=
  ⟨⟨z, la, lb⟩, and_congr_right' (and_congr_left' Nat.lt_succ_iff)⟩

/-! ## Leakage -/

theorem seen_keygen {ξ pk sk} (h : keyGenInternal P ξ = some (pk, sk)) : (keygen P).seen [ξ] = pk.take 32 ::
    (List.range (P.l + P.k)).map fun n => verdicts P.η (take (shake256 (((seeds P ξ).drop 32).take 64 ++ integerToBytes n 2)) 544) := by
  simp only [keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, rfl, -⟩ := h
  rw [pkEncode, List.take_left' (by simp [H, shake256Take, take]), show ∀ ξ, (keygen P).seen [ξ] = generating P ξ from fun _ => rfl, generating, seeds]

omit [Perm] in
/-- Of a half-byte it is shown whether it is below 15 (η = 2) or 9 (η = 4). -/
theorem verdicts_eq : ∀ e ∈ [(2, 15), (4, 9)], ∀ z, verdicts e.1 z =
    z.flatMap fun b => [if b.toNat % 16 < e.2 then 1 else 0, if b.toNat / 16 < e.2 then 1 else 0] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) z <;> simp [verdicts, coeffFromHalfByte]

theorem seen_key {sk} (h : InRange P sk) : (prepareSk P K).seen [sk] = [sk.take 32, List.replicate (P.l + P.k) 1] := by
  show opening P sk = [part sk 0 32, _]
  rw [opening, List.map_congr_left fun n m => ite_eq_left (h n (List.mem_range.1 m)), List.map_const', List.length_range]

omit [Perm] in
theorem length_pieces {α : Type} (n c : Nat) (l : List α) : (pieces n c l).length = c := by simp [pieces_at]

/-- An attempt shows nothing, or c̃, the number of a polynomial, and the signature if it is the result. -/
theorem seen_attempt {sk μ rnd x} (h : x ∈ attempts P sk μ rnd) : x = [] ∨ InRange P sk ∧
    let ρ := H ((skDecode P sk).K ++ rnd ++ μ) 64
    ∃ A n r, expandA P (sk.take 32) = some A ∧ (∀ m < n, attempt P (skDecode P sk) A μ ρ (m * P.l) = some none) ∧
      x = commitHash P A μ ρ (n * P.l) ++ r ∧
      (r = [] ∨ ∃ j ≤ P.l + P.k, ∃ σ, r = integerToBytes j 1 ++ σ ∧ (σ = [] ∨ signMu P sk μ rnd = some σ)) := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
  cases e : expandA P (part sk 0 32) with
  | none => exact .inl rfl
  | some A =>
    simp only [Option.map_some, Option.getD_some]
    split
    · rename_i c
      refine .inr ⟨c.1, A, n, _, e, fun m hm => (c.2.2 m hm).1, rfl, ?_⟩
      split
      · refine .inr ⟨_, ?_, _, rfl, ?_⟩
        · simp only [firstRefused, Option.bind_eq_bind]
          cases sampleInBall P _ with
          | none => exact Nat.zero_le _
          | some c =>
            refine Nat.le_trans List.findIdx_le_length ?_
            simp only [List.length_append, List.length_map, each, each2, List.length_zipWith, scalarVectorNTT, skDecode, length_pieces]
            omega
        · cases a : attempt P (skDecode P sk) A μ _ (n * P.l) with
          | none => exact .inl rfl
          | some o => cases o with
            | none => exact .inl rfl
            | some σ =>
              refine .inr ?_
              rw [signMu, show expandA P (skDecode P sk).ρ = some A from e]
              exact signLoop_eq n 0 (fun m hm => by rw [Nat.zero_add]; exact (c.2.2 m hm).1) (by rw [Nat.zero_add]; exact a)
      · exact .inl rfl
    · exact .inl rfl

theorem seen_sign {sk M ctx a b μ rnd} : (signMuC P).seen [sk, μ, rnd] = (prepareSk P K).seen [sk] ++ attempts P sk μ rnd ∧
    ∀ x ∈ (signC P).seen [sk, M, a, ctx, b, rnd], x ∈ [a, b] ∨ x ∈ (prepareSk P K).seen [sk] ∨
      ctx.length ≤ 255 ∧ x ∈ attempts P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd := by
  refine ⟨rfl, fun x (h : x ∈ [a, b] ++ ([a, b] ++ (opening P sk ++ attemptsOn P sk ctx M rnd))) => ?_⟩
  simp only [List.mem_append, attemptsOn] at h
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inl h
  · exact .inr (.inl h)
  · split at h
    · exact .inr (.inr ⟨by omega, h⟩)
    · cases h

theorem represented {sk parts} (l : parts.length = signerCount P) (h : K.Signer P sk parts) (r) : K.Signer P (source P K (parts ++ r)) parts := by
  have : K.Signs P (source P K (parts ++ r)) (parts ++ r) :=
    Classical.epsilon_spec (p := (K.Signs P · (parts ++ r))) ⟨sk, by rwa [Keys.Signs, List.take_left' l]⟩
  rwa [Keys.Signs, List.take_left' l] at this

theorem seen_signPrepared {parts M ctx a b rnd} (l : parts.length = signerCount P) : let i := parts ++ [M, a, ctx, b, rnd]
    (signPrepared P K).seen i = [a, b, a, b] ++ attemptsOn P (source P K i) ctx M rnd := by
  have p : (signPrepared P K).sig.inPublic = ((K.signer P).map fun _ => false) ++ [false, true, false, true, false] := by
    simp [Sig.inPublic, signPrepared, fn, kept, Param.output, Param.input, Param.free]
  intro i
  rw [Meaning.seen, p, List.zip_append (by rw [List.length_map, (K.count P).1, l]), List.filter_append, List.map_append, hidden (by simp)]
  simp only [signPrepared, i, after l, after0 l]
  rfl

theorem seen_prepared {sk parts M ctx a b μ rnd} (l : parts.length = signerCount P) (h : K.Signer P sk parts) :
    (∃ sk, K.Signer P sk parts ∧ (signPreparedMu P K).seen (parts ++ [μ, rnd]) = attempts P sk μ rnd) ∧
    ∃ sk, K.Signer P sk parts ∧ ∀ x ∈ (signPrepared P K).seen (parts ++ [M, a, ctx, b, rnd]), x ∈ [a, b] ∨
      ctx.length ≤ 255 ∧ x ∈ attempts P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd := by
  refine ⟨⟨_, represented l h [μ, rnd], ?_⟩, _, represented l h [M, a, ctx, b, rnd], fun x m => ?_⟩
  · rw [Meaning.seen, hidden (by simp [Sig.inPublic, signPreparedMu, fn, kept, Param.output, Param.input])]
    simp only [signPreparedMu, after l, after0 l, List.nil_append]
    exact congrArg₂ (attempts P _) rfl rfl
  · rw [seen_signPrepared l, List.mem_append, attemptsOn] at m
    rcases m with m | m
    · exact .inl (by simp at m ⊢; tauto)
    · split at m
      · exact .inr ⟨Nat.le_of_lt_succ ‹_›, m⟩
      · cases m

/-- After a failure the signature buffer holds no new bytes but zeros. -/
theorem spared {m m' p r} {μ : Meaning} (h : μ ∈ [signC P, signMuC P, signPrepared P K, signPreparedMu P K]) (s : μ.sig.Spared (.ptr p :: r) m m') :
    ∀ k < sigBytes P, m'.cell p.blk (p.off + k) = m.cell p.blk (p.off + k) ∨ m'.cell p.blk (p.off + k) = .byte 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact s _ 1 [] [(0, sigBytes P)] p (.head _) (by simp)

/-! ## The hashes that may leak -/

/-- The hash from which an entry of the matrix is sampled. -/
def Entry (P : Params) (ρ : Bytes) (h : Hash) : Prop := ∃ r < P.k, ∃ s < P.l, h = (168, 0x1f, ρ ++ integerToBytes s 1 ++ integerToBytes r 1)

/-- The hash from which the challenge of an attempt that is made is sampled, or that of the empty string. -/
def Drawn (P : Params) (sk μ rnd : Bytes) (h : Hash) : Prop := h = (136, 0x1f, []) ∨
  let ρ := H ((skDecode P sk).K ++ rnd ++ μ) 64
  ∃ A n, expandA P (sk.take 32) = some A ∧ (∀ m < n, attempt P (skDecode P sk) A μ ρ (m * P.l) = some none) ∧
    h = (136, 0x1f, commitHash P A μ ρ (n * P.l))

omit [Perm] in
theorem matrix (P ρ) : (matrixHashes P ρ).length ≤ P.k * P.l ∧ ∀ h ∈ matrixHashes P ρ, Entry P ρ h :=
  ⟨Nat.le_of_eq (length_grid ..), fun h m => by
    simp only [matrixHashes, List.mem_flatMap, List.mem_map, List.mem_range] at m
    obtain ⟨r, hr, s, hs, rfl⟩ := m
    exact ⟨r, hr, s, hs, rfl⟩⟩

theorem drawn (P sk μ rnd) : (challengeHashes P (attempts P sk μ rnd)).length ≤ 1024 ∧
    ∀ h ∈ challengeHashes P (attempts P sk μ rnd), Drawn P sk μ rnd h :=
  ⟨by simp [challengeHashes, attempts], fun h m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    rcases seen_attempt hx with rfl | ⟨-, A, n, r, a, b, rfl, -⟩
    · exact .inl (by rw [List.take_nil])
    · exact .inr ⟨A, n, a, b, by rw [List.take_left' (by simp [commitHash, H, shake256Take, take])]⟩⟩

theorem drawnOn (P sk ctx M rnd) : (challengeHashes P (attemptsOn P sk ctx M rnd)).length ≤ 1024 ∧
    ∀ h ∈ challengeHashes P (attemptsOn P sk ctx M rnd), Drawn P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd h := by
  rw [attemptsOn]; split
  · exact drawn ..
  · exact ⟨Nat.zero_le _, nofun⟩

omit [Perm] in
theorem both {a b : List Hash} {m n} {p q : Hash → Prop} (h : a.length ≤ m ∧ ∀ x ∈ a, p x) (k : b.length ≤ n ∧ ∀ x ∈ b, q x) :
    (a ++ b).length ≤ m + n ∧ ∀ x ∈ a ++ b, p x ∨ q x :=
  ⟨by rw [List.length_append]; omega, fun x m => (List.mem_append.1 m).imp (h.2 x) (k.2 x)⟩

theorem hashes_keys {ξ pk sk} (h : keyGenInternal P ξ = some (pk, sk)) :
    (∀ μ ∈ [keygen P, keygenPrepared P K], μ.Lists [ξ] (P.k * P.l) (Entry P (pk.take 32))) ∧
    (prepareSk P K).Lists [sk] (P.k * P.l) (Entry P (sk.take 32)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨_, congrArg (keygen P).hashes (seen_keygen h), matrix ..⟩, _, congrArg (keygenPrepared P K).hashes (seen_keygen h), matrix ..⟩,
    _, rfl, matrix ..⟩

theorem hashes_sign {sk M ctx a b μ rnd} :
    ((signMuC P).Lists [sk, μ, rnd] (P.k * P.l + 1024) fun h => Entry P (sk.take 32) h ∨ Drawn P sk μ rnd h) ∧
    (signC P).Lists [sk, M, a, ctx, b, rnd] (P.k * P.l + 1024) fun h =>
      Entry P (sk.take 32) h ∨ Drawn P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd h :=
  have e (x y l) : (signMuC P).hashes ([x, y] ++ l) = some (matrixHashes P x ++ challengeHashes P l) ∧
      (signC P).hashes ([a, b] ++ ([a, b] ++ ([x, y] ++ l))) = some (matrixHashes P x ++ challengeHashes P l) := ⟨rfl, rfl⟩
  ⟨⟨_, (e _ _ (attempts P sk μ rnd)).1, both (matrix ..) (drawn ..)⟩, _, (e _ _ (attemptsOn P sk ctx M rnd)).2, both (matrix ..) (drawnOn ..)⟩

theorem hashes_prepared {sk parts M ctx a b μ rnd} (l : parts.length = signerCount P) (h : K.Signer P sk parts) :
    (∃ sk, K.Signer P sk parts ∧ (signPreparedMu P K).Lists (parts ++ [μ, rnd]) 1024 (Drawn P sk μ rnd)) ∧
    ∃ sk, K.Signer P sk parts ∧ (signPrepared P K).Lists (parts ++ [M, a, ctx, b, rnd]) 1024
      (Drawn P sk (H ((skDecode P sk).tr ++ formatted ctx M) 64) rnd) := by
  obtain ⟨sk₁, h₁, e₁⟩ := (seen_prepared (M := M) (ctx := ctx) (a := a) (b := b) (μ := μ) (rnd := rnd) l h).1
  have e (s) : (signPreparedMu P K).hashes s = some (challengeHashes P s) := rfl
  refine ⟨⟨sk₁, h₁, _, (e _).trans (congrArg (some <| challengeHashes P ·) e₁), drawn ..⟩, _, represented l h [M, a, ctx, b, rnd], _,
    congrArg (signPrepared P K).hashes (seen_signPrepared l), drawnOn ..⟩

/-- The round function itself may leak only where all inputs do. -/
theorem unlisted {s} : ∀ μ ∈ muC :: (functions P K).map (·.2), (μ.hashes s).isSome ∨ ∀ i, μ.shows i = i := by
  simp only [functions, List.map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> first | exact .inl rfl | exact .inr fun _ => rfl

theorem hashes_mu {i} : muC.Lists i 0 fun _ => False := ⟨[], rfl, .refl, nofun⟩

omit [Perm] in
/-- The signatures, on which a trace may depend, are the same for all round functions. -/
theorem same_sigs (π π' : Perm) : (@functions π P K).map (·.2.sig) = (@functions π' P K).map (·.2.sig) ∧ (@muC π).sig = (@muC π').sig := by
  simp only [functions, List.map, keygen, signC, signMuC, verifyMessage, verifyMuC, prepareSk, keygenPrepared, signPrepared, signPreparedMu,
    preparePk, verifyPrepared, verifyPreparedMu, muC, and_self]

end PQ.Dsa.Tight
