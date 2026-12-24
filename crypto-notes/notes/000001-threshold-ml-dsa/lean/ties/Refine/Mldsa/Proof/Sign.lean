import Refine.Mldsa.Proof.SignAttempt
/-! # Signing -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- The loop of attempts: at most 1000, at the counters l * n, until one signs or SampleInBall passes its bound. -/
theorem attempts_loop_spec (key : sign.SigningKey) (A : Vector (Vector Rq (par key.set).l) (par key.set).k)
    (mu rho : Array U8 64#usize) (sig : Slice U8) (l : U32) (hl : l.val = (par key.set).l) (hA : IsMatrix key.a A)
    (h1 : AllRed key.parts.s1.val (par key.set).l) (h2 : AllRed key.parts.s2.val (par key.set).k)
    (h0 : AllRed key.parts.t0.val (par key.set).k) (hs : sig.val.length = (par key.set).sigLen) :
    sign.SigningKey.attempts_loop key.set key.a key.parts.rho key.parts.key key.parts.tr key.parts.s1 key.parts.s2
      key.parts.t0 mu sig rho l false true 0#u32 ⦃ ok r =>
      let s := (attempts (par key.set) (attempt (par key.set) real used A (vq key.parts.s1.val _) (vq key.parts.s2.val _)
        (vq key.parts.t0.val _) (bytes mu.val) (bytes rho.val)) used.tries 0).map
          fun x => sigEncode (par key.set) x.1 (centre x.2.1) x.2.2
      (ok = true ↔ s.isSome) ∧ (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold sign.SigningKey.attempts_loop
  have hl7 : (par key.set).l ≤ 7 := by
    have (s : params.Set) : (par s).l ≤ 7 := by cases s <;> decide
    exact this key.set
  generalize hg : attempt (par key.set) real used A (vq key.parts.s1.val _) (vq key.parts.s2.val _)
    (vq key.parts.t0.val _) (bytes mu.val) (bytes rho.val) = g
  generalize hres : attempts (par key.set) g used.tries 0 = res
  -- The state is (sig, done, go on, n). Until one attempt signs or fails whole, the first n attempts were rejected.
  refine loop.spec_decr_nat (fun x => 1000 - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ 1000 ∧
      (x.2.1 = false → x.2.2.1 = true → (∀ u < x.2.2.2.val, g (0 + (par key.set).l * u) = some none) ∧ x.1 = sig) ∧
      (x.2.1 = true → res.map (fun x => sigEncode (par key.set) x.1 (centre x.2.1) x.2.2) = some (bytes x.1.val)) ∧
      (x.2.1 = false → x.2.2.1 = false → res = none ∧ x.1 = sig)) _ _ _ ?_ ?_
  · rintro ⟨sig', done, go, n⟩ ⟨hn, hA', hB, hC⟩
    dsimp only at hn hA' hB hC ⊢
    unfold sign.SigningKey.attempts_loop.body
    have none_of (m : ℕ) (hall : ∀ u < m, g (0 + (par key.set).l * u) = some none)
        (hm : m < 1000 → g (0 + (par key.set).l * m) = none) : res = none := by
      rw [← hres]
      rcases h : attempts (par key.set) g used.tries 0 with _ | a
      · rfl
      obtain ⟨t, ht, et, eu⟩ := (attempts_eq_some _ _ _ _).1 h
      replace ht : t < 1000 := by simpa [used] using ht
      rcases lt_trichotomy t m with c | rfl | c
      · rw [hall t c] at et; cases et
      · rw [hm ht] at et; cases et
      · have := eu m c; rw [hm (by omega)] at this; cases this
    cases done
    · cases go
      · obtain ⟨e1, e2⟩ := hC rfl rfl
        simp [e1, e2]
      · obtain ⟨e1, e2⟩ := hA' rfl rfl
        subst e2
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hlt
          have hn' : n.val < 1000 := by
            have := hlt; simp only [sign.MAX_ATTEMPTS] at this; scalar_tac
          step as ⟨i, hi⟩
          have hk : i.val + (par key.set).l ≤ 2 ^ 16 := by rw [hi, hl]; nlinarith
          have hgi : g i.val = g (0 + (par key.set).l * n.val) := by rw [hi, hl, Nat.mul_comm, Nat.zero_add]
          step with attempt_spec key A mu rho i sig' hA h1 h2 h0 hk hs as ⟨sg, wh, r, hx⟩
          step as ⟨n1, hn1⟩
          rw [hg, hgi] at hx
          rcases hgn : g (0 + (par key.set).l * n.val) with _ | _ | ⟨ct, z, h⟩ <;> rw [hgn] at hx <;>
            obtain ⟨t1, t2, t3⟩ := hx
          · subst t1 t2 t3
            exact ⟨by omega, by simp, by simp, fun _ _ => ⟨none_of n.val e1 fun _ => hgn, rfl⟩, by omega⟩
          · subst t1 t2 t3
            refine ⟨by omega, fun _ _ => ⟨fun u hu => ?_, rfl⟩, by simp, by simp, by omega⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 (hn1 ▸ hu) with c | rfl
            exacts [e1 u c, hgn]
          · subst t1 t2
            have : res = some (ct, z, h) := by
              rw [← hres]
              exact (attempts_eq_some _ _ _ _).2 ⟨n.val, by simpa [used] using hn', hgn, e1⟩
            refine ⟨by omega, by simp, fun _ => by rw [this, Option.map_some, t3], by simp, by omega⟩
        · rename_i hge
          have hn' : n.val = 1000 := by
            have := hge; simp only [sign.MAX_ATTEMPTS] at this; scalar_tac
          rw [none_of 1000 (fun u hu => e1 u (by omega)) (fun h => absurd h (by omega))]
          simp
    · simp only [↓reduceIte]
      obtain e := hB rfl
      simp [e]
  · simp

/-- Algorithm 2 on a context of at most 255 bytes is Algorithm 7 from its mu. -/
theorem sign_join_eq (P : Fips204.Params) (sk M ctx rnd : Bytes) (h : ctx.length ≤ 255) :
    (Fips204.sign P real used sk M ctx rnd).join =
      signMu P real used sk (real.h ((skDecode P sk).tr ++ (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M)) 64) rnd := by
  rw [Fips204.sign, if_neg (by omega)]
  simp only [signInternal]
  cases signMu _ _ _ _ _ _ <;> rfl

/-- Algorithm 4 on a context of at most 255 bytes is Algorithm 7 from its mu. -/
theorem hashSign_join_eq (P : Fips204.Params) (sk ctx oid M rnd : Bytes) (h : ctx.length ≤ 255) :
    (hashSign P real used sk ctx oid M rnd).join = signMu P real used sk
      (real.h ((skDecode P sk).tr ++ (integerToBytes 1 1 ++ integerToBytes ctx.length 1 ++ ctx ++ oid ++ M)) 64) rnd := by
  rw [hashSign, if_neg (by omega)]
  simp only [signInternal]
  cases signMu _ _ _ _ _ _ <;> rfl

@[step] theorem sign_mu_spec {sk} (key : sign.SigningKey) (mu : Array U8 64#usize) (rnd : Array U8 32#usize) (sig : Slice U8)
    (hk : IsSigning key sk) :
    sign.SigningKey.sign_mu key mu rnd sig ⦃ ok r =>
      let s := signMu (par key.set) real used sk (bytes mu.val) (bytes rnd.val)
      (ok = true ↔ sig.val.length = (par key.set).sigLen ∧ s.isSome) ∧ (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold sign.SigningKey.sign_mu sign.SigningKey.attempts
  obtain ⟨-, ⟨A, hA, hm⟩, hK, -, hs1, es1, hs2, es2, ht0, et0⟩ := hk
  rw [Option.mem_def] at hA
  have hsm : signMu (par key.set) real used sk (bytes mu.val) (bytes rnd.val) =
      (attempts (par key.set) (attempt (par key.set) real used A (vq key.parts.s1.val _) (vq key.parts.s2.val _)
        (vq key.parts.t0.val _) (bytes mu.val) (real.h (bytes key.parts.key.val ++ bytes rnd.val ++ bytes mu.val) 64))
          used.tries 0).map fun x => sigEncode (par key.set) x.1 (centre x.2.1) x.2.2 := by
    rw [es1, es2, et0, hK]
    simp only [signMu, hA, Option.bind_eq_bind, Option.bind_some]
    cases attempts _ _ _ _ <;> rfl
  rw [hsm]
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    have : sig.val.length ≠ (par key.set).sigLen := by
      simp only [bne_iff_ne, ne_eq] at hne
      intro e; apply hne; scalar_tac
    simp [this]
  · rename_i heq
    have hs : sig.val.length = (par key.set).sigLen := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [← hi1, ← heq]; simp
    step*
    have hrho : bytes rho.val = real.h (bytes key.parts.key.val ++ bytes rnd.val ++ bytes mu.val) 64 := by
      rw [rho_post, show (31 : Fin 256) = 0x1F from rfl, read_h]; subst s_post s1_post s2_post; simp
    have hl : l.val = (par key.set).l := by
      have : (par key.set).l ≤ 7 := by
        have (s : params.Set) : (par s).l ≤ 7 := by cases s <;> decide
        exact this key.set
      rw [l_post, UScalar.cast_val_eq, p_post.l]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [← hrho]
    refine spec_mono (attempts_loop_spec key A mu rho sig l hl hm hs1 hs2 ht0 hs) ?_
    rintro ⟨ok, r⟩ ⟨e1, e2, e3⟩
    exact ⟨by simp [e1, hs], e2, e3⟩
@[step] theorem signing_sign_spec {sk} (key : sign.SigningKey) (ctx M : Slice U8) (rnd : Array U8 32#usize) (sig : Slice U8)
    (hk : IsSigning key sk) :
    sign.SigningKey.sign key ctx M rnd sig ⦃ ok r =>
      let s := (Fips204.sign (par key.set) real used sk (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join
      (ok = true ↔ sig.val.length = (par key.set).sigLen ∧ s.isSome) ∧ (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold sign.SigningKey.sign
  step as ⟨o, ho1, ho2⟩
  rcases o with _ | mu
  · have : 255 < ctx.val.length := by simp at ho1; omega
    simp [Fips204.sign, this]
  · have hc : (bytes ctx.val).length ≤ 255 := by simpa using ho1
    simp only
    rw [sign_join_eq _ _ _ _ _ hc, bytes_length, hk.2.2.2.1.symm, ← ho2 mu rfl]
    exact sign_mu_spec key mu rnd sig hk
@[step] theorem sign_hashed_spec {sk} (key : sign.SigningKey) (ctx : Slice U8) (oid : Array U8 11#usize) (M : Slice U8)
    (rnd : Array U8 32#usize) (sig : Slice U8) (hk : IsSigning key sk) :
    sign.SigningKey.sign_hashed key ctx oid M rnd sig ⦃ ok r =>
      let s := (hashSign (par key.set) real used sk (bytes ctx.val) (bytes oid.val) (bytes M.val) (bytes rnd.val)).join
      (ok = true ↔ sig.val.length = (par key.set).sigLen ∧ s.isSome) ∧ (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold sign.SigningKey.sign_hashed
  step as ⟨o, ho1, ho2⟩
  rcases o with _ | mu
  · have : 255 < ctx.val.length := by simp at ho1; omega
    simp [hashSign, this]
  · have hc : (bytes ctx.val).length ≤ 255 := by simpa using ho1
    simp only
    rw [hashSign_join_eq _ _ _ _ _ _ hc, bytes_length, hk.2.2.2.1.symm, ← ho2 mu rfl]
    exact sign_mu_spec key mu rnd sig hk
@[step] theorem sign_spec (set : params.Set) (sk ctx M : Slice U8) (rnd : Array U8 32#usize) (sig : Slice U8) :
    sign.sign set sk ctx M rnd sig ⦃ ok r =>
      let s := (Fips204.sign (par set) real used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join
      (ok = true ↔ sk.val.length = (par set).skLen ∧ sig.val.length = (par set).sigLen ∧ s.isSome) ∧ (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold sign.sign sign.sign_once
  dsimp only
  split
  · rename_i hbig
    have : 255 < ctx.val.length := by scalar_tac
    simp [Fips204.sign, this]
  · rename_i hsmall
    have hc : (bytes ctx.val).length ≤ 255 := by simp; scalar_tac
    step as ⟨o, ho1, ho2⟩
    rcases o with _ | key
    · have hnone : sk.val.length = (par set).skLen →
          (Fips204.sign (par set) real used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join = none := by
        intro hl
        have : expandA (par set) real used (skDecode (par set) (bytes sk.val)).rho = none := by simpa [hl] using ho1
        rw [sign_join_eq _ _ _ _ _ hc]
        simp [signMu, this]
      simp
      intro hl
      simp [hnone hl]
    · obtain ⟨hset, hk⟩ := ho2 key rfl
      simp only
      refine spec_mono (signing_sign_spec key ctx M rnd sig hk) ?_
      rintro ⟨ok, r⟩ ⟨e1, e2, e3⟩
      rw [hset] at e1 e3
      have hl : sk.val.length = (par set).skLen := by rw [← hset]; simpa using hk.1
      exact ⟨by simp [e1, hl], e2, e3⟩

end Refine.Mldsa
