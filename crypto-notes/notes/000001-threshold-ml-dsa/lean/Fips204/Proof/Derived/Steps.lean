import Fips204.Proof.Derived.Tables
/-! # The signer and the verifier of Game 1 beside the ideal ones, on one table

Both sides read one oracle with long answers. They agree while SampleInBall ends on each answer at a point of 48 bytes. -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table}

/-- Equal tables that have grown from T, and a value of the standard beside the ideal one. -/
def Signed (b : Bound) (T : Table) (v : Option (Bytes × Vector Rq 5 × Vector R2 6)) (T₁ : Table) (r : Option Sig × Table) : Prop :=
  T₁ = r.2 ∧ Good b T₁ ∧ Grows T T₁ ∧ r.1 = v.map toS ∧ ∀ σ ∈ r.1, Valid σ
theorem attemptP_eq (A s1 s2 t0 mu rho kappa L) : attemptP G b call fresh A s1 s2 t0 mu rho kappa L =
    readAll fresh (List.ofFn fun r : Fin 5 => rho ++ integerToBytes (kappa + r) 2) >>= fun M =>
      call (commit ml65 A mu (expandMask ml65 (patch G (M ++ L)) rho kappa)) >>= fun o => call (first o 48) >>= fun oc =>
        let L' := (first o 48, oc) :: (commit ml65 A mu (expandMask ml65 (patch G (M ++ L)) rho kappa), o) :: (M ++ L)
        (pure (attempt ml65 (patch G L') b A s1 s2 t0 mu rho kappa, L') : LongProg _) := by
  rw [← range_ofFn (fun r => rho ++ integerToBytes (kappa + r) 2) 5]; rfl
theorem mask_read {X : Xof} {rho : Bytes} {kappa : ℕ} {os : Fin 5 → Long}
    (e : ∀ r : Fin 5, X.H (rho ++ integerToBytes (kappa + r) 2) = stream (os r)) : expandMask ml65 X rho kappa = maskOf os := by
  have w : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by rw [show bitlen (ml65.gamma1 - 1) = 19 from bitlens.2.2.2.1]
  unfold expandMask maskOf maskPoly
  refine congrArg Vector.ofFn (funext fun r => ?_)
  rw [w, h_read (e r)]
variable (k : Key) (hb : b.ball ≤ 256)
include hb
theorem attempt_step {mu rho : Bytes} (hmu : mu.length = 64) (hr : rho.length = 64) (kappa L) (hT : Good b T) :
    Both (fun r r' => ∃ v, r.1.1 = some v ∧ Signed b T v r.2 r') (ballRate b)
      (run (attemptP G b call fresh k.A ((modq k.s1).map ntt) ((modq k.s2).map ntt) ((modq k.t0).map ntt) mu rho kappa L) T)
      (run (Stock.attempt short 55 k.a.2 k.s mu) T) := by
  rw [attemptP_eq, run_readAll, attempt_answer, run, lawWith_sample_seq, ← mask_law mask_reader, PMF.bind_map, ← zero_add (ballRate b)]
  refine (Both.refl _).bind fun os os' e => ?_
  subst e
  have rd := patch_ofFn (G := G) (counter_inj rho kappa (show 5 ≤ 256 by norm_num)) os L
  generalize List.ofFn (fun i : Fin 5 => (rho ++ integerToBytes (kappa + i) 2, os i)) ++ L = L' at rd ⊢
  have mask {X : Xof} (e : ∀ y, y.length = 66 → X.H y = (patch G L').H y) : expandMask ml65 X rho kappa = maskOf os :=
    mask_read fun r => (e _ (by simp [hr, integerToBytes])).trans (rd r)
  have lx : (commit ml65 k.A mu (maskOf os)).length = 832 := by rw [commit_eq, List.length_append, hmu, length_w1Encode]
  rw [Function.comp, ← commit_eq, mask (X := patch G L') fun _ _ => rfl]
  refine (read_bind hT (commit ml65 k.A mu (maskOf os)) (ε := ballRate b) fun o T₁ g₁ w₁ _ => ?_).mono (fun _ _ r => r)
    (by rw [if_neg (by omega), zero_add])
  rw [take_head _ (by norm_num)]
  refine (read_bind g₁ (first o 48) (ε := 0) fun oc T₂ g₂ w₂ v => ?_).mono (fun _ _ r => r)
    (by rw [if_pos (first_length _ _), add_zero])
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (g₂ _ _ (first_length _ _) v)
  obtain ⟨v, e1, e2⟩ := respond_eq k (maskOf os) (first o 48) c
  have val : ∀ σ ∈ v.map toS, Valid σ := fun σ hσ => answer_valid (e2.trans hσ) (first_length _ _)
  have l48 := first_length o 48
  dsimp only
  rw [ball_head hb hc, e2, attempt_split, mask fun y hy => by rw [patch_ne (by intro e; rw [e] at l48; omega), patch_ne (by intro e; rw [e] at lx; omega)],
    h_read ((patch_ne (by intro e; rw [e] at l48; omega) _ _).trans (patch_self ..)), show ml65.lambda / 4 = 48 from rfl, ball_read (y := first o 48) (patch_self ..), hc,
    Option.bind_some, e1]
  exact Both.pure ⟨v, rfl, rfl, g₂, w₁.trans w₂, rfl, val⟩
theorem attempts_step {mu rho : Bytes} (hmu : mu.length = 64) (hr : rho.length = 64) (n kappa : ℕ) (L) (hT : Good b T) :
    Both (fun r r' => Signed b T r.1 r.2 r') (n * ballRate b)
      (run (attemptsP G b call fresh k.A ((modq k.s1).map ntt) ((modq k.s2).map ntt) ((modq k.t0).map ntt) mu rho n kappa L) T)
      (run (firstSome (Stock.attempt short 55 k.a.2 k.s mu) n) T) := by
  induction n generalizing kappa L T with
  | zero => exact (Both.pure ⟨rfl, hT, fun _ _ h => h, rfl, nofun⟩).mono (fun _ _ r => r) zero_le
  | succ n ih =>
    rw [attemptsP, firstSome_succ, run, run, lawWith_seq, lawWith_seq]
    refine ((attempt_step k hb hmu hr kappa L hT).bind (ε₂ := n * ballRate b) ?_).mono (fun _ _ r => r)
      (by rw [Nat.cast_succ, add_mul, one_mul, add_comm])
    rintro ⟨⟨_, L'⟩, T₁⟩ ⟨σ, _⟩ ⟨v, rfl, rfl, g, w, rfl, val⟩
    cases v with
    | none => exact (ih _ _ g).mono (fun _ _ ⟨a, c, d, e⟩ => ⟨a, c, w.trans d, e⟩) le_rfl
    | some v => exact (Both.pure ⟨rfl, g, w, rfl, val⟩).mono (fun _ _ r => r) zero_le
theorem sign_step (h : k.Fits G b) {K : Bytes} (hK : K.length = 32) {t : Long} (hT : Good b T) (ht : T k.pk = some t) (M rnd : Bytes) :
    Both (fun r r' => r.2 = r'.2 ∧ Good b r.2 ∧ Grows T r.2 ∧ r.1 = r'.1.map encodeSig ∧ ∀ σ ∈ r'.1, Valid σ)
      (b.tries * ballRate b) (run (signP G b call fresh (skEncode ml65 (k.secret K (first t 64))) M rnd) T)
      (run (Stock.sign short 55 b.tries k.a k.s M) T) := by
  rw [signP, k.decode_secret h hK (first_length _ _), Stock.sign, digest, k.image_eq, k.encode_eq]
  simp only [bind_assoc, pure_bind]
  rw [short, bind_map_left, run, run, lawWith_call_seq (x := k.pk), ro_some _ ht, PMF.pure_bind, take_head _ (by norm_num)]
  refine (read_bind hT (first t 64 ++ M) (ε := b.tries * ballRate b) fun om T₁ g₁ w₁ _ => ?_).mono (fun _ _ r => r)
    (by rw [if_neg (by rw [List.length_append, first_length]; omega), zero_add])
  rw [take_head _ (by norm_num), run, lawWith_sample_seq]
  refine (Both.left (Bad := fun _ => False) (ε := 0) _ (by simp [ind]) fun or _ => ?_).mono (fun _ _ r => r) (zero_add _).le
  rw [expand_G, show (k.secret K (first t 64)).rho = List.ofFn k.rho from rfl, show (patch G []).G = G from rfl, h.1]
  dsimp only
  rw [lawWith_seq, ← PMF.bind_pure (run (firstSome _ _) _)]
  refine ((attempts_step k hb (first_length om 64) (first_length or 64) b.tries 0 [] g₁).bind (ε₂ := 0) ?_).mono
    (fun _ _ r => r) (add_zero _).le
  rintro ⟨v, T₂⟩ ⟨_, _⟩ ⟨rfl, g, w, rfl, val⟩
  refine Both.pure ⟨rfl, g, w₁.trans w, ?_, val⟩
  cases v with
  | none => rfl
  | some v => exact congrArg some (encode_toS v).symm
theorem verify_step (h : k.Fits G b) (hT : Good b T) (M : Bytes) {sig ct z hint} (hl : sig.length = 3309)
    (e : sigDecode ml65 sig = (ct, z, some hint)) :
    Both (fun r r' => (r.1 = some true ↔ r'.1)) (ballRate b) (run (verifyP G b call k.pk M sig) T)
      (run (Common.accepts short 55 (PK.of k.a (toVec k.t)) M (toSig ct z hint)) T) := by
  have lp := k.pk_trip
  have lc : ct.length = 48 := by
    rw [show ct = (sigDecode ml65 sig).1 by rw [e], sigDecode, part, List.length_take, List.length_drop, hl]; rfl
  have wz : Within (-ml65.gamma1) ml65.gamma1 z := by have := sigDecode_z_within stock65 sig; rwa [e] at this
  rw [verifyP, accepts_calls, k.encode_eq]
  refine (read_bind hT k.pk (ε := ballRate b) fun tr T₁ g₁ _ _ => ?_).mono (fun _ _ r => r) (by rw [if_neg (by omega), zero_add])
  rw [take_head _ (by norm_num)]
  refine (read_bind g₁ (first tr 64 ++ M) (ε := ballRate b) fun om T₂ g₂ _ _ => ?_).mono (fun _ _ r => r)
    (by rw [if_neg (by rw [List.length_append, first_length]; omega), zero_add])
  rw [take_head _ (by norm_num), e]
  refine (read_bind g₂ ct (ε := 0) fun oc T₃ g₃ _ v => ?_).mono (fun _ _ r => r) (by rw [if_pos lc, add_zero])
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (g₃ _ _ lc v)
  have eA (L) : expandA ml65 (patch G L) b (pkDecode ml65 k.pk).1 = some k.A := by rw [expand_G, lp.2]; exact h.1
  dsimp only
  rw [eA, ball_read (patch_self ..), hc, ball_head hb hc]
  simp only [Option.getD_some]
  rw [last_eq k.pk _ ct, k.toPK_eq]
  generalize hx : lastPoint (PK.of k.a (toVec k.t)) (first om 64) (toSig ct z hint) c.get = x
  have lx : x.length = 832 := by rw [← hx, lastPoint, List.length_append, first_length, length_w1Encode]
  refine (read_bind g₃ x (ε := 0) fun o T₄ _ _ _ => Both.pure ?_).mono (fun _ _ r => r) (by rw [if_neg (by omega), add_zero])
  dsimp only
  rw [verifyMu_eq, if_neg (show ¬ (k.pk.length ≠ ml65.pkLen ∨ sig.length ≠ ml65.sigLen) from not_or.2 ⟨not_not.2 lp.1, not_not.2 hl⟩), e]
  dsimp only [Option.elim_some]
  rw [eA, ball_read ((patch_ne (by intro e; rw [e] at lx; omega) _ _).trans (patch_self ..)), hc, Option.bind_some, Option.bind_some,
    last_eq k.pk _ ct, k.toPK_eq, hx, h_read (patch_self ..), take_head _ (by norm_num), Option.some.injEq, decide_eq_true_iff]
  simp only [toSig, size_toVec wz, weight_toVec]
  exact (and_iff_left (sigEncode_sigDecode stock65 hl e).2).symm
end Fips204.Derived
