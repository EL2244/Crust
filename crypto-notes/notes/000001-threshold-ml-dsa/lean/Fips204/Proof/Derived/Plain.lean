import Fips204.Proof.Derived.Reads
import Common.Tools.Prog
/-! # The programs in a form that names no point

The values that KeyGen and Sign compute depend on the answers that they read, and not on the points at which they read them.
Here each program is written with functions of the answers alone. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function
variable {Q α : Type} {A : Q → Type} {G : Bytes → ℕ → Fin 256} {b : Bound} {n : ℕ}

/-! ## Lists of reads -/

theorem patch_self (y : Bytes) (o : Long) (L : List (Bytes × Long)) : (patch G ((y, o) :: L)).H y = stream o := by
  simp [patch]
theorem patch_ne {y y' : Bytes} (h : y' ≠ y) (o : Long) (L : List (Bytes × Long)) :
    (patch G ((y', o) :: L)).H y = (patch G L).H y := by simp [patch, List.find?_cons, h]
theorem patch_ofFn {f : Fin n → Bytes} (hf : Injective f) (os : Fin n → Long) (L : List (Bytes × Long)) (r : Fin n) :
    (patch G ((List.ofFn fun r => (f r, os r)) ++ L)).H (f r) = stream (os r) := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append]
    refine Fin.cases (patch_self ..) (fun r => ?_) r
    rw [patch_ne fun e => Fin.succ_ne_zero r (hf e).symm]
    exact ih (hf.comp (Fin.succ_injective n)) (fun r => os r.succ) r
theorem readAll_ofFn (read : Bytes → Prog Q A Long) (f : Fin n → Bytes) (k : List (Bytes × Long) → Prog Q A α) :
    readAll read (List.ofFn f) >>= k = each n (fun r => read (f r)) >>= fun os => k (List.ofFn fun r => (f r, os r)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, readAll, each_succ]
    simp only [bind_assoc, pure_bind, ih, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
theorem range_map (n : ℕ) (f : ℕ → Bytes) : (List.range n).map f = List.ofFn fun r : Fin n => f r :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
theorem two_bytes {i j : ℕ} (h : integerToBytes i 2 = integerToBytes j 2) : i % 65536 = j % 65536 := by
  simp only [integerToBytes_two, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true] at h
  omega
theorem length_two (i : ℕ) : (integerToBytes i 2).length = 2 := by rw [integerToBytes_two]; rfl
theorem length_first (o : Long) (n : ℕ) : (first o n).length = n := List.length_ofFn
theorem near_injective (t : Bytes) (i : ℕ) (hn : n ≤ 65536) : Injective fun r : Fin n => t ++ integerToBytes (i + r) 2 := by
  intro r r' e
  have := two_bytes (List.append_cancel_left e)
  have := r.isLt; have := r'.isLt
  exact Fin.ext (by omega)

/-! ## Functions of the answers -/

/-- The hashes whose H gives the answer o at each point. -/
def only (o : Long) : Xof := ⟨fun _ => stream o, fun _ _ => 0⟩
/-- The n bytes of an answer from place a on. -/
def bytesAt (a n : ℕ) (o : Long) : Fin n → Fin 256 := fun i => stream o (a + i)
theorem part_first {o : Long} {m a n : ℕ} (h : a + n ≤ m) : part (first o m) a n = List.ofFn (bytesAt a n o) :=
  List.ext_getElem (by simp [part, first]; omega) fun _ _ _ => by simp [part, first, bytesAt]
theorem first_bytes (o : Long) (n : ℕ) : first o n = List.ofFn (bytesAt 0 n o) :=
  congrArg List.ofFn (funext fun i => by rw [bytesAt, Nat.zero_add])
variable (b) in
/-- ExpandS on its eleven answers. -/
def secretOf (es : Fin 11 → Long) : Option (Vector R ml65.l × Vector R ml65.k) := do
  let s1 ← every fun r : Fin ml65.l => rejBoundedPoly ml65 (only (es ⟨r, r.isLt.trans (by decide)⟩)) b []
  let s2 ← every fun r : Fin ml65.k => rejBoundedPoly ml65 (only (es ⟨r + ml65.l, Nat.add_lt_add_right r.isLt 5⟩)) b []
  return (s1, s2)
theorem expandS_of {X : Xof} {t : Bytes} {es : Fin 11 → Long} (e : ∀ r : Fin 11, X.H (t ++ integerToBytes r 2) = stream (es r)) :
    expandS ml65 X b t = secretOf b es := by
  have one (r : Fin 11) : rejBoundedPoly ml65 X b (t ++ integerToBytes r 2) = rejBoundedPoly ml65 (only (es r)) b [] := by
    simp only [rejBoundedPoly, Xof.h, e r, only]
  have e1 := congrArg every (funext fun r : Fin ml65.l => one ⟨r, r.isLt.trans (by decide)⟩)
  have e2 := congrArg every (funext fun r : Fin ml65.k => one ⟨r + ml65.l, Nat.add_lt_add_right r.isLt 5⟩)
  unfold expandS secretOf
  rw [e1, e2]
/-- ExpandMask on its five answers. -/
def maskOf (ms : Fin ml65.l → Long) : Vector R ml65.l :=
  Vector.ofFn fun r => bitUnpack (first (ms r) (32 * (1 + bitlen (ml65.gamma1 - 1)))) (ml65.gamma1 - 1) ml65.gamma1
theorem expandMask_of {X : Xof} {t : Bytes} {i : ℕ} {ms : Fin ml65.l → Long}
    (e : ∀ r : Fin ml65.l, X.H (t ++ integerToBytes (i + r) 2) = stream (ms r)) : expandMask ml65 X t i = maskOf ms := by
  have g (r : Fin ml65.l) (n : ℕ) : X.h (t ++ integerToBytes (i + r) 2) n = first (ms r) n := by simp only [Xof.h, e r, first]
  simp only [expandMask, g, maskOf]
variable (b) in
/-- SampleInBall on its answer. -/
def ballOf (o : Long) : Option R := sampleInBall ml65 (only o) b []
theorem sampleInBall_of {X : Xof} {y : Bytes} {o : Long} (e : X.H y = stream o) : sampleInBall ml65 X b y = ballOf b o := by
  have g (n : ℕ) : X.h y n = (only o).h [] n := by simp only [Xof.h, e, only]
  simp only [ballOf, sampleInBall, g]

/-- What KeyGen makes of rho and the answers of ExpandS. -/
structure Core where
  (rho : Rho) (A : Vector (Vector Rq ml65.l) ml65.k) (s1 : Vector R ml65.l) (s2 : Vector R ml65.k)
namespace Core
variable (c : Core)
def t : Vector Rq ml65.k := add ((matrixVectorNTT c.A ((modq c.s1).map ntt)).map intt) (modq c.s2)
def t0 : Vector R ml65.k := c.t.map (·.map fun r => (power2Round r).2)
def pk : Bytes := pkEncode ml65 (List.ofFn c.rho) (c.t.map (·.map fun r => (power2Round r).1))
def secret (K tr : Bytes) : Secret ml65 := ⟨List.ofFn c.rho, K, tr, c.s1, c.s2, c.t0⟩
end Core
variable (G b) in
def coreOf (rho : Rho) (es : Fin 11 → Long) : Option Core :=
  (expandA ml65 (patch G []) b (List.ofFn rho)).bind fun A => (secretOf b es).map fun s => ⟨rho, A, s.1, s.2⟩

theorem Core.pk_length (c : Core) : c.pk.length = 1952 := by
  simp only [Core.pk, pkEncode, List.length_append, List.length_flatMap, simpleBitPack_length, bitlens.2.1]
  simp
theorem coreOf_spec {rho : Rho} {es : Fin 11 → Long} {c : Core} (h : coreOf G b rho es = some c) :
    expandA ml65 (patch G []) b (List.ofFn c.rho) = some c.A ∧ norm c.s1 ≤ ml65.eta ∧ norm c.s2 ≤ ml65.eta := by
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨s1, e1, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨s2, e2, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain rfl := Option.some.inj hs
  exact ⟨hA, (norm_le _ _).2 fun i => rejBoundedPoly_small ((every_eq_some _ _).1 e1 i),
    (norm_le _ _).2 fun i => rejBoundedPoly_small ((every_eq_some _ _).1 e2 i)⟩
theorem secret_trip {rho : Rho} {es : Fin 11 → Long} {c : Core} (h : coreOf G b rho es = some c)
    {K tr : Bytes} (hK : K.length = 32) (ht : tr.length = 64) : skDecode ml65 (skEncode ml65 (c.secret K tr)) = c.secret K tr := by
  obtain ⟨-, n1, n2⟩ := coreOf_spec h
  refine skDecode_skEncode (.inr (.inl rfl)) _ ⟨List.length_ofFn, hK, ht⟩ n1 n2 fun i j => ?_
  have := power2Round_spec c.t[i][j]
  simp only [Core.secret, Core.t0, Fin.getElem_fin, Vector.getElem_map] at this ⊢
  exact this.2.2.2

/-! ## The programs -/

variable (pub priv : Bytes → Prog Q A Long)
/-- The point at which KeyGen expands its seed. -/
def seedPoint (xi : Bytes) : Bytes := xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1
theorem keyGenP_plain (xi : Fin 32 → Fin 256) : keyGenP G b pub priv (List.ofFn xi) =
    priv (seedPoint (List.ofFn xi)) >>= fun o =>
      each 11 (fun r => priv (List.ofFn (bytesAt 32 64 o) ++ integerToBytes r 2)) >>= fun es =>
        (coreOf G b (bytesAt 0 32 o) es).elim (pure none) fun c => pub c.pk >>= fun t =>
          pure (some (c.pk, skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (first t 64)))) := by
  unfold keyGenP
  refine congrArg _ (funext fun o => ?_)
  rw [expandSPoints, range_map, part_first (by decide), readAll_ofFn]
  refine congrArg _ (funext fun es => ?_)
  generalize hy : List.ofFn xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1 = y0
  have l0 : y0.length = 34 := by rw [← hy]; simp [integerToBytes_one]
  generalize hL : (y0, o) :: List.ofFn (fun r : Fin (ml65.k + ml65.l) => (List.ofFn (bytesAt 32 64 o) ++ integerToBytes r 2, es r)) = L
  have key (X : Xof) (hG : X.G = G) (h0 : X.H y0 = stream o)
      (hS : ∀ r : Fin 11, X.H (List.ofFn (bytesAt 32 64 o) ++ integerToBytes r 2) = stream (es r)) :
      keyGenInternal ml65 X b (List.ofFn xi) = (coreOf G b (bytesAt 0 32 o) es).map fun c =>
        (c.pk, skEncode ml65 (c.secret (List.ofFn (bytesAt 96 32 o)) (X.h c.pk 64))) := by
    have x : X.h y0 128 = first o 128 := by simp only [Xof.h, h0, first]
    rw [keyGenInternal_eq, keyPart, hy, x, part_first (by decide), part_first (by decide), part_first (by decide),
      expandS_of hS, expandA_congr (X' := patch G []) hG, coreOf]
    cases expandA ml65 (patch G []) b (List.ofFn (bytesAt 0 32 o)) with
    | none => rfl
    | some A => cases secretOf b es <;> rfl
  have hS (r : Fin 11) : (patch G L).H (List.ofFn (bytesAt 32 64 o) ++ integerToBytes r 2) = stream (es r) := by
    rw [← hL, patch_ne fun e => by have := congrArg List.length e; simp [l0, length_two] at this, ← List.append_nil (List.ofFn _)]
    simpa only [Nat.zero_add] using patch_ofFn (by simpa only [Nat.zero_add] using near_injective _ 0 (by decide)) es [] r
  have h0 : (patch G L).H y0 = stream o := hL ▸ patch_self ..
  dsimp only
  rw [key _ rfl h0 hS]
  cases hc : coreOf G b (bytesAt 0 32 o) es with
  | none => rfl
  | some c =>
    refine congrArg (pub c.pk >>= ·) (funext fun t => ?_)
    have lp : c.pk.length = 1952 := c.pk_length
    rw [key _ rfl ((patch_ne (fun e => by have := congrArg List.length e; omega) ..).trans h0)
      fun r => (patch_ne (fun e => by have := congrArg List.length e; simp [lp, length_two] at this) ..).trans (hS r), hc]
    simp only [Option.map_some, Xof.h, patch_self, first]

variable (b) (cell : ℕ → Prog Q A Long) (M : Vector (Vector Rq ml65.l) ml65.k) (s1 : Vector Rq ml65.l) (s2 t0 : Vector Rq ml65.k)
  (mu : Bytes)
/-- One pass of the signer's loop, which reads the cells from kappa on for its nonce. -/
def attemptN (kappa : ℕ) : Prog Q A (Option (Option (Bytes × Vector Rq ml65.l × Vector R2 ml65.k))) := do
  let ms ← each ml65.l fun r => cell (kappa + r)
  let o ← pub (commit ml65 M mu (maskOf ms))
  let oc ← pub (first o 48)
  pure ((ballOf b oc).bind (respond ml65 M s1 s2 t0 (maskOf ms) (first o 48)))
/-- The signer's loop. -/
def attemptsN : (n kappa : ℕ) → Prog Q A (Option (Bytes × Vector Rq ml65.l × Vector R2 ml65.k))
  | 0, _ => pure none
  | n + 1, kappa => attemptN b pub cell M s1 s2 t0 mu kappa >>= fun
    | none => pure none
    | some (some a) => pure (some a)
    | some none => attemptsN n (kappa + ml65.l)
theorem w1Encode_length (w : Vector R ml65.k) : (w1Encode ml65 w).length = 768 := by
  have f : (q - 1) / (2 * ml65.gamma2) - 1 = 15 := by decide
  simp only [w1Encode, f, List.length_flatMap, simpleBitPack_length, bitlens.2.2.2.2.2.2.2.2.2.1]
  simp
variable {b M mu}
theorem commit_length (hm : mu.length = 64) (y : Vector R ml65.l) : (commit ml65 M mu y).length = 832 := by
  rw [commit, List.length_append, hm, w1Encode_length]
theorem attemptsP_plain (hm : mu.length = 64) {t : Bytes} (ht : t.length = 64) (n kappa : ℕ) (L : List (Bytes × Long)) :
    attemptsP G b pub priv M s1 s2 t0 mu t n kappa L =
      attemptsN b pub (fun i => priv (t ++ integerToBytes i 2)) M s1 s2 t0 mu n kappa := by
  induction n generalizing kappa L with
  | zero => rfl
  | succ n ih =>
    rw [attemptsP, attemptsN, attemptP, attemptN, maskPoints, range_map, bind_assoc, readAll_ofFn, bind_assoc]
    refine congrArg _ (funext fun ms => ?_)
    generalize hL : List.ofFn (fun r : Fin ml65.l => (t ++ integerToBytes (kappa + r) 2, ms r)) ++ L = L1
    have m1 (r : Fin ml65.l) : (patch G L1).H (t ++ integerToBytes (kappa + r) 2) = stream (ms r) :=
      hL ▸ patch_ofFn (near_injective t kappa (by decide)) ms L r
    dsimp only
    rw [expandMask_of m1, ← commit]
    simp only [bind_assoc, pure_bind]
    refine congrArg _ (funext fun o => congrArg _ (funext fun oc => ?_))
    have lx := commit_length (M := M) hm (maskOf ms)
    have lc := length_first o 48
    have m3 (r : Fin ml65.l) : (patch G ((first o 48, oc) :: (commit ml65 M mu (maskOf ms), o) :: L1)).H
        (t ++ integerToBytes (kappa + r) 2) = stream (ms r) := by
      rw [patch_ne fun e => by have := congrArg List.length e; simp [lc, ht, length_two] at this,
        patch_ne fun e => by have := congrArg List.length e; simp [lx, ht, length_two] at this, m1]
    have hx : (patch G ((first o 48, oc) :: (commit ml65 M mu (maskOf ms), o) :: L1)).h (commit ml65 M mu (maskOf ms)) 48 =
        first o 48 := by
      rw [Xof.h, patch_ne fun e => by have := congrArg List.length e; omega, patch_self, first]
    rw [show ml65.lambda / 4 = 48 from rfl, attempt_split, expandMask_of m3, show ml65.lambda / 4 = 48 from rfl, hx,
      sampleInBall_of (patch_self ..)]
    rcases (ballOf b oc).bind (respond ml65 M s1 s2 t0 (maskOf ms) (first o 48)) with _ | _ | a
    exacts [rfl, ih _ _, rfl]

end Fips204.Derived.Hops
