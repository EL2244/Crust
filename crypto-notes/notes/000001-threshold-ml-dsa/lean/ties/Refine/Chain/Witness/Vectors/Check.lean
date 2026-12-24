import Fips204.Witness.Check
import Fips204.Witness.Xofs
import Refine.Chain.Witness.Vectors.Inputs
/-! # Twins on natural numbers for the labelled hash, and for Sign in parts -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Twin Fips204.Keccak Fips204.Witness Fips204.Pack
open _root_.Consensus (ascii)

/-- left_encode, and the first blocks of cSHAKE256 under the label S, on bytes. -/
def leftBytes (x : ℕ) : Bytes :=
  let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
  (d.length :: d).map (.ofNat 256)
def labelHead (S : Bytes) : Bytes :=
  let z := leftBytes 136 ++ (leftBytes 0 ++ (leftBytes (8 * S.length) ++ S))
  z ++ List.replicate ((136 - z.length % 136) % 136) 0
theorem labelHead_eq (S : Bytes) : labelHead S = bytepad (encodeString [] ++ encodeString S) 136 := by
  rewrite [bytepad_form, encodeString_form, encodeString_form, show leftEncode = leftBytes from leftEncode_fun,
    List.append_nil]
  rfl
/-- Passes labelled label x to k. -/
noncomputable def labelledT (label : String) (x : Bytes) (k : Bytes → Bool) : Bool :=
  now (stream 136 4 (labelHead (ascii label) ++ x) 1) fun N => k (integerToBytes N 48)
theorem labelledT_eq {label : String} (h : ascii label ≠ []) (x : Bytes) (k : Bytes → Bool) :
    labelledT label x k = k (labelled label x) := by
  rw [labelledT, labelHead_eq, now_eq, ← map_cshake [] _ x (fun e => h e.2) 48 (by omega)]
  exact congrArg k (List.ext_getElem (by simp [labelled]) fun i _ _ => by
    simp only [labelled, cshake256, List.getElem_map, List.getElem_range, List.getElem_ofFn])
theorem labelled_of {label : String} (h : ascii label ≠ []) {x d : Bytes}
    (e : labelledT label x (fun y => decide (y = d)) = true) : labelled label x = d := by
  rw [labelledT_eq h] at e; exact of_decide_eq_true e
theorem shake_of {x d : Bytes} (e : Twin.hash x 32 (fun y => decide (y = d)) = true) : real.h x 32 = d := by
  rw [hash_eq] at e; exact of_decide_eq_true e

noncomputable def same (a b : Bytes) : Bool := Nat.beq (len a) (len b) && Nat.beq (num a) (num b)
theorem same_spec {a b : Bytes} (h : same a b = true) : a = b := by
  rw [same, Bool.and_eq_true, len_eq, len_eq, num_eq, num_eq, Nat.beq_eq, Nat.beq_eq] at h
  exact eq_of_number h.1 h.2

/-! ## Signing in parts

One run of the kernel holds some five attempts of the signer, so longer searches are cut into parts. -/

/-- The attempt of Sign at a value of the counter. -/
def tryAt (p : Params) (A : Vector (Vector Rq p.l) p.k) (sk mu rnd : Bytes) :=
  let s := skDecode p sk
  attempt p real bnd A ((modq s.s1).map ntt) ((modq s.s2).map ntt) ((modq s.t0).map ntt) mu (real.h (s.K ++ rnd ++ mu) 64)
def encode (p : Params) (x : Bytes × Vector Rq p.l × Vector R2 p.k) : Bytes := sigEncode p x.1 (centre x.2.1) x.2.2
/-- The twin f follows the attempts g. -/
def Follows (p : Params) (f : ℕ → (Option Bytes → Bool) → Bool)
    (g : ℕ → Option (Option (Bytes × Vector Rq p.l × Vector R2 p.k))) : Prop :=
  ∀ kappa k, f kappa k = true → ∃ x, g kappa = some x ∧ k (x.map (encode p)) = true

noncomputable def prepared (p : Params) (Z : ℕ) (A : ℕ → ℕ) (sk mu rnd : Bytes)
    (run : (ℕ → (Option Bytes → Bool) → Bool) → Bool) : Bool :=
  now (32 * bitlen (2 * p.eta)) fun m => now (bitlen (p.eta + p.eta)) fun c => now (num sk) fun S =>
  tab p.l (fun i => piece S (128 + m * i) m) fun a => tab p.l (fun i => nttN Z (off p.eta c (a i))) fun s1 =>
  tab p.k (fun i => piece S (128 + m * (p.l + i)) m) fun a => tab p.k (fun i => nttN Z (off p.eta c (a i))) fun s2 =>
  tab p.k (fun i => piece S (128 + m * (p.l + p.k) + 32 * d * i) (32 * d)) fun a =>
  tab p.k (fun i => nttN Z (off 4096 13 (a i))) fun t0 =>
  Twin.hash (part sk 32 32 ++ rnd ++ mu) 64 fun rho => run (attemptT p Z A s1 s2 t0 mu rho)
theorem prepared_spec {p : Params} (hp : Stock p) {A sk mu rnd run} (h : prepared p zetasN A sk mu rnd run = true) :
    ∃ f, run f = true ∧ Follows p f (tryAt p (M p.k p.l A) sk mu rnd) := by
  simp only [prepared, now_eq, tab_eq, num_eq, piece_eq] at h
  rw [hash_eq] at h
  have e0 := unpack_eq (n := p.k) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * (p.l + p.k) + 32 * d * i) (32 * d))
    (2 ^ (d - 1) - 1) (2 ^ (d - 1))
  rw [bitlens.2.2.2.2.2.2.1, show U p.k (2 ^ (d - 1)) = U p.k 4096 from rfl] at e0
  have e1 := unpack_eq (n := p.l) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * i) (32 * bitlen (2 * p.eta))) p.eta p.eta
  have e2 := unpack_eq (n := p.k) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * (p.l + i)) (32 * bitlen (2 * p.eta))) p.eta p.eta
  generalize cut p.k (fun r => number (part sk (_ + 32 * d * r) _)) = t0 at h e0
  generalize cut p.k (fun r => number _) = s2 at h e2
  generalize cut p.l (fun r => number _) = s1 at h e1
  refine ⟨_, h, fun kappa k e => ?_⟩
  have e := attempt_spec hp e
  rw [V_cut, V_cut, V_cut, V_ntt, V_ntt, V_ntt, V_off, V_off, V_off] at e
  simp only [tryAt, skDecode, e0, e1, e2]
  exact e

/-- The n attempts from kappa on are all refused. -/
noncomputable def skip (l : ℕ) (f : ℕ → (Option Bytes → Bool) → Bool) (n : ℕ) : ℕ → Bool :=
  n.rec (fun _ => true) fun _ r kappa => f kappa fun o => o.rec (now (kappa + l) r) fun _ => false
theorem skip_spec {p : Params} {f g} (hf : Follows p f g) (n m kappa : ℕ) (h : skip p.l f n kappa = true) :
    attempts p g (m + n) kappa = attempts p g m (kappa + p.l * n) := by
  induction n generalizing kappa with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, a, b⟩ := hf _ _ h
    rw [← Nat.add_assoc, attempts, a]
    cases x with
    | none => exact (ih _ ((now_eq _ _).symm.trans b)).trans (by rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc])
    | some x => cases b

/-- The message as Sign formats it under the empty context string. -/
def framed (M : Bytes) : Bytes := integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ M
noncomputable def under (seed pk M : Bytes) (run : (ℕ → (Option Bytes → Bool) → Bool) → Bool) : Bool :=
  now zetasN fun Z => keyT ml65 Z seed fun A pk' sk => same pk' pk &&
    Twin.hash (part sk 64 64 ++ framed M) 64 fun mu => prepared ml65 Z A sk mu (.replicate 32 0) run
/-- The attempts from number a on: the first n are refused, or one of the first n gives sig. -/
noncomputable def skips (seed pk M : Bytes) (a n : ℕ) : Bool := under seed pk M fun f => skip 5 f n (5 * a)
noncomputable def ends (seed pk M : Bytes) (a n : ℕ) (sig : Bytes) : Bool :=
  under seed pk M fun f => loop 5 f (same · sig) n (5 * a)

variable {seed pk M sig : Bytes} {a n m : ℕ}
theorem under_spec {run} (h : under seed pk M run = true) : ∃ sk A f, keyGenInternal ml65 real bnd seed = some (pk, sk) ∧
    expandA ml65 real bnd (part sk 0 32) = some A ∧ run f = true ∧
    Follows ml65 f (tryAt ml65 A sk (real.h (part sk 64 64 ++ framed M) 64) (.replicate 32 0)) := by
  have hp : Stock ml65 := .inr (.inl rfl)
  rw [under, now_eq] at h
  obtain ⟨A, pk', sk, e, hA, h⟩ := key_spec hp h
  rw [Bool.and_eq_true, hash_eq] at h
  obtain rfl := same_spec h.1
  obtain ⟨f, hf⟩ := prepared_spec hp h.2
  exact ⟨sk, _, f, e, hA, hf⟩
/-- The seed gives the public key pk, and one of the n attempts on M from number a on gives sig. -/
def Rest (seed pk M : Bytes) (a n : ℕ) (sig : Bytes) : Prop :=
  ∃ sk A x, keyGenInternal ml65 real bnd seed = some (pk, sk) ∧ expandA ml65 real bnd (part sk 0 32) = some A ∧
    attempts ml65 (tryAt ml65 A sk (real.h (part sk 64 64 ++ framed M) 64) (.replicate 32 0)) n (5 * a) = some x ∧
    encode ml65 x = sig
theorem Rest.last (h : ends seed pk M a n sig = true) : Rest seed pk M a n sig := by
  obtain ⟨sk, A, f, e, hA, h, hf⟩ := under_spec h
  obtain ⟨x, hx, hs⟩ := loop_spec (p := ml65) hf n _ h
  exact ⟨sk, A, x, e, hA, hx, same_spec hs⟩
theorem Rest.after (h : skips seed pk M a n = true) (r : Rest seed pk M (a + n) m sig) : Rest seed pk M a (m + n) sig := by
  obtain ⟨sk, A, f, e, hA, h, hf⟩ := under_spec h
  obtain ⟨sk', A', x, e', hA', hx, hs⟩ := r
  obtain rfl : sk = sk' := (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).2
  obtain rfl : A = A' := Option.some.inj (hA.symm.trans hA')
  exact ⟨sk, A, x, e, hA, (skip_spec hf n m _ h).trans (Nat.mul_add 5 a n ▸ hx), hs⟩

/-- KeyGen gives the public key pk on the seed, and deterministic Sign with the empty context gives each listed
signature on its message. -/
def Gives (seed pk : Bytes) (signs : List (Bytes × Bytes)) : Prop :=
  ∃ sk, keyGen ml65 real .least seed = some (pk, sk) ∧
    ∀ x ∈ signs, sign ml65 real .least sk x.1 [] (.replicate 32 0) = some (some x.2)
theorem Gives.nil {run} (h : under seed pk M run = true) : Gives seed pk [] := by
  obtain ⟨sk, -, -, e, -⟩ := under_spec h
  exact ⟨sk, keyGenInternal_keeps _ _ _ le_least _ e, nofun⟩
theorem Gives.cons {signs} (r : Rest seed pk M 0 n sig) (h : Gives seed pk signs) (hn : n ≤ 814 := by decide) :
    Gives seed pk ((M, sig) :: signs) := by
  obtain ⟨sk, A, x, e, hA, hx, rfl⟩ := r
  obtain ⟨sk', e', h⟩ := h
  obtain rfl : sk = sk' := (Prod.mk.inj (Option.some.inj ((keyGenInternal_keeps _ _ _ le_least _ e).symm.trans e'))).2
  refine ⟨sk, e', List.forall_mem_cons.2 ⟨?_, h⟩⟩
  let b : Bound := { bnd with tries := n }
  have hb : expandA ml65 real b (part sk 0 32) = some A := hA
  have ea : attempt ml65 real b = attempt ml65 real bnd := rfl
  have es : signInternal ml65 real b sk (framed M) (.replicate 32 0) = some (encode ml65 x) := by
    simp only [tryAt, skDecode] at hx
    simp only [signInternal, signMu, skDecode, hb, ea, show b.tries = n from rfl, hx, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, encode]
  rw [sign, if_neg (by simp)]
  exact congrArg (some <$> ·)
    (signInternal_keeps _ _ _ b _ ⟨le_least.1, le_least.2.1, le_least.2.2.1, hn⟩ _ es)

end Refine.Chain.Witness.Vectors
