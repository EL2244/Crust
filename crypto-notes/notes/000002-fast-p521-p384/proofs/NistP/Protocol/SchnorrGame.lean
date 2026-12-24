import NistP.Protocol.Forking
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# From a forger of Schnorr signatures to discrete logarithms

Schnorr's signature is in J. Cryptology 1991 ("Efficient signature generation by smart cards"). This is
the standard reduction in the random-oracle model (Pointcheval and Stern, J. Cryptology 2000;
Bellare and Neven, CCS 2006), for many users with key prefixing (Bernstein, ePrint 2015/996; Kiltz,
Masny and Pan, ePrint 2016/191, treat many users without prefixing), for strong unforgeability under
chosen messages. It is a reduction only: the discrete logarithm problem itself is assumed hard and
not analysed.

The group is written as a vector space `V` over the finite field `K` of scalars with base point `G`.
A forger is classical: a tree of questions, each asked of one input. The oracle is sampled lazily from a tape that has one uniform
cell `(h, u)` for each step: `h` is the answer to a new hash question, `u` the signer's random scalar.
Secret keys and nonces are uniform scalars here, zero included, and no user is corrupted. A signature
counts as given out by the value of its key, which is the convention of Bernstein's paper; judged by
the user's index, a replay between two users with equal keys would count as a forgery.

The reduction is not tight: it loses a factor `q`, the number of steps, and a square root. For algebraic
reductions a loss of `q` is expected (Seurin, ePrint 2012/029). No factor for the number of users is
lost. VCVio (ePrint 2026/899) has an earlier proof in Lean of the security of Schnorr signatures.

Running time is not modelled. The theorem holds for all forgers, and bounds their success only
together with an assumption on algorithms of the cost of `reduce`: two runs of the forger, and in
each one scalar multiplication for a key, two for a simulated signature or a check, and a look-up
in the list of hash values for a step.
-/
namespace NistP.SchnorrGame
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

/-! ## The identification protocol -/
section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {G : V}

/-- STATUS: Special soundness: two accepted transcripts with one commitment and different challenges
give the discrete logarithm of the key. -/
theorem special_soundness {A R : V} {c c' s s' : K} (h : s • G = R + c • A)
    (h' : s' • G = R + c' • A) (hc : c ≠ c') : A = ((s - s') / (c - c')) • G := by
  have e : (c - c') • A = (s - s') • G := by rw [sub_smul, sub_smul, h, h']; abel
  rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ (sub_ne_zero.2 hc)]

/-- STATUS: Perfect honest-verifier zero knowledge: for each challenge, the real transcript with a
uniform nonce and the transcript simulated from a uniform response, without the secret, have the
same distribution. -/
theorem hvzk [Fintype K] (a c : K) (test : V → K → Prop) :
    pr (fun r : K => test (r • G) (r + c * a)) = pr fun s : K => test (s • G - c • a • G) s := by
  rw [← pr_equiv (Equiv.addRight (c * a)) fun s : K => test (s • G - c • a • G) s]
  congr 1; funext r
  rw [Equiv.coe_addRight, add_smul, mul_smul, add_sub_cancel_right]

/-- The same jointly with the event that the nonce is not zero, which for the simulator is the event
that the commitment is not the point at infinity. -/
theorem hvzk_nonzero [Fintype K] (hG : G ≠ 0) (a c : K) (test : V → K → Prop) :
    pr (fun r : K => r ≠ 0 ∧ test (r • G) (r + c * a)) =
      pr fun s : K => s • G - c • a • G ≠ 0 ∧ test (s • G - c • a • G) s := by
  rw [← hvzk a c fun R s => R ≠ 0 ∧ test R s]
  simp [hG]

/-- STATUS: A response for the key `A` turns into one for the related key `A + t G` under the same
challenge.

Remark: this is one reason why the key is among the hashed data; the two keys then have challenges from
different strings. -/
theorem related_key {A R : V} {c s : K} (t : K) :
    s • G = R + c • A ↔ (s + c * t) • G = R + c • (A + t • G) := by
  rw [add_smul, smul_add, mul_smul, ← add_assoc, add_left_inj]

end

/-! ## The game -/

/-- A forger: it asks for hash values, asks users for signatures, and names a forgery. -/
inductive Prog (U M Q H K V : Type) where
  | hash (x : Q) (next : H → Prog U M Q H K V)
  | sign (j : U) (m : M) (next : V → K → Prog U M Q H K V)
  | forge (j : U) (m : M) (R : V) (s : K)

/-- A value of the oracle, with the step at which it was fixed. -/
structure Entry (Q H : Type) where
  x : Q
  h : H
  time : ℕ

inductive Status (U M Q H K V : Type) where
  | running (p : Prog U M Q H K V)
  | lost
  | won (j : U) (m : M) (R : V) (s : K) (e : Entry Q H)

structure Config (U M Q H K V : Type) where
  status : Status U M Q H K V
  /-- The values of the oracle fixed so far. -/
  log : List (Entry Q H)
  /-- Key, message and signature of each answer of a signer. -/
  signed : List (V × M × V × K)
  time : ℕ

/-- The fixed data of the scheme: base point, hashed string of a key, a commitment and a message,
and the challenge of a hash value. -/
structure Scheme (M Q H K V : Type) where
  G : V
  enc : V → V → M → Q
  φ : H → K

variable {U M Q H K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq M] [DecidableEq Q] [DecidableEq K] [DecidableEq V]

def lookup (c : Config U M Q H K V) (x : Q) : Option (Entry Q H) := c.log.find? fun e => e.x = x

/-- The oracle's value at `x`: the one fixed before, else `h`. Also the new log. -/
def ask (c : Config U M Q H K V) (x : Q) (h : H) : Entry Q H × List (Entry Q H) :=
  match lookup c x with
  | some e => (e, c.log)
  | none => (⟨x, h, c.time⟩, ⟨x, h, c.time⟩ :: c.log)

/-- A signer gives the commitment, the response and the new log, or gives up. -/
abbrev Signer (U M Q H K V : Type) :=
  Config U M Q H K V → U → M → H × K → Option (V × K × List (Entry Q H))

variable (S : Scheme M Q H K V)

/-- The real signer, with the secret keys `a`; `t.2` is the nonce. -/
def realSigner (a : U → K) : Signer U M Q H K V := fun c j m t =>
  let R := t.2 • S.G
  let r := ask c (S.enc (a j • S.G) R m) t.1
  some (R, t.2 + S.φ r.1.h * a j, r.2)

/-- The simulated signer, which has the public keys only; `t.2` is the response. It fixes the oracle's
value, and gives up if that was fixed before. -/
def simSigner (A : U → V) : Signer U M Q H K V := fun c j m t =>
  let R := t.2 • S.G - S.φ t.1 • A j
  match lookup c (S.enc (A j) R m) with
  | some _ => none
  | none => some (R, t.2, ⟨S.enc (A j) R m, t.1, c.time⟩ :: c.log)

/-- One step, with public keys `A`, at most `qs` signatures, and the cell `t` of the tape. -/
def step (A : U → V) (qs : ℕ) (signer : Signer U M Q H K V) (c : Config U M Q H K V) (t : H × K) :
    Config U M Q H K V :=
  match c.status with
  | .running (.hash x next) =>
    let r := ask c x t.1
    ⟨.running (next r.1.h), r.2, c.signed, c.time + 1⟩
  | .running (.sign j m next) =>
    match (if c.signed.length < qs then signer c j m t else none) with
    | some (R, s, log) => ⟨.running (next R s), log, (A j, m, R, s) :: c.signed, c.time + 1⟩
    | none => ⟨.lost, c.log, c.signed, c.time + 1⟩
  | .running (.forge j m R s) =>
    let r := ask c (S.enc (A j) R m) t.1
    ⟨if (A j, m, R, s) ∉ c.signed ∧ s • S.G = R + S.φ r.1.h • A j then .won j m R s r.1 else .lost,
      r.2, c.signed, c.time + 1⟩
  | st => ⟨st, c.log, c.signed, c.time + 1⟩

def start (p : Prog U M Q H K V) : Config U M Q H K V := ⟨.running p, [], [], 0⟩

def run (A : U → V) (qs : ℕ) (signer : Signer U M Q H K V) (c : Config U M Q H K V)
    (tape : List (H × K)) : Config U M Q H K V :=
  tape.foldl (step S A qs signer) c

def Won (c : Config U M Q H K V) : Prop := ∃ j m R s e, c.status = .won j m R s e

/-- The forger `p` wins against the real signers within `q` steps, the forgery being one of them. -/
def Forges (a : U → K) (qs : ℕ) (p : Prog U M Q H K V) {q : ℕ} (tape : Fin q → H × K) : Prop :=
  Won (run S (fun j => a j • S.G) qs (realSigner S a) (start p) (List.ofFn tape))

/-- The reduction. Given the point `X`, it gives the forger the keys `X + t j G`, runs it on `tape`,
runs it again with `tape'` from the step on that fixed the forgery's challenge, and solves for the
logarithm of `X`. -/
def reduce (X : V) (t : U → K) (qs : ℕ) (forger : (U → V) → Prog U M Q H K V) {q : ℕ}
    (tape tape' : Fin q → H × K) : Option K :=
  let A := fun j => X + t j • S.G
  let play := fun tape : Fin q → H × K =>
    (run S A qs (simSigner S A) (start (forger A)) (List.ofFn tape)).status
  match play tape with
  | .won j _ _ s e =>
    match play fun i => if i.val < e.time then tape i else tape' i with
    | .won _ _ _ s' e' => some ((s - s') / (S.φ e.h - S.φ e'.h) - t j)
    | _ => none
  | _ => none

/-- The hashed string determines the key, the commitment and the message: key prefixing. -/
def Scheme.Prefixed : Prop :=
  ∀ A R m A' R' m', S.enc A R m = S.enc A' R' m' → A = A' ∧ R = R' ∧ m = m'

/-! ## Real and simulated signers -/

variable {S}

theorem lookup_some {c : Config U M Q H K V} {x : Q} {e : Entry Q H} (h : lookup c x = some e) :
    e ∈ c.log ∧ e.x = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem length_ask (c : Config U M Q H K V) (x : Q) (h : H) :
    (ask c x h).2.length ≤ c.log.length + 1 := by
  unfold ask; split <;> simp

variable [Fintype K] [Fintype H] [Nonempty H]

/-- The probability of a win within `f` more steps. -/
noncomputable def value (S : Scheme M Q H K V) (A : U → V) (qs : ℕ) (signer : Signer U M Q H K V)
    (f : ℕ) (c : Config U M Q H K V) : ℝ :=
  pr fun tape : Fin f → H × K => Won (run S A qs signer c (List.ofFn tape))

theorem value_succ (A : U → V) (qs : ℕ) (signer : Signer U M Q H K V) (f : ℕ)
    (c : Config U M Q H K V) :
    value S A qs signer (f + 1) c = 𝔼 t, value S A qs signer f (step S A qs signer c t) := by
  rw [value, pr, expect_tape_succ]
  simp [value, pr, run, List.ofFn_succ]

/-- A uniform commitment meets one of the strings hashed so far with small probability. -/
theorem pr_collision (hG : S.G ≠ 0) (hS : S.Prefixed) (c : Config U M Q H K V) (A : V) (m : M) :
    pr (fun t : H × K => lookup c (S.enc A (t.2 • S.G) m) ≠ none) ≤
      c.log.length / Fintype.card K := by
  rw [pr_prod]
  refine expect_le univ_nonempty fun h _ => ?_
  rw [pr_eq_card]
  gcongr
  refine le_trans (card_le_card_of_injOn (t := (c.log.map (·.x)).toFinset)
    (fun r => S.enc A (r • S.G) m) ?_ ?_) ((List.toFinset_card_le _).trans (by simp))
  · intro r hr
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 (mem_coe.1 hr)).2
    obtain ⟨h1, h2⟩ := lookup_some he
    simpa using ⟨e, h1, h2⟩
  · intro r _ r' _ e
    exact smul_left_injective K hG (hS _ _ _ _ _ _ e).2.1

theorem value_real_le (hG : S.G ≠ 0) (hS : S.Prefixed) (a : U → K) (qs f : ℕ)
    (c : Config U M Q H K V) :
    value S (fun j => a j • S.G) qs (realSigner S a) f c ≤
      value S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) f c +
        (qs - c.signed.length : ℕ) * (c.log.length + f : ℝ) / Fintype.card K := by
  induction f generalizing c with
  | zero =>
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
    simp [value, run]
  | succ f ih =>
    rw [value_succ, value_succ]
    -- steps in which no signer acts
    have same : (∀ t, step S (fun j => a j • S.G) qs (realSigner S a) c t =
          step S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) c t) →
        (∀ t, (step S (fun j => a j • S.G) qs (realSigner S a) c t).signed = c.signed ∧
          (step S (fun j => a j • S.G) qs (realSigner S a) c t).log.length ≤ c.log.length + 1) →
        𝔼 t, value S (fun j => a j • S.G) qs (realSigner S a) f
          (step S (fun j => a j • S.G) qs (realSigner S a) c t) ≤
        𝔼 t, value S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) f
          (step S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) c t) +
        (qs - c.signed.length : ℕ) * (c.log.length + (f + 1 : ℕ) : ℝ) / Fintype.card K := by
      intro h1 h2
      rw [← Fintype.expect_const (ι := H × K) (_ / _ : ℝ), ← expect_add_distrib]
      refine expect_le_expect fun t _ => (ih _).trans ?_
      rw [← h1, (h2 t).1]
      have : ((step S (fun j => a j • S.G) qs (realSigner S a) c t).log.length : ℝ) ≤
        c.log.length + 1 := by exact_mod_cast (h2 t).2
      refine add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _
    rcases hc : c.status with (⟨x, next⟩ | ⟨j, m, next⟩ | ⟨j, m, R, s⟩) | _ | _
    · exact same (fun t => by simp only [step, hc]) fun t => by simp [step, hc, length_ask]
    · by_cases hq : c.signed.length < qs
      swap
      · exact same (fun t => by simp [step, hc, hq]) fun t => by simp [step, hc, hq]
      let σ : H × K ≃ H × K := Equiv.prodShear (Equiv.refl H) fun h => Equiv.addRight (S.φ h * a j)
      rw [← Fintype.expect_equiv σ (fun t => value S (fun j => a j • S.G) qs
        (simSigner S fun j => a j • S.G) f
        (step S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) c (σ t)))
        (fun t => value S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) f
          (step S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) c t)) fun _ => rfl]
      have hb := pr_collision hG hS c (a j • S.G) m
      set B : ℝ := (qs - (c.signed.length + 1) : ℕ) * (c.log.length + 1 + f : ℝ) / Fintype.card K
        with hB
      have hB' : B + c.log.length / Fintype.card K ≤
          (qs - c.signed.length : ℕ) * (c.log.length + (f + 1 : ℕ) : ℝ) / Fintype.card K := by
        rw [hB, ← add_div, show qs - c.signed.length = (qs - (c.signed.length + 1)) + 1 by omega]
        gcongr
        push_cast
        have : (0 : ℝ) ≤ f := Nat.cast_nonneg f
        nlinarith
      refine le_trans ?_ (add_le_add_right (le_trans (add_le_add_right hb B) hB') _)
      rw [pr, ← Fintype.expect_const (ι := H × K) B, ← expect_add_distrib, ← expect_add_distrib]
      refine expect_le_expect fun t _ => ?_
      have hB0 : 0 ≤ B := by positivity
      by_cases hl : lookup c (S.enc (a j • S.G) (t.2 • S.G) m) = none
      · have e : step S (fun j => a j • S.G) qs (realSigner S a) c t =
            ⟨.running (next (t.2 • S.G) (t.2 + S.φ t.1 * a j)),
              ⟨S.enc (a j • S.G) (t.2 • S.G) m, t.1, c.time⟩ :: c.log,
              (a j • S.G, m, t.2 • S.G, t.2 + S.φ t.1 * a j) :: c.signed, c.time + 1⟩ := by
          simp [step, hc, hq, realSigner, ask, hl]
        have e' : step S (fun j => a j • S.G) qs (simSigner S fun j => a j • S.G) c (σ t) =
            step S (fun j => a j • S.G) qs (realSigner S a) c t := by
          rw [e]
          simp [step, hc, hq, simSigner, σ, add_smul, mul_smul, hl]
        rw [e', ind_of_not (not_not.2 hl), add_zero]
        refine (ih _).trans (le_of_eq ?_)
        rw [e]; simp [hB]
      · rw [ind_of hl]
        refine (pr_le_one _).trans ?_
        exact le_add_of_nonneg_of_le (pr_nonneg _) (by linarith)
    · exact same (fun t => by simp only [step, hc]) fun t => by simp [step, hc, length_ask]
    · exact same (fun t => by simp only [step, hc]) fun t => by simp [step, hc]
    · exact same (fun t => by simp only [step, hc]) fun t => by simp [step, hc]

/-! ## Where a forgery's challenge comes from -/

/-- The string that the forger itself is about to have hashed. -/
def pending (S : Scheme M Q H K V) (A : U → V) (c : Config U M Q H K V) : Option Q :=
  match c.status with
  | .running (.hash x _) => some x
  | .running (.forge j m R _) => some (S.enc (A j) R m)
  | _ => none

/-- The entry was fixed by a question of the forger, from the cell of the tape at its step. -/
def Asked (S : Scheme M Q H K V) (A : U → V) (qs : ℕ) (p : Prog U M Q H K V) (l : List (H × K))
    (e : Entry Q H) : Prop :=
  pending S A (run S A qs (simSigner S A) (start p) (l.take e.time)) = some e.x ∧
    (l[e.time]?).map Prod.fst = some e.h

theorem Asked.concat {A : U → V} {qs : ℕ} {p : Prog U M Q H K V} {l : List (H × K)}
    {e : Entry Q H} (h : Asked S A qs p l e) (t : H × K) : Asked S A qs p (l ++ [t]) e := by
  have hl : e.time < l.length := by
    by_contra hn
    have := h.2
    rw [List.getElem?_eq_none (by omega)] at this
    cases this
  rw [Asked, List.take_append_of_le_length hl.le, List.getElem?_append_left hl]
  exact h

theorem invariant (hG : S.G ≠ 0) (hS : S.Prefixed) (A : U → V) (qs : ℕ) (p : Prog U M Q H K V)
    (l : List (H × K)) :
    let c := run S A qs (simSigner S A) (start p) l
    c.time = l.length ∧
    (∀ e ∈ c.log, Asked S A qs p l e ∨ ∃ y ∈ c.signed, e.x = S.enc y.1 y.2.2.1 y.2.1 ∧
      y.2.2.2 • S.G = y.2.2.1 + S.φ e.h • y.1) ∧
    ∀ j m R s e, c.status = .won j m R s e →
      Asked S A qs p l e ∧ e.x = S.enc (A j) R m ∧ s • S.G = R + S.φ e.h • A j := by
  induction l using List.reverseRecOn with
  | nil => simp [run, start]
  | append_singleton l t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hr : run S A qs (simSigner S A) (start p) (l ++ [t]) =
        step S A qs (simSigner S A) (run S A qs (simSigner S A) (start p) l) t := by
      simp [run]
    rw [hr]
    set c := run S A qs (simSigner S A) (start p) l with hc
    have old : ∀ e ∈ c.log, Asked S A qs p (l ++ [t]) e ∨ ∃ y ∈ c.signed,
        e.x = S.enc y.1 y.2.2.1 y.2.1 ∧ y.2.2.2 • S.G = y.2.2.1 + S.φ e.h • y.1 :=
      fun e he => (h2 e he).imp_left fun h => h.concat t
    have hask : ∀ x, pending S A c = some x → (ask c x t.1).1.x = x ∧
        (ask c x t.1).1 ∈ (ask c x t.1).2 ∧
        ∀ e ∈ (ask c x t.1).2, Asked S A qs p (l ++ [t]) e ∨ ∃ y ∈ c.signed,
          e.x = S.enc y.1 y.2.2.1 y.2.1 ∧ y.2.2.2 • S.G = y.2.2.1 + S.φ e.h • y.1 := by
      intro x hx
      unfold ask
      split
      · rename_i e he
        exact ⟨(lookup_some he).2, (lookup_some he).1, old⟩
      · refine ⟨rfl, List.mem_cons_self, List.forall_mem_cons.2 ⟨.inl ?_, old⟩⟩
        simp [Asked, h1, ← hc, hx]
    rcases hs : c.status with (⟨x, next⟩ | ⟨j, m, next⟩ | ⟨j, m, R, s⟩) | _ | ⟨j, m, R, s, e⟩
    · simp only [step, hs]
      exact ⟨by simp [h1], (hask x (by simp [pending, hs])).2.2, nofun⟩
    · simp only [step, hs]
      split
      · rename_i R s log he
        refine ⟨by simp [h1], ?_, nofun⟩
        split at he
        · simp only [simSigner] at he
          split at he
          · cases he
          · cases he
            refine List.forall_mem_cons.2 ⟨.inr ⟨_, List.mem_cons_self, rfl, by simp⟩, ?_⟩
            exact fun e he => (old e he).imp_right fun ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩
        · cases he
      · exact ⟨by simp [h1], old, nofun⟩
    · simp only [step, hs]
      obtain ⟨k1, k2, k3⟩ := hask (S.enc (A j) R m) (by simp [pending, hs])
      refine ⟨by simp [h1], k3, ?_⟩
      intro j' m' R' s' e he
      split at he
      · rename_i hw
        cases he
        refine ⟨(k3 _ k2).resolve_right ?_, k1, hw.2⟩
        rintro ⟨⟨A', m', R', s'⟩, hy, e1, e2⟩
        obtain ⟨rfl, rfl, rfl⟩ := hS _ _ _ _ _ _ (k1.symm.trans e1)
        obtain rfl : s = s' := smul_left_injective K hG (hw.2.trans e2.symm)
        exact hw.1 hy
      · cases he
    · simp only [step, hs]
      exact ⟨by simp [h1], old, nofun⟩
    · simp only [step, hs]
      refine ⟨by simp [h1], old, ?_⟩
      intro j' m' R' s' e' he
      have := h3 _ _ _ _ _ (hs.trans he)
      exact ⟨this.1.concat t, this.2⟩

/-! ## The reduction -/

/-- The step that fixed the challenge of the forgery. -/
def place (S : Scheme M Q H K V) (A : U → V) (qs : ℕ) (p : Prog U M Q H K V) {q : ℕ}
    (tape : Fin q → H × K) : Option (Fin q) :=
  match (run S A qs (simSigner S A) (start p) (List.ofFn tape)).status with
  | .won _ _ _ _ e => if h : e.time < q then some ⟨e.time, h⟩ else none
  | _ => none

theorem place_ne_none (hG : S.G ≠ 0) (hS : S.Prefixed) {A : U → V} {qs : ℕ} {p : Prog U M Q H K V}
    {q : ℕ} {tape : Fin q → H × K}
    (h : Won (run S A qs (simSigner S A) (start p) (List.ofFn tape))) :
    place S A qs p tape ≠ none := by
  obtain ⟨j, m, R, s, e, h⟩ := h
  have := ((invariant hG hS A qs p _).2.2 _ _ _ _ _ h).1.2
  have hl : e.time < q := by
    by_contra hn
    rw [List.getElem?_eq_none (by simpa using hn)] at this
    cases this
  simp [place, h, hl]

theorem place_eq_some {A : U → V} {qs : ℕ} {p : Prog U M Q H K V} {q : ℕ} {tape : Fin q → H × K}
    {i : Fin q} (h : place S A qs p tape = some i) : ∃ j m R s e,
      (run S A qs (simSigner S A) (start p) (List.ofFn tape)).status = .won j m R s e ∧
        e.time = i := by
  unfold place at h
  split at h
  · rename_i j m R s e he
    split at h
    · cases h; exact ⟨j, m, R, s, e, he, rfl⟩
    · cases h
  · cases h

/-- If the two runs fork, the reduction finds the logarithm. -/
theorem reduce_of_fork (hG : S.G ≠ 0) (hS : S.Prefixed) (x : K) (t : U → K) (qs : ℕ)
    (forger : (U → V) → Prog U M Q H K V) {q : ℕ} {tape tape' : Fin q → H × K} {i : Fin q}
    (h : place S (fun j => x • S.G + t j • S.G) qs (forger fun j => x • S.G + t j • S.G) tape = some i)
    (h' : place S (fun j => x • S.G + t j • S.G) qs (forger fun j => x • S.G + t j • S.G)
      (splice i tape tape') = some i)
    (hc : S.φ (tape i).1 ≠ S.φ (tape' i).1) :
    reduce S (x • S.G) t qs forger tape tape' = some x := by
  obtain ⟨j, m, R, s, e, h, hi⟩ := place_eq_some h
  obtain ⟨j', m', R', s', e', h', hi'⟩ := place_eq_some h'
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := (invariant hG hS _ qs _ _).2.2 _ _ _ _ _ h
  obtain ⟨⟨k1', k2'⟩, k3', k4'⟩ := (invariant hG hS _ qs _ _).2.2 _ _ _ _ _ h'
  have htake : (List.ofFn (splice i tape tape')).take i = (List.ofFn tape).take i := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    have : n < i := by simp at h1; omega
    simp [splice, Fin.lt_def, this]
  rw [hi] at k1 k2
  rw [hi'] at k1' k2'
  rw [htake, k1, Option.some.injEq, k3, k3'] at k1'
  obtain ⟨eA, rfl, -⟩ := hS _ _ _ _ _ _ k1'
  have c1 : (tape i).1 = e.h := by simpa using k2
  have c2 : (tape' i).1 = e'.h := by simpa using k2'
  rw [c1, c2] at hc
  rw [← eA] at k4'
  have := special_soundness k4 k4' hc
  rw [← add_smul] at this
  have hx := smul_left_injective K hG this
  have hsp : (fun n : Fin q => if n.val < e.time then tape n else tape' n) = splice i tape tape' := by
    funext n; rw [hi]; rfl
  simp only [reduce, h, hsp, h', ← hx, add_sub_cancel_right]

variable [Fintype U] [DecidableEq U] {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- STATUS: Security reduction for key-prefixed Schnorr signatures with uniform keys and fresh uniform
nonces, in the random-oracle model, for any finite number of uncorrupted users. If a classical forger
outputs with probability `ε`, within `q` steps (hash questions, at most `qs` signatures, and the forgery), a
valid key, message and signature that no signer gave out, and no challenge has probability above `δ`,
then the explicit reduction, which runs the forger twice, computes the discrete logarithm of a uniform
point with a probability `η` such that `ε ≤ qs q / n + q δ + sqrt (q η)`, for `n` the number of
scalars. Running time is not modelled. -/
theorem reduction (hG : S.G ≠ 0) (hS : S.Prefixed) {δ : ℝ} (hδ : ∀ k, pr (fun h => S.φ h = k) ≤ δ)
    (forger : Ω → (U → V) → Prog U M Q H K V) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : ((U → K) × Ω) × (Fin q → H × K) =>
        Forges S x.1.1 qs (forger x.1.2 fun j => x.1.1 j • S.G) x.2) ≤
      qs * q / Fintype.card K + q * δ +
        √(q * pr fun x : (K × (U → K) × Ω) × (Fin q → H × K) × (Fin q → H × K) =>
          reduce S (x.1.1 • S.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 = some x.1.1) := by
  have hδ0 : 0 ≤ δ := (pr_nonneg _).trans (hδ 0)
  have hδ' : ∀ k, pr (fun t : H × K => S.φ t.1 = k) ≤ δ := fun k => by
    refine le_trans (le_of_eq ?_) (hδ k)
    simp [pr, expect_prod]
  let idx : K × (U → K) × Ω → (Fin q → H × K) → Option (Fin q) := fun w tape =>
    place S (fun j => w.1 • S.G + w.2.1 j • S.G) qs
      (forger w.2.2 fun j => w.1 • S.G + w.2.1 j • S.G) tape
  have h1 := le_of_forking hq hδ0 ((forking idx (fun t => S.φ t.1) hδ').trans
    (pr_mono (q := fun x : (K × (U → K) × Ω) × (Fin q → H × K) × (Fin q → H × K) =>
      reduce S (x.1.1 • S.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 = some x.1.1)
      fun x ⟨i, h, h', hc⟩ => reduce_of_fork hG hS _ _ qs _ h h' hc))
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right h1 _)
  -- the keys `X + t j G` are uniform and independent
  let g : (U → K) × Ω → ℝ := fun w => pr fun tape : Fin q → H × K =>
    place S (fun j => w.1 j • S.G) qs (forger w.2 fun j => w.1 j • S.G) tape ≠ none
  have h2 : pr (fun x : (K × (U → K) × Ω) × (Fin q → H × K) => idx x.1 x.2 ≠ none) = 𝔼 w, g w := by
    rw [pr_prod, expect_prod, ← Fintype.expect_const (ι := K) (𝔼 w, g w)]
    refine expect_congr rfl fun x _ => ?_
    refine Fintype.expect_equiv ((Equiv.addLeft fun _ => x).prodCongr (Equiv.refl Ω)) _ _ fun w => ?_
    simp [g, idx, add_smul]
  rw [h2, pr_prod, ← Fintype.expect_const (ι := (U → K) × Ω) (_ / _ : ℝ), ← expect_add_distrib]
  refine expect_le_expect fun w _ => ?_
  have h3 := value_real_le hG hS w.1 qs q (start (forger w.2 fun j => w.1 j • S.G))
  rw [add_comm]
  refine h3.trans (add_le_add (pr_mono fun tape h => place_ne_none hG hS h) (le_of_eq ?_))
  simp [start]

/-! ## A small instance: the game can be won, and not by replaying a signature -/
section
private def toy : Scheme Bool (ZMod 5 × ZMod 5 × Bool) (ZMod 5) (ZMod 5) (ZMod 5) :=
  ⟨1, fun A R m => (A, R, m), id⟩

example : toy.G ≠ 0 ∧ toy.Prefixed := ⟨by decide, fun _ _ _ _ _ _ h => by simpa [toy] using h⟩

/-- With base point 1 the public key is its own logarithm, so this forger always wins. -/
example (a : ZMod 5) (tape : Fin 2 → ZMod 5 × ZMod 5) : haveI := Fact.mk Nat.prime_five
    Forges toy (fun _ : Unit => a) 0
      (.hash (a, 2, true) fun c => .forge () true 2 (2 + c * a)) tape := by
  simp [Forges, Won, run, step, start, ask, lookup, toy, List.ofFn_succ]

/-- A signature that was given out does not count. -/
example (a : ZMod 5) (tape : Fin 2 → ZMod 5 × ZMod 5) : haveI := Fact.mk Nat.prime_five
    ¬ Forges toy (fun _ : Unit => a) 1 (.sign () true fun R s => .forge () true R s) tape := by
  simp [Forges, Won, run, step, start, realSigner, List.ofFn_succ]

/-- A signature of one message, presented for another, wins only if the challenges agree. -/
example (tape : Fin 2 → ZMod 5 × ZMod 5) : haveI := Fact.mk Nat.prime_five
    Forges toy (fun _ : Unit => 1) 1 (.sign () true fun R s => .forge () false R s) tape ↔
      (tape 0).1 = (tape 1).1 := by
  by_cases h : (tape 0).1 = (tape 1).1 <;>
    simp [Forges, Won, run, step, start, realSigner, ask, lookup, toy, List.ofFn_succ, h]

end

end NistP.SchnorrGame
