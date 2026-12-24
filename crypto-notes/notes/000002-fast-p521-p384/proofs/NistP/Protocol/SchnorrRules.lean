import NistP.Protocol.SchnorrSeeds
import NistP.Spec.P521

/-!
# The rules of the game of forgery, and forgers against weakened schemes

A security bound stays true if the game is made harder for the forger. The statements here fix what the forger of
`reduction_bytes` can do: it is answered by the hash function and by the signers, it has exactly `qs` signatures and `q` steps, and any
accepted string that was not given out counts. The game on points is bounded from below by this one, in the proof of `reduction_bytes`.
-/
namespace NistP.ByteGame
variable {U M : Type}

open Classical in
/-- Asks the questions, `inl` of the hash function and `inr` of a signer, and goes on with `last` if each answer is that of `w`; else it
names `wrong`. -/
private noncomputable def asking (w : World U M) (last wrong : Forger U M) : List (Bytes ⊕ U × M) → Forger U M
  | [] => last
  | .inl x :: l => .hash x fun h => if h = w.hash x then asking w last wrong l else wrong
  | .inr (j, m) :: l => .sign j m fun s => if s = w.sign j m then asking w last wrong l else wrong

/-- What the signers give out for these questions. -/
private def givenFor (w : World U M) (l : List (Bytes ⊕ U × M)) : List (Bytes × M × Bytes) :=
  (l.filterMap Sum.getRight?).map fun y => (w.pk y.1, y.2, w.sign y.1 y.2)

private theorem wins_asking (w : World U M) (qs : ℕ) (j : U) (m : M) (sig : Bytes) (wrong : Forger U M) (l : List (Bytes ⊕ U × M)) (q : ℕ)
    (given : List (Bytes × M × Bytes)) (hg : given.length ≤ qs) :
    Wins w qs q (asking w (.forge j m sig) wrong l) given ↔ l.length < q ∧ given.length + (givenFor w l).length ≤ qs ∧
      w.accepts j m sig ∧ (w.pk j, m, sig) ∉ given ∧ (w.pk j, m, sig) ∉ givenFor w l := by
  induction l generalizing q given with
  | nil => cases q <;> simp [asking, Wins, givenFor, hg]
  | cons x l ih =>
    rcases q with _ | q
    · simp [Wins]
    rcases x with x | ⟨i, n⟩
    · simp only [asking, Wins, if_true, ih q given hg]
      have : givenFor w (.inl x :: l) = givenFor w l := rfl
      simp [this]
    · simp only [asking, Wins, if_true]
      by_cases h : given.length < qs
      · rw [ih q _ (by simpa using h)]
        simp only [givenFor, List.filterMap_cons, Sum.getRight?_inr, List.map_cons, List.length_cons, List.mem_cons, not_or, h]
        constructor
        · rintro ⟨-, a, b, c, ⟨d, e⟩, f⟩; exact ⟨by omega, by omega, c, e, d, f⟩
        · rintro ⟨a, b, c, e, d, f⟩; exact ⟨trivial, by omega, by omega, c, ⟨d, e⟩, f⟩
      · simp only [h, false_and, false_iff, givenFor, List.filterMap_cons, Sum.getRight?_inr, List.map_cons, List.length_cons]
        omega

end NistP.ByteGame

namespace NistP.Curve.Schnorr
open Exec.Schnorr ByteGame
variable {C : Curve} {S : Suite} {B : ℕ} {U : Type}

open Classical in
/-- Asks the questions and names `(j, m, sig)` if the answers are the values of the hash function, of `2 L + 32` bytes, and the signatures of
the scheme; else it names the empty string. -/
noncomputable def checking (C : Curve) (S : Suite) (seed : U → Bytes) (j : U) (m : Msg B) (sig : Bytes) :
    List (Bytes ⊕ U × Msg B) → Forger U (Msg B)
  | [] => .forge j m sig
  | .inl x :: l => .hash x fun h => if h = S.xof x (2 * C.bytes + 32) then checking C S seed j m sig l else .forge j m []
  | .inr (i, n) :: l => .sign i n fun s =>
      if s = sign C.toParams S (seed i) (publicKey C.toParams S (seed i)) n.1 n.2 then checking C S seed j m sig l else .forge j m []

/-- STATUS: The rules of the game of `reduction_bytes`. For any users and any list of questions to the hash function and to signers, a forger
that asks them, compares each answer with the hash value or the signature of the scheme, and then names a user, a message and a string wins
exactly if the questions and the forgery take at most `q` steps, at most `qs` questions are for signatures, `verify` accepts the string under the
user's key, and no signer with this key gave out this string for this message. It is given the public keys. -/
theorem game_rules (seed : U → Bytes) (qs q : ℕ) (l : List (Bytes ⊕ U × Msg B)) (j : U) (m : Msg B) (sig : Bytes) :
    let pk := fun i => publicKey C.toParams S (seed i)
    (Forges (users C S B seed) qs q (fun _ => checking C S seed j m sig l) ↔
      l.length + 1 ≤ q ∧ (l.filterMap Sum.getRight?).length ≤ qs ∧ verify C.toParams S (pk j) m.1 m.2 sig = true ∧
        ∀ i n, .inr (i, n) ∈ l → ¬ (pk i = pk j ∧ n = m ∧ sign C.toParams S (seed i) (pk i) n.1 n.2 = sig)) ∧
    ∀ forger, Forges (users C S B seed) qs q forger ↔ Forges (users C S B seed) qs q fun _ => forger pk := by
  refine ⟨?_, fun _ => Iff.rfl⟩
  have e : checking C S seed j m sig l = asking (users C S B seed) (.forge j m sig) (.forge j m []) l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rcases x with x | ⟨i, n⟩
      · simp only [checking, asking, ih, users, wide, show C.bytes + 32 + C.bytes = 2 * C.bytes + 32 by omega]
      · simp only [checking, asking, ih, users]; congr
  rw [Forges, e, wins_asking _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  simp only [givenFor, users, List.length_nil, zero_add, List.length_map, List.not_mem_nil, not_false_eq_true, true_and,
    List.mem_map, List.mem_filterMap, Prod.mk.injEq, not_exists, not_and, Sum.getRight?_eq_some_iff, Nat.lt_iff_add_one_le]
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h i n hi => h (i, n) ⟨_, hi, rfl⟩, ?_⟩))
  rintro h ⟨i, n⟩ ⟨_, hi, rfl⟩
  exact h i n hi

/-- STATUS: The game can be won after any number of signatures: whoever knows a seed asks for signatures of other messages and signs a new
one. -/
theorem game_won (seed : Bytes) (ms : List (Msg B)) {m : Msg B} (h : m ∉ ms) :
    Forges (users C S B fun _ : Unit => seed) ms.length (ms.length + 1) fun pk =>
      checking C S (fun _ => seed) () m (sign C.toParams S seed (pk ()) m.1 m.2) (ms.map fun n => .inr ((), n)) := by
  refine ((game_rules (fun _ : Unit => seed) _ _ _ () m _).1).2 ⟨by simp, (List.length_filterMap_le ..).trans (by simp), verify_sign .., ?_⟩
  rintro i n hn ⟨-, rfl, -⟩
  simp [h] at hn

/-! ## Weakened schemes -/
section
open SchnorrGame
variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq K] [DecidableEq V]

/-- STATUS: (Negative) If the message is not hashed into the challenge, a signature of one message is a forgery for another, whatever the
hash values are. -/
theorem forged_without_message (G : V) (φ : H → K) (a : K) (tape : Fin 2 → H × K) :
    SchnorrGame.Forges (⟨G, fun A R _ => (A, R), φ⟩ : Scheme Bool (V × V) H K V) (fun _ : Unit => a) 1
      (.sign () true fun R s => .forge () false R s) tape := by
  simp [SchnorrGame.Forges, Won, run, step, start, realSigner, ask, lookup, List.ofFn_succ, add_smul, mul_smul]

/-- STATUS: (Negative) If the key is not hashed into the challenge, a signature under one key gives a forgery under a key at a known
difference, whatever the hash values are. Remark: the keys of `reduction` are independent; see `forged_without_key_iff`. -/
theorem forged_without_key (G : V) (hG : G ≠ 0) (φ : H → K) (a t : K) (ht : t ≠ 0) (tape : Fin 3 → H × K) :
    SchnorrGame.Forges (⟨G, fun _ R m => (R, m), φ⟩ : Scheme Unit (V × Unit) H K V) (fun j : Bool => if j then a + t else a) 1
      (.sign false () fun R s => .hash (R, ()) fun h => .forge true () R (s + φ h * t)) tape := by
  have : ¬ a • G + t • G = a • G := by simp [ht, hG]
  simp [SchnorrGame.Forges, Won, run, step, start, realSigner, ask, lookup, List.ofFn_succ, add_smul, mul_smul, this, add_assoc]

/-- STATUS: Under any two keys, the forger of `forged_without_key` wins exactly if the keys differ and either their difference is the one
that it assumes or the challenge is zero. Remark: so with independent keys and a challenge that is seldom zero it wins only by chance. -/
theorem forged_without_key_iff (G : V) (hG : G ≠ 0) (φ : H → K) (a : Bool → K) (t : K) (tape : Fin 3 → H × K) :
    SchnorrGame.Forges (⟨G, fun _ R m => (R, m), φ⟩ : Scheme Unit (V × Unit) H K V) a 1
      (.sign false () fun R s => .hash (R, ()) fun h => .forge true () R (s + φ h * t)) tape ↔
      a true ≠ a false ∧ (a true = a false + t ∨ φ (tape 0).1 = 0) := by
  have inj : ∀ x y : K, x • G = y • G ↔ x = y := fun x y => by rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_left hG, sub_eq_zero]
  simp only [SchnorrGame.Forges, Won, run, step, start, realSigner, ask, lookup, List.ofFn_succ, List.ofFn_zero, List.foldl]
  simp [← add_smul, ← mul_smul, inj]
  by_cases h : φ (tape 0).1 = 0 <;> by_cases e : a true = a false <;> simp [h, e, add_assoc, ← mul_add, eq_comm]
  split <;> simp [*]
end

/-! ## The curve -/

example := @reduction P521 suite521
example := @reduction_bytes P521 suite521

/-- STATUS: For `2^32` users, `2^64` signatures and `2^100` steps, the terms of the bound of `reduction_bytes` other than the root add up to
less than `2^-155` on P-521. -/
theorem reduction_numbers : ∀ c ∈ [params521], let (u, qs, q) : ℝ × ℝ × ℝ := (2 ^ 32, 2 ^ 64, 2 ^ 100)
    qs * q / c.n + q * (1 / c.n + 1 / 256 ^ wide c) + (u + q) * (1 / 2 ^ 256 + 1 / c.n) + 2 * u * (u + q) / 256 ^ c.bytes
      < 1 / 2 ^ 155 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, wide, params521]; norm_num

/-- STATUS: The size of the root in the bound of `reduction_bytes` at `η = q^2 / n`: for `q = 2^100`, `sqrt (q η)` lies between `2^-111` and
`2^-110` on P-521, far above the sum in `reduction_numbers`. It passes 1 between `q = 2^173` and `2^174`.

Remark: `q^2 / n` is the order of what generic methods reach in `q` group operations, which is not proved here. -/
theorem reduction_root : let root (c : Params) (q : ℝ) := √(q * (q ^ 2 / c.n))
    1 / 2 ^ 111 < root params521 (2 ^ 100) ∧ root params521 (2 ^ 100) < 1 / 2 ^ 110 ∧
      root params521 (2 ^ 173) < 1 ∧ 1 < root params521 (2 ^ 174) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | rw [Real.lt_sqrt (by positivity)] | rw [Real.sqrt_lt' (by positivity)]
  all_goals simp only [params521]; norm_num

end NistP.Curve.Schnorr
