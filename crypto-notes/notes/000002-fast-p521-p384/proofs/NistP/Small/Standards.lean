import NistP.Small.Pinned
import NistP.Protocol.Standards.Sec1Thm
/-! # Answer in the terms of SEC 1 and SP 800-56A, as note 000014 defines them (`Protocol/Standards/Link` has the terms of the comparison) -/
namespace NistP.Small
open Tie Standards Standards.Sec1
variable {C : Curve} {d k h x y r s : Bytes} {ok : ℕ} {F : Fq} {T : Domain F} (N : Nist T C.toParams)
include N

/-- STATUS: the strings in range are those whose number lies in the interval [1, n - 1] of SEC 1, 3.2. -/
theorem range_sec1 : InRange C d ↔ ∃ d' : Interval T.n, int d = d' := by
  have n : T.n = C.n := N.numbers.2.2.2.2.1
  rw [InRange, (int_eq d).1]
  exact ⟨fun v => ⟨⟨_, v.1, by omega⟩, rfl⟩, fun ⟨v, e⟩ => by have := v.2; omega⟩

variable (l : ∀ b ∈ [x, y, r, s], b.length = C.bytes) {out : List (List ℕ)} {H : Hash} {M : Standards.Bytes} {d' k' : Interval T.n}
include l

/-- STATUS: verification accepts exactly if 04, x, y is a point by SEC 1, 2.3.4, and the signature passes 4.1.4. -/
theorem verify_sec1 (D : Digest T H M h) : Answer C d k h x y r s ok 3 [[0]] ↔ ∃ Q, point T (x ++ y) = some Q ∧ verify T H Q M (int r) (int s) := by
  rw [answer_iff l, ← N.verify_sec1 D ((l r (by simp)).trans N.lengths.2.2.2.symm) ((l s (by simp)).trans N.lengths.2.2.2.symm)]
  simp [answer]

/-- STATUS: for a key and a nonce in range, signing gives the pair of SEC 1, 4.1.3, or fails where that asks for another nonce. -/
theorem sign_sec1 (D : Digest T H M h) (vd : int d = d') (vk : int k = k') : Answer C d k h x y r s ok 2 out ↔ out = match signature T H M d' k' with
    | none => refusal (2 * mlen F)
    | some (a, b) => [0] :: shown (octets (mlen F) a ++ octets (mlen F) b) := by
  rw [answer_iff l, answer, N.sign_sec1 D vd vk]
  rcases signature T H M d' k' with _ | ⟨a, b⟩ <;> simp [seen, shown_zero]

/-- STATUS: for a key in range, ECDH gives the secret of SP 800-56A, 5.7.1.2, for a point by SEC 1, 2.3.4, and fails otherwise. -/
theorem ecdh_sec1 (vd : int d = d') : Answer C d k h x y r s ok 1 out ↔ out = match (point T (x ++ y)).join.bind (Sp80056a.ECC.CDH T d') with
    | none => refusal (mlen F)
    | some Z => [0] :: shown (ofLib Z) := by
  rw [answer_iff l]
  simp only [answer]
  rw [if_pos ⟨(range_sec1 N).2 ⟨_, vd⟩, nofun⟩, (N.ecdh vd _).1, takes]
  cases point T (x ++ y) with
  | none => simp [seen, shown_zero]
  | some Q => simp only [Option.join_some]; cases Q.bind (Sp80056a.ECC.CDH T d') <;> simp [seen, shown_zero]

/-- STATUS: for a key in range, the public key is that of SEC 1, 3.2.1, and passes full validation. -/
theorem key_sec1 (vd : int d = d') (a : Answer C d k h x y r s ok 0 out) : ∃ u v, (generateKeyPair T d').Q = some (u, v) ∧
    out = [0] :: shown (ofLib (elementToOctets u) ++ ofLib (elementToOctets v)) ∧ validatePublicKey T (Point.val (some (u, v))) := by
  obtain ⟨u, v, e, f, g⟩ := N.keyPair vd
  rw [answer_iff l, answer, if_pos (show 0 < beNat d ∧ beNat d < C.n from (range_sec1 N).2 ⟨_, vd⟩), f] at a
  exact ⟨u, v, e, a, g⟩

omit N l in
/-- STATUS: witness: both curves meet the premise on the parameters, and every string is a digest for some hash function and message. -/
theorem nist_both : (Nist Sp800186.P384 P384.toParams ∧ ∀ h, ∃ H M, Digest Sp800186.P384 H M h) ∧
    Nist Sp800186.P521 P521.toParams ∧ ∀ h, ∃ H M, Digest Sp800186.P521 H M h :=
  ⟨⟨.p384, fun h => (digests _ h).2⟩, .p521, fun h => (digests _ h).2⟩

end NistP.Small
