import NistP.Small.Standards
import NistP.Small.Extra.Pinned
/-! # The answers of the further calls in the terms of SEC 1, as note 000014 defines it -/
namespace NistP.Small.Extra.Pinned
open Expect Tie Standards Standards.Sec1
variable {C : Curve} {d k h x y r s : Bytes} {n : ℕ} {out : List (List ℕ)} {K : Consts} {ι : ℕ → List ℕ} {a : ℕ} {m : List (Bytes × Bytes)}
variable {F : Fq} {T : Domain F} (N : Nist T C.toParams)
include N

/-- STATUS: for a key in range, multiply gives the multiple, by SEC 1, 2.2.1, of the point that 04, x, y is by 2.3.4, and fails if it is none. -/
theorem multiply_sec1 (lx : x.length = C.bytes) (ly : y.length = C.bytes) (vd : InRange C d) : Answer C n d k h x y 6 out ↔
    out = together (2 * mlen F) [takes T (2 * mlen F) (x ++ y) fun P => returns (T.mul (int d) P)] := by
  rw [multiply_exec lx ly, answer, ranged_in vd, (N.arithmetic d d d _ d).2.1, N.lengths.2.2.2]

/-- STATUS: check_point returns 0 exactly for the pairs that pass the full validation of SEC 1, 3.2.2.1. -/
theorem check_sec1 (lx : x.length = C.bytes) (ly : y.length = C.bytes) : Answer C n d k h x y 7 [[0]] ↔ validatePublicKey T (some (int x, int y)) := by
  rw [← (N.pointCheck (lx.trans N.lengths.2.2.2.symm) (ly.trans N.lengths.2.2.2.symm)).1, ← check_iff lx ly]; simp [Answer]

/-- STATUS: for eight keys in range, public_keys8 gives their public keys by SEC 1, 3.2.1. -/
theorem keys_sec1 {d' : ℕ → Interval T.n} (v : ∀ i < 8, int (part (mlen F) d i) = d' i) : Answer C n d k h x y 8 out ↔
    out = together (16 * mlen F) (eight.map fun i => returns (generateKeyPair T (d' i)).Q) := by
  rw [N.lengths.2.2.2] at v ⊢
  rw [keys_exec, answer, List.map_congr_left fun i hi => (ranged_in ((range_sec1 N).2 ⟨_, v i (mem_eight.1 hi)⟩)).trans
    ((N.arithmetic _ d d d d).1.trans (by rw [v i (mem_eight.1 hi)]))]
  rfl

/-- STATUS: for eight keys and nonces in range, sign8 gives the pairs of SEC 1, 4.1.3, or fails where that asks for another nonce. -/
theorem signs_sec1 (ln : n ≤ 65) {d' k' : ℕ → Interval T.n} {H : ℕ → Hash} {M : ℕ → Standards.Bytes}
    (v : ∀ i < 8, int (part (mlen F) d i) = d' i ∧ int (part (mlen F) k i) = k' i ∧ Digest T (H i) (M i) (part n h i)) : Answer C n d k h x y 9 out ↔
    out = together (16 * mlen F) (eight.map fun i => match signature T (H i) (M i) (d' i) (k' i) with
      | none => (.infinity, NistP.zeros (2 * mlen F))
      | some (a, b) => (.ok, octets (mlen F) a ++ octets (mlen F) b)) := by
  rw [signs_exec, answer, if_pos ln, ← N.lengths.2.2.2, List.map_congr_left fun i hi => let z := v i (mem_eight.1 hi); N.sign_sec1 z.2.2 z.1 z.2.1]
  rfl

/-- STATUS: these verifications accept exactly if all pairs pass full validation and the signature passes SEC 1, 4.1.4, under the first. -/
theorem verifies_sec1 (I : Given C K ι a n m h r s) (ha : a ≠ 13) {H M} (D : Digest T H M h) : Accepts C a m h r s ↔ (∀ z ∈ m, validatePublicKey T (some (int z.1, int z.2))) ∧
    ∃ Q, point T ((m.getD 0 ([], [])).1 ++ (m.getD 0 ([], [])).2) = some Q ∧ verify T H Q M (int r) (int s) := by
  have e := N.lengths.2.2.2.symm
  rw [accepts_iff I, ← N.verify_sec1 D (I.numbers.1.2.trans e) (I.numbers.2.2.trans e)]
  simp only [accepts, if_neg ha, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_left' (forall₂_congr fun z hz => (N.pointCheck (((lengths I).1 z hz).1.trans e) (((lengths I).1 z hz).2.trans e)).1)

/-- STATUS: a claim holds exactly if A and R are points by SEC 1, 2.3.4, s and h are below n, and [s]G = R + [h]A by the rules of 2.2.1. -/
theorem claim_sec1 {ax ay rx ry : Bytes} (l : ∀ b ∈ [ax, ay, rx, ry], b.length = C.bytes) : Claim C ax ay rx ry s h ↔
    ∃ A R, point T (ax ++ ay) = some A ∧ point T (rx ++ ry) = some R ∧ int s < T.n ∧ int h < T.n ∧ T.mul (int s) T.G = T.add R (T.mul (int h) A) := by
  rw [claim_exec l, claims]
  have read (b : Bytes) : (Exec.decodeXY C.toParams b).map some = (point T b).map Point.val := N.decode (4 :: b)
  have on {b P} (e : point T b = some P) : T.OnCurve P := ((N.round_trip ..).1 e).1
  have a := read (ax ++ ay)
  have b := read (rx ++ ry)
  revert a b
  rcases u : point T (ax ++ ay) with _ | A <;> rcases v : point T (rx ++ ry) with _ | R <;> rcases Exec.decodeXY C.toParams (ax ++ ay) with _ | _ <;>
    rcases Exec.decodeXY C.toParams (rx ++ ry) with _ | _ <;> try (simp; done)
  intro a b
  have g := N.group (on u) (on u) (int h)
  have g' := N.group (on v) g.2.2.2.1 0
  simp only [Option.some.inj a, Option.some.inj b, ← (int_eq _).1, ← N.numbers.2.2.2.1, ← N.numbers.2.2.2.2.1, g.2.1, g'.1, (N.group g.2.2.2.2 g.2.2.2.2 _).2.1]
  simp [Point.val_injective.eq_iff, and_assoc]

/-- STATUS: decompress gives the points that the strings are by SEC 1, 2.3.4, and fails if one is none. -/
theorem decompressed_sec1 {cs : List Bytes} (l : ∀ c ∈ cs, c.length = C.bytes + 1) : Decompressed C cs out ↔
    out = together (2 * mlen F * cs.length) (cs.map fun c => match octetsToPoint T.toCurve (toLib c) with | none => (.invalid, NistP.zeros (2 * mlen F)) | some P => returns P) := by
  rw [decompressed_iff, List.map_congr_left fun c hc => N.decompress (by rw [l c hc, N.lengths.2.2.2]), N.lengths.2.2.2]
  rfl

end NistP.Small.Extra.Pinned
