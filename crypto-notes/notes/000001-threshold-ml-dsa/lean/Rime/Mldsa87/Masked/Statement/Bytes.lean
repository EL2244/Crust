import Rime.Mldsa87.Masked.Statement
import Rime.Mldsa87.Proof.HashBytes.WideSpec
/-! # The masked form at ML-DSA-87: the claims on both hashes

The game is the inner game on SHAKE256 and SHAKE128 (both, in Rime.Mldsa87.Proof.HashBytes.WideSpec) with the masked
signer. This module writes the inputs of H in sessions as bytes and states the claims of Rime.Mldsa87.Masked.Statement
on this game: the weak, released and strong wins, and the win Recorded.Released on the commitment hash c̃. They hold
for adversaries that get the bytes that honest code reads, and for those that get whole streams. They take the prefix
rime/masked-87/ or rime/flags-87/ and each suite byte. The bound is that of the typed game at the programs that the
layers make of the adversary, with two more terms: the price of heads, and one use of hiding on streams of SHAKE128
that run out. A whole stream costs each reduction one more call for a call.

*Limits.* The limits of the typed claims hold here, but those on typed oracles, and so do those of CodeSpec, GameSpec
and WideSpec in Rime.Mldsa87.Proof.HashBytes. A request is a typed value, and its decoding is left out, as are the
coordinator and the checks against faults. No claim here gives a number, and Small of
Rime.Mldsa87.Masked.Statement.BytesNumber gives one within caps. Rows has no row for the key-only forger that the
bound names at its end, and Rime.Mldsa87.Proof.End.Faces.WideSpec has the rows of that end. -/
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Masked Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Mldsa87.MaskedForm.Bound (Choice masked Written)
variable {ρ : Row} {W : World ρ.n}

/-- Padded commitments, their sum or pads as bytes, with bits t bits a value. At t = 1 these are 10 bits, and 2,560 bytes
for an attempt. -/
def wraps {t k : ℕ} (x : Fin k → Wrap t) : Bytes := (List.ofFn x).flatMap fun v => bitPack (bits t) fun i => (v i).val
/-- The pad of one attempt, read from byte a of a stream on. -/
def wrapAt (o : Encoding.Stream) (t a : ℕ) : Wrap t := fun i => (o.field a (bits t) i : ℕ)
/-- The input of SHAKE256 at each of the eight points of a session, under the prefix pre. -/
def input (pre : String) : Masked.Point ρ W → Bytes
  | .handle r => frame (pre ++ "handle") [r.bytes]
  | .token gid i u salt => frame (pre ++ "token") [gid.bytes, le16 (number i), u.bytes, salt.bytes]
  | .nonce tau k => frame (pre ++ "nonce") [tau.bytes, le16 k]
  | .coin tau X k => frame (pre ++ "coin") [tau.bytes, X.bytes, le16 k]
  | .mask X k => frame (pre ++ "mask") [X.bytes, le16 k]
  | .commit gid i sd => frame (pre ++ "commit") [gid.bytes, le16 (number i), sd.bytes]
  | .session gid mu S cms sealed => frame (pre ++ "session") [gid.bytes, mu, le16 (setNo S.1), members S.1 cms, wraps sealed]
  | .challenges ct cts => frame (pre ++ "challenges") [ct.bytes, (List.ofFn cts).flatten]
/-- The list of commitment hashes c̃ has 64 bytes for each attempt. All other points fit their encoding. -/
def Sized : Masked.Point ρ W → Prop | .challenges _ cts => ∀ k, (cts k).length = 64 | _ => True
/-- The answer at a point of a session: 64 bytes, and under the tag commit the K pads after them. -/
def read (o : Encoding.Stream) : (x : Masked.Point ρ W) → x.Ans
  | .commit .. => (o.cut 0 64, fun k => wrapAt o 1 (64 + 256 * bits 1 * k))
  | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => o.cut 0 64
/-- The bytes that give an answer at a point of a session. -/
def pack : (x : Masked.Point ρ W) → x.Ans → Bytes
  | .commit .., a => a.1.bytes ++ wraps a.2
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .session .., a | .challenges .., a => a.bytes
/-- The masked form on the wire w, with streams long enough for the K pads. -/
def code (w : Wire (Masked.setting ρ W)) : Coding (Masked.signer ρ W) :=
  ⟨w, input w.pre, Sized, read, pack, reach (Masked.setting ρ W) (256 * bits 1 * ρ.K)⟩

variable (w : Wire (Masked.setting ρ W)) (whole : Bool) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice)
/-- The bound for the win c on both hashes, where more is a further term of the typed game. Each run ends in the terms of
sessions, of the box of attempts and of the ideal box (masked), and the strong win adds MSIS in each run. -/
def terms (c : Win) (A : Both (code w)) (v : Gains) (N : ℕ) (more : ℝ) : ℝ :=
  Wide.terms (code w) whole (Share.work ρ) c C' ld A v N (fun B =>
    masked C' x (c = .weak) B (dealtGains whole (Masked.setting ρ W) (Share.work ρ) v N) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis _ C').run B) else 0) more
/-- The bounds on the three wins and on Recorded.Released. The last term pays for an answered pick whose commitment hash
c̃ is zero. -/
def Under (A : Both (code w)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (both (code w) whole (game _ c).last).chance A ≤ terms w whole C' ld x c A v N 0) ∧
  (both (code w) whole (Recorded.game _ Recorded.Released).last).chance A ≤ terms w whole C' ld x .released A v N
    (max 0 ((typedGains whole v).search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 512)))
/-- The rows of the distinguisher of MLWE and of the solvers of SelfTargetMSIS and MSIS in run r. Each reads the 56
streams and the data of key generation at a call. The first two also read at most qC programmed answers under the tag
commit, and the points of FIPS 204's hash that they have programmed, at most eight for an attempt in the first and one
in the second. -/
def RowsEnd (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let s := Share.work ρ; let D := planted T C' ld r; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := atop (Masked.setting ρ W) s 2 (s + 3 * ((ρ.K + 1) * n))
  (∀ weak, Behind (code w) whole (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own (9 * (x.tries + 1)))) ∧
  Behind (code w) whole (D.comp (L.comp (J.comp (Core.toSis F)))) (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written F.na d.2.2.2) k (own (16 * (x.tries + 1))) ∧
  Behind (code w) whole (D.comp (Sess.toMsis T C')) (fun _ => true) (fun A => (Sess.toMsis T C').run (D.run A))
    (fun s => (stored s.1, ())) (·.1.1.Fits ld) k (atop (Masked.setting ρ W) s 1 s)

/-- A claim at each allowed row, world, set of T - 1 parties with its dealer (under Bound.Fit), choice of the orders and
of the cap on tries, wire under one of the two prefixes, and kind of adversary. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n), Wire (Masked.setting ρ W) → Bool → PieceSet (Masked.setting ρ W) → Fin ρ.n → Choice → Prop) :
    Prop := Bound.Each fun ρ W C' ld x => ∀ w whole, WiredMasked w → P ρ W w whole C' ld x
/-- The bounds for each program that gains at most v from its calls of the hashes and sends at most N messages. Pos asks
that four of the gains are not negative. -/
def Bound : Prop := Each fun _ _ w whole C' ld x => ∀ A v N, Pos v → v.Bounds (hashes (code w)) A →
  Sends (hashes (code w)) A N → Under w whole C' ld x A v N
/-- The bounds for a classical adversary with at most q calls of the hashes. -/
def Counted : Prop := Each fun _ _ w whole C' ld x => ∀ A q N, (∀ i, Law.Calls (hashes (code w)) (A i) q) →
  Sends (hashes (code w)) A N → Under w whole C' ld x A (Gains.counted q) N
/-- The bounds for a quantum adversary with q calls in superposition in d layers and h classical calls. -/
def Quantum : Prop := Each fun _ _ w whole C' ld x => ∀ (A : Quantum.Attacker _ (Wide.Ask (Bare (code w))) _ _) q d h N,
  A.Caps (hashes (code w)) 1 q d h → Sends (hashes (code w)) A.shadow N → Under w whole C' ld x A.shadow (looks q d h) N
/-- The reductions of key generation and of the lattice terms, but the key-only forger, as quantum programs. That the rows
cover the terms is read, and not proved. -/
def Rows : Prop := Each fun ρ _ w whole C' ld x => ∀ r, RowsKey (code w) whole (Share.work ρ) C' ld r ∧ RowsEnd w whole C' ld x r
/-- Sides of Rime.Mldsa87.Proof.HashBytes.WideSpec in each run. -/
def Sides : Prop := Each fun _ _ w whole C' ld _ => ∀ r, Wide.Sides (code w) whole C' ld r
/-- The code is one to one on the points that Own allows and gives their laws, and each of the form's 34 heads has a
point. -/
def Codes : Prop := Each fun _ _ w _ _ _ _ => Framed (code w) fun k =>
  k < 16 ∨ role w.pre ≤ k ∧ k < role w.pre + 10 ∨ sess w.pre ≤ k ∧ k < sess w.pre + 8
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Wide.Host ∧ Rows ∧ Sides ∧ Codes ∧ Wide.Facts
end Rime.Mldsa87.MaskedForm.Joined
