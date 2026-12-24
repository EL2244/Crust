import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Mldsa87.Proof.GainsPairsSpec
import Rime.Mldsa87.Proof.HashBytes.StreamSpec
import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Rime.Mldsa87.Stamped.Statement
/-! # The stamped form on bytes: the bound on forgery

The inner game for the stamped signer with one random function on bytes for SHAKE256 and one for SHAKE128 under
ExpandA. The inputs of the hash in sessions are the framed inputs of the specification under the prefix
rime/stamped-87/, and digits and offsets come from streams of bytes. The claims bound the released and the weak win,
for adversaries that get the bytes that honest code reads and for adversaries that get whole streams. The bound is
that of Rime.Mldsa87.Stamped.Statement.Terms at the programs that the layers make of the adversary, with further terms
for reading FIPS 204's inputs and the framed inputs from one function (Whole.heading), for streams of ExpandA that run
out, and for streams of digits or offsets that run short.

The limits of Rime.Mldsa87.Stamped.Statement hold here, the opening sampler among them, and so do those of
Rime.Mldsa87.Proof.HashBytes.GameSpec and Rime.Mldsa87.Proof.HashBytes.WideSpec. Requests are typed values, so their
decoding is not modelled. The layers sort a string into its typed input by the axiom of choice, and no claim gives a
parser or its cost. -/
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Common.Hop (Flat)
open Rime.Mldsa87.Bound (Choice Fit sessions keyed keyCalls)
open Rime.Mldsa87.Streamed (flows Bases)
variable {ρ : Row} {W : World ρ.n}

/-- The index of vector j in the specification: k for a core, 4096 + k for a free part and 8193 + a for a column. -/
def label (ρ : Row) (j : ℕ) : ℕ := if j < ρ.K then j else if j < ρ.K + ρ.K then 4096 + (j - ρ.K) else 8193 + (j - (ρ.K + ρ.K))
/-- Parts of a total, packed at 23 - r bits for a value. -/
def tops {r k : ℕ} (x : Fin k → Mldsa87.Bound r) : Bytes := (List.ofFn x).flatMap fun v => bitPack (23 - r) fun i => (v i).val
/-- The framed input of SHAKE256 for each input of sessions. -/
def input : Stamped.Point ρ W → Bytes
  | .handle r => frame "rime/stamped-87/handle" [r.bytes]
  | .token gid i u salt S => frame "rime/stamped-87/token" [gid.bytes, le16 (i + 1), u.bytes, salt.bytes, le16 (setNo S.1)]
  | .nonce tau j => frame "rime/stamped-87/nonce" [tau.bytes, le16 (label ρ j)]
  | .commit gid i sd => frame "rime/stamped-87/commit" [gid.bytes, le16 (i + 1), sd.bytes]
  | .stamp gid S cms total pads => frame "rime/stamped-87/batch"
      [gid.bytes, le16 (setNo S.1), members S.1 cms ++ tops total.1 ++ tops total.2, members S.1 pads]
  | .session D mu => frame "rime/stamped-87/content" [D.bytes, mu.bytes ++ 0 :: le16 0]
  | .digits D mu k => frame "rime/stamped-87/content" [D.bytes, mu.bytes ++ 1 :: le16 k]
  | .offset D mu k => frame "rime/stamped-87/content" [D.bytes, mu.bytes ++ 2 :: le16 k]
  | .challenges ct cts => frame "rime/stamped-87/challenges" [ct.bytes, (List.ofFn cts).flatten]
  | .coin tau X k => frame "rime/stamped-87/coin" [tau.bytes, X.bytes, le16 k]
  | .mask X k => frame "rime/stamped-87/mask" [X.bytes, le16 k]
/-- The inputs whose fields have the lengths that honest code gives them. -/
def Sized : Stamped.Point ρ W → Prop | .challenges _ cts => ∀ k, (cts k).length = 64 | _ => True
/-- The answer at an input, from the first bytes of a stream. -/
def read (o : Encoding.Stream) : (x : Stamped.Point ρ W) → Streamed.Ans x
  | .commit .. => (o.cut 0 64, o.cut 64 64)
  | .digits .. | .offset .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => o.cut 0 _
/-- An answer as bytes. -/
def pack : (x : Stamped.Point ρ W) → Streamed.Ans x → Bytes
  | .commit .., a => a.1.bytes ++ a.2.bytes
  | .digits .., a | .offset .., a | .handle _, a | .token .., a | .nonce .., a | .stamp .., a | .session .., a | .challenges .., a
  | .coin .., a | .mask .., a => a.bytes
/-- The encoding of the stamped form on bytes. -/
def code (w : Wire (setting ρ W)) : Coding (Streamed.signer ρ W) :=
  ⟨w, input, Sized, read, pack, reach (setting ρ W) (280 * ρ.m)⟩

/-- The verdict of the weak win, for any signer. Same ties it to Stamped.zero. -/
def pairLast {G : Setting} (T : Signer G) : Whole.Last T := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
  (← (check p f.recoveryData).run).elim (pure false) fun g => do
    let x ← pointOf (fun y => call (Ora.f y)) g.pk (format f.ctx f.msg) f.first
    pure (decide (66 ≤ f.ctx.length ∧ f.ctx.length < 256 ∧ x.isSome ∧ ¬ Answered (under s.log g.gid) (f.ctx.drop 66) f.msg))
variable (w : Wire (setting ρ W)) (whole : Bool)
/-- The released win on both hashes. whole says whether the adversary gets whole streams. -/
abbrev four := both (code w) whole (game (Streamed.signer ρ W) .released).last
/-- The weak win on both hashes. -/
abbrev zero := both (code w) whole (pairLast (Streamed.signer ρ W))
variable {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (x : Choice ρ Cn)
/-- The bound after key generation: the sessions, and a search for a stream that runs short. -/
def rest (v : Gains) (g : More) (N : ℕ) (B : Dealt.Input (setting ρ W) →
    Prog (Dealt.Call (Streamed.signer ρ W)) Dealt.Call.Reply Dealt.Output) : ℝ :=
  sessions C' x ((flows ρ W).toValues.run B) (v.under (· + 1) 0) (g.under (· + 1) 0) N +
    max 0 (v.search 1 (signerWork ρ * (N + 2)) (1 / 2 ^ 600))
variable (W) in
/-- The further gains after key generation. -/
def dealtMore (g : More) (N : ℕ) : More := (g.under (Wide.weight whole) 0).under (keyed W) (keyCalls ρ N)
/-- The bound on both hashes. -/
def terms (A : Both (code w)) (v : Gains) (g : More) (N : ℕ) : ℝ :=
  Wide.terms (code w) whole (signerWork ρ) .released C' ld A v N
    (rest C' x (dealtGains whole (setting ρ W) (signerWork ρ) v N) (dealtMore W whole g N) (N + 2)) 0
variable (W) in
/-- The constant of growth on marks, which 8 s² must cover. -/
def growth (g : More) (N : ℕ) : ℝ :=
  (Box.moreT (ρ := ρ) (((dealtMore W whole g N).under (· + 1) 0).under Share.profile (Share.mine ρ (N + 2))) (N + 4)).mark 1 (N + 8)
/-- Both wins are at most terms, if s covers the growth on marks. -/
def Under (A : Both (code w)) (v : Gains) (g : More) (N : ℕ) : Prop := growth W whole g N ≤ 8 * x.s ^ 2 →
  (four w whole).chance A ≤ terms w whole C' ld x A v g N ∧ (zero w whole).chance A ≤ terms w whole C' ld x A v g N

variable (O : Opener ρ Cn) (r : ℕ)
/-- The rows of the four named solvers of MLWE in the step to the gadget, in run r, on both hashes. They count calls
alone. -/
def RowsTokens : Prop := let D := planted (Streamed.signer ρ W) C' ld r; let X := (flows ρ W).toValues
  let L := Share.toBox C'; let J := Box.toTokens C'
  Bound.Named W.qC x fun E cast =>
  Behind (code w) whole (D.comp (X.comp (L.comp (J.comp E)))) (fun _ => false) (fun A => E.run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored s.1, (), s.2.2.1.book, fun tk => (s.2.2.2.1.book.slots tk).isSome, cast s.2.2.2.2))
    (fun d => d.1.1.Fits ld ∧ d.2.2.1.Small) (keyed W 4)
    (atop (setting ρ W) (signerWork ρ) 4 (2 * (2 * Share.work ρ + 28 * ρ.K + 32)))
/-- The rows of MLWE at the widths of a piece and of SelfTargetMSIS in run r, on both hashes. -/
def RowsEnd : Prop := let D := planted (Streamed.signer ρ W) C' ld r; let X := (flows ρ W).toValues
  let L := Share.toBox C'; let J := Box.toIdeal C' O; let E := Ideal.toKey W.qC O; let F := Ideal.toSis W.qC O
  let k := keyed W (ρ.K + 10)
  let own := atop (setting ρ W) (signerWork ρ) (ρ.K + 10) (2 * ((Share.work ρ + 8 * ρ.K + 8) * (ρ.K + 8) + 4 * Ideal.work ρ))
  Behind (code w) whole (D.comp (X.comp (L.comp (J.comp E)))) (fun _ => false) (fun A => E.run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored s.1, (), s.2.2.1.book, fun tk => (s.2.2.2.1.book.slots tk).isSome, s.2.2.2.2.slots))
    (fun d => d.1.1.Fits ld ∧ d.2.2.1.Small) k own ∧
  Behind (code w) whole (D.comp (X.comp (L.comp (J.comp F)))) (fun _ => true) (fun A => F.run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored s.1, (), s.2.2.1.book, fun tk => (s.2.2.2.1.book.slots tk).isSome, s.2.2.2.2.slots))
    (fun d => d.1.1.Fits ld ∧ d.2.2.1.Small) k own ∧
  Bound.Probes ((toWide (code w) whole).comp (D.comp (X.comp (L.comp (J.comp F))))) (hashes (code w)) (ρ.K + 1)

/-- A claim for each case of Bound.Each whose bases fit the streams, each encoding of keys and ciphertexts that meets
Wired at the suite byte 10 and the prefix rime/stamped-87/, and both values of whole. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n) (Cn : Type) [Fintype Cn] [Nonempty Cn], Wire (setting ρ W) → Bool →
    PieceSet (setting ρ W) → Fin ρ.n → Choice ρ Cn → Prop) : Prop :=
  Bound.Each fun ρ W Cn _ _ C' ld x => Bases ρ → ∀ w whole, Wired w 10 "rime/stamped-87/" → P ρ W Cn w whole C' ld x
/-- The bound for any gains that the adversary meets. -/
def Bound : Prop := Each fun _ _ _ _ _ w whole C' ld x => ∀ A v g N, let o := hashes (code w)
  Pos v → v.Plus → v.Bounds o A → g.Bounds o A → g.Marks o A → Sends o A N → Under w whole C' ld x A v g N
/-- The bound for a classical adversary with at most q calls of the hashes. -/
def Counted : Prop := Each fun _ _ _ _ _ w whole C' ld x => ∀ A q N, (∀ i, Law.Calls (hashes (code w)) (A i) q) →
  Sends (hashes (code w)) A N → Under w whole C' ld x A (Gains.counted q) (.counted q) N
/-- A quantum adversary of the game on both hashes. -/
abbrev Foe {G : Setting} {T : Signer G} (C : Coding T) :=
  Quantum.Attacker (Party G → Option G.W.identity.VK) (Wide.Ask (Bare C)) (Wide.Ask.Reply Whole.Ask.Reply) (Forgery G)
/-- The bound for a quantum adversary, at the gains looks and at the gains paired. -/
def Quantum : Prop := Each fun _ _ _ _ _ w whole C' ld x => ∀ (A : Foe (code w)) q d h N, A.Caps (hashes (code w)) 1 q d h →
  Sends (hashes (code w)) A.shadow N →
  Under w whole C' ld x A.shadow (looks q d h) (.looks q d h) N ∧ Under w whole C' ld x A.shadow (paired q d h) (.looks q d h) N
/-- The rows of the solvers, on both hashes. They count calls alone. -/
def Rows : Prop := Each fun ρ _ _ _ _ w whole C' ld x => ∀ r,
  RowsKey (code w) whole (signerWork ρ) C' ld r ∧ RowsTokens w whole C' ld x r ∧ RowsEnd w whole C' ld x.O r
/-- The counts of identity signatures, decapsulations and calls of F, the uniform laws of the private tables, and the fact
that the layers down to the typed game add no message. -/
def Sides : Prop := Each fun ρ W _ _ _ w whole C' ld x => ∀ r, Wide.Sides (code w) whole C' ld r ∧
  Bound.AsksKey (Streamed.signer ρ W) (signerWork ρ) C' ld r ∧ Bound.FlatKey (Streamed.signer ρ W) C' ld r ∧
  Flat (flows ρ W).toValues.ν ∧ Bound.FlatRest C' x.O
/-- The encoding meets Framed for the tags of key generation and of this form. -/
def Codes : Prop := Each fun _ _ _ _ _ w _ _ _ _ => Framed (code w) fun k => k < 26 ∨ 36 ≤ k ∧ k < 45
/-- pairLast is the last step of Stamped.zero. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n), (Stamped.zero ρ W).last = pairLast (signer ρ W)
/-- The nine rows have bases that fit the streams, nu = 5, wb = 8, eb = 12 and most = 2^16. -/
def Lines : Prop := ∀ e ∈ Num.table, Bases e.row ∧ e.row.nu = 5 ∧ e.row.wb = 8 ∧ e.row.eb = 12 ∧ e.row.most = 2 ^ 16
/-- The claims together. -/
def Claims : Prop :=
  Bound ∧ Counted ∧ Quantum ∧ Wide.Host ∧ Rows ∧ Sides ∧ Codes ∧ Wide.Facts ∧ Streamed.Facts ∧ Same ∧ Lines
end Rime.Mldsa87.Joined
