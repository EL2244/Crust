import Rime.Mldsa87.Statement.Claims
import Rime.Mldsa87.Statement.Identity
/-! # Rime at ML-DSA-87: the bounds with identity keys under EUF-CMA of the hedged signer

The right sides are those of the game's claims, with each sum of terms euf replaced by the sum of the prices at the
hedged advantage of the forger. δ bounds the chance that the signer of identity keys gives up, and d is the signature
that a forger returns when it has none. The claims are on the masked form. No claim puts the step into the bounds of
the stamped form or of the forms with estimates. -/
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.Identity
open Rime.Identity (hedged GivesUp strip)
variable {ρ : Row} {W : World ρ.n}

section
variable {G : Setting} (T : Signer G)
/-- The bound Solvers.terms on key generation, with the number e in place of the sum of the terms euf. -/
def keyed (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ) (x : ℕ → ℝ) (e : ℝ) : ℝ :=
  let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + e
      + ∑ r ∈ range G.W.qG, solvers.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
/-- The price of heads (Whole.heading), with the number e in place of the sum of the terms euf. -/
def headed (G : Setting) (v : Gains) (n : ℕ) (e : ℝ) : ℝ := let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256)) + e
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
variable (δ : ℝ) (d : G.W.identity.Sig) (w : ℕ)
/-- The sum over the honest parties of the price at the hedged advantage of the forger. -/
def identity (A : Attacker T) (v : Gains) (N : ℕ) : ℝ := ∑ i, price G w v N δ (hedged G.W.identity (forger T i d A))
/-- The price of heads for an adversary with N messages, at the hedged advantages. -/
def heading (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  headed G v (2 * calls G w N) (identity T δ d w ((Whole.toRec T).run A) v N)
/-- The term Bound.whole at the hedged advantages. -/
def whole (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  keyed T c C' ld w A v N (fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0) (identity T δ d w A v N)
/-- The term Wide.terms at the hedged advantages. -/
def wide (C : Whole.Coding T) (full : Bool) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Wide.Both C) (v : Gains) (N : ℕ)
    (rest : (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → ℝ) (more : ℝ) : ℝ :=
  let B := (Wide.toWide C full).run A; let D := (Wide.toMat T).run B; let u := Wide.typedGains full v
  Wide.hidden v (56 * calls G w N) (keyed T c C' ld w D u N (fun r => rest ((Wide.planted T C' ld r).run B))
    (identity T δ d w D u N) + more + heading T δ d w D u N)
end
/-- The right side in the inner game on typed oracles, at the hedged advantages. -/
def termsMasked (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (y : Choice) (c : Win) (ld : Fin ρ.n) (A : Attacker (signer ρ W))
    (v : Gains) (N : ℕ) : ℝ := whole (signer ρ W) δ d (Share.work ρ) c C' ld A v N (masked C' y)
/-- The right side in the inner game on both hashes, at the hedged advantages. -/
def termsJoined (δ : ℝ) (d : W.identity.Sig) (w : Wire (setting ρ W)) (whole : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice)
    (c : Win) (A : Wide.Both (code w)) (v : Gains) (N : ℕ) : ℝ :=
  wide (signer ρ W) δ d (Share.work ρ) (code w) whole c C' ld A v N (fun B =>
    masked C' y (c = .weak) B (Wide.dealtGains whole (setting ρ W) (Share.work ρ) v N) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis _ C').run B) else 0) 0
/-- δ is at least 0 and bounds the chance that the signer gives up. -/
def Rarely (L : Scheme) (δ : ℝ) : Prop := 0 ≤ δ ∧ GivesUp L δ
/-- Under Rarely and Pos, for an adversary of the inner game that meets Hedged, the right sides with the terms euf and the
chances of the weak, released and strong wins are at most the new right sides. On both hashes Hedged is asked of the
program that toWide and toMat make of the adversary. -/
def Inner : Prop := Bound.Each fun _ W C' ld y => ∀ δ d c v N, Rarely W.identity δ → Pos v →
  (∀ A, v.Bounds Call.isOra A → Sends Call.isOra A N → Hedged A →
    Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N ∧ (Mldsa87.game _ c).chance A ≤ termsMasked δ d C' y c ld A v N) ∧
  ∀ w whole, Wired w → ∀ A, v.Bounds (Wide.hashes (code w)) A → Sends (Wide.hashes (code w)) A N →
    Hedged ((Wide.toMat _).run ((Wide.toWide (code w) whole).run A)) →
    Joined.terms w whole C' ld y c A v N 0 ≤ termsJoined δ d w whole C' ld y c A v N ∧
    (Wide.both (code w) whole (Mldsa87.game _ c).last).chance A ≤ termsJoined δ d w whole C' ld y c A v N

/-- The adversary of the forgery game on typed oracles, as an adversary of the inner game. -/
def fromTyped (A : Player (typed (signer ρ W)) (Output ρ W)) : Attacker (signer ρ W) := (toTyped ρ W).run ((down ρ W _).run A)
/-- The adversary of the forgery game on both hashes, as an adversary of the inner game. -/
def fromBoth {C : Whole.Coding (signer ρ W)} {whole : Bool} (A : Player (both C whole) (Output ρ W)) : Wide.Both C :=
  (toBoth C whole).run ((down ρ W _).run A)
section
variable (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
/-- The right side for the party h on typed oracles. -/
def onTyped (A : Player (typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked δ d C' y (claim weak) ld (fromTyped A) v (2 * N)
/-- The right side for the party h on both hashes. -/
def onBoth {w : Wire (setting ρ W)} {whole : Bool} (A : Player (both (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsJoined δ d w whole C' ld y (claim weak) (fromBoth A) v (2 * N)
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} {whole : Bool} (A : Player (both (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) δ d C' ld y weak (moved h A) v N
end

/-- Each adversary of the forgery game gives a program that meets Hedged in the inner game, also under the layer toRec. -/
def Faced : Prop := ∀ (ρ : Row) (W : World ρ.n), let P (B : Attacker (signer ρ W)) := Hedged B ∧ Hedged ((Whole.toRec _).run B)
  (∀ A, P (fromTyped A)) ∧ ∀ (C : Whole.Coding (signer ρ W)) whole A,
    P ((Wide.toMat _).run ((Wide.toWide C whole).run (fromBoth (C := C) (whole := whole) A)))
/-- Under Rarely and Pos, for an adversary with gains of at most v and at most N moves, the right sides of
Rime.Mldsa87.Statement.Claims are at most the new ones. -/
def Raised : Prop := Bound.Each fun ρ W C' ld y => ∀ δ d weak (v : Gains) N, Rarely W.identity δ → Pos v →
  (∀ A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → Model.onTyped C' ld y weak A v N ≤ onTyped δ d C' ld y weak A v N) ∧
  ∀ (w : Wire (setting ρ W)) whole (A : Player (both (code w) whole) _), v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N ∧
    (Wired w → Model.onFewest C' ld y weak A v N ≤ onFewest δ d C' ld y weak A v N)
/-- A claim on the adversaries and gains that meet P, as Each of Rime.Mldsa87.Statement.Claims, with the new right sides
and the premise Rarely. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (typed _) k False weak A ≤ onTyped δ d C' ld y weak A v N) ∧
    ∀ w, Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (both (code w) whole) k False weak A ≤ onBoth δ d C' ld y weak A v N ∧
      chance x (both (code w) whole) k True weak A ≤ onFewest δ d C' ld y weak A v N
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its moves are classical,
and its chance is that of its shadow. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- On both hashes, the win that counts the adversary's calls itself is at most the sum onFewest at the gains of qH
classical calls, for the adversary cut at that count. -/
def Printed : Prop := Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ whole A out, Sends Sum.isLeft A N →
  printed x (both (code w) whole) k True weak A ≤ onFewest δ d C' ld y weak (capped k out A) (Gains.counted k.qH) N

/-- The hedged forgers as quantum programs with counted calls: on typed oracles the one under toRec (Identity.Row has the
other), and on both hashes the two of them. -/
def Rows : Prop := ∀ G (T : Signer G) C' ld w i d, Keygen.Fit T C' ld w →
  let F := (toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d)); let M := Wide.toMat T; let R := Whole.toRec T
  Hop.Solver (R.comp F) Call.isOra (fun _ => false) (fun A => forger T i d (R.run A)) (fun _ => ((), (), (), ()))
    (fun _ => True) 1 (2 * work G w) False ∧ ∀ (C : Whole.Coding T) whole,
  Wide.Behind C whole (M.comp F) (fun _ => false) (fun A => forger T i d (M.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 2
    (2 * work G w + 1) ∧
  Wide.Behind C whole (M.comp (R.comp F)) (fun _ => false) (fun A => forger T i d (R.run (M.run A))) (fun _ => ((), (), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1)
/-- The claims together. -/
def Claims : Prop := Faced ∧ Raised ∧ Inner ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Rows
end Rime.Mldsa87.MaskedForm.Model.Identity
