import Rime.Proof.ClosedClaims
import Rime.Statement.Identity
/-! # Rime: the bounds with identity keys under EUF-CMA of the hedged signer

The right sides are those of the game's claims, with each sum of terms euf replaced by the sum of the prices at the
hedged advantage of the forger. δ bounds the chance that the signer of identity keys gives up, and d is the signature
that a forger returns when it has none. The closed form adds 2 n ((2 N + 4) δ + (1 + qRun / 2^22) ε) to each party's
terms. -/
open Common.Hop Rime.Bound Rime.Encoding Rime.Model.Closed
noncomputable section
namespace Rime.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Identity
variable {ρ : Row} {W : World ρ.n}

section
variable {G : Setting} (T : Signer G)
def keyed (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Rime.Attacker T) (v : Gains) (N : ℕ) (x : ℕ → ℝ) (e : ℝ) : ℝ :=
  let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + e
      + ∑ r ∈ range G.W.qG, solvers.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
def headed (G : Setting) (v : Gains) (n : ℕ) (e : ℝ) : ℝ := let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256)) + e
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
variable (δ : ℝ) (d : G.W.identity.Sig) (w : ℕ)
def identity (A : Rime.Attacker T) (v : Gains) (N : ℕ) : ℝ := ∑ i, price G w v N δ (hedged G.W.identity (forger T i d A))
def heading (A : Rime.Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  headed G v (2 * calls G w N) (identity T δ d w ((Whole.toRec T).run A) v N)
def whole (c : Win) (C' : PieceSet G) (ld : Party G) (A : Rime.Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  keyed T c C' ld w A v N (fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0) (identity T δ d w A v N)
def wide (C' : PieceSet G) (ld : Party G)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ)
    (c : Win) (A : Wide.Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  keyed T c C' ld w ((Wide.toMat T).run A) (v.under (· + 1) 0) N (fun r => let B := (Wide.planted T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0)
    (identity T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N)
end
def termsMasked (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (y : Choice) (c : Win) (ld : Fin ρ.n) (A : Rime.Attacker (signer ρ W))
    (v : Gains) (N : ℕ) : ℝ := whole (signer ρ W) δ d (Share.work ρ) c C' ld A v N (masked C' y)
def termsOpen {ℓ : Line} {W : World ℓ.n} (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (Open.setting ℓ W)) (y : Choice) (c : Win)
    (ld : Fin ℓ.n) (A : Rime.Attacker (Open.signer ℓ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole (Open.signer ℓ W) δ d (Sess.work ℓ) c C' ld A v N (opened C' y)
/-- δ is at least 0 and bounds the chance that the signer gives up. -/
def Rarely (L : Scheme) (δ : ℝ) : Prop := 0 ≤ δ ∧ GivesUp L δ
def Inner : Prop :=
  (EachOpen fun _ W C' ld y => ∀ δ d c A v N, Rarely W.identity δ → Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → Hedged A →
    Bound.termsOpen solvers C' y c ld A v N ≤ termsOpen δ d C' y c ld A v N ∧ (Rime.game _ c).chance A ≤ termsOpen δ d C' y c ld A v N) ∧
  EachMasked fun _ W C' ld y => ∀ δ d c A v N, Rarely W.identity δ → Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → Hedged A →
    Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N ∧ (Rime.game _ c).chance A ≤ termsMasked δ d C' y c ld A v N

def fromTyped (A : Player (typed (signer ρ W)) (Output ρ W)) : Rime.Attacker (signer ρ W) := (toTyped ρ W).run ((down ρ W _).run A)
def fromBytes {C : Whole.Coding (signer ρ W)} {whole : Bool} (A : Player (bytes C whole) (Output ρ W)) : Rime.Attacker (signer ρ W) :=
  (Whole.toTyped C whole).run ((toBytes C whole).run ((down ρ W _).run A))
def fromBoth {C : Whole.Coding (signer ρ W)} (A : Player (both C) (Output ρ W)) : Wide.Attacker (signer ρ W) :=
  (Wide.toWide C).run ((toBoth C).run ((down ρ W _).run A))
section
variable (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
def onTyped (A : Player (typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked δ d C' y (claim weak) ld (fromTyped A) v (2 * N)
def onBytes {w : Wire (setting ρ W)} {whole : Bool} (A : Player (bytes (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let u := v.under (Whole.weight whole) 0
  zero W v N + (termsMasked δ d C' y (claim weak) ld (fromBytes A) u (2 * N) +
    heading (signer ρ W) δ d (Share.work ρ) (fromBytes A) u (2 * N))
def onBoth {w : Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + Wide.hidden v (30 * calls (setting ρ W) (Share.work ρ) (2 * N))
    (wide (signer ρ W) δ d (Share.work ρ) C' ld (masked C' y) (claim weak) (fromBoth A) v (2 * N) +
      heading (signer ρ W) δ d (Share.work ρ) ((Wide.toMat _).run (fromBoth A)) (v.under (· + 1) 0) (2 * N))
def onFewest {w : Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) δ d C' ld y weak (moved h A) v N
end

def Faced : Prop := ∀ (ρ : Row) (W : World ρ.n), let P (B : Rime.Attacker (signer ρ W)) := Hedged B ∧ Hedged ((Whole.toRec _).run B)
  (∀ A, P (fromTyped A)) ∧ ∀ C : Whole.Coding (signer ρ W), (∀ whole A, P (fromBytes (C := C) (whole := whole) A)) ∧
    ∀ A, P ((Wide.toMat _).run (fromBoth (C := C) A))
def Raised : Prop := EachMasked fun ρ W C' ld y => ∀ δ d weak (v : Gains) N, Rarely W.identity δ → Pos v →
  (∀ A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → Model.onTyped C' ld y weak A v N ≤ onTyped δ d C' ld y weak A v N) ∧
  ∀ w : Wire (setting ρ W), (∀ whole (A : Player (bytes (code w) whole) _), v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    Model.onBytes C' ld y weak A v N ≤ onBytes δ d C' ld y weak A v N) ∧
  ∀ A : Player (both (code w)) _, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N ∧
    (Wired w → Model.onFewest C' ld y weak A v N ≤ onFewest δ d C' ld y weak A v N)
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (typed _) k False weak A ≤ onTyped δ d C' ld y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (bytes (code w) whole) k False weak A ≤ onBytes δ d C' ld y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (both (code w)) k False weak A ≤ onBoth δ d C' ld y weak A v N ∧
      chance x (both (code w)) k True weak A ≤ onFewest δ d C' ld y weak A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Printed : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ A out, Sends Sum.isLeft A N →
  printed x (both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (capped k out A) (Gains.counted k.qH) N

section
open Rime Rime.Model.Closed
/-- The hedged forger of party i's identity key, from key generation. -/
def hedgedForger (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Rime.Inner ρ W) := forger (signer ρ W) i d (keyStage B)
/-- The hedged forger of party i's identity key, from the check of recovery data against the heads. -/
def hedgedForgerHeads (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Rime.Inner ρ W) :=
  forger (signer ρ W) i d ((Whole.toRec (signer ρ W)).run (keyStage B))
structure Covers (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Rime.Inner ρ W) (ε : ℝ)
    (a : Advantages) : Prop where
  identity : ∑ i, hedged W.identity (hedgedForger i d B) + ∑ i, hedged W.identity (hedgedForgerHeads i d B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo + ε ≤ a.last r
/-- What the step to the hedged notion adds, for two forgers of each key. -/
def added (ρ : Row) (W : World ρ.n) (N : ℕ) (δ ε : ℝ) : ℝ := 2 * ρ.n * ((2 * N + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
def Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w (A : Player (both (code w)) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (direct A) ε a → chance x _ k False weak A ≤ Closed.side ρ W weak ε a + added ρ W N δ ε
end
def Rows : Prop := ∀ G (T : Signer G) C' ld w i d, Keygen.Fit T C' ld w →
  let F := (toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d)); let M := Wide.toMat T; let R := Whole.toRec T
  Solver (R.comp F) Call.isOra (fun _ => false) (fun A => forger T i d (R.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 1
    (2 * work G w) False ∧
  Solver (M.comp F) Wide.mark (fun _ => false) (fun A => forger T i d (M.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 2
    (2 * work G w + 1) False ∧
  Solver (M.comp (R.comp F)) Wide.mark (fun _ => false) (fun A => forger T i d (R.run (M.run A))) (fun _ => ((), (), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1) False
def Claims : Prop := Faced ∧ Raised ∧ Inner ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Closed ∧ Rows
end Rime.Model.Identity
