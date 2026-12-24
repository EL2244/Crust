import Common.Hops.Statement.Solver
import Rime.Proof.Bound.Statement.Terms
import Rime.Proof.KeyGeneration.PrfSpec
import Rime.Proof.KeyGeneration.ShellSpec
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Common Rime.Keygen Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
def atop (G : Setting) (w c w' : ℕ) : ℕ := work G w * (work G w + width G + 1) * c + 2 * w'
def Written (k : ℕ) (d : Option Table × Core.Cover) : Prop := d.1 = none ∧ {y | d.2 y ≠ none}.encard ≤ k
def Cells {P : Type} {V : P → Type} (k : ℕ) (d : (p : P) → Option (V p)) : Prop := {p | d p ≠ none}.encard ≤ k
def Msis {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((toDealt T C' ld r).comp (Sess.toMsis T C')) Call.isOra (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((toDealt T C' ld r).run A)) (fun s => (s.1.2.1.data, ())) (·.1.Fits ld) (width G)
    (atop G w 1 w) True
def RowsKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver ((Shell.toEuf T).comp (toSigner G.W.identity i)) Call.isOra (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) (fun _ => ((), ())) (fun _ => True) 1 (work G w) False) ∧
  (∀ c j i, Solver ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  ∀ c i, Solver ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i)) Call.isOra (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1) False

def RowsOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Open.signer ℓ W; let w := Sess.work ℓ; let D := toDealt T C' ld r; let L := Sess.toTries C'
  let J := Core.Single.toIdeal ℓ W mark; let F := Core.Single.frame ℓ W (leastM ℓ) x.tries; let k := width (Open.setting ℓ W)
  let own (n : ℕ) := atop (Open.setting ℓ W) w 2 (w + (2 ^ ℓ.n + 1) * n); let cells := (ℓ.K + 5) * W.qC
  (∀ weak, Solver (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) Call.isOra (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (s.1.2.1.data, s.2.1.kept.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells cells d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own ((ℓ.K + 1) * (9 * (x.tries + 1)))) True) ∧
  Solver (D.comp (L.comp (J.comp (Core.toSis F)))) Call.isOra (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (s.1.2.1.data, s.2.1.kept.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells cells d.2.1 ∧ Written F.na d.2.2.2) k (own ((ℓ.K + 1) * (16 * (x.tries + 1)))) True ∧
  Msis T w C' ld r ∧
  (∀ weak, Solver (D.comp (L.comp (Sess.toStreams ℓ W weak))) Call.isOra (fun _ => false)
    (fun A => (Sess.toStreams ℓ W weak).run (L.run (D.run A))) (fun s => (s.1.2.1.data, s.2.1.kept.cells, ()))
    (fun d => d.1.Fits ld ∧ Cells cells d.2.1) k (own (16 * ℓ.K + 7)) False) ∧
  ∀ j, Solver (D.comp ((Sess.toForge C').comp (toSigner W.identity j))) Call.isOra (fun _ => false)
    (fun A => (toSigner W.identity j).run ((Sess.toForge C').run (D.run A))) (fun s => (s.1.2.1.data, (), ())) (·.1.Fits ld) k
    (atop (Open.setting ℓ W) w 1 w) False
def RowsMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Share.work ρ; let D := toDealt T C' ld r; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := atop (Masked.setting ρ W) w 2 (w + 3 * ((ρ.K + 1) * n))
  (∀ weak, Solver (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) Call.isOra (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own (9 * (x.tries + 1))) True) ∧
  Solver (D.comp (L.comp (J.comp (Core.toSis F)))) Call.isOra (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written F.na d.2.2.2) k (own (16 * (x.tries + 1))) True ∧
  Msis T w C' ld r

def Asks (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (n : ℕ → ℕ) : Prop :=
  ∀ A N, Sends o A N → ∀ i, Law.Calls (fun _ => true) (F A i) (n N)
def AsksKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  (∀ i, Asks (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) Call.isOra (· + 4)) ∧
  (∀ c j i, Asks (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n) ∧
  ∀ c i, Asks (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) Call.isOra n
def AsksOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (r : ℕ) : Prop :=
  let D := toDealt (Open.signer ℓ W) C' ld r
  (∀ weak, Asks (fun A => (Sess.toStreams ℓ W weak).run ((Sess.toTries C').run (D.run A))) Call.isOra
    fun N => 2 * ℓ.K * (2 ^ ℓ.n * (N + 4) + 2)) ∧
  ∀ j, Asks (fun A => (toSigner W.identity j).run ((Sess.toForge C').run (D.run A))) Call.isOra (· + 6)
def FlatKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Flat (toDealt T C' ld r).ν ∧ Flat (Shell.toEuf T).ν ∧ (∀ c, Flat (toKem T c C' ld).ν ∧ Flat (toPrf T c C' ld).ν) ∧
  Flat (Sess.toMsis T C').ν ∧ (∀ i : HiddenKey G, Flat (toKey G.W.prf i).ν) ∧ (∀ i : HonestParty G, Flat (toSigner G.W.identity i).ν) ∧
  (∀ j (i : Fin G.W.qRun), Flat (toPair G.W.kem (G.n ^ 2) j i).ν) ∧ ∀ F w, Flat (Core.toKey F w).ν ∧ Flat (Core.toSis F).ν
end Rime.Bound
