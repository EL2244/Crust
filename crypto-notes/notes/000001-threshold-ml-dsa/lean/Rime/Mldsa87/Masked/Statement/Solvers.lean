import Common.Hops.Statement.LastCall
import Rime.Mldsa87.Masked.Statement.Terms
import Rime.Mldsa87.Proof.KeyGeneration.PrfSpec
import Rime.Mldsa87.Proof.KeyGeneration.ShellSpec
/-! # The masked form at ML-DSA-87: the reductions as quantum programs

A row here is a claim on one reduction, and not a row of parameters. It names the reduction's layer, the data that it
reads at an oracle call with a cap on them, its calls for one call, and its own calls for one message. A row counts
calls and no gates. Its content lies in the text of the layer that it names, since a layer that ignores the adversary
can meet the same counts. Private oracles stand for private random functions, and data are read in superposition. A
private call returns a whole value, which may be longer than one block of a hash, and Flat says that its law is
uniform on a finite type. A quantum program is chosen after the instance of its problem. The counts are loose. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Some routine for an oracle call has a path that calls y. -/
def Reached {Y : Type} {U : Y → Type} (o : Q → Bool) (ans : T → (x : Q) → Prog Y U (R x)) (y : Y) : Prop :=
  ∃ t x, o x ∧ ¬ Law.Calls (fun z => decide (z = y)) (ans t x) 0
/-- The reduction F is the run of the layer L. Its routine for an oracle call reads data alone and makes at most k calls.
Around a quantum adversary it is a quantum program P with that adversary's quantum calls and layers, whose data meet
fits and which makes at most w (N + 2) + k h classical calls that go to private oracles or that o' marks. Its other calls, such as queries to sign or to
decapsulate, are not in this count. If adds holds, a routine makes at most one call of the
problem's hash, and P has the law of a program B of the usual model with 2 k - 1 calls for a quantum call and 2 k - 1
layers for a layer. This holds for each code by type that is one to one on the adversary's answers and on the values
that routines reach. This form has the limits of Common.Hop.Solver: it hides the routine and asks nothing of private
oracles, which Sides shows uniform. -/
def Solver (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k w : ℕ) (adds : Prop) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (adds → ∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) 1) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (adds → ∀ code : (β : Type) → β → A.S.V, (∀ x, o x → Injective (code (R x))) →
      (∀ y, Reached o ans y → Injective (code (Two R' L.V y))) → A.Usual o (fun x => code (R x)) q d h →
      ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V) (side : ∀ z, L.V z → A.S.V),
        let enc := Hop.codes (fun y => code (R' y)) side
        (∀ y, Reached o ans y → m y ∧ Injective (enc y)) ∧
        B.Meets (fun _ => false) (Once (decide <| Reached o ans ·) fun y r => e (enc y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel (P.tree ()).skel ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Two R' L.V y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
        ∀ (ν : ∀ y, PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true)
/-- The own calls of a step of toDealt, over a layer with c calls for a call and w' own calls for a message. -/
def atop (G : Setting) (w c w' : ℕ) : ℕ := work G w * (work G w + width G + 1) * c + 2 * w'
/-- The data hold no whole table of the hash and at most k programmed points. -/
def Written (k : ℕ) (d : Option Constants.Table × Core.Cover) : Prop := d.1 = none ∧ {y | d.2 y ≠ none}.encard ≤ k
/-- The data hold at most k stored values. -/
def Cells {P : Type} {V : P → Type} (k : ℕ) (d : (p : P) → Option (V p)) : Prop := {p | d p ≠ none}.encard ≤ k
/-- The row of MSIS in run r, for a signer whose step makes at most w calls. -/
def Msis {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((toDealt T C' ld r).comp (Sess.toMsis T C')) Call.isOra (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((toDealt T C' ld r).run A)) (fun s => (s.1.2.1.data, ())) (·.1.Fits ld) (width G)
    (atop G w 1 w) True
/-- The rows of the identity keys, and of ML-KEM-1024 and F in run r. -/
def RowsKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver ((Shell.toEuf T).comp (toSigner G.W.identity i)) Call.isOra (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) (fun _ => ((), ())) (fun _ => True) 1 (work G w) False) ∧
  (∀ c j i, Solver ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  ∀ c i, Solver ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i)) Call.isOra (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1) False

/-- The rows of MLWE, SelfTargetMSIS and MSIS in run r. -/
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

/-- For N messages the reduction F makes at most n(N) calls of its problem's oracle, where n is a function. -/
def Asks (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (n : ℕ → ℕ) : Prop :=
  ∀ A N, Sends o A N → ∀ i, Law.Calls (fun _ => true) (F A i) (n N)
/-- The counts of signatures under an identity key, of decapsulations and of calls of F. -/
def AsksKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  (∀ i, Asks (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) Call.isOra (· + 4)) ∧
  (∀ c j i, Asks (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n) ∧
  ∀ c i, Asks (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) Call.isOra n
/-- Each law is uniform on a finite type. -/
def Flat {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Prop := ∀ z, ∃ (_ : Fintype (V z)) (_ : Nonempty (V z)), ν z = unif (V z)
/-- The private oracles of the layers of key generation, of MSIS and of the ideal box are uniform. A composed layer has
the private oracles of its parts. -/
def FlatKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Flat (toDealt T C' ld r).ν ∧ Flat (Shell.toEuf T).ν ∧ (∀ c, Flat (toKem T c C' ld).ν ∧ Flat (toPrf T c C' ld).ν) ∧
  Flat (Sess.toMsis T C').ν ∧ (∀ i : HiddenKey G, Flat (toKey G.W.prf i).ν) ∧ (∀ i : HonestParty G, Flat (toSigner G.W.identity i).ν) ∧
  (∀ j (i : Fin G.W.qRun), Flat (toPair G.W.kem (G.n ^ 2) j i).ν) ∧ ∀ F w, Flat (Core.toKey F w).ν ∧ Flat (Core.toSis F).ν
end Rime.Mldsa87.MaskedForm.Bound
