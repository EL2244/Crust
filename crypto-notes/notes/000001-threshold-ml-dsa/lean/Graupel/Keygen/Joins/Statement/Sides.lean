import Graupel.Keygen.Joins.Statement.Resharing
/-! # Resharing after the ideal key generation, when a second PRF reads the secrets of capsules

Let a second protocol use the ML-KEM keys of the machines, through a PRF γ at labels of its own. The adversary may ask for γ under the secret
that any machine gets from any capsule, also from a capsule that an honest party made in a move. The classical bounds at a release of
IdealKeygen.Resharing.Costs and Reshare.Strong.Statement.Generated still hold, with four terms in place of those on ML-KEM and on the PRF
under secrets of capsules. Two are on ML-KEM, and two on the PRF of resharing and γ as one function under up to 2 ^ 40 keys, which no claim
takes down to one key. These are small only if the labels of both never meet. The game is theirs, for a scheme whose encapsulation key
carries the table of γ. The adversary reads this table by d calls alone, and each counts as one more decapsulation. As in that
game, a refused command to reshare toward a committee that is not sound can end the protection of the key. -/
noncomputable section
namespace Graupel.Reshare
/-- The same scheme, where the encapsulation key carries the values of γ under the secret of each capsule. No step reads them. -/
@[reducible] def Kem.showing (kem : Kem) {Z : Type} (γ : Key → kem.CT → Z → Key) : Kem :=
  { kem with
    EK := kem.EK × (kem.CT → Z → Key)
    keygen := kem.keygen.map fun k => ((k.1, fun c => γ (kem.decaps k.2 c) c), k.2)
    encaps e := kem.encaps e.1
    encode e := kem.encode e.1 }
end Graupel.Reshare
namespace Graupel.Reshare.Joins.Sides
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Tamper.Release (Opens)
open IdealKeygen (Correct)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))

/-! ## The adversary -/
variable (L kem Z) in
/-- A call for γ names the machine, the capsule and the label. -/
abbrev Side := Seat L × kem.CT × Z
/-- The keys without the tables. -/
def bare (ek : Seat L → (kem.showing γ).EK) : Seat L → (kem.showing γ).EK := fun s => ((ek s).1, 0)
abbrev Asking (α : Type) := Given F → Prog (AfterKeygen.Call F ⊕ Side L kem Z) (Two (AfterKeygen.Reply F) fun _ => Key) α
variable {F} in
/-- A, which is shown no table. -/
def blind (A : Asking F α) : Asking F α := fun y => A ((y.1.1, bare y.1.2), fun s => (y.2 s).map fun u => (u.1, u.2.1, bare u.2.2))
variable {F} in
/-- **The adversary of the game of resharing**, whose calls for γ the tables answer. -/
def answered (A : Asking F α) : Given F → Prog (AfterKeygen.Call F) (AfterKeygen.Reply F) α := fun y =>
  (blind A y).via fun | .inl x => call x | .inr (s, c, z) => pure ((y.1.2 s).2 c z)
/-- A layer that also passes on the calls X. -/
def passing {I I' Q Q' X β β' : Type} {R : Q → Type} {R' : Q' → Type} (P : Layer I R β I' R' β') :
    Layer I (Two R fun _ : X => Key) β I' (Two R' fun _ : X => Key) β' :=
  let up : (y : Q' ⊕ P.Z) → Prog ((Q' ⊕ X) ⊕ P.Z) (Two (Two R' fun _ => Key) P.V) (Two R' P.V y) := fun
    | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)
  { σ := P.σ, Z := P.Z, V := P.V, ν := P.ν, first i := (P.first i).via up, last a s := (P.last a s).via up
    host := fun | .inl x, s => (P.host x s).via up | .inr y, s => (·, s) <$> call (Sum.inl (Sum.inr y)) }

/-! ## The solvers -/
abbrev Calls := Two (StoreCall.Ans (L := L) (CT := kem.CT)) fun _ : Side L kem Z => Key
/-- The reduction to ML-KEM at level 3, and on the way back at level 4, where it wins if the caller loses. -/
def toKems (back : Bool) : Layer (Issued L (kem.showing γ)) (Calls (L := L) (kem := kem) (Z := Z)) Bool (Seat L → kem.EK)
    (KemCall.Ans (L := L) (CT := kem.CT)) Bool := let level := if back then 4 else 3
  { σ := AfterKeygen.Rings L (kem.showing γ) × Vault L kem.CT, Z := PrfAsk L kem.CT, V := PrfAsk.Ans, ν c := c.2.dist
    first ek := (fun k => let k' := (fun s => (if s ∈ C then (k.1 s).1 else ek s, 0), k.2); (issued C k', k', Vault.start (kem := kem.showing γ) C level k.2)) <$>
      closed (rings L (kem.showing γ))
    host := fun
      | .inl x, s => (fun y => (y.1, s.1, y.2)) <$> vault F C level false ⟨s.1.1, fun d => call (Sum.inl (KemCall.enc d)),
          fun d c => call (Sum.inl (KemCall.dec d c)), fun n _ x => call (Sum.inr (n, x))⟩ x s.2
      | .inr (d, c, z), s => (fun k => (γ k c z, s)) <$>
          if d ∈ C then pure (kem.decaps (s.1.2 d).dk c) else call (Sum.inl (KemCall.dec d c))
    last b s := pure (if back then !sound b s.2 else fitting b s.2) }
/-- The PRF of resharing and γ under one uniform key for each capsule, or independent random functions. -/
abbrev Both (kem : Kem) (Z : Type) := kem.CT × (PrfIn kem.CT ⊕ Z)
abbrev Both.Ans (c : Both kem Z) : Type := Two PrfIn.Ans (fun _ => Key) c.2
def both : Bool → Game Unit (Both.Ans (kem := kem) (Z := Z)) Bool
  | true => .on (V := fun _ : kem.CT => Key) (fun _ => unif Key) (pure ((), ())) (fun
      | (c, .inl x), u => (fun k => (F.prf k x, u)) <$> call c | (c, .inr z), u => (fun k => (γ k c z, u)) <$> call c) fun b _ => pure b
  | false => .on (V := Both.Ans) (fun | (_, .inl x) => x.dist | (_, .inr _) => unif Key) (pure ((), ())) (fun c u => (·, u) <$> call c)
      fun b _ => pure b
/-- The reduction to this problem at level 4. On the way back it asks for γ alone. -/
def toBoth (back : Bool) : Layer (Issued L (kem.showing γ)) (Calls (L := L) (kem := kem) (Z := Z)) Bool Unit
    (Both.Ans (kem := kem) (Z := Z)) Bool :=
  { σ := AfterKeygen.Rings L (kem.showing γ) × Vault L kem.CT, Z := PrfAsk L kem.CT, V := PrfAsk.Ans, ν c := c.2.dist
    first _ := (fun k => let k' := (bare k.1, k.2); (issued C k', k', Vault.start (kem := kem.showing γ) C 4 k.2)) <$> closed (rings L (kem.showing γ))
    host := fun
      | .inl x, s => (fun y => (y.1, s.1, y.2)) <$> vault F C 4 false (means s.1 fun n _ x => match n, back with
          | .capsule c, false => call (Sum.inl (c, Sum.inl x)) | n, _ => call (Sum.inr (n, x))) x s.2
      | .inr (d, c, z), s => (·, s) <$> if (d, c) ∈ s.2.caps then call (Sum.inl (c, Sum.inr z)) else pure (γ (kem.decaps (s.1.2 d).dk c) c z)
    last b s := pure (sound b s.2) }
/-- The four terms for the caller B of the stores, where k prices a caller of ML-KEM. -/
def sides (k : ((Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool) → ℝ)
    (B : Issued L (kem.showing γ) → Prog _ (Calls (L := L) (kem := kem) (Z := Z)) Bool) : ℝ :=
  ∑ back, (k ((toKems F C back).run B) + advantage (both F) ((toBoth F C back).run B ()))
/-- The terms on the hash and the PRF that stay, for the search p and the solvers q, with the terms k. -/
def outer (k : ℝ) (p : Common.Closed (Option (Hashed E L × Hashed E L))) (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) : ℝ :=
  collision F p + k + ∑ level ∈ {1, 2, 5, 6}, advantage (prfs F) (q level)

/-- The terms kemTerms of Resharing, with d more decapsulations. -/
def kemTerms (d : ℕ) : Set (((Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool) → ℝ) :=
  {fun B => max 0 ((kems L kem true).chance B - (kems L kem false).chance B)} ∪
    Set.range fun (ρ : Rates kem) B => rungs B (most C) (2 ^ 40) (2 ^ 40 + d) ρ.δ ρ.δ' ρ.γ

/-! ## The bounds -/
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (ε : ℝ)
/-- The bound for plain forgery, where u forms the term outside the powers from the search and the solvers. -/
def plain (u : (Issued L (kem.showing γ) → Prog _ (Calls (L := L) (kem := kem) (Z := Z)) Bool) → Common.Closed (Option (Hashed E L × Hashed E L)) →
    (ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) → ℝ) (A : Asking F (Forgery (types L (kem.showing γ).EK))) (qH M : ℕ) : ℝ :=
  let A' := answered A
  bound (calls qH M) ε (u ((passing (AfterKeygen.toStores F C)).run (blind A)) ((AfterKeygen.toCollision F C).run A' ()) fun level =>
      (toPrf F C level).run (AfterKeygen.caller F C A') ())
    (AfterKeygen.Solver.staying F C A' + x ((AfterKeygen.Solver.generator F C).run A' ()))
    (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F C).run A'))
/-- The bound by points. -/
def points (u : (Issued L (kem.showing γ) → Prog _ (Calls (L := L) (kem := kem) (Z := Z)) Bool) → Common.Closed (Option (Hashed E L × Hashed E L)) →
    (ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) → ℝ) (n : ℕ) (A : Asking F (Strong.Many L (kem.showing γ).EK)) (qH M : ℕ) : ℝ :=
  let S := Generated.onReal F C n; let A' := answered A
  S.terms A' x y (u ((passing S.stores).run (blind A)) (S.collision.run A' ()) fun level => (S.prf C level).run A' ())
    (bound (calls (qH + 11 * n) M) ε)
/-- **Unforgeability beside γ, plain and by points.** -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (Z : Type) (γ : Key → kem.CT → Z → Key) (F : Prims E L (kem.showing γ).CT) C,
  ∀ x ∈ generatorTerms, ∀ y ∈ Turns.Keys.classicalTerms, ∀ d, ∀ k ∈ kemTerms C d, ∀ (ε : ℝ) (qH M : ℕ), Fits C → 0 ≤ ε → Correct E ε →
  let u B := outer F (sides F C k B)
  (∀ A, (∀ i, Law.Calls Sum.isRight (A i) d) → AfterKeygen.Bounded F (answered A) qH M → AfterKeygen.forge F C Opens (answered A) ≤ plain F C x y ε u A qH M) ∧
  ∀ n A, (∀ i, Law.Calls Sum.isRight (A i) d) → Strong.Bounded (AfterKeygen.isOracle F) (answered A) qH M n →
    Generated.forge F C Opens (answered A) ≤ points F C x y ε u n A qH M
end Graupel.Reshare.Joins.Sides
