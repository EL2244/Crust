import Graupel.Keygen.Joins.Statement.Sides
/-! # Resharing beside a second PRF: the steps -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Finset Function Common Common.Threshold
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))
abbrev Caller (L : Line) (γ : Key → kem.CT → Z → Key) := Issued L (kem.showing γ) → Prog _ (Calls (L := L) (kem := kem) (Z := Z)) Bool
/-- The tables of ek answer the calls for γ. -/
def byTables (ek : Seat L → (kem.showing γ).EK) : (y : StoreCall L kem.CT ⊕ Side L kem Z) → Prog (StoreCall L kem.CT) StoreCall.Ans (Calls y)
  | .inl x => call x | .inr (s, c, z) => pure ((ek s).2 c z)
/-- B is B' on keys with no tables, with the calls for γ answered by the tables. -/
def Reads (B : Issued L (kem.showing γ) → Prog (StoreCall L kem.CT) StoreCall.Ans Bool) (B' : Caller L γ) : Prop :=
  ∀ k : AfterKeygen.Rings L (kem.showing γ), B (issued C k) = (B' (issued C (bare k.1, k.2))).via (byTables k.1)
/-- The counts that Ladder asks. -/
def Few (B : Caller L γ) (d : ℕ) : Prop := ∀ back x, let p := (toKems F C back).run B x
  Law.Calls (· matches .enc _) p (2 ^ 40) ∧ Law.Calls (· matches .dec ..) p (2 ^ 40 + d) ∧ ∀ s, Law.Calls (KemCall.toward s) p (most C s)
abbrev Always (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (Z : Type) (γ : Key → kem.CT → Z → Key), Prims E L (kem.showing γ).CT →
    Finset (Seat L) → Prop) : Prop := ∀ E L kem Z γ F C, p E L kem Z γ F C
def Tables : Prop := Always fun _ _ _ _ _ F C =>
  (∀ A, Reads C (AfterKeygen.caller F C (answered A)) ((passing (AfterKeygen.toStores F C)).run (blind A))) ∧
  ∀ n A, Reads C ((Generated.onReal F C n).stores.run (answered A)) ((passing (Generated.onReal F C n).stores).run (blind A))
def Counts : Prop := Always fun _ _ _ _ _ F C => ∀ d,
  (∀ A, (∀ i, Law.Calls Sum.isRight (A i) d) → Few F C ((passing (AfterKeygen.toStores F C)).run (blind A)) d) ∧
  ∀ n A, (∀ i, Law.Calls Sum.isRight (A i) d) → Few F C ((passing (Generated.onReal F C n).stores).run (blind A)) d
def Middle : Prop := Always fun _ L kem _ γ F C => ∀ B B', Reads C B B' →
  (kems L (kem.showing γ) true).chance ((toKem F C).run B) ≤ (prfs F false).chance ((toPrf F C 4).run B) +
    ∑ back, ((kems L kem true).chance ((toKems F C back).run B') - (kems L kem false).chance ((toKems F C back).run B') +
      advantage (both F) ((toBoth F C back).run B' ()))
end Graupel.Reshare.Joins.Sides
