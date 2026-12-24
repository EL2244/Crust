import Sylvanite.Spec.Uc.QClaimsMixLite
import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Math.Quantum.ThinSmall
/-! What the counts in the quantum claims mean for the programs whose advantages appear in the bounds. -/
namespace Sylvanite.Claim
open Final Final.QPrf Quantum Seeding Bridge Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) (T : Setting C N) (M : Reg Bytes)
  (K₁ K₂ : Type) [LinearOrder K₁] [LinearOrder K₂]

/-- `Uses`, `Frugal` and `FrugalM` count an experiment. The programs in the bounds run it on sorted lists. -/
structure OnLists : Prop where
  /-- Their queries to the PRF: forgery, forgery with all calls and the search for a password, and the two searches of
  POPRF and passwords. -/
  uses : ∀ (κ₁ : _ ↪ K₁) (κ₂ : M.D ↪ K₂) B size n ops e syms, U.Uses B size n ops e syms → ∀ m,
    (redPrf (U.play κ₁ κ₂ m B)).QBound syms ∧ U.Starts size ∧ ∀ k, Counts (U.body B k) n ops e syms
  frugal : ∀ (κ₁ : _ ↪ K₁) (κ₂ : M.D ↪ K₂) {G RG α} c (A : (Qrom M).Adv G RG α) n ops e syms,
    U.Frugal c A n ops e syms → ∀ m, (redPrf (U.playWith fun k L => Algo.den
      ((carve U.β U.E).algo (Carve.dom_dom _ M) κ₁ κ₂ m m (c k) L))).QBound syms
  stops : ∀ π J u (κ₁ : _ ↪ K₁) (κ₂ : _ ↪ K₂) {G RG α β} (B : RestS T M α) (A : (Qrom M).Adv G RG β) n ops e,
    U.FrugalM T π J u B A n ops e → ∀ V two (m : ℕ+),
      (redPrf (U.playWith (expRunG (u := u) T U.E U.read (standIn π) J κ₁ κ₂ V B two m))).QBound
        (e * P.nMain + (P.nChk + 1))
  /-- The table of strings with which the experiment starts. -/
  table : ∀ size, U.Starts size → ∀ A mat,
    ∀ o ∈ ((U.start A mat).run (semG fun _ => 0) {}).support, o.2.pub.length ≤ size
  /-- The later tables, and the operations on the register: five for each operation counted, beside the `a`
  instruments of the adversary; 27 in the searches. -/
  runs : ∀ (κ₁ : _ ↪ K₁) (κ₂ : M.D ↪ K₂) (c : SProg U.E Block M Bool) n ops e syms, Counts c n ops e syms → ∀ m L,
    let cut := carve U.β U.E
    (cut.ops (cut.dom_dom M) c).Tables ops ∧
    (Quantum.ops (CProg.runS (M := M.on _) κ₁ m (cut.ops (cut.dom_dom M) c)) L).Tables (L.length + ops) ∧
    ∀ a, c.Cost (fun | .inl (.inl (.inl (.act _))) => 1 | _ => 0) a →
      (cut.algo (cut.dom_dom M) κ₁ κ₂ m m c L).Cost (Sum.elim (fun _ => 1) fun _ => 0) (a + 5 * ops)
  searches : ∀ {Q₁ Q₂ Y β : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {W : Reg Q₁} {D : Finset Q₂}
    [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
    (κ₁ : W.D ↪ K₁) (κ₂ : D ↪ K₂) (c : MProg β R₁ R₂ W D 4 (Q₂ ⊕ Y) (SumR R₂ RY) Bool) ops,
    c.Cost (fun | .inl (.act _) => 0 | .inr (.inr _) => 0 | _ => 1) ops → ∀ syms,
    c.Cost (fun | .inr (.inr _) => 1 | _ => 0) syms → ∀ m₁ m₂ L,
    CProg.Tables (c.simE compileM []) ops ∧
    (Quantum.ops ((fun o => o.any (·.1)) <$> c.onList κ₁ m₁ []) L).Tables (L.length + ops) ∧
    ∀ a, c.Cost (fun | .inl (.act _) => 1 | _ => 0) a →
      (c.algo κ₁ κ₂ m₁ m₂ L).Cost (Sum.elim (fun _ => 1) fun _ => 0) (a + 27 * ops)

end Sylvanite.Claim
