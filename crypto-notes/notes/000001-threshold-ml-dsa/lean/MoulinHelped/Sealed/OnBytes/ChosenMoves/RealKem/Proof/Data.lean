import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
/-! # The games of ChosenMoves/Proof/Plan, for other laws of ciphertexts and secrets that are known from the start -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} {W : Wire G}

/-- The law of the cell for given coins, the law of a ciphertext to each party, and the secret that the adversary may know for a ciphertext. -/
class Data where (made : ℕ → Short → PMF Ct) (sent : ℕ → PMF Ct) (opens : ℕ → Ct → Option Short)
variable [Data]
def Extra.law : (c : Extra G) → PMF c.Ans
  | .base x => x.law | .echo .. => unif _ | .mark .. => unif _ | .sent _ _ _ j => Data.sent j | .made j m => Data.made j m | .secret .. => unif _
  | .flow .. => unif _ | .off .. => unif _ | .wide .. => unif _ | .run .. => unif _ | .half .. => unif _ | .source .. => unif _
  | .pad .. => unif _ | .slip .. => unif _
def known (G : Setup) : List ((Party G × Ct) × Short) := (Finset.univ.filter fun y : (Party G × Ct) × Short => Data.opens y.1.1 y.1.2 = some y.2).toList
theorem mem_known {j : Party G} {c k} : ((j, c), k) ∈ known G ↔ Data.opens j c = some k := by simp [known]
def belowLaw (G : Setup) : (z : (Cell G ⊕ Extra G) ⊕ Ora) → PMF (Below G z) := laws (laws Cell.law Extra.law) Ora.law
def staged (G : Setup) (guard hid ideal loose apart : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { keys := K, learnt := known G })) <$> sample (unif (Keys G))) (mid guard hid ideal loose) fun b s => pure (b && decide (apart → s.Apart))
abbrev tables (G : Setup) := staged G false false false false false
abbrev logged (G : Setup) := staged G false false false false true
abbrev guarded (G : Setup) := staged G true false false false true
/-- The guarded game, lost also once a context clashes with a key run. -/
def careful (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { keys := K, learnt := known G })) <$> sample (unif (Keys G))) (mid true false false false) fun b s => pure (b && decide (s.Apart ∧ ¬ s.Clash))
abbrev flowing (G : Setup) := staged G true true false false true
abbrev shut (G : Setup) := staged G true true true false true
abbrev veiled (G : Setup) := staged G true true true true true
def atFirst (W : Wire G) : Deeds G (Start W × Books W) := (fun r => (r.1, { r.2 with learnt := known G })) <$> ChosenMoves.atFirst W
def first (W : Wire G) (same : Bool := false) : Calls G (Start W × Books W × Dict G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve (translate same) {}
def unlayerBy (W : Wire G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Move.Reply (G := G)) Win where
  σ := (Books W × Dict G) × Shelf G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.law
  first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (first W).serve route {}
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
  last f s := Prod.fst <$> (lastBy pick f s.1.2).serve route s.2
def booksBy (W : Wire G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Call.Ans (G := G)) Win where
  σ := Books W × Dict G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (first W)
  host x s := alone (front x s)
  last f s := alone (lastBy pick f s.2)
def lazilyBy (G : Setup) (ver : α → State G → X Bool) (late : Bool) : Game Unit (Call.Ans (G := G)) α :=
  .on (belowLaw G) (pure ((), GameState.init, {}, [])) (lazyHost late) fun o s => down (ver o s.1.2)

/-! ## The steps that carry over -/
def ToLogged : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M (m : ℕ) (ε : ℝ), Mono v → v.Bounds Svc.marked B → Tame B M →
  Law.Calls (· matches .wish _ (.send ..)) (B ()) m → 0 ≤ ε → (∀ j ∉ G.corrupt, ∀ c, Data.sent (j : Party G) c ≤ .ofReal ε) →
  (tables G).chance B ≤ (logged G).chance B + v.collide 1 (own G M) (1 / 2 ^ 496) + m * (M * G.n) * ε
def ToGuarded : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (fin : α → Seats W → X Bool) A, G.Ok →
  (logged G).chance ((worldBy W fin).run A) ≤ (careful G).chance ((worldBy W fin).run A)
def ToFlowing : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Named B →
  Near ((careful G).chance B) ((flowing G).chance B) (3 * v.hideX 1 (own G M) (secrets G M / 2 ^ 512))
    (3 * v.hideE 1 (own G M) (secrets G M / 2 ^ 512) + 3 * secrets G M ^ 2 / 2 ^ 513)
def ToShut : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  Near ((flowing G).chance B) ((shut G).chance B) (v.freshX 1 (own G M) M (1 / 2 ^ 384) + v.hideX 1 (own G M) (1 / 2 ^ 384))
    (v.freshE 1 (own G M) M (1 / 2 ^ 384) + v.hideE 1 (own G M) (1 / 2 ^ 384))
def ToVeiled : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, M ≤ 2 ^ 64 → Tame B M → (shut G).chance B ≤ (veiled G).chance B + M / 2 ^ 183
def ToNames : Prop := ∀ (G : Setup) (ver : Win → State G → X Bool) (B : Unit → Calls G Win) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
  Near ((lazilyBy G ver false).chance B) ((lazilyBy G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
    (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
