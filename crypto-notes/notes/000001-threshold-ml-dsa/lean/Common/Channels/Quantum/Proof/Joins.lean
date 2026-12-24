import Common.Channels.Quantum.Proof.Inline
import Common.Channels.Quantum.Proof.Plan
import Common.Channels.Proof.Bound
/-! # The joins between worlds, on the hosts of the channels alone

World A' stands between the real parties and world true of the hiding host. It reads `G` from a table of its own, and
the opening of each context and party from a cell. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ}

/-- The hiding host in world `b`, as a box. -/
def hideBox (Γ : Suite ρ) (b : Bool) : Box (HCall Γ) (HReply Γ) :=
  ⟨HCell Γ, HCell.Ans, HCell.law, ρ.Cx × τ.Id → Prop, fun _ => False, (hideHost (Γ := Γ)).answer b⟩
/-- Uniform pairs, and pairs whose second part is a function of the first. -/
def pairBox (Γ : Suite ρ) : Bool → Box (Pt Γ) (FReply Γ)
  | false => ⟨Pt Γ, FReply Γ, fun _ => unif _, Unit, (), fun x u => (·, u) <$> call x⟩
  | true => ⟨Pt Γ ⊕ (ρ.Cx × τ.Id) × Γ.Fp, SmallRange.Cell (Pt Γ) Γ.Fp fun _ => Γ.W,
      (fun | .inl _ => unif Γ.Fp | .inr _ => unif Γ.W), Unit, (), fun x u => (·, u) <$> SmallRange.factored stem x⟩
/-- The cells of world A': the opening of a context and party, and `G` at a point. -/
abbrev ACell (Γ : Suite ρ) := Pt Γ ⊕ ρ.Cx × τ.Id
abbrev ACell.Ans (Γ : Suite ρ) : ACell Γ → Type := Two (fun _ => Γ.Com) fun _ => Γ.Rnd
def nameBox (Γ : Suite ρ) : Box (ACell Γ) (ACell.Ans Γ) :=
  ⟨ACell Γ, ACell.Ans Γ, (fun | .inl _ => unif Γ.Com | .inr _ => unif Γ.Rnd), Unit, (), fun z u => (·, u) <$> call z⟩
def meetsA : Meets Γ (ACell Γ) (ACell.Ans Γ) Unit where
  get _ x := .ask (.inl x) .ret
  commit a i _ := .ask (.inr (ρ.ctx a.1, i)) fun r => .ask (.inl (ρ.ctx a.1, i, r)) fun y => .ret ((default, y), ())
  release a i _ _ := .ask (.inr (ρ.ctx a.1, i)) fun r => .ask (.inl (ρ.ctx a.1, i, r)) fun _ => .ret (r, ())
/-- The chance of `Z` in the world of `m` over the box `B`. -/
def winOver {Q κ : Type} {R : Q → Type} (m : Meets Γ Q R κ) (k₀ : κ) (B : Box Q R) (bad : τ.Id → Prop)
    (Z : Prog (Core Γ) Core.Ans Prop) : ℝ≥0∞ := win (lawOf (inlineCore m B bad)) Z (WSt.init k₀, B.b₀, fun _ => none)

variable (Γ)
/-- A party commits once in a context, so the opening that it draws is a cell that nobody has read. -/
def SimA1 : Prop := ∀ bad Z, win (lawOf (realCore (Γ := Γ) bad)) Z .init ≤ winOver meetsA () (nameBox Γ) bad Z
/-- At fixed openings, the two worlds read one table through a one-to-one map. -/
def SimA2 : Prop := ∀ bad Z, winOver meetsA () (nameBox Γ) bad Z ≤ winOver meetsH () (hideBox Γ true) bad Z
def SimHF : Prop := ∀ bad Z, winOver meetsH () (hideBox Γ false) bad Z ≤ winOver meetsF .init (pairBox Γ false) bad Z
def SimFD : Prop := ∀ bad Z, winOver meetsF .init (pairBox Γ true) bad Z ≤ win (lawOf (realCoreD (Γ := Γ) bad)) Z .init
/-- The cap on steps does not bind an adversary within it. -/
def Capped : Prop := ∀ (O α σ : Type) (RO : O → Type) (P : Protocol τ O RO ρ) (M : Model P.onBoard) C (win : LogGoal P α)
  (E : Env O RO) (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) s (A : Adversary (Real P Γ) α) n,
  (∀ w, (A w).Calls (· matches .step ..) n) → chance E h s (aroundCap M C win n A) = chance E h s (around M C win A)
end Common.Channels.Quantum
