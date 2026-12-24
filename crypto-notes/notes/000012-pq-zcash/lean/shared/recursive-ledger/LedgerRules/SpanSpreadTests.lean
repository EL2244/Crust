import LedgerRules.SealReleaseForm
/-! The tower's tests with the spread S file: baseS, imageS, imageSpread and relSpread on that file, apart from their ends. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText List
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
def baseS0 : Bool := (c.headTop m && c.checkS (sec m 17) (sec m 18) d.p' d.L' d.gs d.x') && okBase (opn m) a f aL row pin
def imageS0 : Bool := c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g && (c.baseS0 m d a f aL row pin && c.r < 2 ^ 32)
def imgSpread : Bool := (cids (opn m) && (tie m && setB (opn m))) && c.imageS0 m d μ g a f aL row pin
def relSpreadImg : Bool := (margins (opn m) && gapped (opn m)) && c.imgSpread m d μ g a f aL row pin
variable {c m d μ g a f aL row pin}
theorem partS0 (o : c.baseS0 m d a f aL row pin = true) : c.ok = true ∧ (sRS c.P c.r c.d).checkG c.cv c.G (aB m false).ex 8192 d.p' d.L' d.gs = true := by
  have := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2; simp only [checkS, Bool.and_eq_true] at this; exact ⟨this.1.1.1.1.1, this.1.2⟩
attribute [local irreducible] tagLift in
theorem tagS0 {x : Bool} (g : (x && c.cv DomainTagNumber.it != Leaf.Z) = true ∧ decide (tagLift m = pq (c.cv DomainTagNumber.it)) = true) : c.cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq (c.cv DomainTagNumber.it) :=
  ⟨bne_iff_ne.1 (Bool.and_eq_true_iff.1 g.1).2, of_decide_eq_true g.2⟩
end CompiledCircuits.Cfg
