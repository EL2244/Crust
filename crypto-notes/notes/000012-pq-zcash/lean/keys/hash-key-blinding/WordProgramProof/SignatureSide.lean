import WordProgramProof.RowProfileFloor
import LedgerRules.TowerEndToEnd
/-! The recursive design's side of the test of the row profile's image; the last link (V's hidden child). -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
/-- UNTRUSTED: op lists and layouts of V (gh, μ, g: its child) and of L; o = the first input word of the row's program -/
structure AdE where
  (p p' : Prog)
  (L L' : Lay)
  (gh g : Prog × Lay)
  μ : HiddenVerifierText.Map
  (x x' : Adv)
  o : ℕ
variable (c : Cfg) (m : ByteArray) (d : AdE) (R : TowerProofs.SlotPrograms.Prog)
/-- headTop with L's number 12 -/
def headE : Bool := [8, 9, 23, 87, 56, 120].map (hw m) = [c.net, c.branch, 8, 12, 1, 1] && c.lgE < hw m 14 && c.cv DomainTagNumber.it != Leaf.Z && tagLift m = pq (c.cv DomainTagNumber.it)
/-- head; V with its child; L; the row's word program -/
def coreE : Bool := (c.headE m && R.check d.o (tagCv c.nt c.chid 201)) && c.checkE (sec m 17) (sec m 18) d.p' d.L' d.x' && c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x d.μ d.g
/-- V's reading, given the child's tables -/
abbrev rdV (tb : Asg → ℕ → ℕ → UInt64) := unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows
variable (Dc : Lg → Prop) (Gc : Lg → Asg → (ℕ → ℕ → UInt64) → Prop)
/-- the last link: D holds the true calls of the V assignments on the child's slice of BLAKE3 and is good (Dc); the tables decoded from it (Gc) give Ψ -/
def LastGeneric (W : List Obj) (Ψ : (Asg → ℕ → ℕ → UInt64) → Prop) : Prop := ∀ D, (∀ y w, ((0, y), .inl w) ∈ W → ∀ b < (parse (sec m 7)).NB,
    Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → Dc D → ∃ tb, (∀ y w, ((0, y), .inl w) ∈ W → Gc D w (tb w)) ∧ Ψ tb
variable {c m d Dc Gc}
theorem LastGeneric.mono {Ψ Ψ' W} (i : ∀ Z, Ψ Z → Ψ' Z) (h : LastGeneric m Dc Gc W Ψ) : LastGeneric m Dc Gc W Ψ' := fun D a b => (h D a b).imp fun _ x => ⟨x.1, i _ x.2⟩
theorem rdV_eq {T w} : unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) T).rows) w = c.rdV d (fun _ => T) w := by unfold rdV unitP; rfl
end CompiledCircuits.Cfg
