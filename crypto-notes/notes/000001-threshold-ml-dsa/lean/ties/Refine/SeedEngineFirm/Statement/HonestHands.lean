import Refine.SeedEngineFirm.Statement.HonestAccount
/-! # The sheets of honest holders fit

These claims read no code. The holders in A describe one run, or one word, on keys of one set-up. The prover may be anyone. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The mirrors g of the holders in A lie on the plan P and hold the same wires and public vectors, and their points fit. -/
structure Mirroring (P : Plan) (A : ℕ) (g : ℕ → Glass) : Prop where
  plans : ∀ l ∈ members A, (g l).plan = P ∧ (g l).shadow = false ∧ ∃ M, IsMirror M (g l)
  same : ∀ l ∈ members A, ∀ i ∈ members A, (g l).mem.publics = (g i).mem.publics ∧ ∀ w, ((g l).mem.points w).There ↔ ((g i).mem.points w).There
  fit : ∀ w < P.nodes.val.length, Lie P.terms (node P w).ring (node P w).count.val A fun l => (g l).mem.points w

/-- **Formed points fit** in a run. -/
def FormsFit : Prop := Words64 → ∀ aes P setup seed A k g (ids : Slice (Array U8 64#usize)) wanted, FirmOk P → P.run →
  OneSetup P.terms setup seed A k → Mirroring P A g → (∀ w ∈ wanted, w < P.nodes.val.length) → let names := ids.val.map (bytes ·.val)
  (∀ l ∈ members A, ((g l).form aes (some (k l)) names wanted).1 = true) → Mirroring P A fun l => ((g l).form aes (some (k l)) names wanted).2

/-- **The rows on a check or a closed attempt fit,** if lines modulo 2^n have 17 bits. -/
def SheetsFit : Prop := Words64 → ∀ aes P setup seed A k (u : ℕ → Reading) (p p' : ℕ → Page) (g : ℕ → Glass) (ids : Slice (Array U8 64#usize))
  lines check, FirmOk P → Rowed P → (∀ L ∈ P.lines.val, ∀ n, L.ring = .Z n → n.val = 17) →
  OneSetup P.terms setup seed A k → Mirroring P A (u · |>.g) → Hands P.terms A p → (∀ i ∈ lines, i < P.lines.val.length) →
  (∀ c ∈ check, c < (tallies P).length) → (∀ l ∈ members A, (u l).keys = some (k l) ∧ (u l).names = ids.val.map (bytes ·.val) ∧ (p' l).Room 0 ∧
    (u l).rows aes (p l) lines check = some (.ok (), p' l, g l) ∧
    ∀ i ∈ members A, (u l).record = (u i).record ∧ (p l).j = (p i).j) → Hands P.terms A p' ∧ Mirroring P A g

/-- **The rows of the call plain fit** if their vectors do, and so does the row on the word of a tally. No claim says that the rows of plain_in and row fit. -/
def PlainFits : Prop := (∀ t A ring n (v : ℕ → Vec) (p : ℕ → Page) (y : ℕ → Prove.Book), Valid t → A < 2 ^ t.n.val → Hands t A p → Lie t ring n A v →
    (∀ l ∈ members A, (∃ d, AreRows (degreeOf t) ring n d (v l)) ∧ plainRows ring (v l) (p l).book = some (y l) ∧ entries (y l) < 2 ^ 30) →
    Hands t A fun l => { p l with book := y l }) ∧
  ∀ aes t setup seed A k label U (rings : List Ring), Valid t → OneSetup t setup seed A k → U < 2 ^ t.n.val → 2 * t.f.val < (members U).card →
    rings.length ≤ 3 → (∀ a ∈ rings, a ∈ [program.Ring.K, .F, .P26, .L 17#usize, .L 22#usize]) → ∀ i < rings.length, ∀ j < t.n.val,
    Lie t rings[i]! 1 A fun l => weighedWord t rings[i]! 1 U j
      (wordOf aes (k l) label U (rings.map fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) i j)

end Refine.SeedEngineFirm.Honest
