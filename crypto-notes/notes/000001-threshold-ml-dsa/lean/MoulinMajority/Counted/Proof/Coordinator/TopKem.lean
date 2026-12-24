import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.GameRel
import MoulinMajority.Counted.Proof.Programs.TopKem
import MoulinMajority.Proof.Packed.SizeForms
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G) {α : Type}

def CoreWith (s : ℕ) (p : Prices4) : Prop := ∀ g : Code, ∃ M : Reduction, M.size ≤ s + g.size ∧
  ∀ E β π [Lends E G k β π] δ φ N u, N < 2 ^ 290 → ∀ (α : Type) (last : α → State G → X Bool) (r : _root_.Cost.Rep α) (A B : ℕ),
  (∀ n x y wx wy, n ≤ 2 ^ 292 → r x wx → state β n y wy →
    _root_.Cost.Ex E δ (oraPort β (φ.move + 2 ^ 30 + 2 ^ 4 * π)) (pair wx wy) (last x y) (sized 2) g (A + n * B)) → ∃ S,
  CertTo' E δ M Beneath.isOra N (core last) (beneathPort β { p.at π φ with move := (p.at π φ).move + 4 * B } false)
    (asking (secPort β φ) (oraPort β φ.move)) S hostKeys r hostKeys (sized 2) 16 (fun _ => A + 2 ^ 10 + u) fun _ => u
abbrev orCode (g : Code) : Code := .comp (.ite .fst (.num 1) .snd) (.pair (.comp .snd .fst) (.comp g (.pair (.comp .fst .fst) .snd)))
theorem or_last {E δ J g n} {r : _root_.Cost.Rep α} {o : α × Bool} {p : X Bool} {wx wy : Val} (h : _root_.Cost.both r (sized 2) o wx)
    (H : _root_.Cost.Ex E δ J (pair wx.fst wy) p (sized 2) g n) : _root_.Cost.Ex E δ J (pair wx wy) ((o.2 || ·) <$> p) (sized 2) (orCode g) (n + 20) := by
  refine ⟨?_⟩
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E g (pair wx.fst wy)) _) _) _)
  refine ((H.out.right' _).right' _).bind ?_
  rintro b _ m ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩
  have e : wx.snd = code o.2 := h.2.1
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if wx.snd = num 0 then _ else _) _) _)
  rw [e]
  rcases o with ⟨_, _ | _⟩
  · rw [if_pos (show code false = num 0 from rfl)]; exact .ret ⟨h1, by simp only; omega⟩
  · rw [if_neg (by simp [code])]; exact .ret ⟨⟨rfl, le_refl 2⟩, by simp only [Nat.size_one]; omega⟩
def underCore (P : KemPrices) : Lins := ⟨P.ora, P.overSafe.show.add (2 ^ 39) 32, P.overSafe.sec.add (2 ^ 30) 32, P.overSafe.ora.add (2 ^ 30) 32⟩
def overOf (P : KemPrices) (B : Programs.Lin) : Lins := P.vault.on
  (Lins.up { P.core.on (underCore P) with move := (P.core.on (underCore P)).move.plus ⟨4 * B.a, 4 * B.b, 4 * B.t, 4 * B.z⟩ })
def moveOf (P : KemPrices) (B : Programs.Lin) : Programs.Lin := ((P.wire.on (overOf P B)).sup (P.wire'.on (overOf P B))).add (lift + 100) 0
def endOf (P : KemPrices) (B : Programs.Lin) (e : Price) : Programs.Lin := (e.on (overOf P B)).add 2000 0
def oraOver (P : KemPrices) : Programs.Lin := (underCore P).move.add (2 ^ 30) 16
end MoulinMajority.Counted.Cheaters
