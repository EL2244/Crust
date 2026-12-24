import MoulinMajority.Counted.Kept.Proof.Claims
import MoulinMajority.Counted.Kept.Proof.Stub
import MoulinMajority.Counted.Proof.Forgery.End
open Cost Cost.Circuit MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted (Prices price)
open MoulinMajority.Counted.Forgery.Close (More)
open MoulinMajority.Counted.Forgery (KemCovers kem_total far)
variable {G : Setup} {α : Type}

theorem kem_of {c : ℕ → ℕ → ℕ} [Data α] {last : ∀ G : Setup, α → State G → X Bool} {r : ℕ → _root_.Cost.Rep α} (P : KemPrices) {s₁ s₂ s₃ s₄ s₅ : ℕ}
    (hr : ∀ β a, (code a).size ≤ β → r β a (code a))
    (W : ∀ G (k : Kit G), WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : ∀ G (k : Kit G), VaultCert k false s₂ P.vault)
    (C : ∀ G (k : Kit G), CoreCut k (last G) r s₃ P.core P.coreEnd) (S : ∀ G (k : Kit G), SafeCert k s₄ P.safeSeat P.safe)
    (T : ∀ G (k : Kit G), ManyCert k s₅ P.manyStart P.many) (O : ∀ G (k : Kit G), OraRoutes k P.ora)
    (F : ∀ G (k : Kit G), FunRoutes k P.whole P.head)
    (cov : KemCovers (c 0) (s₁ + 3 * (s₂ + s₃ + s₄ + s₅) + 2 ^ 24) P) (ans : More kemNums (c 0))
    (rows : Wider kemRows (c 0)) : Kem c α last := by
  intro G k D x ok e s cap home t len
  have h := meets ok e s cap home t len
  obtain ⟨Y, size, C⟩ := kem_chain k P (W G k) (V G k) (C G k) (S G k) (T G k) (O G k) (F G k) cov.2.2.2.2 (M := x.M) (by omega)
  obtain ⟨N, sN, sa, plain, A⟩ := kem_links
  refine ⟨wrapped Y clip_made.code (.num 0) kemCode, fun y 𝒜 => ?_⟩
  intro E h𝒜
  have L : Lends E G k (bits x) (price x y) := lends y h _
  obtain ⟨R, C⟩ := C E (bits x) (price x y) y.g (far (bits x) y.g) y.ζ le_rfl
  have own := cov.1.own G x y
  simp only [Lin.add_at, Lin.plus_at, show other false y = y.ζ from rfl] at own
  have sp := Sized.out (c := clip_made.code)
  have fin := linked C (L := kemChain k x.M (last G)) (e := kemAt) (n := kemOf) (p := clip_made.code) (pre := clip k)
    (ans := fun _ => kemAns) (c := c 0) (c' := kemNums) (x := x) (y := y) (below := false) (b := 0)
    (view := fun _ => num 0) (v := .num 0) (m' := 1) (φ := nought') (Φ := fun _ => 0) (d := 0) (K := N)
    (lands_top fun z => by cases z <;> exact le_rfl) kemAt_inj (kemAt_law k _ (bits x) (price x y) x.M (last G))
    (fun a ha => hr _ a (ha.trans (bits_ge x))) (bits_ge x) (fun i hi => clip_made.spec G k _ i hi (by omega))
    (fun _ _ _ _ => ⟨1, le_rfl, rfl⟩) (fun j s t _ => A G _ _ _ y 0 _)
    (fun j s t u => ⟨rfl, trivial, cov.2.2.1.trans (Nat.le_add_right ..), Later.nought C u⟩) plain (fun _ e => e) (Nat.zero_le _) ans rows
    (le_trans (by simp only [Code.size, Shape.text, Val.size, Nat.size_zero]; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 cov.2.1
    cov.2.2.2.1 (kem_total own) h𝒜
  exact ⟨fin.1, cca_close ok (fun s => (len s).1) fun i hi hs =>
    ((Close.of_same' (ε := 0) (kem_same ok (last G) h𝒜.1 i hi)).trans' (fin.2 i hs)).mono' (by simp)⟩

end MoulinMajority.Counted.Kept
