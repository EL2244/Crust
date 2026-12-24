import MoulinMajority.Counted.Proof.Combined.Plan
import MoulinMajority.Counted.Proof.Coordinator.TopKem
import MoulinMajority.Counted.Proof.Forgery.Ways
import MoulinMajority.Counted.Proof.Programs.LawResend
open Cost MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Combined
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted.Programs.Resend (resends_sec resends_ring)
open MoulinMajority.Counted.Cheaters (ProbeCert CoreWith orCode or_last underCore endOf oraOver probeL)
variable {G : Setup} (k : Kit G) {α : Type}

theorem probed_chain (P : KemPrices) (e : Price) (B : Programs.Lin) {s₁ s₂ s₃ s₄ s₅ : ℕ} (W : ProbeCert k s₁ P.square P.wireSeat P.wire P.wire' e)
    (V : VaultCert k false s₂ P.vault) (C : CoreWith k s₃ P.core) (S : SafeCert k s₄ P.safeSeat P.safe)
    (T : ManyCert k s₅ P.manyStart P.many) (O : OraRoutes k P.ora) (F : FunRoutes k P.whole P.head)
    (flat : P.ora.z = 0 ∧ P.whole.z = 0) {M : ℕ} (hM : M < 2 ^ 250) (g₀ : Code) :
    ∃ Y : Reduction, Y.size ≤ s₁ + 3 * (s₂ + s₃ + g₀.size + s₄ + s₅) + 2 ^ 23 ∧ ∀ E β π [Lends E G k β π] g₁ [Tolls E g₁] g ζ, Forgery.far β g₁ ≤ g →
      ∀ (last : α → State G → X Bool) (r : _root_.Cost.Rep α) (A : ℕ), (∀ n x y wx wy, n ≤ 2 ^ 292 → r x wx → state β n y wy →
        _root_.Cost.Ex E 0 (oraPort β ((oraOver P).at π g ζ)) (pair wx wy) (last x y) (sized 2) g₀ (A + n * B.at π g ζ)) → ∃ R,
      Upper E 0 β Y (probedChain k M last) (ontoPort E (.top (Ask.Reply (ι := ManyKeys.Hosts k)) (2 ^ 14) fun _ => ζ) 64 kemAt kemOf) R r
        (fun y w => w = code y ∧ ∀ h, (y h).length ≤ 4096) (sized 2) ((moveOf P B).at π g ζ + P.square * β * β)
        ((G.n + 1) * P.seat.at π g ζ + 2000) ((endOf P B e).at π g ζ + A) 0 := by
  obtain ⟨M₁, z₁, W⟩ := W
  obtain ⟨M₂, z₂, V⟩ := V
  obtain ⟨M₃, z₃, C⟩ := C (orCode g₀)
  obtain ⟨M₄, z₄, S⟩ := S
  obtain ⟨M₅, z₅, T⟩ := T
  obtain ⟨cO, O, zO⟩ := O
  obtain ⟨cF, F, zF⟩ := F
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 29 * (2 * M + 2 + 2) < 2 ^ 290 := by omega
  have n₄ : 2 ^ 30 * (2 * M + 2 + 2) < 2 ^ 290 := by omega
  have n₅ : 2 ^ 31 * (2 * M + 2 + 2) < 2 ^ 290 := by omega
  refine ⟨Programs.below (Programs.below (Programs.below (Programs.below (M₁.limited' M no_real.code) M₂)
    ((Programs.pieces M₃ (resends_sec k).code cO).limited' (2 ^ 29 * (2 * M + 2 + 2)) no_beneath.code))
    ((Programs.pieces M₄ (resends_ring k).code cF).limited' (2 ^ 30 * (2 * M + 2 + 2)) no_sec.code))
    (M₅.limited' (2 ^ 31 * (2 * M + 2 + 2)) no_ring.code), ?_, fun E β π l g₁ tl g ζ hg last r A hl => ?_⟩
  · have a₁ := size_cap (M := M₁) n₁ ((Sized.out (c := no_real.code)).trans (by norm_num))
    have a₃ := size_cap (M := Programs.pieces M₃ (resends_sec k).code cO) n₃ (Sized.out (c := no_beneath.code))
    have a₄ := size_cap (M := Programs.pieces M₄ (resends_ring k).code cF) n₄ (Sized.out (c := no_sec.code))
    have a₅ := size_cap (M := M₅) n₅ ((Sized.out (c := no_ring.code)).trans (by norm_num))
    have b₃ := size_cut (M := M₃) ((Sized.out (c := (resends_sec k).code)).trans (by norm_num)) zO
    have b₄ := size_cut (M := M₄) ((Sized.out (c := (resends_ring k).code)).trans (by norm_num)) zF
    have o : (orCode g₀).size ≤ g₀.size + 30 := by simp only [Code.size, Nat.size_one]; omega
    have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (Programs.below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
    exact (step (step (step (step le_rfl)))).trans (by omega)
  have big := l.large
  obtain ⟨φ₅, e₅⟩ : ∃ φ, KemPrices.game.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₄, e₄⟩ : ∃ φ, P.underSafe.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₄, d₄⟩ : ∃ φ, P.overSafe.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₃, e₃⟩ : ∃ φ, (underCore P).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ n, B.at π g ζ = n := ⟨_, rfl⟩
  obtain ⟨χ, eχ⟩ : ∃ φ : Fees, φ = { P.core.at π φ₃ with move := (P.core.at π φ₃).move + 4 * b } := ⟨_, rfl⟩
  obtain ⟨ring, d₅⟩ : ∃ n, P.ring.at π g ζ = n := ⟨_, rfl⟩
  have f₅ : φ₅.move = ζ := by simp [← e₅, KemPrices.game, Lins.at, Lin.at]
  have g₅ : P.many.at π φ₅ + 2 ^ 20 + 330 ≤ ring := by simp only [← d₅, ← e₅, KemPrices.ring, Lin.add_at, Price.on_at, lift]; omega
  have f₄ : ring + 2 ^ 15 ≤ φ₄.move ∧ P.whole.at π g ζ ≤ φ₄.sec ∧ P.head.at π g ζ ≤ φ₄.ora := by
    simp only [← d₅, ← e₄, KemPrices.underSafe, Lins.at, Lin.add_at]; omega
  have g₄ : ψ₄ = (P.safe.at π φ₄).up := by rw [← d₄, ← e₄, KemPrices.overSafe, Lins.up_at, Prices4.on_at]
  have f₃ : ψ₄.show + 2 ^ 39 + 32 * π ≤ φ₃.show ∧ ψ₄.sec + 2 ^ 30 + 32 * π ≤ φ₃.sec ∧ ψ₄.ora + 2 ^ 30 + 32 * π ≤ φ₃.ora ∧
      P.ora.at π g ζ ≤ φ₃.move := by
    simp only [← d₄, ← e₃, underCore, Lins.at, Lin.add_at]; omega
  have mid : (Lins.up { P.core.on (underCore P) with move := (P.core.on (underCore P)).move.plus ⟨4 * B.a, 4 * B.b, 4 * B.t, 4 * B.z⟩ }).at π g ζ = χ.up := by
    rw [Lins.up_at, eχ, ← e₃, ← eb, ← Prices4.on_at]
    simp only [Lins.at, Lin.plus_at]; congr 3; simp only [Lin.at]; ring
  have ov : (overOf P B).at π g ζ = P.vault.at π χ.up := by rw [overOf, Prices4.on_at, mid]
  have h₁ : max (P.wire.at π (P.vault.at π χ.up)) (P.wire'.at π (P.vault.at π χ.up)) + lift + 100 ≤ (moveOf P B).at π g ζ := by
    have := Lin.sup_at (P.wire.on (overOf P B)) (P.wire'.on (overOf P B)) π g ζ
    rw [Price.on_at, Price.on_at, ov] at this
    rw [moveOf, Lin.add_at, Nat.add_assoc]
    exact (Nat.add_le_add_right this _).trans (Nat.le_add_right ..)
  have h₂ : e.at π (P.vault.at π χ.up) + 2000 ≤ (endOf P B e).at π g ζ := by
    rw [endOf, Lin.add_at, Price.on_at, ov]; exact Nat.le_add_right ..
  have h₃ : P.manyStart.at π φ₅ * (G.n + 1) + P.safeSeat * (G.n + 1) + (P.wireSeat + π) * (G.n + 1) ≤ (G.n + 1) * P.seat.at π g ζ := by
    simp only [← e₅, KemPrices.seat, Lin.add_at, Price.on_at]; exact le_of_eq (by ring)
  have h₄ : (oraOver P).at π g ζ = φ₃.move + 2 ^ 30 + 2 ^ 4 * π := by simp only [oraOver, Lin.add_at, ← e₃, Lins.at]; omega
  rw [h₄, eb] at hl
  clear e₅ e₄ d₄ e₃ d₅ mid ov h₄ eb
  obtain ⟨R₅, T⟩ := T E β π 0 nofun φ₅ _ 0 n₅
  obtain ⟨R₄, S⟩ := S E β π 0 nofun φ₄ _ 22 n₄
  obtain ⟨R₃, C⟩ := C E β π 0 φ₃ _ 52 n₃ (α × Bool) (fun o s => (o.2 || ·) <$> last o.1 s) (_root_.Cost.both r (sized 2)) (A + 20) b
    fun n x y wx wy hn hx hy => (or_last hx (hl n x.1 y _ wy hn hx.1 hy)).mono (fun _ _ => id) (by omega)
  rw [← eχ] at C
  obtain ⟨R₂, V⟩ := V E β π 0 nofun χ.up 0 (A + 1200) (by norm_num) (α × Bool) (_root_.Cost.both r (sized 2))
  obtain ⟨R₁, W⟩ := W E β π 0 nofun (P.vault.at π χ.up) _ (A + 1216) n₁ α r
  have T' := Programs.counted (U := ringPort ⟨ring, 0, 0, 0⟩) (d := noRing) (fee := fun _ => P.many.at π φ₅) T n₅ (no_ring.spec G E _) fun _ => g₅
  have S₀ := CertTo.split (L := marked (safe k false) heavy) (V' := Parts Fun) (route := funWay) (ν := fun z => Part.law z.2) (U := ringPort ⟨ring, 0, 0, 0⟩) S
    ((resends_ring k).spec E β π φ₄ (fun _ => ring) fun _ => f₄.1) (F E β π g₁ g ζ hg (fun h => absurd flat.2 h) _ _ f₄.2.1 f₄.2.2)
  have S' := Programs.counted (U := secPort β ψ₄) (d := noSec) (fee := fun x => (secPort β (P.safe.at π φ₄)).fee x + 8) S₀ n₄
    (no_sec.spec G E β _) fun x => by rw [g₄]; exact sec_up β _ x
  have C₀ := CertTo.split (L := core fun (o : α × Bool) s => (o.2 || ·) <$> last o.1 s) (route := oraWay) (ν := Piece.law) (U := secPort β ψ₄) C
    ((resends_sec k).spec E β π φ₃ (secFee ψ₄) fun x => by
      cases x <;> simp only [secFee, if_true, if_false, Bool.false_eq_true] <;> omega) (O E β π g₁ g ζ hg (fun h => absurd flat.1 h) _ (by omega))
  have C' := Programs.counted (U := beneathPort β χ.up false) (d := noBeneath) (fee := fun x => (beneathPort β χ false).fee x + 8)
    C₀ n₃ (no_beneath.spec G E β _ false) fun x => beneath_up β _ false x
  generalize max (P.wire.at π (P.vault.at π χ.up)) (P.wire'.at π (P.vault.at π χ.up)) = w at W h₁
  obtain ⟨f, hf⟩ : ∃ f, f = w + P.square * β * β + lift := ⟨_, rfl⟩
  have W' : Upper E 0 β _ _ _ _ r _ _ f _ _ _ := Programs.counted (L := probeL k α) (U := realPort β ⟨f, 0, 0, 0⟩) (d := noReal)
    (fee := fun _ => w + P.square * β * β) W n₁ (no_real.spec G E β _) fun x => by
      simp only [realPort, hf, lift]; omega
  have tag {Q : Type} {R : Q → Type} {c : _root_.Cost.Rep Q} {r : (x : Q) → _root_.Cost.Rep (R x)} {o f} : Tagged (port c r o f) o := fun _ _ ⟨v, a, _, b⟩ => ⟨v, a, b⟩
  have U := (((W'.below V tag (by omega)).below C' tag (by omega)).below S' tag (by omega)).below T' tag (by omega)
  have e : joint (joint (joint (joint nil nil) pieceOf) fun z : Fun × Forgery.Part => partOf z.2) nil = kemOf := by
    funext z; rcases z with (((z | z) | z) | z) | z <;> rfl
  subst f₅
  refine ⟨_, (U.more (by omega) (by omega) (by omega)).at ?_⟩
  rw [← e]; rfl
end MoulinMajority.Counted.Combined
