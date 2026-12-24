import MoulinMajority.Counted.Proof.Forgery.Ways
import MoulinMajority.Counted.Proof.Programs.LawResend
import MoulinMajority.Counted.Proof.Programs.PlanMore
import MoulinMajority.Counted.Proof.Programs.TopKem
open Cost MoulinMajority.Counted.Programs MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted.Programs.Resend (resends_sec resends_ring)
variable {G : Setup} (k : Kit G) {α : Type}

theorem kem_chain {last : α → State G → X Bool} {r : ℕ → _root_.Cost.Rep α} (P : KemPrices) {s₁ s₂ s₃ s₄ s₅ : ℕ}
    (W : WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : VaultCert k false s₂ P.vault) (C : CoreCut k last r s₃ P.core P.coreEnd)
    (S : SafeCert k s₄ P.safeSeat P.safe) (T : ManyCert k s₅ P.manyStart P.many) (O : OraRoutes k P.ora)
    (F : FunRoutes k P.whole P.head) (flat : P.ora.z = 0 ∧ P.whole.z = 0) {M : ℕ} (hM : M < 2 ^ 256) :
    ∃ Y : Reduction, Y.size ≤ s₁ + 3 * (s₂ + s₃ + s₄ + s₅) + 2 ^ 23 ∧ ∀ E β π [Lends E G k β π] g₀ [Tolls E g₀] g ζ, far β g₀ ≤ g → ∃ R,
      Upper E 0 β Y (kemChain k M last) (ontoPort E (.top (Ask.Reply (ι := ManyKeys.Hosts k)) (2 ^ 14) fun _ => ζ) 64 kemAt kemOf) R (r β)
        (fun y w => w = code y ∧ ∀ h, (y h).length ≤ 4096) (sized 2) (P.move.at π g ζ + P.square * β * β)
        ((G.n + 1) * P.seat.at π g ζ + P.last.at π g ζ) (P.last.at π g ζ) 0 := by
  obtain ⟨M₁, z₁, W⟩ := W
  obtain ⟨M₂, z₂, V⟩ := V
  obtain ⟨M₃, z₃, C⟩ := C
  obtain ⟨M₄, z₄, S⟩ := S
  obtain ⟨M₅, z₅, T⟩ := T
  obtain ⟨cO, O, zO⟩ := O
  obtain ⟨cF, F, zF⟩ := F
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 29 * (M + 2) < 2 ^ 290 := by omega
  have n₄ : 2 ^ 30 * (M + 2) < 2 ^ 290 := by omega
  have n₅ : 2 ^ 31 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨Programs.below (Programs.below (Programs.below (Programs.below (M₁.limited' M no_real.code) M₂)
    ((Programs.pieces M₃ (resends_sec k).code cO).limited' (2 ^ 29 * (M + 2)) no_beneath.code))
    ((Programs.pieces M₄ (resends_ring k).code cF).limited' (2 ^ 30 * (M + 2)) no_sec.code))
    (M₅.limited' (2 ^ 31 * (M + 2)) no_ring.code), ?_, fun E β π l g₀ tl g ζ hg => ?_⟩
  · have a₁ := size_cap (M := M₁) n₁ ((Sized.out (c := no_real.code)).trans (by norm_num))
    have a₃ := size_cap (M := Programs.pieces M₃ (resends_sec k).code cO) n₃ (Sized.out (c := no_beneath.code))
    have a₄ := size_cap (M := Programs.pieces M₄ (resends_ring k).code cF) n₄ (Sized.out (c := no_sec.code))
    have a₅ := size_cap (M := M₅) n₅ ((Sized.out (c := no_ring.code)).trans (by norm_num))
    have b₃ := size_cut (M := M₃) ((Sized.out (c := (resends_sec k).code)).trans (by norm_num)) zO
    have b₄ := size_cut (M := M₄) ((Sized.out (c := (resends_ring k).code)).trans (by norm_num)) zF
    refine (size_below ..).trans (le_trans (Nat.add_le_add_right (Nat.add_le_add_right ((size_below ..).trans
      (Nat.add_le_add_right (Nat.add_le_add_right ((size_below ..).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (size_below ..) _) _)) _) _)) _) _) ?_)
    omega
  have big := l.large
  obtain ⟨φ₅, e₅⟩ : ∃ φ, KemPrices.game.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₄, e₄⟩ : ∃ φ, P.underSafe.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₄, d₄⟩ : ∃ φ, P.overSafe.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₃, e₃⟩ : ∃ φ, P.underCore.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₃, d₃⟩ : ∃ φ, P.overCore.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ring, d₅⟩ : ∃ n, P.ring.at π g ζ = n := ⟨_, rfl⟩
  have f₅ : φ₅.move = ζ := by simp [← e₅, KemPrices.game, Lins.at, Lin.at]
  have g₅ : P.many.at π φ₅ + 2 ^ 20 + 330 ≤ ring := by simp only [← d₅, ← e₅, KemPrices.ring, Lin.add_at, Price.on_at, lift]; omega
  have f₄ : ring + 2 ^ 15 ≤ φ₄.move ∧ P.whole.at π g ζ ≤ φ₄.sec ∧ P.head.at π g ζ ≤ φ₄.ora := by
    simp only [← d₅, ← e₄, KemPrices.underSafe, Lins.at, Lin.add_at]; omega
  have g₄ : ψ₄ = (P.safe.at π φ₄).up := by rw [← d₄, ← e₄, KemPrices.overSafe, Lins.up_at, Prices4.on_at]
  have f₃ : ψ₄.show + 2 ^ 39 + 32 * π ≤ φ₃.show ∧ ψ₄.sec + 2 ^ 30 + 32 * π ≤ φ₃.sec ∧ ψ₄.ora + 2 ^ 30 + 32 * π ≤ φ₃.ora ∧
      P.ora.at π g ζ ≤ φ₃.move := by
    simp only [← d₄, ← e₃, KemPrices.underCore, Lins.at, Lin.add_at]; omega
  have g₃ : ψ₃ = (P.core.at π φ₃).up := by rw [← d₃, ← e₃, KemPrices.overCore, Lins.up_at, Prices4.on_at]
  have h₁ : max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + lift + 100 ≤ P.move.at π g ζ := by
    have := Lin.sup_at (P.wire.on (P.vault.on P.overCore)) (P.wire'.on (P.vault.on P.overCore)) π g ζ
    simp only [Price.on_at, Prices4.on_at, d₃] at this
    simp only [KemPrices.move, Lin.add_at]; omega
  have h₂ : P.coreEnd.at π φ₃ + 2000 ≤ P.last.at π g ζ := by simp only [← e₃, KemPrices.last, Lin.add_at, Price.on_at]; omega
  have h₃ : P.manyStart.at π φ₅ * (G.n + 1) + P.safeSeat * (G.n + 1) + (P.wireSeat + π) * (G.n + 1) ≤ (G.n + 1) * P.seat.at π g ζ := by
    simp only [← e₅, KemPrices.seat, Lin.add_at, Price.on_at]; exact le_of_eq (by ring)
  clear e₅ e₄ d₄ e₃ d₃ d₅
  obtain ⟨R₅, T⟩ := T E β π 0 nofun φ₅ _ 0 n₅
  obtain ⟨R₄, S⟩ := S E β π 0 nofun φ₄ _ 22 n₄
  obtain ⟨R₃, C⟩ := C E β π 0 nofun φ₃ _ 52 n₃
  obtain ⟨R₂, V⟩ := V E β π 0 nofun ψ₃ 0 (P.coreEnd.at π φ₃ + 66) (by norm_num) α (r β)
  obtain ⟨R₁, W⟩ := W E β π 0 nofun (P.vault.at π ψ₃) _ (P.coreEnd.at π φ₃ + 82) n₁ α (r β)
  have T' := Programs.counted (U := ringPort ⟨ring, 0, 0, 0⟩) (d := noRing) (fee := fun _ => P.many.at π φ₅) T n₅ (no_ring.spec G E _) fun _ => g₅
  have S₀ := CertTo.split (L := marked (safe k false) heavy) (V' := Parts Fun) (route := funWay) (ν := fun z => Part.law z.2) (U := ringPort ⟨ring, 0, 0, 0⟩) S
    ((resends_ring k).spec E β π φ₄ (fun _ => ring) fun _ => f₄.1) (F E β π g₀ g ζ hg (fun h => absurd flat.2 h) _ _ f₄.2.1 f₄.2.2)
  have S' := Programs.counted (U := secPort β ψ₄) (d := noSec) (fee := fun x => (secPort β (P.safe.at π φ₄)).fee x + 8) S₀ n₄
    (no_sec.spec G E β _) fun x => by rw [g₄]; exact sec_up β _ x
  have C₀ := CertTo.split (L := core last) (route := oraWay) (ν := Piece.law) (U := secPort β ψ₄) C
    ((resends_sec k).spec E β π φ₃ (secFee ψ₄) fun x => by
      cases x <;> simp only [secFee, if_true, if_false, Bool.false_eq_true] <;> omega) (O E β π g₀ g ζ hg (fun h => absurd flat.1 h) _ (by omega))
  have C' := Programs.counted (U := beneathPort β ψ₃ false) (d := noBeneath) (fee := fun x => (beneathPort β (P.core.at π φ₃) false).fee x + 8)
    C₀ n₃ (no_beneath.spec G E β _ false) fun x => by rw [g₃]; exact beneath_up β _ false x
  obtain ⟨f, hf⟩ : ∃ f, f = max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + P.square * β * β + lift := ⟨_, rfl⟩
  have W' : Upper E 0 β _ _ _ _ (r β) _ _ f _ _ _ := Programs.counted (U := realPort β ⟨f, 0, 0, 0⟩) (d := noReal)
    (fee := fun _ => max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + P.square * β * β) W n₁ (no_real.spec G E β _) fun x => by
      simp only [realPort, hf, lift]; omega
  have U := (((W'.below V port_tagged (by omega)).below C' port_tagged (by omega)).below S' port_tagged (by omega)).below T' port_tagged (by omega)
  have e : joint (joint (joint (joint nil nil) pieceOf) fun z : Fun × Part => partOf z.2) nil = kemOf := by
    funext z; rcases z with (((z | z) | z) | z) | z <;> rfl
  subst f₅
  refine ⟨_, (U.more (by omega) (by omega) (by omega)).at ?_⟩
  rw [← e]; rfl
end MoulinMajority.Counted.Forgery
