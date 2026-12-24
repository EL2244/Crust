import Moulin.IdealSigner.Statement
import Moulin.Proof.Lift
import Common.OracleGames.Proof.ReprogramWhole
import Moulin.Proof.Rows.Bridge
/-! # The statement's functions are those of the games below -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function

def cls : Size → Proof.Class | .small => .c32 | .large => .c128
/-- Block names as numbers: the parity names the size. -/
def enc (no : BlockId) : ℕ := 2 * no.1 + match no.2 with | .small => 0 | .large => 1
def dec (n : ℕ) : BlockId := (n / 2, if n % 2 = 0 then .small else .large)
theorem dec_enc (no : BlockId) : dec (enc no) = no := by
  obtain ⟨n, _ | _⟩ := no <;> simp only [enc, dec] <;> refine Prod.ext (by dsimp only; omega) ?_
  exacts [if_pos (by omega), if_neg (by omega)]
theorem enc_dec (n : ℕ) : enc (dec n) = n := by
  unfold enc dec; split_ifs <;> dsimp only <;> omega
theorem dec_eq {n : ℕ} {no : BlockId} : dec n = no ↔ n = enc no := ⟨fun h => h ▸ (enc_dec n).symm, fun h => h ▸ dec_enc no⟩
theorem kind_enc (no : BlockId) : Proof.Rows.kind (enc no) = cls no.2 := by
  obtain ⟨n, _ | _⟩ := no <;> simp only [enc, Proof.Rows.kind, cls]
  exacts [if_pos (by omega), if_neg (by omega)]

theorem dither_eq (k : Size) : k.dither = Proof.dither (cls k).row := by cases k <;> rfl
theorem wideWidth_eq : wideWidth = Proof.sW := rfl
theorem width_eq (d) : width d = Proof.Chain.width d := rfl
theorem ones_eq : ∀ k x, ones x k = Proof.Nonce.pop x k
  | 0, _ => rfl
  | k + 1, x => by rw [ones, Proof.Nonce.pop, ones_eq k]
theorem mixer_eq (r c : Fin 11264) : mixer r c = Proof.Nonce.Hd r c := by rw [mixer, Proof.Nonce.Hd, ones_eq]; rfl
theorem nonce_eq (β : Block) (j) : β.nonce j = Proof.slice (Proof.Block.nonce β) j := by
  have : β.mixed = Proof.Block.nonce β := funext fun g => by simp only [Block.mixed, mixer_eq]; rfl
  rw [Block.nonce, this]; rfl
theorem tilt_eq (k : Size) (c x s) : linearForm c (cross k.row x s) (gram k.row s) = Proof.logRatio (cls k).row x s c := by
  cases k <;> rfl
theorem accepts_eq (k : Size) (v r) : Accepts k.row v r = Proof.Accepts (cls k).row v r := by cases k <;> rfl
theorem bits_eq (s) : testBits s = Proof.bits Proof.Class.c32.row s := by
  simp only [Proof.bits, Proof.Rows.gram'_eq]; rfl
theorem ranked_eq (k : Proof.Class) (A w j) : ranked A w j = Proof.least k.row A w j := by cases k <;> rfl
theorem point_eq (k : Proof.Class) (A mu w) : hashPoint A mu w = Proof.points k.row A mu w := by
  funext j; rw [hashPoint, ranked_eq k]; rfl
def newPick (p : Proof.Pick) : Pick := ⟨p.k, p.ct, p.c⟩
theorem residue_eq (k : Size) (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) :
    ((fun i => residue k.lift₁ (x.1 i) (d.1 i), fun i => residue k.lift₂ (x.2 i) (d.2 i)) : Pair) = Proof.residue (cls k).row x d := by
  cases k <;> rfl
theorem key_eq : Stock.key = Proof.keyLaw := by
  have e : Proof.keyOf = fun e : Proof.Signs => ((fun i => -4 + (e.1 i).val, fun i => -4 + (e.2 i).val) : Pair) :=
    funext fun e => Prod.ext (funext fun i => by simp only [Proof.keyOf]; ring) (funext fun i => by simp only [Proof.keyOf]; ring)
  rw [Proof.keyLaw, PMF.map, Reprogram.unif_prod, e]
  exact (PMF.bind_map ..).trans (congrArg _ (funext fun a => PMF.bind_map ..))
theorem rate_eq (k : Size) (v : Fp) : publicChance k.row v = Proof.Chain.rate (cls k).row v := by
  open Moulin.Proof.Window in
  have l : Proof.Chain.constants.lam = 1 / (6 * variance) := by norm_num [Cst.lam, Cst.nat, Proof.Chain.constants, variance]
  open Moulin.Proof.Window in
  have n : Proof.Chain.constants.nat = 6 * variance := by norm_num [Cst.nat, Proof.Chain.constants, variance]
  open Moulin.Proof.Window in rw [Proof.Chain.rate, n, Cid, Cdig, fh0, tI, xI, hU]
  open Moulin.Proof.Window in simp only [pI, l, Fin.val_zero, pow_zero]
  cases k <;> rfl
theorem pick_eq {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) (k : Proof.Class) (A mu w) :
    pick h A mu w = Option.map newPick <$> Proof.pickOffset k.row h A mu w := by
  simp only [pick, Proof.pickOffset, point_eq k, ranked_eq k, _root_.map_bind, map_pure, Option.map_map]; rfl
/-- The lift is the dither plus the residue, since P is 1 modulo q. -/
theorem lift_eq (k : Size) (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) :
    (liftVec k.lift₁ x.1 d.1, liftVec k.lift₂ x.2 d.2) =
      (modq (d + Proof.residue (cls k).row x d).1, modq (d + Proof.residue (cls k).row x d).2) := by
  rw [← residue_eq]
  exact Prod.ext (funext fun i => Correct.liftForm ..) (funext fun i => Correct.liftForm ..)
end Moulin.IdealSigner
