import Rime.Mldsa87.Witness.Live.Samp
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.KeyWorld
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
def zeroStr (v : Width) : Strings := if h : ∃ X, gaussianSample v.1 v.2 X = some 0 then h.choose else 0
theorem samp_zeroStr (v : Width) (hv : v ∈ widths) : gaussianSample v.1 v.2 (zeroStr v) = some 0 := by
  have h := samp_zero v hv; rw [zeroStr, dif_pos h]; exact h.choose_spec
def toyF (pw : Width) (nw : ℕ → Width) (tag : ℕ → Dig → Block) : Prf := fun _ p c lab =>
  if p = 7 then zeroStr pw (Fin.ofNat _ c) else if p = 2 then zeroStr (nw (lab 0).val) (Fin.ofNat _ c)
  else if p = 4 then tag c lab else 0
variable (pw : Width) (nw : ℕ → Width) (tag : ℕ → Dig → Block) (K : Key) (lab : Dig)
theorem use_id (c) : (toyF pw nw tag).use K (.id c lab) = (0 : Dig) := by funext i; simp [Prf.use, toyF, Block.cut]
theorem use_piece : (toyF pw nw tag).use K (.piece lab) = zeroStr pw := by funext i; simp [Prf.use, toyF]
theorem use_nonce : (toyF pw nw tag).use K (.nonce lab) = zeroStr (nw (lab 0).val) := by funext i; simp [Prf.use, toyF]
theorem use_coins : (toyF pw nw tag).use K (.coins lab) = fun _ => 0 := by funext i b; simp [Prf.use, toyF, Block.cut]
theorem use_abort : (toyF pw nw tag).use K (.abort lab) = (tag 2 lab).cut 0 48 := by simp [Prf.use, toyF]
theorem use_seed : (toyF pw nw tag).use K (.seed lab) = (tag 3 lab).cut 0 48 := by simp [Prf.use, toyF]
abbrev toyWorld (n : ℕ) (C : Finset (Fin n)) (h : Fin n) (F : Prf) : World n := ⟨C, h, toyScheme, toyKem, F, 99, 99, 99, 99, 99⟩
def zeroAns {G : Setting} : (x : Point G) → x.Ans
  | .draw _ _ x => by cases x <;> exact 0
  | .dealDraw _ x => by cases x <;> exact 0
  | .identity _ | .pieceKey .. | .pairKey _ | .pad _ | .box .. | .rootKey _ | .rho .. | .image .. | .description _ | .other _
  | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _ | .mac .. | .certify ..
  | .id _ | .piece .. | .coin .. | .dealDigest .. => 0
def toyH {G : Setting} : (x : Point G) → x.Ans
  | .identity s => s
  | .entry (.one e) => B.take 64 e.nonce
  | .entry (.two e) => B.take 64 e.coin
  | .round _ _ _ e => e
  | .coin _ _ c => B.take 64 c
  | .rho _ c => (∑ j, c j, 0)
  | .dealDigest _ _ _ x => B.take 64 (x.headD 0)
  | .pair k .. => B.take 64 k
  | .tag p x => p + B.take 64 (x.headD 1 - 1)
  | .view _ k es _ => if k = 2 ∧ B.take 64 (2 : Key) ∈ es then 1 else 0
  | .pad _ => 1
  | .box .. => 1
  | .dealDraw _ (.opening _) => (1 : Seed)
  | .give p => p
  | .image V _ si => (B.take 64 (si - 1), fun k => if V ≠ 0 ∨ k.val = 0 ∧ si = 0 then 0 else 1)
  | .mac _ _ _ x => fun _ => x.sum
  | x => zeroAns x
def toyTable {G : Setting} (T : Signer G) (sess : (x : T.P) → T.A x) (fips : Bytes → Out) : (z : Ora T) → z.Ans
  | .h x => toyH x | .a _ => 0 | .s x => sess x | .f y => fips y
theorem toyTable_support {G : Setting} (T : Signer G) (sess : (x : T.P) → T.A x) (fips : Bytes → Out)
    (hs : ∀ x, sess x ∈ (T.law x).support) : ∀ z, toyTable T sess fips z ∈ (Ora.law z).support := by
  intro z
  rcases z with x | r | x | y
  · cases x with
    | draw _ _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | dealDraw _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · exact PMF.mem_support_uniformOfFintype _
  · exact hs x
  · exact PMF.mem_support_uniformOfFintype _
end Rime.Mldsa87.Live
