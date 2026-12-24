import Rime.BoundSessions.Model.Protocol
noncomputable section
namespace Rime.BoundSessions.Live
open Classical Finset Function Shared.Games Common
def zeroAns {G : Setting} : (x : Point G) → x.Ans
  | .draw _ _ x => by cases x <;> exact 0
  | .dealDraw _ x => by cases x <;> exact 0
  | .identity _ | .pieceKey .. | .pairKey _ | .pad _ | .box .. | .rootKey _ | .rho .. | .image .. | .description _ | .other _
  | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _ | .mac .. | .certify ..
  | .id _ | .piece .. | .coin .. | .dealDigest .. | .lock .. => 0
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
end Rime.BoundSessions.Live
