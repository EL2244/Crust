import Rime.Witness.Live.Spec
import Rime.Witness.Live.Text
noncomputable section
namespace Rime.Live
open Classical Finset Function Shared.Games Common
abbrev toyScheme : Scheme where
  VK := Key
  SK := Key
  Sig := Key × Bytes × Bytes
  gen k := (k, k)
  sign sk c m _ := some (sk, c, m)
  verify vk c m s := decide (s = (vk, c, m))
theorem toyScheme_binds : Scheme.Binds toyScheme := by
  intro vk c m c' m' s h h'
  have h := of_decide_eq_true h; have h' := of_decide_eq_true h'
  rw [h] at h'; simp only [Prod.mk.injEq] at h'; exact h'.2
abbrev toyKem : Kem where
  EK := Unit
  DK := Unit
  CT := Key
  gen _ := ((), ())
  valid _ := true
  enc _ m := (m, m)
  dec _ c := c
abbrev Width := (ℕ × ℕ) × ℕ × ℕ
def zeroStr (v : Width) : Strings := if v.1.1 = 0 then stockZero else if h : ∃ X, gaussianSample v.1 v.2 X = some 0 then h.choose else 0
theorem samp_zeroStr (v : Width) (hv : v ∈ widths) : gaussianSample v.1 v.2 (zeroStr v) = some 0 := by
  have h := samp_zero v hv; rw [zeroStr, if_neg ((by decide : ∀ v ∈ widths, v.1.1 ≠ 0) v hv), dif_pos h]; exact h.choose_spec
def dvWidth : Width := ((2 ^ 32 - 16, 1), 2 ^ 28, 1)
def toyF (pw : Width) (nw : ℕ → Width) (coin : ℕ → B 8) : Prf := fun K p c _ =>
  if p = 7 then zeroStr pw (Fin.ofNat _ c) else if p = 2 then zeroStr (nw (K 0).val) (Fin.ofNat _ c)
  else if p = 9 then zeroStr dvWidth (Fin.ofNat _ c) else if p = 5 then fun b => if h : b.val < 8 then coin c ⟨b.val, h⟩ else 0
  else 0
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
def toySeed (n : ℕ) (i : Fin n) : Key := fun b => if b.val = 0 then Fin.ofNat _ i.val else 0
end Rime.Live
