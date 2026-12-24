import Rime.Estimates.Repair.Witness.Live.Spec
import Rime.Estimates.Witness.Live.World
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
export Rime.Estimates.Live (script_eq ends_of plays_of toyScheme_binds toyKem_sound rowF use_dither use_piece use_nonce rowToy)

def zeroAns {G : Setting} : (x : Point G) → x.Ans
  | .draw _ _ x => by cases x <;> exact 0
  | .dealDraw _ x => by cases x <;> exact 0
  | .mend _ _ x => by cases x <;> exact 0
  | .identity _ | .pieceKey .. | .partyKey .. | .pad _ | .box .. | .rho .. | .image .. | .description _ | .other _
  | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _ | .mac .. | .certify ..
  | .piece .. | .coin .. | .dealDigest .. | .wrap .. => 0
def wrapDig (i : ℕ) : Dig := fun b => if b.val = 0 then Fin.ofNat _ i else 0
def toyH {G : Setting} (cd : Dig → Party G → Key → Coin) : (x : Point G) → x.Ans
  | .identity s => s
  | .coin pid j c => cd pid j c
  | .pad p => if p = 0 ∨ B.take 32 p + 1 = 0 then 1 else fun _ => B.take 32 p + 1
  | .box .. => 1
  | .dealDraw _ (.opening _) => (1 : Seed)
  | .image .. => (0, 1)
  | .pieceKey s _ _ => (0, B.take 64 s)
  | .wrap _ _ i _ _ => wrapDig i
  | .mac _ _ _ x => fun _ => x.sum
  | x => zeroAns x
def coinTable {G : Setting} (T : Signer G) (cd : Dig → Party G → Key → Coin) (sess : (x : T.P) → T.A x) (fips : Bytes → Out) :
    (z : Ora T) → z.Ans
  | .h x => toyH cd x | .a _ => 0 | .s x => sess x | .f y => fips y
abbrev toyTable {G : Setting} (T : Signer G) (sess : (x : T.P) → T.A x) (fips : Bytes → Out) : (z : Ora T) → z.Ans :=
  coinTable T (fun _ _ _ => 0) sess fips
theorem coinTable_support {G : Setting} (T : Signer G) (cd) (sess : (x : T.P) → T.A x) (fips : Bytes → Out)
    (hs : ∀ x, sess x ∈ (T.law x).support) : ∀ z, coinTable T cd sess fips z ∈ (Ora.law z).support := by
  intro z
  rcases z with x | r | x | y
  · cases x with
    | draw _ _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | dealDraw _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | mend _ _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · exact PMF.mem_support_uniformOfFintype _
  · exact hs x
  · exact PMF.mem_support_uniformOfFintype _
theorem toyTable_support {G : Setting} (T : Signer G) (sess : (x : T.P) → T.A x) (fips : Bytes → Out)
    (hs : ∀ x, sess x ∈ (T.law x).support) : ∀ z, toyTable T sess fips z ∈ (Ora.law z).support :=
  coinTable_support T _ sess fips hs

theorem take_zero {n : ℕ} (m : ℕ) : B.take m (0 : B n) = 0 := by
  funext b; simp [B.take, B.slice]
theorem zero_fun : (fun _ : Fin 64 => (0 : Fin 256)) = (0 : Dig) := rfl
@[simp] theorem sum_zeros (k : ℕ) : (List.replicate k (0 : Fin 256)).sum = 0 := by simp
end Rime.Estimates.Repair.Live
