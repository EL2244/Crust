import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunAsks
/-! # The values of the four rounds -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}
open MoulinHelped.Fast.Witness (zeroPick shares_zero)
/-- The steps f, what follows them, and the messages W. -/
structure Four (key : KeyInfo) (x : Sit → OutputShares) (p : ReadyBatch) (f : ℕ → Sit → Outgoing Tri OutputShares) (k : ℕ → Sit → Next Tri) (W : ℕ → Sit → Message Tri) : Prop where
  first : ∀ j, eval Chain.table (asked (fastSigning (tb key) j p [0] [])) = .send (f 0 j) (k 0 j)
  word : ∀ n j, W n j = { sum := told key j (x j) (f n j) }
  live : ∀ n < 4, ∀ j, n = 0 ∨ liveIn (f n j).step = 1
  size : ∀ n < 3, ∀ j, sizeOf (tb key) [0] (f n j).step = wide n
  more : ∀ n < 3, ∀ j v, (f n j).step ≠ .release v
  next : ∀ n < 3, ∀ j, eval Chain.table (asked (k n j { sum := cut (wide n) (∑ i ∈ (tb key).signers, (W n i).sum) } 0)) = .send (f (n + 1) j) (k (n + 1) j)
  verdict : ∀ n < 3, ∀ j ∈ (tb key).signers, (∃ v, (f (n + 1) j).step = .release v) → ∀ c, Owns (tb key).signers (wide n) j c →
    (cut (wide n) (∑ i ∈ (tb key).signers, (W n i).sum) c).2 + ((((f n j).body (additiveShares (tb key) j (x j))).sum + sgn j) c).2 = 0
  one : ∑ i ∈ (tb key).signers, cut (0, 1536) (W 0 i).sum = 0
  four : ∑ i ∈ (tb key).signers, cut (1280, 0) (W 3 i).sum = 0
  shown : ∀ j ∈ (tb key).signers, ((W 3 j).sum 0).1 ≠ 0
theorem four (key : KeyInfo) (x : Sit → OutputShares) (p : ReadyBatch) (hm : ∀ j, x j .macKeys = 0) (hn : ∀ j, x j (.nonce 0) = 0) (hp : ∀ j, x j .part = cut (11664, 128) (sgn j)) :
    ∃ f k W, Four key x p f k W := by
  let t := tb key; let s := t.signers
  have card : #s = 3 := by rw [show s = _ from signers_eq key]; decide
  have pads : ∑ i ∈ s, sgn i = 0 := by
    rw [show s = _ from signers_eq key]; simp only [sgn]; rw [← sum_smul, show ∑ i ∈ S1, (if i.val = 3 then 2 else -1 : ℤ) = 0 by decide, zero_smul]
  have parts : ∑ i ∈ s, cut (11664, 128) (sgn i) + 0 = 0 := by simp only [← cutL_apply]; rw [← map_sum, pads, map_zero, add_zero]
  have xm (j) : additiveShares t j (x j) .macKeys = 0 := shares_zero t j (hm j)
  have xn (j) : additiveShares t j (x j) (.nonce 0) = 0 := shares_zero t j (hn j)
  have xp (j) : additiveShares t j (x j) .part = cut (11664, 128) (sgn j) := (if_pos rfl).trans (hp j)
  have padded {m : Sit → Vals} (h : ∑ i ∈ s, m i = 0) : ∑ i ∈ s, (m i + sgn i) + 0 = 0 := by rw [sum_add_distrib, pads, h, add_zero, add_zero]
  have lin {L : OutputShares → Vals} (hL : IsLinearMap Twin L) : ∑ i ∈ s, L (Pi.single .part (cut (11664, 128) (sgn i))) = 0 := by
    have := parts_cancel hL parts
    rwa [Pi.single_zero, hL.map_zero, add_zero] at this
  choose mu emu using fun j => asked_first (t := t) (i := j) Chain.table p []
  let Y (n : ℕ) (f : Sit → Outgoing Tri OutputShares) : Vals := cut (wide n) (∑ i ∈ s, told key i (x i) (f i))
  let f₀ : Sit → Outgoing Tri OutputShares := fun _ => sentW p.A [0] (p.on [0])
  let f₁ : Sit → Outgoing Tri OutputShares := fun _ => sentGv t p.maskedKey zeroPick [0] [0] (Y 0 f₀)
  let f₂ (j : Sit) := sentAcc t j zeroPick [0] (Y 1 f₁)
  let f₃ (j : Sit) := sentShut t j zeroPick [0] (Y 1 f₁) (Y 2 f₂)
  let f (n : ℕ) : Sit → Outgoing Tri OutputShares := match n with | 0 => f₀ | 1 => f₁ | 2 => f₂ | _ => f₃
  let k (n : ℕ) (j : Sit) : Next Tri := match n with
    | 0 => fun r _ => shortGv t j p [0] (mu j) r.sum | 1 => fun r _ => shortAcc t j zeroPick [0] r.sum
    | 2 => fun r _ => shortShut t j zeroPick [0] (Y 1 f₁) r.sum | _ => fun _ _ => .fail
  have gv (y : Vals) : (List.range 32).countP (gvOf [0] y · ≠ none) = 1 := by
    rw [List.countP_congr (q := (· = 0)) fun τ _ => by by_cases u : τ = 0 <;> simp [gvOf, u, List.idxOf?_cons, Ne.symm]]; decide
  have l₂ (y : Vals) : [0].filter (gvOf [0] y · ≠ none) = [0] := List.filter_cons_of_pos (by simp [gvOf])
  have z₂ (y : Vals) : sizeOf t [0] (.accept (gvOf [0] y)) = wide 2 := by simp only [sizeOf, l₂]; rw [show #t.signers = 3 from card]; rfl
  have z₃ (y : Vals) : sizeOf t [0] (.release (gvOf [0] y)) = (1280, 0) := by simp only [sizeOf, l₂]; rfl
  have cl (n i y) : cut n (leaves s n false i y) = leaves s n false i y := by funext c; simp only [leaves, cut]; split_ifs <;> rfl
  have m₃ (i) : ((f₃ i).body (additiveShares t i (x i))).sum = Brief.rows [0] (1280, 0) (shutter t [0] (Y 2 f₂) (Pi.single .part (cut (11664, 128) (sgn i)))) := by
    rw [← xp]; exact shut_part _ _ (xm i) (xn i)
  refine ⟨f, k, fun n j => { sum := told key j (x j) (f n j) }, emu, fun _ _ => rfl, fun n u j => ?_, fun n u j => ?_, fun n u j v => ?_, fun n u j => ?_, fun n u j v e c own => ?_, ?_, ?_, fun j v => ?_⟩
  · interval_cases n
    · exact .inl rfl
    · exact .inr (show (List.range 32).countP (zeroPick · ≠ none) = 1 by
        rw [List.countP_congr (q := (· = 0)) fun τ _ => by by_cases u : τ = 0 <;> simp [zeroPick, u]]; decide)
    · exact .inr (gv _)
    · exact .inr (gv _)
  · interval_cases n
    · rfl
    · show (let n := ([0].filter (zeroPick · ≠ none)).length; (n, 8 * n)) = _
      rw [show [0].filter (zeroPick · ≠ none) = [0] from List.filter_cons_of_pos (by simp [zeroPick])]; rfl
    · exact z₂ _
  · interval_cases n <;> nofun
  · interval_cases n
    · exact asked_second (fun _ => rfl) p _ _
    · rfl
    · rfl
  · interval_cases n
    · obtain ⟨_, e⟩ := e; cases e
    · obtain ⟨_, e⟩ := e; cases e
    have := verdict_true (z := fun i => ((f₂ i).body (additiveShares t i (x i))).sum + sgn i) (padded (by
      simp only [f₂, fun i => acc_part (t := t) (i := i) j zeroPick [0] (Y 1 f₁) (xm i), xp]; exact lin (lin_sentAcc t j zeroPick [0] _))) v c own
    rw [add_zero] at this
    refine Eq.trans (congrArg (fun y : Vals => (cut (wide 2) y c).2 + _) (sum_congr rfl fun i _ => ?_)) this
    exact congrArg (leaves s · true i _) (z₂ _)
  · have := sum_true (n := (0, 1536)) (padded (m := fun i => ((f₀ i).body (additiveShares t i (x i))).sum)
      (sum_eq_zero fun i _ => Fast.Witness.sentW_zero (G := Tri) _ _ _ _ fun τ u => by rw [List.mem_singleton.1 u]; exact xn i)) (cut_zero _)
    rw [add_zero] at this
    exact (sum_congr rfl fun i _ => cl ..).trans this
  · have := sum_true (n := (1280, 0)) (padded (m := fun i => ((f₃ i).body (additiveShares t i (x i))).sum)
      (by simp only [m₃]; exact lin (Lin.rows [0] (1280, 0) (lin_shutter t [0] _)))) (cut_zero _)
    rw [add_zero] at this
    refine (sum_congr rfl fun i _ => ?_).trans this
    exact (congrArg (fun n => cut (1280, 0) (leaves s n false i _)) (z₃ _)).trans (cl ..)
  · show (leaves s (sizeOf t [0] (.release (gvOf [0] _))) false j (((f₃ j).body (additiveShares t j (x j))).sum + sgn j) 0).1 ≠ 0
    rw [z₃, m₃]
    have a := rows_one (l := [0]) (e := 0) (τ := 0) (k := 0) (1280, 0) (shutter t [0] (Y 2 f₂) (Pi.single .part (cut (11664, 128) (sgn j)))) rfl (by decide)
    have b : (shutter t [0] (Y 2 f₂) (Pi.single .part (cut (11664, 128) (sgn j))) 0 0).1 = 0 := by
      have g : macTimes t 0 (Pi.single .part (cut (11664, 128) (sgn j))) (MacField.element (Y 2 f₂) ([0].idxOf 0)) = 0 := by
        rw [← (lin_guarded t 0 (MacField.element (Y 2 f₂) ([0].idxOf 0))).map_zero]; unfold macTimes macOf; simp
      simp only [shutter, g, add_zero, depositOf, skip, Pi.single_eq_same, cut]
      unfold sgn unit; split_ifs <;> simp
    simp only [leaves, cut, Pi.add_apply, Prod.fst_add, if_pos (show 0 < 1280 by decide)]
    rw [show 0 = 1280 * 0 + 0 from rfl, a, b, zero_add]
    unfold sgn unit; split_ifs
    · simp only [Pi.smul_apply, Pi.single_eq_same, Prod.smul_fst]; decide
    · simp
end MoulinHelped.Sealed.OnBytes.RunSix
