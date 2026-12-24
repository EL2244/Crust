import Refine.Rime.Witness.Real.Key
import Refine.Rime.Witness.Twin.Pick
import Refine.Rime.Witness.Real.Run.Draw0
import Refine.Rime.Witness.Real.Run.Draw1
import Refine.Rime.Witness.Real.Run.Draw2
import Refine.Rime.Witness.Real.Run.Pick0
import Refine.Rime.Witness.Real.Run.Pick1
import Refine.Rime.Witness.Real.Run.Pick2
import Refine.Rime.Witness.Real.Run.Open
/-! # From the values of the run to Commit and to the picks of the model -/
noncomputable section
namespace RimeReal
open Classical Rime Rime.Tie Rime.Tie.Witness Rime.Tie.Witness.Whole Rime.Encoding Rime.Masked Finset RimeReal.Values
open Common hiding Dig Seed
open Fips204 (ml65 real toMat integerToBytes)
open Fips204.Twin (dig hashNum now_eq)
open Fips204.Keccak (shake256 shake128)
open Refine.Mldsa (used)
open RimeTwin (Try pieceOf nonceOf ballOf rests phasesOf blockOf nonceIs nonceIs_spec picks_spec coinsN coinsN_spec matrixT_spec)
attribute [local instance] form
attribute [local irreducible] gaussianSample keyCheck stockPiece cells Rime.choose Wide.intt Common.image Oracles.matrix wide accept
  combine phases admissible sampleInBall w1Encode maskOf hashNum padded
attribute [local irreducible] Values.xi1 Values.key1 Values.own1 Values.pieceKey1 Values.pieceLabel1 Values.piece1 Values.boxed1 Values.mac1
  Values.certified1 Values.token1 Values.sd1 Values.coin1 Values.xi2 Values.key2 Values.own2 Values.pieceKey2
  Values.pieceLabel2 Values.piece2 Values.boxed2 Values.mac2 Values.certified2 Values.token2 Values.sd2 Values.coin2 Values.pid
  Values.idLabel Values.shared Values.pub Values.gid Values.mu Values.handle Values.ssid Values.lb Values.keySum Values.sigSum
  Values.sum Values.column0 Values.column1 Values.label01 Values.nonce01 Values.label02 Values.nonce02 Values.score0
  Values.cells0 Values.opened0 Values.high0 Values.label11 Values.nonce11 Values.label12 Values.nonce12 Values.score1
  Values.cells1 Values.opened1 Values.high1 Values.label21 Values.nonce21 Values.label22 Values.nonce22 Values.score2
  Values.cells2 Values.opened2 Values.high2
variable {φ : Fns} {κ : Caps 2}

/-- A value for each attempt. -/
def three {α : Type} (a b c : α) (k : Fin 3) : α := if k = 0 then a else if k = 1 then b else c
theorem all3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ k, P k := Fin.forall_fin_succ.2 ⟨a, both b c⟩
abbrev tries := three try0 try1 try2
variable (φ κ) in
abbrev vals (j : Fin 2) : Masked.Values (rowAt 3) := drawn (std φ κ) (grp φ κ) (share φ κ) j
variable (φ κ) in
abbrev desk : Desk (ρ := rowAt 3) φ.stock κ := last (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ) 0
variable (φ κ) in
theorem at_step {x : Masked.Point (rowAt 3) (φ.stock.world κ)} {n head parts y} (e : inputMasked pre x = frame head parts)
    (h : gives n head parts y = true) : (Stream.cut (shake256 (inputMasked pre x)) 0 n).bytes = y := e ▸ gives_spec h
theorem group_is : (grp φ κ).gid.bytes = gid := gid_eq

/-! ## Commit -/
theorem token_is : ∀ j, (vals φ κ j).token.bytes = two token1 token2 j := by
  have h : (handleAt (std φ κ)).bytes = handle :=
    at_step φ κ (x := .handle _) (by simp only [inputMasked, heads, String.reduceAppend, B.bytes]; erw [List.ofFn_const]; rfl) handle_is
  have z : B.bytes (0 : Key) = .replicate 32 0 := List.ofFn_const ..
  exact both (at_step φ κ (x := .token ..) (by simp only [inputMasked, heads, String.reduceAppend, group_is, h, z]; rfl) token1_is)
    (at_step φ κ (x := .token ..) (by simp only [inputMasked, heads, String.reduceAppend, group_is, h, z]; rfl) token2_is)
theorem nonce_at (j : Fin 2) (k : Fin 3) {key tk l Y n} (e₁ : two key1 key2 j = key) (e₂ : two token1 token2 j = tk) (e₃ : k.val = n)
    (h₁ : gives 64 "rime/masked-65/nonce" [tk, le16 n] l = true) (h₂ : nonceIs key l Y = true) : (vals φ κ j).nonce k = some (nonceOf Y) := by
  have a : (hs (std φ κ) (.nonce (vals φ κ j).token k)).bytes = l :=
    at_step φ κ (x := .nonce ..) (by simp only [inputMasked, heads, String.reduceAppend, token_is, e₂, e₃]) h₁
  rw [← nonceIs_spec h₂, ← a, ← e₁, ← root_is (φ := φ) (κ := κ) j]; rfl
theorem nonce_is : ∀ k, (vals φ κ 0).nonce k = some (nonceOf (tries k).nonce1) ∧ (vals φ κ 1).nonce k = some (nonceOf (tries k).nonce2) :=
  all3 ⟨nonce_at 0 0 rfl rfl rfl label01_is nonce01_drawn, nonce_at 1 0 rfl rfl rfl label02_is nonce02_drawn⟩
    ⟨nonce_at 0 1 rfl rfl rfl label11_is nonce11_drawn, nonce_at 1 1 rfl rfl rfl label12_is nonce12_drawn⟩
    ⟨nonce_at 0 2 rfl rfl rfl label21_is nonce21_drawn, nonce_at 1 2 rfl rfl rfl label22_is nonce22_drawn⟩
theorem sd_is : ∀ j, (vals φ κ j).sd.bytes = two sd1 sd2 j := by
  have (j : Fin 2) {key tk y} (e₁ : two key1 key2 j = key) (e₂ : two token1 token2 j = tk) (h : starts key 4 2 tk 48 y = true) :
      (vals φ κ j).sd.bytes = y := by
    rw [← starts_spec (by decide) (by decide) h, ← e₁, ← e₂, ← root_is (φ := φ) (κ := κ) j, ← token_is (φ := φ) (κ := κ) j]; rfl
  exact both (this 0 rfl rfl sd1_is) (this 1 rfl rfl sd2_is)
/-- The digest and the pad of party j, from the stream on x. -/
theorem stream_is (j : Fin 2) {n y} (e₁ : number (G := GG φ κ) j = n) (e₂ : two sd1 sd2 j = y) :
    let x := frame "rime/masked-65/commit" [gid, le16 n, y]; (vals φ κ j).commit.bytes = integerToBytes (hashNum x 5824) 64 ∧
      ∀ k i, ((vals φ κ j).pad k i).val = dig 10 (hashNum x 5824 / 256 ^ 64) (1536 * k.val + i) := by
  intro x
  have e : inputMasked (ρ := rowAt 3) (W' := φ.stock.world κ) pre (.commit (grp φ κ).gid j (vals φ κ j).sd) = x := by
    simp only [inputMasked, heads, String.reduceAppend, group_is, sd_is, e₂]; exact e₁ ▸ rfl
  have := opens_at (O := std φ κ) (g := grp φ κ) (s := share φ κ) (fun _ => rfl) j
  rw [← commit_bytes, ← e]
  exact ⟨congrArg (·.1.bytes) this.symm, fun k i => (congrArg (fun z => (z.2 k i).val) this.symm).trans (pad_val _ k i)⟩

/-! ## Picks -/
variable (φ κ) in
def cellsAt (k : Fin 3) : Wrap 1 :=
  (cellOf (image (grp φ κ).A (nonceOf (tries k).nonce1))).wrap + (cellOf (image (grp φ κ).A (nonceOf (tries k).nonce2))).wrap
theorem sum_is (k : Fin 3) : (desk φ κ).sum k = cellsAt φ κ k + (vals φ κ 0).pad k + (vals φ κ 1).pad k := by
  have : (desk φ κ).sum = paddedAt (grp φ κ) (vals φ κ 0) + paddedAt (grp φ κ) (vals φ κ 1) := Fin.sum_univ_two _
  rw [this, Pi.add_apply, paddedAt, paddedAt, (nonce_is k).1, (nonce_is k).2, Option.getD_some, Option.getD_some, cellsAt]; abel
theorem opened_is (k : Fin 3) : (desk φ κ).opened k = openSum 2 (cellsAt φ κ k) := by
  have : (desk φ κ).pad = (vals φ κ 0).pad + (vals φ κ 1).pad := Fin.sum_univ_two fun j => (vals φ κ j).pad
  rw [Desk.opened, sum_is, this, Pi.add_apply, add_assoc, add_sub_cancel_right]
theorem matrix_facts : (∀ k, (∀ i, (cellsAt φ κ k i).val = dig 10 (three cells0 cells1 cells2 k) i) ∧
      phases (grp φ κ).A (openSum 2 (cellsAt φ κ k)) = phasesOf (tries k).opened column0 column1) ∧
    ∃ s, combine (grp φ κ).A (rests q 6 23 sum) (rests 16 6 4 try0.high) try0.ct (ballOf try0.ball)
      (bare try0.ball piece1 try0.nonce1 + bare try0.ball piece2 try0.nonce2 + shiftOf try0.shift) = some s ∧ real.h (sigBytes s) 32 = sigSum := by
  obtain ⟨B, f, e, hf, h⟩ := matrixT_spec open_check
  obtain ⟨B', g, e', hg, k⟩ := matrixT_spec key_check
  obtain rfl := Option.some.inj (e.symm.trans e')
  have m : toMat B = (grp φ κ).A := Combine.matrix_out (std φ κ) rho e
  rw [m] at hf hg
  simp only [Bool.and_eq_true] at h k
  have c := columns_spec hg k.2
  exact ⟨all3 (opens_spec hf h.1.1.1 c) (opens_spec hf h.1.1.2 c) (opens_spec hf h.1.2 c), combines_spec hf h.2⟩
theorem mu_is : (desk φ κ).mu (std φ κ) (grp φ κ) = mu := (mu_same _).symm.trans keyed.choose_spec.2.2.2.2.2
theorem picked (k : Fin 3) : let X := cells (grp φ κ).A 21372 ((desk φ κ).opened k)
    (desk φ κ).pick (std φ κ) (grp φ κ) k = some ⟨mu ++ w1Encode (rests 16 6 4 (tries k).high), (tries k).ct, ballOf (tries k).ball⟩ ∧
      X.shift = (tries k).shift ∧ X.w1 (tries k).pick = rests 16 6 4 (tries k).high := by
  have b : (phasesOf (tries k).opened column0 column1).best 21372 = (tries k).shift := all3 (P := fun k =>
    (phasesOf (tries k).opened column0 column1).best 21372 = (tries k).shift) best0 best1 best2 k
  have p : RimeTwin.picks column0 column1 sum mu (tries k) = true := all3 (P := fun k =>
    RimeTwin.picks column0 column1 sum mu (tries k) = true) picks0 picks1 picks2 k
  obtain ⟨p₀, p₁, p₂, p₃, p₄, -⟩ := picks_spec (matrix_facts.1 k).2 b p
  rw [← opened_is] at p₀ p₁ p₂ p₃
  refine ⟨?_, p₀, p₁⟩
  rw [Desk.pick, value_steer, funext (Combine.value_hash _ ()), mu_is, keyed.choose_spec.2.2.1, steerAt, chosen]
  refine (congrArg (Option.map _) p₂).trans (congrArg some ?_)
  refine (congrArg (fun c => Pick.mk _ c (sampleInBall (real.out c))) p₃).trans ?_
  rw [p₄]; exact congrArg (fun x => Pick.mk (mu ++ w1Encode x) _ _) p₁

end RimeReal
