import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.NizkCheat
import Sylvanite.Proof.Math.Nizk.ClientSuites
/-!
The client proof of each suite accepts a true statement, and accepts every statement once the test
on `z`, the last sumcheck equation or the check of the opened columns is dropped. Statements without a
witness exist under every key that passes (K2) (`ClientSound.false`, Witness/NizkClientControl.lean).
-/
open ENNReal Matrix
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Params Client

theorem grind_tail {g : ℕ} (hg : g ≤ 24) :
    (1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ 32 ≤ (2 ^ 256)⁻¹ := by
  have h : (1 - ((2 : ℝ) ^ g)⁻¹) ^ 2 ^ g ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
      (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, mul_neg, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity),
      Real.exp_neg]
    exact inv_anti₀ two_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  have h' : (1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ g ≤ 2⁻¹ := by
    have := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_pow (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))),
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at this
  obtain ⟨d, hd⟩ : ∃ d, 32 = g + (8 + d) := ⟨24 - g, by omega⟩
  rw [hd, pow_add, pow_mul, show ((2 : ℝ≥0∞) ^ 256)⁻¹ = 2⁻¹ ^ 256 from ENNReal.inv_pow]
  refine (pow_le_pow_left' h' _).trans (pow_le_pow_right_of_le_one' (by simp) ?_)
  exact (Nat.pow_le_pow_right two_pos (Nat.le_add_right 8 d) :)

variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] (c : ClientCfg P K)
  (H : Hashes P)
open Classical

/-- Tail A of the client proof under the key `key`. -/
noncomputable def under (key : P.FullKey) :
    TailA (ZMod P.q) K (ClSt H) (Raw c.B) c.nr c.k c.l c.η c.e (c.J₀ + c.J₁) :=
  { c.tail H with front := ⟨fun s => (c.tail H).front.A (s, key),
      fun s => (c.tail H).front.b (s, key), fun s => (c.tail H).front.zok (s, key)⟩ }

omit [Fintype K] in
/-- It is the oracle proof that `ClientCfg.sys` runs. -/
theorem under_iop (key) : (under c H key).iop = (c.tail H).iop.comap (·, key) := rfl

/-- Sizes under which the restart terms add up to at most `2^-190`. -/
structure Small : Prop where
  g : c.g ≤ 24
  n : c.η * (c.nr + c.e + c.e) + c.e * (c.J₀ + c.J₁) ≤ 2 ^ 20
  l : c.l ≤ 2 ^ 5 ∧ 2 * c.l ≤ 2 ^ c.logN
  num : ∃ ψ a zk, 200 ≤ zk ∧ NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk

variable {c H} (ok : c.Ok) (s : Small c)
include ok

theorem under_wf (key) : (under c H key).Wf c.g := { ok.wf (H := H) with }

omit [Fintype K] in
theorem under_fail (key) : Fail (under c H key) ((c.η * (c.nr + c.e + c.e) : ℕ) * (2 ^ 256)⁻¹)
    ((c.e * (c.J₀ + c.J₁) : ℕ) * (2 ^ 256)⁻¹) (c.e * (2 ^ 256)⁻¹)
    (c.l * ((c.l : ℝ≥0∞) / 2 ^ c.logN) ^ 256) :=
  ⟨Raw.mat_none ok.bits_le ok.q_ge _ ok.blkΓ,
    (Pr_mono' _ fun _ hx => Option.map_eq_none_iff.1 hx).trans
      (Raw.mat_none ok.bits_le ok.q_ge _ ok.blkγ),
    (Pr_mono' _ fun _ hx => Option.map_eq_none_iff.1 hx).trans
      (Raw.unif_none ok.bits_le ok.q_ge ok.blkr),
    Raw.pos_none ok.g_le ok.logN_le ok.blkp⟩

include s in
theorem slack_le (key) : slackA (under c H key) Digest ((c.η * (c.nr + c.e + c.e) : ℕ) * (2 ^ 256)⁻¹)
    ((c.e * (c.J₀ + c.J₁) : ℕ) * (2 ^ 256)⁻¹) (c.e * (2 ^ 256)⁻¹)
    (c.l * ((c.l : ℝ≥0∞) / 2 ^ c.logN) ^ 256) ≤ (2 ^ 190)⁻¹ := by
  obtain ⟨ψ, a, zk, hz, num⟩ := s.num
  have u : ∀ {a b : ℕ}, a ≤ b → ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ := fun h =>
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)
  have v : ∀ n : ℕ, n ≤ 2 ^ 20 → (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 200)⁻¹ := fun n h => by
    have := div_le_inv_of_nat (x := n) (y := 2 ^ 256) (z := 2 ^ 200)
      ((Nat.mul_le_mul_left _ h).trans (by norm_num))
    rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have h1 := le_self_add.trans ((num.zk_le c.basis).trans (u hz))
  have h2 : Pr (U (Raw c.B)) (fun x => Raw.grind c.g x = false) ^ 2 ^ 32 ≤ (2 ^ 200)⁻¹ := by
    rw [Raw.grind_false ok.g_le (by have := ok.blkp; omega)]
    exact (grind_tail s.g).trans (u (by omega))
  have h3 : c.l * ((c.l : ℝ≥0∞) / 2 ^ c.logN) ^ 256 ≤ (2 ^ 200)⁻¹ := by
    have : (c.l : ℝ≥0∞) / 2 ^ c.logN ≤ 2⁻¹ := by
      simpa using div_le_inv_of_nat (z := 2) s.l.2
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' this _)) ?_
    rw [← ENNReal.inv_pow]; exact v _ (by have := s.l.1; omega)
  have h4 := num.fresh_le.trans (u (show 200 ≤ num(digestBits) by omega))
  have hn := s.n
  rw [slackA, ClientCfg.card_digest, ZMod.card]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (v _ (by omega)) (v _ (by omega))) h1)
    (add_le_add h2 h3)) (add_le_add h4 (u (show 200 ≤ num(digestBits) by omega)))).trans ?_
  have := div_le_inv_of_nat (x := 7) (y := 2 ^ 200) (z := 2 ^ 190) (by norm_num)
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  refine le_trans (le_of_eq ?_) this
  generalize ((2 : ℝ≥0∞) ^ 200)⁻¹ = x
  ring

omit ok [Fintype K] in
theorem zok_zero (key st) : (under c H key).front.zok st 0 = true := by
  simp [under, ClientCfg.tail, TailA.ofStreams, Front.ofProj, Proj.zok]

/-- Masks that cancel the projection of the zero witness. -/
noncomputable def cancel (key : P.FullKey) (st : ClSt H) (x : Raw c.B) : c.Tab :=
  c.tab ⟨0, 0⟩ (fun r => -((c.tail H).front.proj (st, key) x (c.tab ⟨0, 0⟩ 0) (Fin.castAdd _ r)).val,
    fun r => -((c.tail H).front.proj (st, key) x (c.tab ⟨0, 0⟩ 0) (Fin.natAdd _ r)).val)

omit ok [Fintype K] in
theorem proj_cancel (key st x) : (under c H key).front.proj st x (cancel key st x) = 0 := by
  change (c.tail H).front.proj (st, key) x _ = 0
  funext r
  simp only [cancel, ClientCfg.proj_tab]
  induction r using Fin.addCases <;> simp

/-- The ciphertext whose entries all equal `y` in `u` and zero in `v`. -/
def flatCt (P : Params) (y : Fin (2 ^ P.du)) : P.Ct := ⟨fun _ _ _ => y, fun _ _ _ => 0⟩

omit ok [Fintype K] in
theorem proj_zero (key kid tag h x) :
    (under c H key).front.proj ⟨kid, tag, h, flatCt P 0⟩ x (c.tab ⟨0, 0⟩ 0) = 0 := by
  have d : ∀ D, P.decompressR D (fun _ => 0) = 0 := fun D => by
    have : P.decompress D 0 = 0 := by
      simp [Params.decompress, Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two D.lt_succ_self)]
    simp only [decompressR, this]; exact map_zero _
  have e₀ : vec₀ ⟨0, 0⟩ key h (flatCt P 0) = 0 := by
    funext i; rcases i with i | i | i | i | i <;> simp [vec₀, ClWit.e, ClWit.e', Ct.u, flatCt, d]
  have e₁ : vec₁ ⟨0, 0⟩ key (flatCt P 0) = 0 := by
    funext i; simp [vec₁, ClWit.wh, Ct.v, flatCt, d]
  change (c.tail H).front.proj (_, key) x _ = 0
  funext r
  simp only [ClientCfg.proj_tab, e₀, e₁]
  induction r using Fin.addCases <;> simp

/-- What the four provers achieve, under every key and for every key id, tag and tag value. -/
structure Cheats (c : ClientCfg P K) (H : Hashes P) : Prop where
  /-- The real verifier accepts the zero ciphertext. -/
  real : ∀ key kid tag h, refused Digest (under c H key).iop (under c H key).iop
    ⟨kid, tag, h, flatCt P 0⟩ (c.tab ⟨0, 0⟩ 0) ≤ (2 ^ 190)⁻¹
  norm : ∀ key st, refused Digest (noNorm (under c H key)).iop (noNorm (under c H key)).iop st 0
    ≤ (2 ^ 190)⁻¹
  final : ∀ key st, refused Digest (zeroProj (under c H key)).iop (noFinal (under c H key).iop) st 0
    ≤ (2 ^ 190)⁻¹
  columns : ∀ key st, ∃ msg, refused Digest (withMsg (noColumns (under c H key).iop) msg)
    (noColumns (under c H key).iop) st 0 ≤ (2 ^ 190)⁻¹

include s in
theorem cheats : Cheats c H where
  real key _ _ _ := (acceptsA (under_wf ok key) ok.l_pos (under_fail ok key) fun x => by
    rw [proj_zero]; exact zok_zero ..).trans (slack_le ok s key)
  norm key st := (noNormA (under_wf ok key) ok.l_pos (under_fail ok key) st 0).trans
    (slack_le ok s key)
  final key st := (noFinalA (under_wf ok key) ok.l_pos (under_fail ok key) 0 (zok_zero ..)).trans
    (slack_le ok s key)
  columns key st := ⟨_, (noColumnsA (under_wf ok key) ok.l_pos (under_fail ok key) 0 (cancel key st)
    fun x => by rw [proj_cancel]; exact zok_zero ..).trans (slack_le ok s key)⟩

end Sylvanite.Witness.Cheat

namespace Sylvanite.Witness.Cheat
open Nizk Suites

protected theorem _root_.Sylvanite.SuiteId.cheats (s : SuiteId) (H : Hashes s.P) : Cheats s.cl H :=
  cheats s.clOk ⟨by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel,
    _, _, _, by cases s <;> norm_num, s.numA⟩

/-- Control: without grinding the query round misses its bound. -/
example : ¬ NumCore num(q_P192T) num(qb_P192T) 14 num(psi_P192T) num(k_P192T) num(rows_P192T)
    num(ell_P192T) num(eta_P192T) 0 num(thr_P192T) num(level) :=
  fun h => absurd h.query (by decide +kernel)

end Sylvanite.Witness.Cheat
