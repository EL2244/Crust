import MoulinHelped.Witness.Runs.MoreSigTable
import MoulinHelped.Witness.Runs.RestCoin
open Moulin.Engine Moulin.Proof.Nonce MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
variable {S α β : Type}

theorem gives_then {Q : α → Prop} {P : β → Prop} {p : Program S α} {f : α → Program S β} (hp : p.Gives Q)
    (h : ∀ a, Q a → (f a).Gives P) : (p >>= f).Gives P := by
  induction hp with
  | done ha => exact h _ ha
  | fail => exact .fail
  | step _ ih => exact .step ih

theorem gives_par {Q : α → Prop} {p : Program S α} (hp : p.Gives Q) : ∀ q : Program S β, (p.par q).Gives fun z => Q z.1 := by
  induction hp with
  | done ha => intro q; rw [Program.par]; exact gives_bind q fun _ => .done ha
  | fail => intro q; cases q <;> exact .fail
  | step hk ih =>
    intro q
    cases q with
    | done b => rw [Program.par]; exact gives_then (.step hk) fun _ h => .done h
    | fail => exact .fail
    | step c' k' => rw [Program.par]; exact .step fun r => ih _ _

theorem batching_told [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Row) (kept e : ℕ → S) (K live) :
    (batchProgram r kept e K live).Gives fun out => ∀ τ x, out.revealed τ = some x → ∀ g < 2816,
      out.shared (.nonce τ) g = kept (2816 * live τ + g) + x g • 1 := by
  unfold batchProgram
  dsimp only
  refine gives_then (gives_par (Q := fun y : (ℕ → ℕ → Moulin.Fp) × (ℕ → ℕ → S) × (ℕ → ℕ → S) => ∀ τ, ∀ g < 2816,
    y.2.1 τ g = kept (2816 * live τ + g) + y.1 τ g • 1)
    (gives_bind _ fun y => gives_bind _ fun u => .done fun τ g hg => if_pos hg) _) ?_
  rintro ⟨⟨shown, nx, u⟩, coin⟩ h
  refine .done fun τ x hx g hg => ?_
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
  show (coin τ).elim 0 (fun _ => nx τ) g = _
  rw [show coin τ = some c from hc]; exact h τ g hg

def rowBit (i : ℕ) : Bool := i ∈ [0, 1, 2, 3, 7, 8, 10, 14, 15, 16]
def zeroBit (n : ℕ) : Bool := if n < 247808 then rowBit (n / 11264) else coinBit (n - 247808)
def zeroSign (n : ℕ) : Moulin.Fp := if zeroBit n then sqrtLow 1 else -sqrtLow 1
def zeroOm : Om := (fun i => rowBit i.val, fun i => rowBit (14 + i.val))
theorem tv_zero : tv zeroOm = 0 := by decide +kernel
theorem zeroSign_sq (n : ℕ) : zeroSign n ^ 2 = 1 := by
  unfold zeroSign; split <;> simp [sq, coin_root_sq]
theorem zeroSign_ne (n : ℕ) : zeroSign n ≠ 0 := fun h => by simpa [h] using zeroSign_sq n

theorem progSign_zero {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 = v false n ^ 2) (hv : v false n = zeroSign n) :
    progSignAt y v n = if zeroBit n then 1 else -1 := by
  unfold progSignAt signsOf
  rw [read_smul]
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy, hv, zeroSign_sq, zeroSign]
  split
  · exact inv_mul_cancel₀ coin_root_ne
  · rw [mul_neg, inv_mul_cancel₀ coin_root_ne]

variable {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if zeroBit n then 1 else -1)
include hE

theorem isOne_zero {n : ℕ} (hn : n < 62716 * 4) : isOne (E n) = zeroBit n := by
  unfold isOne
  rw [hE n hn]
  cases zeroBit n <;> simp [Prog.neg_one_ne_one']

theorem nonce_zero (g : Fin 11264) : (blockOf E 0).nonce g = 0 := by
  have h : ∀ h : Fin 11264, (blockOf E 0).2 h = zeroOm := fun h => by
    have hh := h.2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * i + h)) = rowBit i
      rw [isOne_zero hE (by omega), zeroBit, if_pos (by omega), show (247808 * 0 + 11264 * i.val + h.val) / 11264 = i by omega]
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * (14 + i) + h)) = rowBit (14 + i)
      rw [isOne_zero hE (by omega), zeroBit, if_pos (by omega),
        show (247808 * 0 + 11264 * (14 + i.val) + h.val) / 11264 = 14 + i by omega]
  unfold Block.nonce
  rw [sum_eq_zero fun x _ => by rw [h x, tv_zero, mul_zero], mul_zero]

theorem coinOf_zero : coinOf 4 E 0 = coinC ∧ gateVal 4 E 0 = 0 := by
  have hb : ∀ j < 764, bitAt 4 E 0 j = coinBit j := fun j hj => by
    unfold bitAt
    rw [isOne_zero hE (by omega), zeroBit, if_neg (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => hb _ (by omega)), ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (coinBit (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [hb _ (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, hb _ (by omega)]
    simp [coinBit, show ¬ (676 + l < 552) by omega]
omit hE

attribute [local irreducible] batchProgram Block.nonce in
theorem zero_out {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = zeroSign n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧
      (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧ ∀ g, read v (out.shared (.nonce 0) g) = 0 := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if zeroBit n then 1 else -1 :=
    fun n hn => progSign_zero (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg⟩ := coinOf_zero hE
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinC, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = 0 := funext (nonce_zero hE)
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn]
    simp [flat, modP, Moulin.Proof.slice, nth]

theorem batch_zero (key : KeyInfo) (hkey : key.committee = 0) : ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)) (x : ℕ → Moulin.Fp),
    Plain T ∧ BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ) ∧ 3 ≤ N ∧ κ.revealed 0 = some x ∧ (∀ g < 2816, x g = 0) ∧
    Gated (fun j => κ.out j (own' (tb key) T (fun _ => 0) j)) 0 ∧
    ∀ j k, (κ.out j (own' (tb key) T (fun _ => 0) j) (.nonce 0) k).2 = 0 := by
  let δ : Row → ℕ → Pair := fun _ => 0
  have hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, nth_zero'⟩
  have hok := tb_ok key hkey
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hplain, hT0⟩ := exists_plain shifts (trio_ok 1) rfl (tb key) hok rfl (planned _ (trio_ok 1) _ hok rfl) δ
    fun n => if n < (tb key).plan.signs then zeroSign n else 0
  have hT : ∀ n < (tb key).plan.signs, Find.totals (tb key) (own' (tb key) T δ) false n = zeroSign n := fun n hn => by
    rw [hT0 n (by omega), if_pos hn]
  have hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact zeroSign_ne n) fun c hc => by
      rw [hT0 _ (by omega), if_neg (by omega)]
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey hδ hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, h2, hκ, hsq, -, hgives, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem hgives
  obtain ⟨htold, h0, hj, hnx⟩ := zero_out (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num))
    (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain rfl : κ = fun _ => (tb key).plan.ended (tb key) out r₂ := funext fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  obtain ⟨X, hX⟩ := out_curve (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (engine_kept (tb key) i₀ rfl _ _ (hbe.done i₀)) (.nonce 0)
  choose α hα hα0 using fun k => held_curve_at (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (out.shared (.noise 0) k)
  have hN : 3 ≤ N := by
    have : 2 < (L (tb key) T δ batchReplies N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  refine ⟨T, N, _, x, hplain, hbe, hN, hx, fun g hg => ?_, ⟨X, fun m k => (α k m, 0), fun j => ?_, fun j => ?_,
    (hα0 0).trans h0, fun j => (hα0 _).trans (hj j)⟩, fun j k => ?_⟩
  · have h := hnx g
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg] at h
    have hk : Find.totals (tb key) (own' (tb key) T δ) true (2816 * candidateOf (tb key) r₂ 0 + g) = 0 := by
      simp only [Find.totals, hplain.kept]
      simp [through]
    rw [Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    exact (zero_add _).symm.trans ((congrArg (· + x g) hk.symm).trans h)
  · have h := hX j (mem_univ _)
    rw [tb_f] at h
    exact h
  · funext k
    have h := hα k j (mem_univ _)
    rw [tb_f] at h
    exact Prod.ext (by rw [vals_curve_fst]; exact h) (by rw [vals_curve_snd]; simp [Plan.ended])
  · simp only [Plan.ended]
    split_ifs
    · rw [hplain.kept]; rfl
    · rfl
end MoulinHelped.Witness.More
