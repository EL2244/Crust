import SeedEngine.Setup.Witness.FreshRun
import SeedEngine.Setup.Witness.Hedged
import SeedEngine.Witness.ProgramSplit

/-! # The set-up and the engine at the sizes with two moduli -/
noncomputable section
namespace SeedEngine.Setup.Witness
open Finset Function Classical Common
open _root_.SeedEngine.Setup.Setting

set_option exponentiation.threshold 512 in
/-- **`FreshAtSize` with the moduli `q` and 1021.** The sizes of the engine are those of `AtSizePaired`. All other premises and the
bound are the same. -/
theorem fresh_paired : ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting), P.Ok → ∀ (T : Serves E K P)
  (X : E.Profile) (F : P.Dg → K.Fn) (C : Finset E.Sets) (M) (l : ℕ) (δ : ℝ), E.Paired l → E.Rings l X.used → Premises K X C M (q ^ 11) 1 1 δ →
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 →
  ∀ (W : P.Wiring) (D : Hedging W), W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
  ∀ (A : Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (N : SeedEngine.Setting.Counts) (m : ℕ),
  Setting.Counted A N m → N.Capped X → E.perStep * m * δ ≤ 1 / 2 ^ 129 →
  A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
  let A' := (above T X F A).via (reorder D)
  Setting.hedged D A' < goal T X F (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
    |setTerms T X F (freshOpens D) (freshSimulator D) C A| + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169 := by
  intro E _ K P okP T X F C M l δ s r pre hK hD hn hN W D hf hF A N m hc cap hδ hq
  have a := wholeFresh E K P okP T X F C M _ 1 1 δ pre W D A N m (2 ^ 128) (2 ^ 128) hc
    (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
    (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
  have b := atSize P W (unhedged D ((above T X F A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
  have c := SeedEngine.Proof.whole_paired s (SeedEngine.Proof.rings_mono pre.profile.rowed r) cap
  have c' : (N.calls E : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have d : (N.calls E : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
  have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 120 + 1 / 2 ^ 129 + (2 ^ 128) ^ 2 / 2 ^ 512 ≤
      1 / 2 ^ 119 := by norm_num
  dsimp only at a ⊢
  rw [price, SeedEngine.Setting.readCost, s.digest, hF, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_pow 2 128,
    Nat.cast_ofNat] at a
  linarith

open GyreHelped.Links (Key Digest) in
open Serving Served Keyed.Witness ENNReal in
set_option exponentiation.threshold 600 in
/-- **The premises hold together, and an honest run passes.** Take at most 32 holders, each of whom picks `q` or the short form of 1021 and
runs the sums of this modulus alone. The profile uses the ring of a modulus exactly if some holder picks it. Some streams under one hidden seed, a
set-up with keys of 32 bytes and digests of 64 bytes, a KEM and 64 fresh bytes then meet the premises of `fresh_paired` on types, sizes and rules.
The honest run of set-up, admission and batch, on terms that fit and with a run for each holder, keeps to the caps. If all holders are honest,
it passes but for `2⁻²⁴⁸`. The proof takes streams of bits, constant hashes for names, keys and lists, a constant function under pair keys, and a
toy KEM that hides nothing. -/
theorem paired_run (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) (few : Z.N ≤ 32) (j₀ : Fin Z.N) (known) :
    let E := SeedEngine.Witness.Short.G Z
    let X := SeedEngine.Witness.Split.profile Z pick
    let p := SeedEngine.Witness.Split.plan Z pick known j₀
    (∀ m, .odd m ∈ X.used ↔ ∃ j, m = pick j) ∧
    ∃ (K : E.Keying) (P : Setting), P.Ok ∧ ∃ (T : Serves E K P) (M : _), E.Paired 256 ∧ E.Rings 256 X.used ∧
      Premises K X {E.plus} M (q ^ 11) 1 1 (1 / 2 ^ 300) ∧ Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
      Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32 ∧
      ∃ (W : P.Wiring) (D : Hedging W), W.κ.failure ≤ 1 / 2 ^ 174 ∧ Fintype.card D.Fresh = 2 ^ 512 ∧
      ∃ τ run c₀ N m, T.fits τ ∧ Set.InjOn run (P.holders τ) ∧ Setting.Counted (freshRun D X τ run c₀ T j₀ p) N m ∧ N.Capped X ∧
        E.perStep * (m : ℕ) * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129 ∧ (freshRun D X τ run c₀ T j₀ p).Calls hashes 0 ∧
        (Z.corrupt = ∅ → ∀ F, 1 - 1 / 2 ^ 248 ≤ Setting.hedged D ((above T X F (freshRun D X τ run c₀ T j₀ p)).via (reorder D))) := by
  intro E X p
  obtain ⟨ok, s, -, r, ⟨M, hM⟩, used, -⟩ := SeedEngine.Witness.Split.split_ok Z pick
  have c : Fintype.card E.H = Z.N := Fintype.card_fin _
  have a₁ : E.f + 2 ≤ Fintype.card E.H := by
    have := Z.one
    have := Z.many
    exact le_of_le_of_eq (show Z.f + 2 ≤ Z.N by omega) c.symm
  have a₂ : Fintype.card E.H ≤ 32 := c.trans_le few
  have b : ∀ B ∈ E.family, 2 ≤ #B := fun B h => absurd h (notMem_empty _)
  have k : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have d : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have pre : Premises (bitKeying E) X {E.plus} M (q ^ 11) 1 1 (1 / 2 ^ 300) :=
    ⟨ok, hM, by norm_num [q], SeedEngine.Proof.least_paired s r, .inl rfl, (bits_meet ..).1, mem_singleton_self _,
      fun U hU => by rw [mem_singleton.1 hU]; exact ok.within⟩
  have fits := SeedEngine.Witness.Split.plan_fits Z pick known j₀
  have good := (hM.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  have last : p.prog.last ≤ 12 := by
    have : p.prog.height ≤ 6 := Finset.sup_le fun c _ => (good.shape.blocks c).1
    have : p.prog.depth = 5 := rfl
    rw [SeedEngine.Setting.Program.last_eq_closing rfl]
    unfold SeedEngine.Setting.Program.closing
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 32 := a₂
  have calls : p.calls ≤ 2 ^ 27 := by
    change 2 + Fintype.card ((s : Bool) × Empty) + Fintype.card (Fin Z.N) * (4 + Fintype.card Bool) +
      (p.prog.last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 11)) ≤ _
    rw [show parts 11 = 66 from rfl, @Fintype.card_eq_zero _ _ ⟨fun c => c.2.elim⟩, Fintype.card_bool]
    calc _ ≤ 2 + 0 + 32 * (4 + 2) + (12 + 1) * ((32 + 1) * (2 + 32 * 66)) := by gcongr
      _ ≤ _ := by norm_num
  have most : p.calls + 1 ≤ 2 ^ 28 := (Nat.succ_le_succ calls).trans (by norm_num)
  have cap : SeedEngine.Setting.Counts.Capped ⟨p.calls + 1, p.calls + 1, p.calls + 1, p.calls + 1, 1⟩ X := by
    refine ⟨?_, by norm_num, most.trans (by norm_num), most.trans (by norm_num), few.trans (by norm_num)⟩
    change (p.calls + 1) + (2 + (Fintype.card (Fin Z.N) + 1) * parts 11) * (p.calls + 1) ≤ _
    rw [show parts 11 = 66 from rfl]
    calc _ ≤ 2 ^ 28 + (2 + (32 + 1) * 66) * 2 ^ 28 := by gcongr
      _ ≤ _ := by norm_num
  have cost : E.perStep * (p.calls + 1 : ℕ) * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129 := by
    have x : (E.perStep : ℝ) ≤ 2 ^ 38 := (Nat.cast_le.2 (perStep_le E a₂)).trans_eq (by norm_num)
    have y : ((p.calls + 1 : ℕ) : ℝ) ≤ 2 ^ 28 := (Nat.cast_le.2 most).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul x y (Nat.cast_nonneg _) (by norm_num)) (by norm_num)).trans (by norm_num)
  have node : p.prog.nodeChance ≤ .ofReal (1 / 2 ^ 249) := by
    have e : p.prog.nodeChance = 6 * (15 / 2 ^ 256) := by
      unfold SeedEngine.Setting.Program.nodeChance
      rw [Fintype.sum_eq_single Ring3.two fun c hc => by rw [show p.prog.blocks c = [] from if_neg hc]; simp,
        show p.prog.blocks .two = List.replicate 6 8 from if_pos rfl, show residues (E.ring .two).Λ = 2 ^ 256 from s.two]
      norm_num
    rw [e, show (6 * (15 / 2 ^ 256) : ℝ≥0∞) = .ofReal (90 / 2 ^ 256) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc]; norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  let P := under E (bitKeying E) j₀ Key (fun _ => 0) (fun _ => 0) fun _ => 0
  let F₀ : P.K → P.Known := fun _ z => Classical.choice (Label.some _ z)
  let T : Serves E (bitKeying E) P := serves (Fintype.equivFinOfCardEq k)
  let D := Fresh.toyHedging P F₀ Digest
  have fail : (toy P F₀).κ.failure = 0 := toy_failure
  refine ⟨used, bitKeying E, P, under_ok a₁ b, T, M, s, r, pre, k, d, a₂.trans (by norm_num), a₂, toy P F₀, D, fail.trans_le (by positivity),
    d, (), id, (0 : Key), _, _, trivial, fun _ _ _ _ h => h, (fresh_counted D good.shape).1, cap, cost, (fresh_counted D good.shape).2,
    fun hon F => le_trans ?_ (fresh_passes D (τ := ()) (run := id) (c₀ := (0 : Key)) (T := T) (i := j₀) F hon ok (under_ok a₁ b)
      (Keyed.Proof.shaped_of_ok hM) _ good fits (SeedEngine.Witness.Split.never Z pick known j₀) p.prog (fun _ _ _ => rfl) trivial
      (fun _ _ _ _ h => h) (by norm_num) node)⟩
  have x : (Fintype.card P.Id : ℝ) ≤ 32 := by exact_mod_cast a₂
  have y : (Fintype.card P.Id : ℝ) * Fintype.card P.Id / 2 ^ 512 ≤ 32 * 32 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul x x (Nat.cast_nonneg _) (by norm_num)) (by norm_num)
  have z : (1 : ℝ) / 2 ^ 249 + 32 * 32 / 2 ^ 512 ≤ 1 / 2 ^ 248 := by norm_num
  rw [fail, show (Fintype.card D.Fresh : ℝ) = 2 ^ 512 from (congrArg Nat.cast d).trans (by norm_num), mul_zero]
  linarith only [y, z]

end SeedEngine.Setup.Witness
