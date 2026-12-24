import Aggregate.Outer.Proof.Reading.Top
import Aggregate.Outer.Proof.Verifier.Top
import Aggregate.Outer.Proof.WordReading.Pins
import Aggregate.Outer.Statement.PinnedReading
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.Levels Aggregate.Iop.Oracle Aggregate.Iop.WordReading

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

theorem frontRounds_eq (ly : Layout) : frontRounds ly = frontRuns ly := by
  unfold frontRounds frontRuns
  omega

def ByteOk (x : ℕ × Kind) : Prop :=
  let p := (pins.find? fun p => p.byte = x.1).getD ⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩
  PinOk target p x.2 ∧ frontRounds p.ly + runsFrom x.2.mu x.2.levels + 1 ≤ 241

instance (x : ℕ × Kind) : Decidable (ByteOk x) := by
  unfold ByteOk
  exact instDecidableAnd

theorem bytes_ok : ∀ x ∈ classes, ByteOk x := by decide +kernel

theorem yFR_mono (N : NumsFR) (q d h : ℕ) {x x' a e : ℝ} (hx : x ≤ x') (ha : 0 < a) (he : 0 < e) :
    yFR N q d h x a e ^ 2 ≤ yFR N q d h x' a e ^ 2 := by
  unfold yFR ampFR
  gcongr

section Luck
variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

theorem score_le_calls (f : C → V) {a : DB C V → C → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (ha : ∀ D c, a D c ≤ κ)
    (P : Prog C V W K) : ∀ (q d n : ℕ) (ψ : Reg C V W K → ℂ) (D : DB C V), P.Caps q d n →
      P.score f (fun _ => 0) a ψ D ≤ n * κ * mass ψ := by
  induction P with
  | stop =>
      intro q d n ψ D _
      have := mass_nonneg ψ
      simp only [Prog.score, zero_mul]
      positivity
  | call c next ih =>
      intro q d n ψ D hP
      have h0 := mass_nonneg ψ
      have h1 := ih (f c) q d (n - 1) ψ (D.put c (f c)) (hP.2 _)
      have h2 : (if D c = none then a D c else 0) ≤ κ := by
        split
        · exact ha D c
        · exact hκ
      have h3 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hP.1, Nat.cast_one]
      rw [h3] at h1
      have h4 := mul_le_mul_of_nonneg_right h2 h0
      simp only [Prog.score]
      linarith
  | layer slots next ih =>
      intro q d n ψ D hP
      have h1 := ih _ _ n (fun z => ψ (z.1, fun i => if i ∈ slots then z.2.1 i - f (z.1 i) else
        z.2.1 i, z.2.2)) D hP.2.2
      rw [mass_shift] at h1
      exact h1
  | act m op next ih =>
      intro q d n ψ D hP
      simp only [Prog.score]
      refine le_trans (Finset.sum_le_sum fun o _ => ih o q d n _ D (hP.2 o)) (le_of_eq ?_)
      rw [← Finset.mul_sum, sum_mass_act op hP.1]

theorem lucky_le_calls {luck : DB C V → C → ℚ} {κ : ℚ} (hκ : 0 ≤ κ) (hl : ∀ D c, luck D c ≤ κ)
    {P : Prog C V W K} {q d n : ℕ} (hP : P.Caps q d n) {ψ : Reg C V W K → ℂ} (hψ : mass ψ = 1) :
    P.lucky ψ luck ≤ n * κ := by
  unfold Prog.lucky Prog.mean
  have hc : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  refine le_trans (Finset.sum_le_sum fun f _ => score_le_calls f (κ := κ) (by exact_mod_cast hκ)
    (fun D c => by exact_mod_cast hl D c) P q d n ψ _ hP) (le_of_eq ?_)
  simp [hψ, mul_comm]

end Luck

variable {T : Compile.Sorts} {U : Type} [Fintype T.Y] [Nonempty T.Y]

omit [Fintype T.Y] [Nonempty T.Y] in
theorem rounds_check5 (G : Compile.Game (sorts T Fields.K)) (B : Build T U) {b : Cls} {kd : Kind}
    (hk : kindOf b = some kd) : ((game G B.check cm).V b).rounds =
      frontRounds (pinOf b).ly + runsFrom kd.mu kd.levels + 1 := by
  rw [game_some G _ _ hk]
  show (linesCheck _ 5 kd (List.replicate _ _)).length = _
  rw [length_linesCheck _ 5 (classes_facts _ (mem_of_lookup hk)).2.2.2.1, List.length_replicate]

theorem check_ok (G : Compile.Game (sorts T Fields.K)) {B : Build T U} (hB : B.Ok) (b : Cls) (kd : Kind)
    (hk : kindOf b = some kd) : (B.check b).Ok 5 cm kd (1 / 2 ^ 142) ∧
      ((game G B.check cm).V b).rounds ≤ 241 := by
  have hm := mem_of_lookup hk
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hr⟩ :
    PinOk target (pinOf b) kd ∧ frontRounds (pinOf b).ly + runsFrom kd.mu kd.levels + 1 ≤ 241 :=
    bytes_ok _ hm
  refine ⟨⟨fun x hx => ?_, fun l m => ?_⟩, by rw [rounds_check5 G B hk]; exact hr⟩
  · rw [List.eq_of_mem_replicate hx]
    exact ⟨by positivity, le_rfl⟩
  · obtain ⟨hs, hf, hi⟩ := hB b kd hk l m
    have hrun : Rounds ((B.check b).front l m) (frontRounds (pinOf b).ly) := by
      rw [frontRounds_eq]
      exact core_front_rounds (B.sys b l m)
    refine ⟨hf, hi, by simpa [Build.check] using hrun, fun lv hlv W h0 hW => ?_⟩
    refine (open_each_bridge _ _ _ (1 / 2 ^ 142) _ []).1 ?_ hrun
    have hgm : (B.sys b l m).gm = kd.gm := by
      show (kindOf b).elim 0 Kind.gm = _
      rw [hk]
      rfl
    have hS : (B.sys b l m).Ok :=
      ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, by rw [← h2] at hs; exact hs,
        Nat.two_pow_pos _, by rw [hgm]; exact h9, h10⟩
    have hL : (B.sys b l m).Lines (Fintype.card E2) (1 / 2 ^ 142) := by
      rw [fintypeCard_E2]
      unfold Sys.Lines
      rw [hgm]
      exact h13
    obtain ⟨rest, hl⟩ : ∃ rest, kd.levels = lv :: rest := by
      cases hkl : kd.levels with
      | nil => rw [hkl] at hlv; cases hlv
      | cons a rest => rw [hkl] at hlv; cases hlv; exact ⟨rest, rfl⟩
    have hc := (classes_ok _ hm).2
    rw [hl, ← fintypeCard_E2] at hc
    rw [hl] at h12
    rw [← h1] at h0 ⊢
    refine front_front _ _ _ (B.sys b l m) (1 / 2 ^ 142) (Item5 β (pinOf b).ly) _ W hS hL
      (layers_sound _ _ β (pinOf b).ly _ W h11
        (hc.2.1.2.2.2.2.2.2.2.2.2 _ (by simp [Lv.lines]))) fun h => hW ⟨?_, h⟩
    exact fun y hy => h0 _ (h12.1.le.trans (Front.top_le_phys h7 h12.2 hy))

theorem nums_ok (R : ℕ) : (nums R).Ok := by
  refine ⟨?_, ?_, ?_, le_rfl⟩ <;> simp only [nums]
  · positivity
  · positivity
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))

theorem pinned_rules [Fintype (Compile.Cell (sorts T Fields.K))] [Fintype T.Val] [AddCommGroup T.Val]
    {G : Compile.Game (sorts T Fields.K)} {B : Build T U} (hG : Uniform G) (hB : B.Ok) :
    Compile.Rules (game G B.check cm) (nums 241) :=
  (joint_end T U Fields.K E2 Unit G B.check cm 241 0 (fun _ _ => 0) .stop 0 0 0 0
    fintypeCard_E2 cm_injOn_rows hG.1 hG.2.1 hG.2.2 (by norm_num) (check_ok G hB)).1

theorem zip_mem : ∀ {ps : List Pin} {cs : List (ℕ × Kind)} {b : ℕ} {kd : Kind} (p₀ : Pin),
    ps.map Pin.byte = cs.map Prod.fst → cs.lookup b = some kd →
      ((ps.find? fun p => p.byte = b).getD p₀, (b, kd)) ∈ ps.zip cs
  | _, [], _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | p :: ps, (a, w) :: cs, b, kd, p₀, h, hl => by
      simp only [List.map_cons, List.cons.injEq] at h
      by_cases e : b = a
      · subst e
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        simp [h.1, hl]
      · have e' : (b == a) = false := by simpa using e
        simp only [List.lookup_cons, e'] at hl
        have e'' : ¬ p.byte = b := by rw [h.1]; exact fun x => e x.symm
        simp only [List.find?_cons, e'', decide_false, List.zip_cons_cons]
        exact List.mem_cons_of_mem _ (zip_mem p₀ h.2 hl)

theorem pin_mem {b : Cls} {kd : Kind} (hk : kindOf b = some kd) :
    (pinOf b, (b.val, kd)) ∈ pins.zip classes := zip_mem _ core_pinned.1 hk

theorem chance_pick {a b : ℕ} (σ : Fin a → Fin b) (hσ : Function.Injective σ) (x : Fin a → Word) :
    Compressed.chance {u : Fin b → Word | (fun j => u (σ j)) = x} = 1 / Fintype.card (Fin a → Word) := by
  let f : (Fin b → Word) →+ (Fin a → Word) :=
    { toFun := fun u j => u (σ j), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend σ y 0, funext fun j => hσ.extend_apply y 0 j⟩
  have h1 : ∀ y, #{u | f u = y} = #{u | f u = x} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf x)
  have h2 : Fintype.card (Fin b → Word) = Fintype.card (Fin a → Word) * #{u | f u = x} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h3 : {u : Fin b → Word | (fun j => u (σ j)) = x}.ncard = #{u | f u = x} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [f]
  have h4 : (0 : ℚ) < Fintype.card (Fin b → Word) := by exact_mod_cast Fintype.card_pos
  have h5 : (0 : ℚ) < Fintype.card (Fin a → Word) := by exact_mod_cast Fintype.card_pos
  rw [OpFrame.chance_eq, h3, div_eq_div_iff h4.ne' h5.ne', h2]
  push_cast
  ring

theorem card_words (a : ℕ) : (Fintype.card (Fin a → Word) : ℚ) = 2 ^ (64 * a) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  exact Nat.cast_pow 2 _

section Words
variable (N : ℕ) (e : Word × Word ≃ E2) (e4 : (Fin 4 → Word) ≃ E4)
  (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)

theorem word_uniform : Uniform (wordGame N e e4 Ms len) :=
  ⟨fun x => le_of_eq ((chance_pick _ (Fin.castLE_injective _) x).trans (by rw [card_words])),
    fun x => le_of_eq ((chance_pick _ (Fin.castLE_injective _) x).trans (by rw [card_words])),
    fun y => chance_pick (Fin.natAdd 8) (Fin.natAdd_injective 102 8) y⟩

theorem word_q {b : Cls} {kd : Kind} (hk : kindOf b = some kd) (l m : Words N) :
    (wordBuild N e e4 Ms len).q b l m = codeQ e e4 5 1280 102
      ((wordBuild N e e4 Ms len).sys b l m) (fun x => algebraMap Fields.K E2 (cm x)) kd := by
  show (kindOf b).elim _ _ = codeQ e e4 5 1280 102 ((pinOf b).sys ((kindOf b).elim 0 Kind.gm) _ _) _ _
  rw [hk]
  rfl

theorem word_ok (hlen : ∀ b, ∀ kd ∈ kindOf b, len b ≤ 2 ^ kd.sl) : (wordBuild N e e4 Ms len).Ok := by
  intro b kd hk l m
  have h := (code_pins _ _ _ e e4 (fun x => algebraMap Fields.K E2 (cm x))).1 _
    (pin_mem hk) ((wordBuild N e e4 Ms len).sys b l m) rfl
  rw [word_q N e e4 Ms len hk]
  refine ⟨?_, h.2.1, h.2.2.2.1⟩
  have h1 := hlen b kd hk
  have h2 : 0 < 2 ^ kd.sl := Nat.two_pow_pos _
  show (stmtOf N (len b) m).length ≤ _
  simp only [stmtOf, List.length_cons, List.length_map, List.length_range]
  omega

end Words

end Aggregate.Iop.CompileOuter
