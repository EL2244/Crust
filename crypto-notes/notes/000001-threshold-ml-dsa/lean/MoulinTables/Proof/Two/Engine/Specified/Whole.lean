import MoulinTables.Proof.Two.Engine.Specified.Late
import MoulinTables.Proof.Two.Engine.Specified.Counts
import MoulinTables.Proof.Two.Engine.Whole
import MoulinTables.Proof.Two.Engine.Deployed

/-! # Frazil on the engine as specified: the steps joined, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
open Opened (Build Tally Tallied ToLate Figures)
open Opened.Step (late_same aside_aside_sample sets_le)
open MoulinCores (bits)
open MoulinCores.Run.Swap (pr_same)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {V : Build (F.setting C C')}

/-- The residue fields of all check rings are large. -/
theorem Joined.residues {k ε} (J : Joined X k ε) (c : (F.setting C C').Rg) : k ≤ SeedEngine.residues ((F.setting C C').ring c).Λ := by
  rcases c with _ | m | _ | _
  exacts [J.fields.2.1.trans_eq (Swap.residues_field _).symm, m.elim, J.fields.2.2.1, J.fields.2.2.2.trans_eq (Swap.residues_field _).symm]
theorem Joined.premises {z : Specified.Sizes} {b ε} (J : Joined X z.k ε) (ok : V.Ok X.profile z b) :
    Specified.Premises V.S X.profile matching {(F.setting C C').plus} z := by
  have g := programGood p F C C' X J.frame J.rules
  refine ⟨setting_ok F J.sets.1 J.sets.2, g.1, J.fields.1, fun c _ => J.residues c, .inr ?_, ok.reads, ok.timed, ok.suffices', ok.most, mem_singleton_self _⟩
  rintro (o | _) y hy
  · simp only [Rules.profile] at hy
    split at hy
    · cases hy; exact (g.2 o).2
    · cases hy
  · cases hy
/-- From keys to the functionality, for each way to draw the noise and each value that is shown first. -/
theorem keys_by [Draws] (late : ToLate) (N : ℕ) (P : Draws.W → KeyedPlayer V (Bytes × Sig)) {z b} {c : Tally} {ε} (J : Joined X z.k ε)
    (ok : V.Ok X.profile z b) {A : V.Game Prop} (e : A.Same (playBy N (keyedPorts V) fun w => entered (P w)))
    (t : Tallied A ⟨0, c.steps, c.steps, c.steps, c.steps⟩ c.raw c.steps ∧ A.Calls Sum.isRight c.fn ∧
      ∀ o, A.Calls (fun | .inl (.inl (.inl y)) => V.O.mark o y | _ => false) (if o then c.e else c.d)) :
    V.chance X.profile A ≤ onRunsBy N X (fun w => carried X (P w)) + V.terms X.profile A c.d c.e + V.error X.profile z b c.raw c.fn c.steps := by
  have := late _ V ok.setup X.profile matching z b (J.premises ok) ok.pages A _ _ _ _ c.d c.e t.1 t.2.1 fun o =>
    (t.2.2 o).of_le (by rintro (((_ | _) | _) | _) a <;> exact a)
  rw [late_same e, Carry.late_eq] at this
  simp only [Build.error]
  linarith
/-- The game with exact noise is the general one without its empty draw. -/
theorem onKeys_split (N : ℕ) (P : KeyedPlayer V (Bytes × Sig)) : ∃ body : Key → V.Game Prop, onKeys N P = sample (ideal Stock.key) >>= body ∧
    @playBy exactDraws p F C C' N _ _ _ _ _ (keyedPorts V) (fun _ => entered P) =
      sample (ideal Stock.key) >>= fun key => sample (PMF.pure ()) >>= fun _ => body key := by
  refine ⟨_, aside_aside_sample .., (aside_aside_sample ..).trans (congrArg _ (funext fun key => (aside_aside_sample ..).trans ?_))⟩
  simp only [turn_exact]
  congr! 8

theorem specifiedToRuns_of (late : ToLate) : SpecifiedToRuns := fun p F C C' X V N P z b c ε J ok hP => by
  have t := @Carry.tallied p F C C' V exactDraws N (fun _ => P) c fun _ => hP
  obtain ⟨body, e, e'⟩ := onKeys_split N P
  simp only [e'] at t
  obtain ⟨⟨⟨t₁, t₂, t₃, t₄, t₅⟩, t₆, t₇⟩, t₈, t₉⟩ := t
  have := @keys_by p F C C' X V exactDraws late N (fun _ => P) z b c ε J ok _ (play_exact N _ _).symm (by
    show Tallied (onKeys N P) _ _ _ ∧ (onKeys N P).Calls _ _ ∧ ∀ o, (onKeys N P).Calls _ _
    rw [e]
    exact ⟨⟨⟨(t₁ · ()), (t₂ · ()), (t₃ · ()), (t₄ · ()), (t₅ · ())⟩, (t₆ · ()), (t₇ · ())⟩, (t₈ · ()), fun o => (t₉ o · ())⟩)
  exact this.trans_eq (congrArg (· + _ + _) (pr_same _ (play_exact N _ _)))
theorem unforgeableAsSpecified_of (late : ToLate) (wire : Wire.UnforgeableOnMessages) (numbers : Wire.NumbersOnMessages) : UnforgeableAsSpecified :=
  fun p F C C' X V N P z b c ε a J ok cap hP => by
  have a₁ := specifiedToRuns_of late p F C C' X V N P z b c ε J ok hP
  have a₂ := runsToBatches p F C C' X N (carried X P) z.k ε J
  have n := specifiedCalls p F C C' X V _ P c hP
  have a₃ := wire p F.R C C'.1 N _ _ _ _ ε J.profile J.rings J.sets.2 C'.2 cap n
  have a₄ := numbers p F.R C C'.1 N _ _ _ _ ε a J.profile J.rings J.sets.2 C'.2 cap n
  intro m A added
  simp only [m, A, added] at *
  constructor <;> linarith
theorem joinedAsSpecified_of (late : ToLate) (wire : Wire.JoinedNumbers) : JoinedAsSpecified := fun p F C C' X V N d P z b c ε a J ok fit dev cap hP => by
  have a₁ := @keys_by p F C C' X V (drawsBy (drawn p.row.n d)) late N P z b c ε J ok _ (.refl _) (@Carry.tallied p F C C' V (drawsBy (drawn p.row.n d)) N P c hP)
  have a₂ := @overDraws (drawsBy (drawn p.row.n d)) p F C C' X N (fun w => carried X (P w)) z.k ε J
  have a₃ := wire p F.R d C C'.1 N (fun w => translate X (carried X (P w))) c.h c.h' _ ε a J.profile J.rings fit dev J.sets.2 C'.2 cap
    fun w => specifiedCalls p F C C' X V _ (P w) c (hP w)
  rw [play_with] at a₁
  rw [game_with] at a₂
  intro m A G
  refine ⟨a₃.1, ?_⟩
  exact (a₁.trans (add_le_add (add_le_add (a₂.trans a₃.2) le_rfl) le_rfl)).trans_eq ((add_assoc ..).trans (add_comm ..))
theorem deployedAsSpecified_of (j : JoinedAsSpecified) : DeployedAsSpecified := fun p F D z ε d N ok fit dev cap C C' sub V P b c a keys hP =>
  (j p F C C' _ V N d P z b c ε a ((deploys p F D z.k ε ok).1 C C' sub) keys fit dev cap hP).2

set_option exponentiation.threshold 600 in
theorem specifiedNumbers_of (figures : Figures) : SpecifiedNumbers :=
  fun p F C C' X V z b c ε J hε hN most dg fresh key mac family k link apart keys first pages δ η h h' raw fn moves steps items => by
  have m : F.relayed c ≤ 258 * 2 ^ 128 := by
    have := Nat.mul_le_mul most (show 4 * c.items + 2 * c.fn ≤ 4 * 2 ^ 100 + 2 * 2 ^ 128 by omega)
    rw [Frame.relayed]; omega
  refine ⟨?_, ?_, fun row => ?_⟩
  · rw [MoulinCores.Join.bits_ofNat 118]
    refine figures _ V.Y V.S X.profile z b _ c.raw c.steps c.fn (by simpa using hN) (sets_le hN _) rfl (show p.N + 2 ≤ 27 by omega) ?_
      (fun r _ => k ▸ J.residues r) dg fresh key mac family k link apart keys first pages δ η (by simpa using raw) fn steps steps steps steps
    refine (card_le_card (t := {.two, .more false, .more true}) ?_).trans card_le_three
    rintro (_ | m | _ | _) - <;> first | exact m.elim | simp
  · have : c.h' + F.relayed c ≤ 259 * 2 ^ 128 := by omega
    have : (c.h' : ℝ) + F.relayed c ≤ 259 * 2 ^ 128 := by exact_mod_cast this
    rw [MoulinCores.Join.bits_ofNat 256] at hε
    rw [MoulinCores.Join.bits_ofNat 118]
    exact ((mul_le_mul_of_nonneg_left hε (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
      (by positivity))).trans_lt (by norm_num)
  · have far : bits p.row.farBits ≤ bits 400 := Real.rpow_le_rpow_of_exponent_le one_le_two (by rcases row with e | e <;> rw [e] <;> norm_num [Row.farBits])
    have a : ((49 * F.relayed c : ℕ) : ℝ) + 1 ≤ 12643 * 2 ^ 128 := by exact_mod_cast (by omega : 49 * F.relayed c + 1 ≤ 12643 * 2 ^ 128)
    have e : ((c.h + 1088 * F.relayed c : ℕ) : ℝ) ≤ 2 ^ 147 := by exact_mod_cast (by omega : c.h + 1088 * F.relayed c ≤ 2 ^ 147)
    simp only [Row.floor]
    rw [MoulinCores.Join.bits_ofNat 400] at far
    rw [MoulinCores.Join.bits_ofNat 217, MoulinCores.Join.bits_ofNat 299, MoulinCores.Join.bits_ofNat 333, MoulinCores.Join.bits_ofNat 490,
      MoulinCores.Join.bits_ofNat 187]
    refine le_trans (b := (1 : ℝ) / 2 ^ 217 + 1 / 2 ^ 299 + 12643 * 2 ^ 128 * (1 / 2 ^ 333) +
      (2 ^ 147 + 2 ^ 18 * (12643 * 2 ^ 128)) * (12643 * 2 ^ 128) * (1 / 2 ^ 490) + 2 * (2 ^ 65 : ℕ) * (1 / 2 ^ 400)) ?_ (by norm_num)
    gcongr

end MoulinTables.Two.Run
