import SeedEngine.Specified.Witness.ClockRun
import SeedEngine.Specified.Witness.RealSalts
/-! # The engine as specified: time can be asked, and it must not show values

The setting has three holders, of which holder 0 is corrupt. Holder 1 starts a batch, and the environment asks what time shows of the stream of its MAC
toward holder 2, whose key is hidden. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option exponentiation.threshold 600

/-- One page under one key is the stream of the first coin, and a salt has as many fresh bytes as a digest. -/
def clockHash (G : Setting) : Hashing G where
  Page := G.Tail
  No := Unit
  first := (realOneByte G).first
  join := (realOneByte G).join
  Fresh := G.Dg
  Beside := Unit

/-- No label has pages. A stream holds the values and one more bit, and `show'` gives what time shows of them. -/
@[reducible] def clockStreams {G : Setting} (Y : Hashing G) {W : Type} [Nonempty W] (show' : (u : G.Use) → Use.Ans G u × Bool → W) :
    Streaming Y where
  Key := Unit
  Other := Empty
  reach _ := ⟨0, nofun, nofun⟩
  Plain := Two (fun u => Use.Ans G u × Bool) fun _ => Unit
  plain | .inl _ => inferInstance | .inr _ => inferInstance
  plain' | .inl _ => inferInstance | .inr _ => inferInstance
  read _ _ x := x.2.1
  seeds _ h := absurd rfl h
  Shown := W
  shown _ u x := show' u x.2

section General
variable {G : Setting} (Y : Hashing G) {W : Type} [Nonempty W] (show' : (u : G.Use) → Use.Ans G u × Bool → W)

theorem clock_mean (u : G.Use) (φ : Use.Ans G u × Bool → ℝ≥0∞) : mean (unif ((clockStreams Y show').long.Raw u)) (fun t => φ t.2) =
    mean (unif (Use.Ans G u)) fun a => mean (unif Bool) fun b => φ (a, b) :=
  (mean_unif_prod _).trans ((mean_const _ (mean (unif (Use.Ans G u × Bool)) φ)).trans (mean_unif_prod φ))

theorem clock_reads (X : G.Profile) (P : G.Program) : (clockStreams Y show').long.Reads X 0 0 := by
  refine ⟨le_rfl, fun x y _ u => (statDist_eq_zero.2 (ext_mean fun φ => ?_)).le, .inr ⟨P, fun _ _ _ => rfl⟩⟩
  rw [mean_map]
  exact (clock_mean Y show' u fun a => φ a.1).trans (by simp only [mean_const])

/-- The further bit tells nothing of the values. -/
theorem clock_timed (X : G.Profile) (P : G.Program) : (clockStreams Y fun _ => Prod.snd).Timed X 0 0 := by
  refine ⟨fun x y _ u => (statDist_eq_zero.2 (ext_mean fun φ => ?_)).le, .inr ⟨P, fun _ _ _ => rfl⟩⟩
  simp only [mean_map, mean_bind]
  refine (clock_mean Y _ u φ).trans (mean_congr _ fun a _ => ?_)
  exact ((clock_mean Y _ u fun b => φ (a, b.2)).trans (mean_const _ (mean (unif Bool) fun b => φ (a, b)))).symm

/-- Time shows `β` of a MAC. -/
def showMac {V : Type} (β : G.Mac → V) : (u : G.Use) → Use.Ans G u × Bool → Option V
  | .join .., a => some (β a.1)
  | _, _ => none

/-- If `β` takes each value with a chance of at most one half, this tells much of the MAC. -/
theorem showMac_leak {V : Type} {β : G.Mac → V} (h : ∀ b, mean (unif G.Mac) (fun a => ind (b = some (β a))) ≤ 1 / 2) (P : G.Program)
    (n : G.Dg) (i v : G.H) : 1 / 2 ≤ leak (T := (clockStreams Y (showMac β)).long.Raw (.join n i v))
      ((clockStreams Y (showMac β)).read P (.join n i v)) ((clockStreams Y (showMac β)).shown P (.join n i v)) := by
  refine le_trans ?_ (((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans
    (statDist_map _ _ fun r : G.Mac × Option V => r.2 = some (β r.1)))
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [mean_map, mean_bind]
  rw [mean_comm, show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num]
  refine sub_le_sub (ge_of_eq ?_) ?_
  · exact (congrArg _ ((mean_congr _ fun _ _ => ind_pos rfl).trans (mean_const ..))).trans ENNReal.toReal_one
  · exact (ENNReal.toReal_mono (by simp) (mean_le _ (c := 1 / 2) fun t _ => h _)).trans_eq (by simp)
end General

open SeedEngine.Witness SeedEngine.Witness.Sizes

theorem clockPrice_small : price (clockHash realG) realX realZero ⟨0, 1, 1, 0, 1⟩ 0 3 < 1 / 2 ^ 200 := by
  have s := realThree.setting_sizes (realNames RealTail)
  have per : realX.perCall ≤ 14 * (3 * (1 / 2 ^ 252)) := by
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (1 / 2 ^ 252) fun c _ => ?_).trans ?_) (by norm_num)
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast s.2.2.2.2.2 c)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : Fintype.card realG.Rg ≤ 3 := (Fintype.card_le_of_injective (fun | .two => 0 | .odd _ => 1 | .more _ => (2 : Fin 3))
        (by rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | cases h)).trans_eq (Fintype.card_fin 3)
      exact_mod_cast (card_le_univ _).trans this
  simp only [price, bound, readCost, realZero, Counts.all, Counts.calls, s.2.2.2.1, show realX.width = 3 from rfl,
    show parts 10 = 55 from rfl, show (clockHash realG).first.keys = 1 from rfl, Fintype.card_fin, Nat.cast_zero, zero_mul, mul_zero,
    add_zero, zero_add, zero_div, show Fintype.card (clockHash realG).Fresh = 2 ^ 512 from s.2.2.2.1]
  push_cast
  linarith

theorem clock_fits (a : realG.Dg) : ∃ y, realX.parse a = some y ∧ (2 : Fin 3) ∈ y.prog.targets ∧
    ∀ address t, y.Fits (1 : Fin 3) (some a) () address t :=
  ⟨_, rfl, mem_univ _, fun _ _ =>
    ⟨mem_univ _, rfl, trivial, fun _ l => Empty.elim l, fun _ c => Empty.elim c, fun _ c => Empty.elim c⟩⟩

/-- **The call for time can be played.** All premises hold for streams of which time shows a further bit, and this bit takes both values. In both worlds the
call surely gives nothing before the start, whatever label it names, and it gives a value after the start. -/
theorem clock_plays (I : Intake realG) (F : (clockStreams (clockHash realG) fun _ => Prod.snd).short.Fn) (k u₀) :
    let S := clockStreams (clockHash realG) fun _ => Prod.snd
    let A : S.Holder Prop := (fun r => r.1 = none ∧ r.2.1.isSome ∧ r.2.2.isSome) <$> clockRun () id k 1 2 () u₀
    Premises S realX (fun _ => ⟨0, fun _ => (), 0, 0⟩) {realG.plus} realZero ∧ (∀ P u, Surjective (S.shown P u)) ∧
      Keeps A ⟨0, 1, 1, 0, 1⟩ 0 3 ∧ (∀ T, keyed realX I {realG.plus} F T A True = 1) ∧
      ideal realX I {realG.plus} F (fun _ => ⟨0, fun _ => (), 0, 0⟩) A True = 1 := by
  have p := realPremises (clockHash realG)
  refine ⟨⟨p.setting, p.profile, p.one, p.rings, p.linked, clock_reads _ _ _ realProg, clock_timed _ _ realProg, p.suffices',
    fun _ => le_rfl, p.plus⟩, fun P u b => ⟨(nofun, Classical.arbitrary _, b), rfl⟩, clockRun_keeps .., fun T => ?_,
    clockRun_ideal _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) clock_fits fun _ a b c => ⟨a, b, c⟩⟩
  refine clockRun_real _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) clock_fits T fun r ⟨a, _, _, _, b, _, c⟩ => ⟨a, ?_, ?_⟩
  exacts [by rw [b]; rfl, by rw [c]; rfl]

/-- The claim `RealizesUnkeyed` with no premise on time. -/
def RealizesUntimed : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (M : G.Program → G.Matching)
  (C : Finset G.Sets) (z : Specified.Sizes), G.Ok → X.Ok M → 1 ≤ z.k → (∀ c ∈ X.used, z.k ≤ residues (G.ring c).Λ) →
  (z.link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) → S.long.Reads X z.δ z.apart → Suffices X z.η →
  (∀ l, (S.reach l).keys ≤ z.most) → G.plus ∈ C → ∀ (I : Intake G) (F : S.short.Fn) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ),
  Keeps A N p m → statDist (keyed X I C F (hiddenKeys C) A) (ideal X I C F M A) ≤ price Y X z N p m

/-- The first bit of a MAC. -/
def firstBit (a : realG.Mac) : ZMod 2 := a 0

theorem firstBit_half {i : Fintype realG.Mac} {j : Nonempty realG.Mac} (b : Option (ZMod 2)) :
    mean (@unif realG.Mac i j) (fun a => ind (b = some (firstBit a))) ≤ 1 / 2 := by
  rw [Subsingleton.elim i Pi.instFintype]
  refine (Proof.Strings.mean_unif_at (A := fun _ : Fin 256 => ZMod 2) 0 fun y => ind (b = some y)).trans_le ?_
  cases b with
  | none => exact (mean_le _ fun a _ => (ind_neg nofun).le).trans zero_le
  | some b =>
    simp only [Option.some.injEq, eq_comm (a := b)]
    rw [mean_ind_eq, unif_apply, ZMod.card, one_div, Nat.cast_ofNat]

/-- **Control: time must not show values.** Let time show the first bit of the MAC of Join. Values are read exactly uniformly, the premise on time fails, and
the price is under `2⁻²⁰⁰`. The event that time shows the first bit of the MAC which the start sent is sure in the real world, and has chance at most one
half in the ideal world. -/
theorem clock_control (I : Intake realG) (F : (clockStreams (clockHash realG) (showMac firstBit)).short.Fn) (k u₀) :
    let S := clockStreams (clockHash realG) (showMac firstBit)
    let A : S.Holder Prop := (fun r => ∃ a, r.2.1 = some a ∧ r.2.2 = some (some (firstBit (a.2 (2 : Fin 3))))) <$>
      clockRun () id k 1 2 () u₀
    S.long.Reads realX 0 0 ∧ (∀ apart, ¬ S.Timed realX (1 / 4) apart) ∧ Keeps A ⟨0, 1, 1, 0, 1⟩ 0 3 ∧
      price (clockHash realG) realX realZero ⟨0, 1, 1, 0, 1⟩ 0 3 < 1 / 2 ^ 200 ∧
      keyed realX I {realG.plus} F (hiddenKeys {realG.plus}) A True = 1 ∧
      ideal realX I {realG.plus} F (fun _ => ⟨0, fun _ => (), 0, 0⟩) A True ≤ 1 / 2 := by
  refine ⟨clock_reads _ _ _ realProg, fun apart h => ?_, clockRun_keeps .., clockPrice_small, ?_, ?_⟩
  · have := (showMac_leak (clockHash realG) (β := firstBit) (fun b => firstBit_half b) realProg (Classical.arbitrary _) 1 2).trans
      (h.near (Classical.arbitrary realG.Dg) _ rfl _)
    norm_num at this
  · refine clockRun_real _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) clock_fits _ fun r ⟨_, a, _, t, b, d, c⟩ => ⟨a, b, ?_⟩
    exact c.trans (congrArg (fun x => some (some (firstBit x))) d).symm
  · exact clockRun_rare (S := clockStreams (clockHash realG) (showMac firstBit)) _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)
      (fun a => let ⟨y, b, c, _⟩ := clock_fits a; ⟨y, b, c⟩) (e := fun a => some (firstBit a)) fun b => firstBit_half b

/-- **The claim fails without this premise.** -/
theorem untimed_fails : ¬ RealizesUntimed := fun h => by
  let I : Intake realG := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩
  let F : (clockStreams (clockHash realG) (showMac firstBit)).short.Fn := fun _ l => (Keying.some _ l).some
  obtain ⟨rd, -, keeps, lt, re, id⟩ := clock_control I F (Classical.arbitrary _) (.seed (Classical.arbitrary _) realG.plus)
  have p := realPremises (clockHash realG)
  have a := ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans ((h _ _ _ _ _ _ realZero p.setting p.profile p.one p.rings p.linked rd
    p.suffices' (fun _ => le_rfl) p.plus I F _ _ _ _ _ keeps).trans lt.le)
  have b := ENNReal.toReal_mono (by simp) id
  rw [re] at a
  simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at a b
  have c : (1 : ℝ) / 2 + 1 / 2 ^ 200 < 1 := by norm_num
  linarith

end SeedEngine.Specified.Witness
