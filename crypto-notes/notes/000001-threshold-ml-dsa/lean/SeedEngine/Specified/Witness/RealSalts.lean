import SeedEngine.Specified.Witness.RealTools
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Witness.ProgramFrame
import Common.Tools.StatDist
/-! # The engine as specified: fresh bytes that can be guessed

If the fresh bytes of a salt have one value, the environment computes the salt itself. It then forms the name of a batch before the
party has drawn its salt. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600

section General
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)
  (b : Y.Fresh) (z : Y.Beside) (name : G.Dg → G.Name) (k : S.short.Named) (i : G.H) (priv : G.Priv)

/-- The environment hashes the bytes b to a salt and the request with this salt to a name. Then party i draws its salt and starts on the
request. The event: the party has drawn this salt, and its batch gets this name. -/
def realEarly : S.Holder Prop := do
  let a : G.Dg ← call (R := Act.Ans) (.hash (.inr (.salt b z)))
  let rid : G.Dg ← call (R := Act.Ans) (.hash (.inl (name a)))
  let _ ← call (R := Act.Ans) (.fix k)
  let s : Option G.Dg ← call (R := Act.Ans) (.draw i z)
  let o : Option (G.Dg × (G.H → G.Mac)) ← call (R := Act.Ans) (.run (.start i (name a) priv))
  pure (s = some a ∧ o.map Prod.fst = some rid)

theorem realEarly_keeps : Keeps (realEarly b z name k i priv) ⟨0, 1, 1, 0, 1⟩ 2 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun a _ _ _ o => ?_⟩, ?_, ?_⟩
  on_goal 5 =>
    refine (card_le_card (t := {name a}) ?_).trans (card_singleton _).le
    cases o <;> simp [Act.taken, Call.taken]
  all_goals
    refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩⟩ <;>
      simp [Act.mark, Act.hashes, Act.reads, Call.reads]

/-- With one value for the fresh bytes the event is sure in the real world. -/
theorem realEarly_sure [Subsingleton Y.Fresh] (hi : i ∉ G.corrupt)
    (fits : ∀ a, ∃ y, X.parse (name a) = some y ∧ ∀ address t, y.Fits i (some a) priv address t) (T : Finset G.KeyName) :
    keyed X I C F T (realEarly b z name k i priv) True = 1 := by
  rw [keyed, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun κ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun r _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  have (c : Y.Raw) : Nonempty (Y.Ans c) := by cases c <;> infer_instance
  refine real_sure Y.law fun f => ?_
  obtain ⟨y, hy, fit⟩ := fits (f (.inr (.salt b z)))
  simp only [realFixed, exposed, realEarly, serve_seq, serve_call, serve_pure, opened, salted, via_bind, via_call, via_pure,
    Keyed.answering, map_bind, map_pure, pure_bind, bind_map_left, hi, Option.isSome_some, not_false_eq_true, and_self, if_true,
    via_sample, bind_assoc]
  intro b'
  obtain rfl : b = b' := Subsingleton.elim _ _
  simp only [Prog.bind_ret_left]
  simp only [step, taking, asks, engine, hy, update_self, fit, if_true, hashOnly, via_bind, via_call, via_pure, Hashing.expand,
    Keyed.answering, pure_bind, bind_assoc]
  exact Keyed.Proof.Ends.seq _ fun t => ⟨trivial, rfl⟩

/-- In the ideal world the salt is uniform. -/
theorem realEarly_rare (M : G.Program → G.Matching) :
    ideal X I C F M (realEarly b z name k i priv) True ≤ (Fintype.card G.Dg : ℝ≥0∞)⁻¹ := by
  rw [ideal, ← mean_ind_true, mean_bind]
  refine mean_le _ fun τ _ => ?_
  rw [mean_bind]
  refine mean_le _ fun g _ => ?_
  rw [Env.mean_law]
  refine mean_le _ fun u _ => ?_
  rw [simulated, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  simp only [realEarly, mean_lawWith_call_seq, mean_lawWith_pure]
  refine mean_le _ fun a _ => mean_le _ fun rid _ => mean_le _ fun w _ => ?_
  refine le_trans (mean_mono _ fun s _ => mean_le _ (c := ind (s.1 = some a.1)) fun o _ => ind_mono And.left) ?_
  simp only [under, simulator, inward, intake, desk, front, serve_map, serve_call, via_map, via_call, mean_map, mean_lawWith_map,
    lawWith_call, keeps, func, user]
  split_ifs
  · simp only [mean_lawWith_map, mean_lawWith_sample, Option.some.injEq]
    exact ((mean_ind_eq _ _).trans (unif_apply _)).le
  · rw [mean_lawWith_pure, ind_neg nofun]
    exact zero_le
end General

/-! ## An instance -/

/-- One page under one key is the stream of the first coin, and the fresh bytes have one value. -/
def realOneByte (G : Setting) : Hashing G where
  Page := G.Tail
  No := Unit
  first := ⟨1, fun _ => 1, fun _ => ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩⟩
  join := (Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)
  Fresh := Unit
  Beside := Unit

/-- No label has pages, and the plain part holds the values. -/
def realBare {G : Setting} (Y : Hashing G) : Streaming Y where
  Key := Unit
  Other := Empty
  reach _ := ⟨0, nofun, nofun⟩
  Plain := Two (Use.Ans G) fun _ => Unit
  plain | .inl u => Use.fin G u | .inr _ => inferInstance
  plain' | .inl u => Use.some G u | .inr _ => inferInstance
  read _ _ x := x.2
  seeds _ h := absurd rfl h

theorem realBare_reads {G : Setting} (Y : Hashing G) (X : G.Profile) (P : G.Program) : (realBare Y).long.Reads X 0 0 := by
  refine ⟨le_rfl, fun x y _ u => (statDist_eq_zero.2 (ext_mean fun φ => ?_)).le, .inr ⟨P, fun _ _ _ => rfl⟩⟩
  rw [mean_map]
  exact (mean_unif_prod _).trans (mean_const _ (mean (unif (Use.Ans G u)) φ))

/-- A program that reads its coins from a stream of ready coins is fair. -/
theorem real_fair {G : Setting} {P : G.Program} (e : G.Tail ≃ G.Coins × G.Expansion) (h : P.coins = fun _ x => (e x.2).1)
    (h' : P.expand = fun _ x => (e x.2).2) : P.Fair := by
  refine ⟨fun _ => ext_mean fun φ => ?_, fun _ => ext_mean fun φ => ?_⟩
  · simp only [h, mean_map, mean_unif_prod, mean_const]
    exact (mean_unif_congr e fun y => φ y.1).trans ((mean_unif_prod _).trans (by simp only [mean_const]))
  · simp only [h', mean_map]
    refine (mean_unif_prod _).trans ((mean_congr _ fun _ _ => mean_unif_congr e fun y => φ y.2).trans ((mean_const ..).trans ?_))
    exact (mean_unif_prod _).trans (mean_const _ (mean (unif G.Expansion) φ))

theorem real_suffices {G : Setting} {X : G.Profile} (h : ∀ x y, X.parse x = some y → ∀ t,
    (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t)) : Suffices X 0 :=
  ⟨∅, by simp, fun x y e t _ => h x y e t⟩

theorem real_fields {G : Setting} (no : ∀ s, G.Car s → False) (y : G.Request) (x : G.Dg) (h : ∀ j, y.salt j = x) : #y.fields ≤ 1 := by
  refine (card_le_card fun a ha => mem_singleton.2 ?_).trans (card_singleton x).le
  rcases mem_union.1 ha with e | e
  · obtain ⟨j, -, e⟩ := mem_image.1 e
    exact e.symm.trans (h j)
  · obtain ⟨s, c, -⟩ := (mem_filter.1 e).2
    exact (no s c).elim

open SeedEngine.Witness SeedEngine.Witness.Sizes

/-- Three holders, of which holder 0 is corrupt. -/
@[reducible] def realThree : SeedEngine.Witness.Sizes := ⟨3, 1, le_rfl, le_rfl, by norm_num, {0}, ⟨{0}, rfl⟩, Subset.rfl⟩

/-- Names with no place. A request is named by one salt. -/
@[reducible] def realNames (T : Type) [Fintype T] [Nonempty T] : Names where
  Place := Empty
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort := nofun
  claimSort := nofun
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  Stream := Unit
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Name := Digest
  Tail := T

/-- A stream that holds coins and an expansion. -/
abbrev RealTail : Type := (realThree.setting (realNames Unit)).Coins × (realThree.setting (realNames Unit)).Expansion

instance realFinite (G : Setting) : Fintype (G.Coins × G.Expansion) := by
  have : Finite G.Expansion := inferInstance
  have : Finite G.Coins := inferInstance
  exact Fintype.ofFinite _

instance : Fintype RealTail := realFinite _

/-- The setting, with digests of 64 bytes. -/
abbrev realG : Setting := realThree.setting (realNames RealTail)

instance : realG.Chosen := ⟨realThree.plus⟩

/-- The coins in a stream are coins of this setting. -/
def realCoins : (realThree.setting (realNames Unit)).Coins ≃ realG.Coins :=
  Equiv.piCongrRight fun | .two => .refl _ | .odd _ => .refl _ | .more _ => .refl _

/-- The program reads its coins from the stream. -/
def realProg : realG.Program :=
  { realThree.empty (realNames RealTail) with coins := fun _ x => realCoins x.2.1, expand := fun _ x => x.2.2 }

/-- The profile. -/
def realX : realG.Profile := profile (n := realNames RealTail) (fun a => some ⟨realProg, fun _ => a, fun _ c => c.elim⟩) 3

theorem realProg_good : realProg.Good ⟨0, fun _ => (), 0, 0⟩ realX := by
  have no : ¬ realProg.Linked := not_nonempty_empty
  have fr : Framed (Z := realThree) (n := realNames RealTail) realProg :=
    ⟨rfl, rfl, rfl, fun h => absurd h no, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨fr.shape _ _ (by simp) ⟨fun p => p.elim, fun c => c.elim⟩ (fun _ => .inl rfl) (fun p => p.elim) le_rfl (fun c => c.elim)
      (fun _ o => o.elim) (fun h => absurd h no) (fun j h => absurd h (notMem_empty j)) (fun ι => ι.2.elim)
      (fair := real_fair (realCoins.prodCongr (.refl _)) rfl rfl), fr.separates, fun _ _ _ c => c.elim,
    fun t => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl, fun p => p.elim⟩⟩, fun _ _ _ _ p => p.elim,
    ⟨fun h h' _ _ => ⟨fun _ _ _ _ p => p.elim, fun _ _ p => p.elim, fun _ _ _ _ p => p.elim, fun p => p.elim, fun _ => rfl⟩,
      fun p => p.elim⟩,
    fun h h' x named r _ _ _ _ => ⟨fun p => p.elim, fun _ => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ _ o => o.elim⟩⟩, fun k => absurd (fun p => p.elim) k, fun k => absurd k no⟩

/-- The numbers: nothing is lost in reading, no stream runs out and no label has pages. -/
def realZero : Specified.Sizes := ⟨1, 0, 0, 0, 0, 0⟩

theorem realPremises (Y : Hashing realG) : Premises (realBare Y) realX (fun _ => ⟨0, fun _ => (), 0, 0⟩) {realG.plus} realZero where
  setting := realThree.setting_ok _
  profile := profile_ok _ _ _ (by norm_num) fun x y hy => by
    cases hy
    exact ⟨realProg_good, (real_fields (G := realG) (fun _ c => Empty.elim c) _ x fun _ => rfl).trans (by norm_num)⟩
  one := le_rfl
  rings c _ := (Nat.one_le_pow 252 2 two_pos).trans ((realThree.setting_sizes (realNames RealTail)).2.2.2.2.2 c)
  linked := .inr fun x y hy => by cases hy; exact not_nonempty_empty
  reads := realBare_reads Y _ realProg
  timed := Proof.timed_of_const (realBare_reads Y _ realProg) _ fun _ _ _ => rfl
  suffices' := real_suffices fun x y hy _ => by cases hy; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  most _ := le_rfl
  plus := mem_singleton_self _

/-- The claim `RealizesUnkeyed` without the term for fresh bytes. -/
def RealizesNoFresh : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (M : G.Program → G.Matching)
  (C : Finset G.Sets) (z : Specified.Sizes), Premises S X M C z → ∀ (I : Intake G) (F : S.short.Fn) (α : Type)
  (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (keyed X I C F (hiddenKeys C) A) (ideal X I C F M A) ≤
      price Y X z N p m - N.salts * (p + N.salts) / Fintype.card Y.Fresh

theorem realPrice_small : price (realOneByte realG) realX realZero ⟨0, 1, 1, 0, 1⟩ 2 1 -
    (1 : ℕ) * ((2 : ℕ) + (1 : ℕ)) / Fintype.card (realOneByte realG).Fresh < 1 / 2 ^ 200 := by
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
    show parts 10 = 55 from rfl, show (realOneByte realG).first.keys = 1 from rfl, Fintype.card_fin, Nat.cast_zero, zero_mul, mul_zero,
    add_zero, zero_add, zero_div]
  push_cast
  linarith

/-- **Control: fresh bytes must be hard to guess.** In a setting with digests of 64 bytes that meets all premises, let the fresh bytes have one value. An
environment that hashes the salt and the name of a batch before the party draws is right surely in the real world, and with chance at most
`2⁻⁵¹²` in the ideal world. The price without the term for fresh bytes is under `2⁻²⁰⁰`. -/
theorem realFresh_control (I : Intake realG) (F : (realBare (realOneByte realG)).short.Fn) (k) :
    let A : (realBare (realOneByte realG)).Holder Prop := realEarly () () id k 1 ()
    Premises (realBare (realOneByte realG)) realX (fun _ => ⟨0, fun _ => (), 0, 0⟩) {realG.plus} realZero ∧ Keeps A ⟨0, 1, 1, 0, 1⟩ 2 1 ∧
      keyed realX I {realG.plus} F (hiddenKeys {realG.plus}) A True = 1 ∧
      ideal realX I {realG.plus} F (fun _ => ⟨0, fun _ => (), 0, 0⟩) A True ≤ 1 / 2 ^ 512 ∧
      price (realOneByte realG) realX realZero ⟨0, 1, 1, 0, 1⟩ 2 1 -
        (1 : ℕ) * ((2 : ℕ) + (1 : ℕ)) / Fintype.card (realOneByte realG).Fresh < 1 / 2 ^ 200 := by
  have : Subsingleton (realOneByte realG).Fresh := inferInstanceAs (Subsingleton Unit)
  refine ⟨realPremises _, realEarly_keeps .., realEarly_sure _ _ _ _ _ _ _ _ _ _ (by decide) (fun a => ⟨_, rfl, fun _ _ =>
    ⟨mem_univ _, rfl, trivial, fun _ l => Empty.elim l, fun _ c => Empty.elim c, fun _ c => Empty.elim c⟩⟩) _, (realEarly_rare ..).trans_eq ?_,
    realPrice_small⟩
  rw [(realThree.setting_sizes _).2.2.2.1, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- The claim fails without the term for fresh bytes. -/
theorem realNoFresh_fails : ¬ RealizesNoFresh := fun h => by
  let I : Intake realG := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩
  let F : (realBare (realOneByte realG)).short.Fn := fun _ l => (Keying.some _ l).some
  obtain ⟨pre, keeps, re, id, lt⟩ := realFresh_control I F (Classical.arbitrary _)
  have a := ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans ((h _ _ _ _ _ _ _ pre I F _ _ _ _ _ keeps).trans lt.le)
  have b := ENNReal.toReal_mono (by simp) id
  rw [re] at a
  simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at a b
  have c : (1 : ℝ) / 2 ^ 512 + 1 / 2 ^ 200 < 1 := by norm_num
  linarith

end SeedEngine.Specified.Witness
