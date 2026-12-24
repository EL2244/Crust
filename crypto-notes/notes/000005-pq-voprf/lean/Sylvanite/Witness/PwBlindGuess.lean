import Sylvanite.Witness.PaidZero
import Sylvanite.Witness.ServerRefuted
import Sylvanite.Witness.Passwords.Recover
import Sylvanite.Solution.Hardening
/-! On the two suites, on the code: the premises of the three bounds of `Claim.harden` on naming (online, offline, and with Argon2id
random) hold for the adversary that draws one of two passwords and names one without another call. It wins with probability 1/2,
the assumption terms of its reductions are zero, and each bound is at most 1/2 + 2^-150. -/
open ENNReal
namespace Sylvanite.Witness.PwBlindGuess
open Final Final.Model Final.Uc Pw Pw.Yard Impl.Pw Claim Headline
open Sylvanite.Comp hiding pure

/-- The program only tosses coins. -/
def Mute {Q α} {R : Q → Type} (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query .. => False
  | .sample _ k => ∀ b, Mute P (k b)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop} {c : Comp Q R α}
theorem Mute.bind {f : α → Comp Q R β} (h : Mute P c) (k : ∀ a, P a → Mute P' (f a)) : Mute P' (c >>= f) := by
  induction c with
  | pure a => exact k a h
  | query => exact h.elim
  | sample p _ ih => exact fun b => ih b (h b)
theorem Mute.map {f : α → β} (h : Mute P c) (k : ∀ a, P a → P' (f a)) : Mute P' (f <$> c) := h.bind fun a x => k a x
theorem Mute.sim (h : Mute P c) (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : Mute (fun o => P o.1 ∧ o.2 = s) (c.sim g s) := by
  induction c with
  | pure a => exact ⟨h, rfl⟩
  | query => exact h.elim
  | sample p _ ih => exact fun b => ih b (h b)
theorem Mute.subst (h : Mute P c) (g : ∀ q, Comp Q' R' (R q)) : Mute P (c.subst g) := by
  induction c with
  | pure a => exact h
  | query => exact h.elim
  | sample p _ ih => exact fun b => ih b (h b)
theorem Mute.prune (h : Mute P c) : Mute P c.prune := by
  induction c with
  | pure a => exact h
  | query => exact h.elim
  | sample p _ ih => exact fun b => ih _ (h _)
theorem Mute.always (h : Mute P c) : Always P c := by
  induction c with
  | pure a => exact h
  | query => exact h.elim
  | sample p _ ih => exact fun b _ => ih b (h b)
end

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P}
  (D : Data C (proofs C.hashes c k)) [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]

/-- An environment without calls gives a forger without a forgery. -/
theorem mute_zero {Leak free} (f : ℕ → Leak) (hW : Function.Injective D.W.tag) (e : (C.suite (proofs C.hashes c k)).η = Consts.cbdElt P)
    {E : Env Rom free Leak Bool} (h : Mute (fun _ => True) E) (lim qH m) :
    assumed (against (setup₀ D) (D.ucRed f lim 1 qH m E)) = 0 := by
  refine manyKeys_zero D hW e (misses_of_empty (Mute.always (Mute.subst (Mute.map (Mute.sim (P := (·.2.2 = [])) ?_ _ _) fun _ x => x.1) _)))
  refine Mute.bind (Mute.sim (Mute.sim (Mute.sim (Mute.map (P' := (· = {})) (Mute.sim (h.subst _) _ _) fun _ x => x.2) _ _) _ _) _ _) ?_
  rintro ⟨⟨⟨_, _⟩, _, _⟩, _⟩ ⟨⟨⟨rfl, -⟩, -⟩, -⟩
  exact rfl

noncomputable def two : PMF Bytes := PMF.uniformOfFinset {[0], [1]} (by simp)
/-- Draws one of two passwords and names the first. -/
noncomputable def blind {M : Model Bytes H} {Leak} : Adv M Leak Op Op.Ans Bytes :=
  .query (.inr (.inl (.draw two))) fun _ => .pure [0]
def budget : Budget := ⟨0, 1, 0, 0, 1⟩

theorem short_two : ∀ x ∈ two.support, x.length < 2 ^ 20 := by simp [two]

theorem dict_two : Dict (0 + 1) (1 / 2) two := by
  simpa [two] using Recover.dict_uniform (s := {[0], [1]}) (by simp) 1

theorem bounds {Leak} : Op.weights.Bounds (M := Rom) (Leak := Leak) (RG := Op.Ans) blind budget := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Nat.one_pos⟩ <;> exact ((Comp.Cost.ask _).map (fun _ => ([0] : Bytes))).mono (by first | exact Nat.zero_le _ | exact le_rfl)

variable [Raid.Channel]
theorem draw_step {K St SK} (shape r t) : (guessingOff shape r t false 0 (1 / 2)).step (.draw two) ({} : State K St SK) =
    .sample two fun w => .pure ((), { book := { pw := some (two, w) } }) := (if_pos short_two).trans rfl

theorem blind_mute (shape r t hard Leak) :
    Mute (fun _ => True) (env (Leak := Leak) (M := Rom) hard (guessingOff shape r t false 0 (1 / 2)) blind) := by
  refine Mute.prune ?_
  change Mute _ (_ <$> (((_ <$> ((guessingOff shape r t false 0 (1 / 2)).step (.draw two) ({} : State ℕ ℕ ℕ)).sim _ _)) >>= _))
  rw [draw_step]
  exact fun _ => trivial

theorem blind_wins {Leak} (S : Scheme Bytes H Leak) (shape r t hard) :
    (guessingOff shape r t false 0 (1 / 2)).play (M := Rom) S hard blind true = 1 / 2 := by
  have : (guessingOff shape r t false 0 (1 / 2)).play (M := Rom) S hard blind = two.map fun w => decide (w = [0]) := by
    change Rom.run (_ <$> (hon (_ <$> ((guessingOff shape r t false 0 (1 / 2)).step (.draw two) ({} : State S.CK S.St S.SK)).sim _ _) >>= _)) = _
    rw [draw_step]
    refine (PMF.pure_bind ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun w => ?_)))
    refine (PMF.pure_map ..).trans (congrArg PMF.pure ((@decide_eq_decide _ _ (_) _).2 ?_))
    simp [Raid.Site.Fair, Raid.Site.guesses, Raid.Site.online, -one_div, dict_two]
  rw [this, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, two, PMF.toOuterMeasure_uniformOfFinset_apply]
  rw [@Finset.filter_congr _ _ (· = [0]) (_) _ _ (by simp), Finset.filter_eq']
  simp

section
variable {Leak : Type} (T : Scheme Bytes H Leak) (shape : Bytes → Option Shape) (hard : Stretch → Bytes → Bytes → Bytes) (t : Bytes) (r : Rate × Rate)
theorem online_wins : (guessing shape r t 0 (1 / 2)).play (M := Rom) T hard blind true = 1 / 2 := by
  refine Eq.trans (congrArg (· true) (?_ : _ = Game.play ..)) (blind_wins T shape r t hard)
  have e {K St SK} : (guessing shape r t 0 (1 / 2)).step (.draw two) ({} : State K St SK) = _ := draw_step shape r t
  change Rom.run (_ <$> (hon (_ <$> ((guessing shape r t 0 (1 / 2)).step (.draw two) ({} : State T.CK T.St T.SK)).sim _ _) >>= _)) =
    Rom.run (_ <$> (hon (_ <$> ((guessingOff shape r t false 0 (1 / 2)).step (.draw two) ({} : State T.CK T.St T.SK)).sim _ _) >>= _))
  rw [e, draw_step]
  rfl

theorem thief_mute : Mute (fun _ => True) (env hard (Raid.guessing shape r false 0 (1 / 2)) (thief (M := Rom) shape T hard t blind)) := by
  simp only [thief, Cast.adv, Cast.raw, blind, Comp.sim, Cast.handler, Yard.cast, Ways.step, if_pos short_two]
  exact Mute.prune fun _ => trivial

/-- `blind` in the games with Argon2id. -/
noncomputable def blindA {M : Model Bytes H} {Leak} : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) Bytes :=
  .query (.inr (.inl (.inl (.draw two)))) fun _ => .pure [0]

theorem argon_wins : (guessingOff shape r t true 0 (1 / 2)).stretched.play (M := Rom) T hard blindA true = 1 / 2 := by
  refine Eq.trans (congrArg (· true) (?_ : _ = Game.play ..)) (blind_wins T shape r t hard)
  have e {K St SK} : (guessingOff shape r t true 0 (1 / 2)).step (.draw two) ({} : State K St SK) = _ := draw_step shape r t
  change Rom.run (_ <$> (hon (_ <$> (_ <$> ((guessingOff shape r t true 0 (1 / 2)).step (.draw two) ({} : State T.CK T.St T.SK)).sim _ _).sim _ _) >>= _)) =
    Rom.run (_ <$> (hon (_ <$> ((guessingOff shape r t false 0 (1 / 2)).step (.draw two) ({} : State T.CK T.St T.SK)).sim _ _) >>= _))
  rw [e, draw_step]
  rfl

theorem thiefA_mute :
    Mute (fun _ => True) (env hard (Raid.guessing shape r true 0 (1 / 2)).stretched (thiefA (M := Rom) shape T hard t blindA)) := by
  simp only [thiefA, Cast.adv, Cast.raw, Cast.argued, blindA, Comp.sim, Cast.handler, Yard.cast, Ways.step, if_pos short_two]
  exact Mute.prune fun _ => trivial
end

omit [Raid.Channel]
noncomputable abbrev term (s : SuiteId) (hard : Stretch → Bytes → Bytes → Bytes) (ver : Bool) : Oprf Rom (Option Bool) :=
  if ver then s.D.verOprf Impl.Code.noAttempt hard s.plain else s.D.plainOprf Impl.Code.noAttempt hard s.plain

theorem term_mute (s : SuiteId) (ht : s.tagged) (hard : Stretch → Bytes → Bytes → Bytes) (ver) {G RG α} {γ : Game G RG α} {A : Adv Rom (Option Bool) G RG α}
    (h : Mute (fun _ => True) (env hard γ A)) :
    (term s hard ver).err γ A (Op.weights.count budget) (Op.weights.extra budget) (2 ^ 45) ≤ 1 / 2 ^ 151 := by
  have z lim qH m := mute_zero s.D Impl.Code.noAttempt s.codec_ok.tag s.serverCores.eta h lim qH m
  cases ver <;> simp only [term, plainOprf, verOprf, oprfOf, bound, Numbers.server, if_true, Bool.false_eq_true, if_false]
  all_goals erw [z]; cases s <;> cases ht
  all_goals
    simp only [Numbers.client, Weights.count, budget, SuiteId.K, SuiteId.simBits]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]
    set_option exponentiation.threshold 500 in norm_num

/-- The three bounds on naming are met at the note's parameters, on either channel, with no guess allowed: the premises hold, the win
has probability 1/2, and the other terms are small. -/
theorem tight (s : SuiteId) (ht : s.tagged) (g : Given) (rates) [Raid.Channel] (ver : Bool) :
    let X := g.on s; let o := term s g.hard ver; let r := ratesV rates; let T := s.D.lazySpec.mapLeak Impl.Code.noAttempt
    let work := Raid.raidWork (2 ^ 31) (2 ^ 42); let b := budget.playing 0; let slip := slipErr romErr (2 ^ 31) (2 ^ 42) b
    o.Covers (RG := Op.Ans) Op.weights budget (2 ^ 45) blind ∧ o.fits (Op.weights.count b) (Op.weights.extra b) (2 ^ 45) ∧
    -- `RaidedOnCode.guessing`
    (let c := YardPlay.onGuessing X rates [] 0 (1 / 2)
     Calls (blind (M := Rom) (Leak := Option Bool)) (Sum.elim Op.fee fun _ => 0) 0 ∧ wins .rom c blind = 1 / 2 ∧ ∀ O,
      romTwin (0 + 1) (work b) + o.at' Raid.Op.weights b (2 ^ 45) (Raid.guessing X.shapes r false 0 (1 / 2))
        (thief X.shapes T g.hard [] ((c O).clip blind)) + romErr b.calls (work b) + slip ≤ 1 / 2 ^ 150) ∧
    -- `RaidedOffOnCode.guessing`
    (let c := YardPlay.onGuessingOff X rates [] false 0 (1 / 2); let b' := budget.aided 2 8
     wins .rom c blind = 1 / 2 ∧ ∀ O,
      romTwin (0 + 1) (work b') + o.at' Op.weights budget (2 ^ 45) (guessingOff X.shapes r [] false 0 (1 / 2))
        ((c O).clip blind) + romErr b'.calls (work b') + romErr 0 (work b') ≤ 1 / 2 ^ 150) ∧
    -- `StretchedOnCode.guessing`
    ∀ dear, let c := YardPlay.onGuessingArgon X dear rates [] 0 (1 / 2); let w := Raid.Argon.argWork (2 ^ 31) (2 ^ 42) (b.playing (0 + b.own))
     Spends (M := Rom) (Leak := Option Bool) blindA budget 0 0 ∧ RaidPlay.winsBoth .rom c blindA = 1 / 2 ∧ ∀ F O,
      romTwin (0 + 1) w + o.at' Raid.Op.weights.stretched b (2 ^ 45) (Raid.guessing X.shapes r true 0 (1 / 2)).stretched
        (thiefA X.shapes T g.hard [] ((c F O).clip blindA)) + Raid.Argon.argErr b.calls w + slip ≤ 1 / 2 ^ 150 := by
  intro X o r T work b slip
  have fits : o.fits (Op.weights.count budget) (Op.weights.extra budget) (2 ^ 45) := by cases ver <;> (change _ ≤ 2 ^ 45; decide +kernel)
  have e {η M} {c : CodeGame η Op Op.Ans Bytes} (h : c.small (.draw two)) : c.clip (M := M) (Leak := Option Bool) blind = blind := by
    unfold CodeGame.clip blind
    simp only [Comp.subst]
    rw [if_pos h]; rfl
  have eA {η M} {c : CodeGame η _ _ Bytes} (h : c.small (.inl (.draw two))) : c.clip (M := M) (Leak := Option Bool) blindA = blindA := by
    unfold CodeGame.clip blindA
    simp only [Comp.subst]
    rw [if_pos h]; rfl
  have free {w} (h : w (.inr (.inl (.inl (.draw two)))) ≤ 0) {n} : (blindA (M := Rom) (Leak := Option Bool)).Cost w n :=
    ((Comp.Cost.ask _).map fun _ => ([0] : Bytes)).mono (h.trans (Nat.zero_le _))
  refine ⟨⟨bounds, fits⟩, fits, ⟨((Comp.Cost.ask _).map fun _ => ([0] : Bytes)).mono le_rfl, ?_, fun O => ?_⟩, ⟨?_, fun O => ?_⟩,
    fun dear => ⟨⟨⟨free le_rfl, free le_rfl, free le_rfl, free le_rfl, ((Comp.Cost.ask _).map fun _ => ([0] : Bytes)).mono le_rfl,
      Nat.one_pos⟩, free le_rfl, free le_rfl⟩, ?_, fun F O => ?_⟩⟩
  · exact (((YardPlay.yard_code X .rom rates (tenant := []) (by simp) (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair false 0 (0 + 1) (1 / 2) ∧ f = none)
      (guessing_linear _ _ [] 0 (1 / 2)) blind).1 (fun _ _ => 0) true).trans (congrArg (Game.play _ _ _ · true) (e trivial))).trans (online_wins ..)
  rotate_left
  · exact (((YardPlay.yardOff_code X .rom rates (tenant := []) (by simp) (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair false 0 (0 + 1) (1 / 2) ∧ f = none)
      (guessingOff_linear _ _ [] false 0 (1 / 2)) blind).1 (fun _ _ => 0) true).trans (congrArg (Game.play _ _ _ · true) (e trivial))).trans (blind_wins ..)
  rotate_left
  · exact ((YardPlay.winsBoth_yard X _ dear rates (by simp) (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair true 0 (0 + 1) (1 / 2) ∧ f = none)
      (guessingOff_linear _ _ [] true 0 (1 / 2)) blindA (Classical.arbitrary _) fun _ _ => 0).trans
      (congrArg (Game.play _ _ _ · true) (eA ⟨trivial, trivial⟩))).trans (argon_wins ..)
  on_goal 1 => rw [eA (by exact ⟨trivial, trivial⟩)]; have := term_mute s ht g.hard ver (thiefA_mute T X.shapes g.hard [] r)
  on_goal 2 => rw [e (by exact trivial)]; have := term_mute s ht g.hard ver (thief_mute T X.shapes g.hard [] r)
  on_goal 3 => rw [e (by exact trivial)]; have := term_mute s ht g.hard ver (blind_mute X.shapes r [] g.hard (Option Bool))
  all_goals
    refine (add_le_add (add_le_add (add_le_add le_rfl this) le_rfl) le_rfl).trans ?_
    simp only [romTwin, romErr, slip, slipErr, Raid.Argon.argErr, work, b, Raid.raidWork, Raid.Argon.argWork, Harden.rogueWork, Budget.aided,
      Budget.playing, budget, Quantum.rt]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    set_option exponentiation.threshold 500 in norm_num

end Sylvanite.Witness.PwBlindGuess
