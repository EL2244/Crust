import Pins
import Sponge.KeccakOnto
import Sponge.Curbed
import Complete.Perm
import Leaky.Shows
import Signer.Attempt
import Signer.ComplexCount
import Target.Complex
import Signer.Alone
import Signer.Tables
import Target.DirectEnd
import Target.PinUses
import Target.PinTerms
import Signer.LazyTest
import Signer.Extracted
import Runs.Calls
import Runs.Elsewhere
import Runs.Shown
import Runs.Shows
import OnProgram.Pinned
import OnProgram.Over
import Pins.OnBinaries
import Pins.PermLevel
import Pins.Idle
import Pins.Failure
import Pins.WeakKey
import Pins.Blind
import Pins.Thief
import Pins.Premises
import Pins.Shown
import Pins.Outside
import Pins.Layout
import Pins.Spin
import OnProgram.Format
/-! The proofs of the claims. -/
namespace MlDsa.Proved
open Signer

theorem unforgeable : Claim.unforgeable := fun _ => Free.secure
theorem unforgeableQ : Claim.unforgeableQ := fun _ => Free.secureQ
theorem answers : Claim.answers := Complete.answers
theorem playable : Claim.playable := have h := Processor.callee _ _
  ⟨h.1, h.2, fun _ k _ A a => Free.equal OnProgram.fine (fun i => (OnBinary.carried i).1) k h.1 _ A a⟩
theorem unforgeableC : Claim.unforgeableC := ⟨fun _ h => secureC_of (Free.secureQ h) (hybrid_binary h) (Real.reduceM_alike _ _)
    (Real.reduceM_calls _ _), secureC_of Leaky.secureQ hybrid_leaky Real.reduceLeaky_alike Real.reduceLeaky_calls,
  Target.Real.tight (by decide +kernel) Target.tightQ_known, Target.Real.apart _⟩
theorem complexModel : Claim.complexModel := fun _ =>
  ⟨fun run s x A => ⟨plain_complex A, fun c cq n => ⟨budget_complex A c cq n, (Skel.QL.Alike.toReal A 1).budget c cq n⟩, odds_complex run s x A⟩,
    fun A g => adv_eq fun e => Real.reduceM_alike _ _ _ _ _ g e (.toReal A e),
    fun A g => adv_eq fun e => Real.reduceLeaky_alike _ _ _ g e (.toReal A e), phase⟩
theorem oneOracle : Claim.oneOracle := fun _ h => Free.secureStd h Target.fits_known
theorem oneOracleQ : Claim.oneOracleQ := fun _ h => Free.secureStdQ h Target.fits_known
theorem modelQ : Claim.modelQ := fun _ =>
  ⟨Quant.Pin.ins_iff, Quant.Pin.born_rule, fun T => ⟨Quant.Pin.budget_iff T, Quant.Pin.plain_iff⟩⟩
theorem superposed : Claim.superposed := fun run x =>
  ⟨fun p hp => ⟨fun _ _ => ⟨rfl, fun _ => trivial⟩, fun c cq h _ => ⟨h ▸ Nat.zero_le _, fun _ => ⟨by omega, fun _ => trivial⟩⟩,
    Quant.Pin.deutsch_wins run x p, fun _ => Quant.Pin.guess_half run x p hp⟩,
  fun _ P => ⟨Quant.Up.plain_ofProg P, fun _ _ _ => ⟨Join.of_ofProg, .ofProg⟩, fun _ => Quant.Pin.embedded run x _ P⟩⟩
theorem solversQ : Claim.solversQ := fun B =>
  ⟨Quant.Pin.solve_one B, fun _ _ => rfl, fun _ => rfl, Quant.Pin.out_ofProg _ _, Quant.Pin.inH_iff⟩
theorem countedQ : Claim.countedQ :=
  ⟨fun run _ _ x h => ⟨Quant.Pin.counts run x h, Quant.Pin.levels run x h⟩, countsStd,
  fun p => ⟨Quant.Pin.broken p, Quant.Pin.not_idle p, Quant.Pin.brokenStd p⟩⟩
theorem standardSolvers : Claim.standardSolvers :=
  ⟨fun _ S _ => ⟨fun _ => ⟨S.standard_of _ _ _, S.alone_of _ _⟩, fun _ => ⟨S.standard_of _ _ _, S.alone_of _ _⟩⟩,
    fun _ _ _ _ p i w => ⟨.ofUsual p i w⟩, fun _ S => ⟨S.twice⟩⟩
theorem polynomialOracle : Claim.polynomialOracle := ⟨Quant.tower_card, Poly.number_inj, Poly.number_lt,
  fun m => ⟨Poly.grade_ge m, Poly.lt_grade m, fun _ => Poly.grade_le⟩,
  fun p h b => have := Poly.log_lt (k := 64) (by decide) b
    ⟨fun _ => Poly.grade_number p h _ (by decide) (by omega), fun _ => Poly.grade_number p h _ (by decide) (by omega),
      fun _ => Poly.grade_number p h _ (by decide) (by omega)⟩,
  fun B c => ⟨have ⟨zs, r⟩ := Poly.reach B; have ⟨n, l⟩ := Poly.levels c zs; ⟨zs, n, r, l⟩, fun _ => Poly.graded_form,
    fun _ => Poly.none_drawn B, fun _ _ _ _ a b c d => by
      obtain ⟨x, y, z⟩ := Poly.same B a b c d
      unfold Red.adv; rw [x, y, z]⟩⟩
theorem toOneOracle : Claim.toOneOracle := ⟨Target.tight_known, Target.tightQ_known⟩
attribute [local irreducible] Nat.choose in
open Target.Pin in
theorem standardForm : Claim.standardForm :=
  ⟨image_is, card_ball, fun _ _ => coef_inj, fun c => ⟨Target.coef_le c, coef_count c⟩, one_query, embed⟩
theorem tableUses : Claim.tableUses := ⟨fun cs n h =>
  have e := Target.Pin.exact cs h n
  ⟨fun _ => ⟨fun r => e.1 (r (fun _ _ => 0) []), fun l _ _ => e.2 l⟩, fun _ => ⟨fun r => e.1 (r (fun _ _ => 0) []), fun l _ _ => e.2 l⟩⟩,
  fun _ => Target.Pin.blind⟩
theorem oneOracleTerms : Claim.oneOracleTerms := Target.Pin.terms
open Target.Pin in
theorem oneOracleStrict : Claim.oneOracleStrict := fun _ _ _ => ⟨fun B s _ => sums B _ s, fun B s _ => sums B.den _ s,
  fun _ _ _ _ _ h => h.elim counts countsP, fun _ _ _ => countsQ (),
  fun d _ a b h => h.elim (faulty d a b) (faultyP d a b), fun d _ _ => faultyD d, fun d _ => faultyQ d⟩
theorem overPermutation : Claim.overPermutation :=
  ⟨fun T h => Free.securePT T h OnBinary.secureP, fun i => ⟨(Free.over i).1, (Free.over i).2, Free.overV i⟩⟩
theorem oneOracleP : Claim.oneOracleP := fun T h => Std.secureP_of Target.tight_known (overPermutation.1 T h)
theorem permutationAnswers : Claim.permutationAnswers := ⟨Complete.answersP OnBinary.light, Complete.mute⟩
theorem permutationLaw : Claim.permutationLaw := ⟨Sponge.perms_mass, Sponge.supp_iff, fun _ _ => Sponge.even,
  fun _ h x => ⟨rfl, Sponge.answer_forth ((Sponge.supp_iff _).1 h) x⟩, (Sponge.supp_iff _).2 Sponge.keccakF_inj, Sponge.sponge_keccak⟩
theorem permutationSimulator : Claim.permutationSimulator := fun L s p => ⟨Sponge.step_budget _ s p, (Sponge.step_curbed L s p).2⟩
theorem permutationCounts : Claim.permutationCounts :=
  ⟨fun l o => ⟨Weak.line_perm l o, Weak.line_cmd l o, Weak.line_ends l o, fun _ _ _ _ _ => rfl⟩, levelP⟩
theorem permutationCalls : Claim.permutationCalls := fun π i => ⟨fun _ _ _ => ⟨Processor.Ends.move_eq, .stuck⟩, fun _ _ _ _ => ⟨fun _ h => congrArg _ (Processor.Ends.result_of h),
  fun h => congrArg _ (dif_neg h)⟩, Free.signsOn π i, Free.verifiesOn π i⟩
theorem permutationBroken : Claim.permutationBroken := fun i H s h => ⟨Weak.always _ s, fun _ z => Free.brokenP i H h (by decide) z s⟩
section
attribute [local irreducible] Fips.keyGen Fips.sign Fips.signMu Spec.exec
theorem keygen : Claim.keygen := fun i ξ h => have ⟨_, g, _, m⟩ := OnProgram.keygen_is keccakOracle ξ h; Free.told i h (g.map _) m
theorem sign : Claim.sign := fun i quick ext M sk rnd h =>
  have ⟨_, g, _, m⟩ := OnProgram.sign_is keccakOracle quick ext M sk rnd h; Free.told i h (g.map _) m
end
theorem refuses : Claim.refuses := Free.refuses
theorem budget : Claim.budget := Pins.budget
theorem costs : Claim.costs := fun x c => by have := Pins.costs (Processor.signer OnProgram.entry) OnProgram.entry x c; cases c <;> exact this
theorem firstReply : Claim.firstReply := Pins.first_reply
theorem commands : Claim.commands := Pins.commands
theorem verdict : Claim.verdict := Pins.verdict
theorem failures : Claim.failures := fun O => ⟨Pins.lost_of O, Pins.empty_of, Pins.trial_of O⟩
theorem oracle : Claim.oracle := Pins.oracle
theorem textbook : Claim.textbook := Pins.textbook
theorem weakKey : Claim.weakKey := Pins.weakKey
theorem leaking : Claim.leaking := fun s M rnd h => Rat.le_trans (by have := Test.rare.1; unfold Params.trialBits; grind) (Test.leak_loses () s M h rnd)
theorem silent : Claim.silent := ⟨Test.silent_fails (), fun σ e M rnd a b => Test.mute_fails () σ a e M b rnd⟩
theorem rare : Claim.rare := ⟨Test.trial_rare, fun _ _ => Test.miss_is, by decide +kernel⟩
theorem reach : Claim.reach := ⟨fun _ _ s q => ⟨fun _ _ h A => Test.rest_is h s A q, fun _ _ h G A x => Test.restQ_is x h s G A q⟩, Test.reach.2,
  fun _ _ _ x h => restC_is x h, by decide +kernel⟩
theorem standardEnds : Claim.standardEnds := ⟨⟨_, Target.Test.winner_asks, Target.Test.won_long⟩, Target.Test.bound_zero⟩
theorem steps : Claim.steps := fun _ _ _ _ => Processor.Control.stepped
theorem registers : Claim.registers := Processor.Control.named
theorem levels : Claim.levels := Pins.levels
theorem unsolved : Claim.unsolved := Pins.idle _ _
theorem laws : Claim.laws := Pins.laws
theorem learning : Claim.learning := Pins.learning
theorem shortVector : Claim.shortVector := Pins.shortVector
theorem selfTarget : Claim.selfTarget := Pins.selfTarget
theorem selfTargetEnds : Claim.selfTargetEnds := Pins.selfTargetEnds
theorem shownKey : Claim.shownKey := Witness.shownKey
theorem premises : Claim.premises := ⟨Witness.premises.1, Witness.premises.2.1⟩
theorem probes : Claim.probes := fun i => ⟨⟨_, (Processor.callee _ _).1⟩, Pins.probes i⟩
theorem shells : Claim.shells := Pins.layouts
theorem endless : Claim.endless := Pins.endless
theorem verify : Claim.verify := Free.verify
theorem carried : Claim.carried := fun i => ⟨Free.carried i, Free.verifier i⟩
theorem unlisted : Claim.unlisted := Processor.Control.unlisted
theorem simulated : Claim.simulated := Free.shown
theorem constantTime : Claim.constantTime := Free.alike
theorem oneRun : Claim.oneRun := fun _ _ _ _ => ⟨fun _ => Processor.Call.Runs.unique, fun _ _ => Processor.Ends.unique⟩
theorem addresses : Claim.addresses :=
  ⟨fun _ _ _ _ _ => Processor.move_shows, fun _ h _ _ _ _ _ _ => Processor.Control.touches (by simpa using h)⟩
theorem operands : Claim.operands := ⟨Processor.Control.rules, fun _ _ _ _ _ _ => Processor.Control.operands⟩
theorem visible : Claim.visible := ⟨fun _ _ => Pins.outside_eq, Processor.Ends.before_cuts⟩
theorem cleared : Claim.cleared := fun _ _ => Processor.cleared
theorem layouts : Claim.layouts := fun _ _ _ h _ _ a b => Pins.ready_same h ⟨rfl, a, b⟩
theorem leftovers : Claim.leftovers := fun _ _ _ _ _ => Processor.leftovers
theorem elsewhere : Claim.elsewhere := ⟨fun _ hX => ⟨fun O _ _ _ _ junk s ⟨a, f, b⟩ r =>
    have ⟨u, p, g, _⟩ := Free.anyState hX a f (Free.fit_bytes f b) O junk s r; ⟨u, p, g⟩,
  fun Y hY _ won => have h := Free.anyWorld hX Y (fun O w i H e ins a f b => hY O w i H e ins ⟨a, f, b⟩) won
    ⟨h, fun _ => Free.anyWorldC won h⟩⟩, fun T hT _ => Free.anyWorldP T hT⟩
theorem refines : Claim.refines := OnProgram.fine.refines
section
attribute [local irreducible] Fips.keyGen Fips.sign Fips.signMu Fips.verify Spec.exec
theorem replies : Claim.replies := fun O => ⟨fun ξ h => have ⟨_, g, _, m⟩ := OnProgram.keygen_is O ξ h; OnProgram.told h (g.map _) m,
  fun quick ext M sk rnd => ⟨fun h => have ⟨_, g, _, m⟩ := OnProgram.sign_is O quick ext M sk rnd h; OnProgram.told h (g.map _) m,
    fun h => OnBinary.marks_refused O M sk rnd h.2 h.1 quick ext⟩,
  fun pk M σ a => have ⟨_, g, m⟩ := OnProgram.verify_is O pk M σ a; m ▸ g.map _⟩
end
theorem correct : Claim.correct := OnProgram.correct
theorem views : Claim.views := PPf.views
theorem fits : Claim.fits := PPf.fits
theorem signs : Claim.signs := PPf.signs
attribute [local irreducible] Signer.muView Fips.keyGen List.replicate Spec.sign in
theorem alike : Claim.alike := ⟨PPf.mild_same, fun O _ _ _ _ μ rnd h => PPf.bent_view O h μ rnd, PPf.mild_quick⟩
theorem alikeAccepted : Claim.alikeAccepted := fun O _ _ _ _ _ _ _ => PPf.still_same O
theorem formatted : Claim.formatted := fun _ _ => ⟨fun _ _ h => (OnProgram.format_inj h).2,
  fun a b c => ⟨OnProgram.format_bytes (by decide) a b c, nofun⟩⟩
theorem plain : Claim.plain := ⟨fun _ _ _ h => h.E_run (), fun _ _ _ e => List.mem_filter.trans (and_congr_right fun _ => by cases e <;> simp [Ev.isLeak])⟩
theorem complete : Claim.complete := Complete.complete
theorem printed : Claim.printed := OnProgram.joined
theorem meanDelta : Claim.meanDelta := ⟨Rejected.Lat.D_mean, Rejected.Lat.D_zero⟩
theorem rejected : Claim.rejected := ⟨fun A _ h chal r y => have h := Lat.spread A h
  ⟨fun s => h.close chal s r y, fun x => ⟨h.entropy r x, fun t => h.simEntropy chal t r y x⟩⟩, ⟨maskLaw_mass, simView_mass⟩, above Rejected.Lat.D_mean, guessed⟩
theorem printedRefuses : Claim.printedRefuses := OnProgram.refused
theorem printedVerify : Claim.printedVerify := fun O pk M σ a b =>
  have ⟨_, g, h⟩ := OnProgram.joined_verify O pk M σ a b
  h _ rfl ▸ g.map _
theorem printedNames : Claim.printedNames := OnProgram.named
theorem printedTime : Claim.printedTime := ⟨OnProgram.over_keccak, OnProgram.over_time⟩
theorem printedShows : Claim.printedShows := fun c b => OnProgram.of_tells (OnProgram.shows c b)
theorem printedFaults : Claim.printedFaults := fun c b => have ⟨x, y⟩ := OnProgram.faults c b
  ⟨fun m => Bool.false_ne_true (x.symm.trans (OnProgram.any_fault.2 m)), OnProgram.any_fault.1 y⟩
theorem leaky : Claim.leaky := Leaky.secure
theorem leakyQ : Claim.leakyQ := Leaky.secureQ
theorem leakyOneOracle : Claim.leakyOneOracle := Std.leaky Target.fits_known
theorem leakyOneOracleQ : Claim.leakyOneOracleQ := Std.leakyQ Target.fits_known
theorem leakyShows : Claim.leakyShows := View.shown
theorem leakyCovers : Claim.leakyCovers := fun O _ _ _ _ _ _ => View.covers O
theorem countedC : Claim.countedC :=
  ⟨fun h G A x p a b c d e g => h.2.2.2 _ (2 ^ 64) fun sb M t =>
      (((h.1 _ (Processor.callee _ _).1 false G A x _ _ _ _ 1 (by decide) p a b c (by decide) d e).2 g).2 M).2 t |>.2 sb,
    fun _ _ _ x h => ⟨countsC x h, levelsC x h⟩, fun _ => ⟨insC_iff, fun h st g T v s => ⟨run_phase h st g T v s, T.run_real h st g v s⟩⟩⟩
theorem realValues : Claim.realValues :=
  ⟨fun f h => ⟨.mk ⟨f, fun e e0 => (h e e0).imp fun _ g m n a b => g m a n b⟩, Sig.Real.mk_limit _⟩,
    fun _ => ⟨fun _ _ => ⟨.rfl, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ => ⟨fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl⟩,
      fun _ _ l T h => Skel.QL.realVal_eq l h T⟩,
    fun B => have h := Target.Real.rational B; ⟨h.1, h.2.1, (h.2.2 _).2⟩, fun _ => Target.Real.tightQ_of⟩
theorem lazyTables : Claim.lazyTables := ⟨Lazy.drawn_machine OnProgram.fine _, Lazy.drawn_leaky⟩
theorem unforgeableLazy : Claim.unforgeableLazy :=
  ⟨fun X h => Lazy.secure_of lazyTables.1 (unforgeable X h), Lazy.secure_of lazyTables.2 Leaky.secure⟩
theorem onceQ : Claim.onceQ := ⟨Once.is_machine OnProgram.fine _, Once.is_leaky⟩
theorem sampledQ : Claim.sampledQ := ⟨Once.sampled_machine OnProgram.fine _, Once.sampled_leaky, Once.polys_zero⟩
theorem extracted : Claim.extracted := fun E M t => ⟨fun _ g sb => ⟨fun _ h => handed _ _ h g sb M t, fun _ h => handedL h g sb M t⟩, Signer.extracted E M t⟩
theorem toOneOracleDirect : Claim.toOneOracleDirect := fun _ _ _ a b => ⟨Target.Dir.direct_budget a, Target.Dir.direct_le a b⟩
theorem oneOracleDirect : Claim.oneOracleDirect :=
  ⟨fun X h => Std.direct_of lazyTables.1 (unforgeable X h), Std.direct_of lazyTables.2 Leaky.secure⟩
theorem boundedTests : Claim.boundedTests := ⟨Decided.claim_ok, fun _ => Decided.land_call⟩
theorem reading : Claim.reading := ⟨Lazy.counts, Lazy.once, Lazy.alike, by decide +kernel⟩
theorem erasedCost : Claim.erasedCost := OnBinary.erasedCost
end MlDsa.Proved
