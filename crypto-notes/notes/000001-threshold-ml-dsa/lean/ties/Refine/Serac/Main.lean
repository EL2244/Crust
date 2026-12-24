import Refine.Serac.Statement
import Refine.Serac.Proof.Answer
import Refine.Serac.Proof.Armed
import Refine.Serac.Proof.Attempts
import Refine.Serac.Proof.Book
import Refine.Serac.Proof.Coordinator.Asking
import Refine.Serac.Proof.Coordinator.Hosts
import Refine.Serac.Proof.Coordinator.Signing
import Refine.Serac.Proof.Families
import Refine.Serac.Proof.Ground
import Refine.Serac.Proof.History
import Refine.Serac.Proof.Honest
import Refine.Serac.Proof.Joined
import Refine.Serac.Proof.Keygen
import Refine.Serac.Proof.Kits
import Refine.Serac.Proof.Labels
import Refine.Serac.Proof.Lengths
import Refine.Serac.Proof.LiftsTrue
import Refine.Serac.Proof.Nonces
import Refine.Serac.Proof.Once
import Refine.Serac.Proof.Party
import Refine.Serac.Proof.Programs
import Refine.Serac.Proof.Rules
import Refine.Serac.Proof.Sources
import Refine.Serac.Proof.Tables
import Refine.Serac.Proof.TablesTrue
import Refine.Serac.Proof.Terms
import Refine.Serac.Proof.Unseeded
/-! # The claims on serac -/
namespace Refine.Serac.Main
open Proof Proof.Coord Proof.Honest
theorem stored [serac.Ext] : Stored := ⟨rows_holds, crews_holds, inBounds_holds, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, groups_holds, vectors_holds, shares_holds, admitsKeys_holds, tests_holds,
  deals_holds, takesString_holds, holdsString_holds, handsDigest_holds, offFamilies_holds⟩
theorem messages [serac.Ext] : Messages := ⟨onLimits_holds, onViews_holds, windows_holds, cells_holds, verdicts_holds, digests_holds, sends_holds,
  checks_holds, folded_holds, statistics_holds, deposits_holds, answers_holds, opens_holds, releases_holds, unlocks_holds, seals_holds⟩
theorem noRow [serac.Ext] : NoRow := fun W share keys h => by
  unfold serac.party.Party.new
  exact Aeneas.Std.WP.spec_bind (valid_spec W _) fun b hb => by rw [if_neg fun c => h (hb.1 c)]; exact (Aeneas.Std.WP.spec_ok _).2 rfl
theorem holders [serac.Ext] : Holders := ⟨orders_holds, pools_holds, Pool.knows_spec, whole_holds, noRow, starts_holds, joins_holds, rounds_holds, signsAll_holds,
  unseeded_holds, saltCounts_holds⟩
theorem coordinators [serac.Ext] : Coordinators := ⟨founds_holds, coordinates_holds, asking_holds, hosts_holds, verified_holds⟩
theorem batches [serac.Ext] : Batches := ⟨runsTables_holds, drawsTrue_holds, tablesDraw_holds, liftsTrue_holds, noises_holds, noncesStarts_holds, noncesSteps_holds,
  kitsStarts_holds, kitsSteps_holds, attemptsLaysOut_holds, attemptsStarts_holds, attemptsSteps_holds, sees_holds⟩
theorem generates [serac.Ext] : Generates := ⟨keygenLaysOut_holds, keygenStarts_holds, keygenSteps_holds, keygenHosts_holds, trueValues_holds,
  keygenBegins_holds, keygenEnds_holds⟩
theorem sources [serac.Ext] : Sources := sources_holds
theorem joined [serac.Ext] : Joined := Joined.joined_holds
theorem history [serac.Ext] : History := Past.history_holds
theorem rules : Rules := ⟨spentOnce_holds, leaves_holds, tidies_holds, staysTidy_holds, once_holds, staysArmed_holds, servesOnce_holds,
  labels_holds⟩
theorem honest : Honest := ⟨lengths_holds, deposited_holds, agrees_holds, trueSums_holds, unseals_holds, releaseOpens_holds,
  answerOpens_holds, finishes_holds⟩
theorem modelled : Modelled := ⟨Terms.Proof.terms_holds, Model.joined_holds, Model.keeps_holds, Model.drops_holds, Model.joins_holds,
  Model.passes_holds, Model.signs_holds⟩
theorem refines : Claim := ⟨⟨stored, messages, holders, coordinators, batches, generates, sources, joined, history⟩, rules, honest, modelled⟩
end Refine.Serac.Main
