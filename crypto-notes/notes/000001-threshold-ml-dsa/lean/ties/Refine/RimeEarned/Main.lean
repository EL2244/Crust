import Refine.RimeEarned.Statement
import Refine.RimeEarned.Proof.All
import Refine.RimeEarned.Proof.Once
import Refine.RimeEarned.Proof.Host
import Refine.RimeEarned.Proof.HostBound
import Refine.RimeEarned.Proof.HostDuties
import Refine.RimeEarned.Proof.HostHistory
import Refine.RimeEarned.Proof.Guards
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Paired
import Refine.RimeEarned.Proof.ShownAtOpen
import Refine.RimeEarned.Proof.Process.Check
import Refine.RimeEarned.Proof.Bodies
import Refine.RimeEarned.Proof.Sums
import Refine.RimeEarned.Proof.FixedSet.Records
import Refine.RimeEarned.Proof.FixedSet.Runs
import Refine.RimeEarned.Proof.Pieces.Records
import Refine.RimeEarned.Proof.Pieces.Runs
import Refine.RimeEarned.Proof.Groups.Records
import Refine.RimeEarned.Proof.Groups.Deals
import Refine.RimeEarned.Proof.Groups.Runs
import Refine.RimeEarned.Proof.Groups.Relays
import Refine.RimeEarned.Witness.Session
import Refine.RimeEarned.Witness.Prime.Run
import Refine.RimeEarned.Witness.Keys
import Refine.RimeEarned.Witness.Host
/-! # The crate rime-earned computes its specification -/
namespace Refine.RimeEarned.Main
/-- Rows, heads, files, the process, the six steps of a party and Expire compute the specification's steps. -/
theorem signs [rime_earned.Ext] : Signs := signs_all
/-- The coordinator computes the stated steps on all replies. -/
theorem coordinates [rime_earned.Ext] : Coordinates := coordinates_all
/-- The calls keep the machine of credits, and a reply to Respond erases the attempts that it answers. -/
theorem earns [rime_earned.Ext] : Earns ∧ Once := ⟨earns_all, once_all⟩
/-- The sample host computes the stated calls, its rations bound the opened attempts, and it meets the duties that HostDuties lists. -/
theorem hosts [rime_earned.Ext] : Hosts ∧ Rationed ∧ RationedCalls ∧ Duties := ⟨hosts_all, rationed_all, rationed_calls, duties_all⟩
/-- Keys of a fixed set: descriptions, Check, Recover and key generation. -/
theorem fixed : FixedSet.Recovers ∧ FixedSet.Generates := ⟨FixedSet.recovers_all, FixedSet.generates_all⟩
/-- Keys on replicated pieces: descriptions, CheckRecord, Load and key generation. -/
theorem pieces : Pieces.Loads ∧ Pieces.Generates := ⟨Pieces.loads_all, Pieces.generates_all⟩
/-- Keys on small groups: descriptions, records, both loads, the deal, the five rounds and their relay. -/
theorem groups : Groups.Loads ∧ Groups.Deals ∧ Groups.Runs ∧ Groups.Relays :=
  ⟨Groups.loads_all, Groups.deals_all, Groups.runs_all, Groups.relays_all⟩
/-- The bodies of the hashes and of the calls of ML-DSA-87 are the standards' functions, at which assembled signatures verify. -/
theorem hashes : Bodies ∧ Verified ∧ Assembles ∧ Stocks := ⟨bodies_all, verified_all, assembles_all, stocks_all⟩
/-- The steps after Open test the set of their state, and at rows with masks the call that writes responses tests the set that it is handed against the second copy. -/
theorem seats : Seated ∧ Masked := ⟨seated_all, masked_all⟩
/-- The six steps test pair keys, number, gid and row, and on a fixed set the own key in place of pair keys. -/
theorem paired : Paired := paired_all
/-- A kept rest is tested against its check value before it is handed out. -/
theorem kept : RestsKept := rests_kept
/-- Responses add up. -/
theorem adds : Adds := adds_all
/-- Open tests a sum over some public values of the group. -/
theorem shown : Shown := shown_all
/-- A key of a fixed set keeps two digests, and a new rest tests them. -/
theorem fixedHeld : FixedHeld := FixedSet.fixed_held
/-- The tests on values in memory are there, two forms of a rest agree, and shares add up. -/
theorem guards : Guards := guards_all
/-- At toy functions a session runs through a wait to the responses, and a store on small groups passes step 1 of Keys. -/
theorem sessionRuns : SessionRuns 10 .fixed ∧ SessionRuns 5 .pieces ∧ SessionRuns 13 .groups ∧ StoreMet :=
  ⟨RimeEarned.sessionRuns.1, RimeEarned.sessionRuns.2, Prime.runs, storeMet⟩
/-- At toy functions keys are made and loaded at rows 1 and 5, and the first steps pass at row 13. -/
theorem keysRun : FixedSet.KeysRun ∧ Pieces.KeysRun ∧ Groups.KeysBegin := ⟨FixedSet.keysRun, Pieces.keysRun, Groups.keysBegin⟩
/-- At toy functions a host earns credit and gives a response. -/
theorem hostRuns : HostRuns := RimeEarned.hostRuns
end Refine.RimeEarned.Main
