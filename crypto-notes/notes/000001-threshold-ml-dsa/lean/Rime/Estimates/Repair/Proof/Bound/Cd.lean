import Rime.Estimates.Repair.Proof.Bound.CdBase
import Rime.Estimates.Repair.Proof.Bound.Join
import Rime.Estimates.Repair.Proof.Bound.Small
import Rime.Estimates.Repair.Proof.Bound.SmallIdle
import Rime.Estimates.Repair.Proof.LongDigest.Top
import Rime.Estimates.Repair.Proof.MoveKemShapeRun
import Rime.Estimates.Repair.Proof.OverCode
import Rime.Estimates.Repair.Proof.OverTop
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Rime.Estimates.Repair.Keygen
theorem digested_key (h : Outlasts) (sh : Still.Keygen.Shell @Still.Keygen.Shell.toEuf) : Keygen.Bound digested.S :=
  Keygen.joins digested.S tools (Moves.seeds tools) (Moves.clashes tools) (Moves.kems tools h) (Moves.wraps tools)
    (Moves.zeros tools) (Moves.macs tools) (Moves.lids tools) Moves.counts
    (Still.Keygen.joins digested.S.low tools sh (Still.Keygen.draws tools) (Still.Keygen.roles tools) (Still.Keygen.kems tools)
      (Still.Keygen.names tools) (Still.Keygen.pads tools) (Still.Keygen.lates tools places) (Still.Keygen.randoms tools)
      (Still.Keygen.Cd.closes_of tools (Still.Keygen.opens tools) (Still.Keygen.ends tools)) Still.Keygen.idles Still.Keygen.counts)
theorem digest_claims_of (h : Outlasts) (sh : Still.Keygen.Shell @Still.Keygen.Shell.toEuf) : Digested :=
  have t := through (digested_holds (digested_key h sh) (Keygen.grows _) (Keygen.Cd.profiled tools)
    Keygen.Cd.flat Keygen.Cd.sorts) Keygen.claims (Moves.lastShape tools)
  ⟨t, sized (fun _ _ => (by norm_num : 2 ≤ 8)) cheap_digested t.2.2.1, idle quiet_digested, Still.Keygen.Cd.xorsMet,
    Still.Keygen.Cd.xorsFail⟩
theorem digest_claims : Digested := digest_claims_of outlasts (Still.Keygen.shell tools)
end Rime.Estimates.Repair.Bound
