import Refine.MoulinMajorityFull.Proof.ClaimEvents
import Refine.MoulinMajorityFull.Proof.RelayBase
import Refine.MoulinMajorityFull.Proof.RelayState
/-! # The relay's last steps

A last step turns what the attacker on code names into what the game reads, with no call below. The game names a
stored share by its place in the list of stored shares, and the relay keeps its own list in that order
(Proof.RelaySteps). So a share that the attacker names by its host and committee, by its key or by its report is named
below by its place in that list. An output that names no share of the list names place 0. Proof.ClaimCombined joins
the four steps into one. -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The place of the share that host h holds under the hash a of its committee. -/
def St.placeOf (s : St G) (h : Party G) (a : Dig) : ℕ := (s.stored.findIdx? fun e => e.host = h ∧ e.committee = List.ofFn a).getD 0
/-- The place of the newest share with this public key: the same ρ and the same high part of t. -/
def St.placeKey (s : St G) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : ℕ :=
  (s.stored.findIdx? fun e => e.rho = rho ∧ high e.t = high T).getD 0
/-- The place of the newest share with the committee, the name, ρ and t of this report. The origin is not compared. -/
def St.placeReport (s : St G) (r : Report) : ℕ :=
  (s.stored.findIdx? fun e => e.committee = r.committee ∧ e.called = r.name ∧ e.rho = r.rho ∧ e.t = r.t).getD 0
/-- A filler for an output that holds no signature. -/
def noSig : Sig := ⟨[], fun _ => 0, fun _ => false⟩
/-- A filler for bytes that are no report. -/
def noReport : Report := ⟨[], [], 0, 0, []⟩

/-- A forgery under the share of host h, named by its place. Each other output gives fillers. -/
def finForged (o : Out G) (s : St G) : Dn G (ℕ × Bytes × Sig) := pure (match o with
  | .forged h a m σ => (s.placeOf h a, m, σ)
  | _ => (0, [], noSig))
/-- A forgery, a secret key, or a party's share mod P or mod q, as a win of the game at the place of the named share. -/
def finSecret (o : Out G) (s : St G) : Dn G Win := pure (match o with
  | .forged h a m σ => .forged (s.placeOf h a) m σ
  | .found h a x => .key (s.placeOf h a) x
  | .modP h a x => .shareModP (s.placeOf h a) x
  | .modQ h a y => .shareModQ (s.placeOf h a) y)
/-- A certificate on a report, named below with a stored share of the report's key. -/
def finCertified (o : Bytes × Sig) (s : St G) : Dn G (ℕ × File) := pure (match reportIn o.1 with
  | some rep => (s.placeKey rep.rho rep.t, (rep, o.2))
  | none => (0, (noReport, o.2)))
/-- An old report and a certified new one, named below with a stored share of the old report. -/
def finTrusted (o : Bytes × Bytes × Sig) (s : St G) : Dn G (ℕ × Report × File) :=
  pure (match reportIn o.1, reportIn o.2.1 with
  | some old, some new => (s.placeReport old, old, (new, o.2.2))
  | _, _ => (0, noReport, (noReport, o.2.2)))

end Refine.MoulinMajorityFull
