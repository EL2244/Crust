import Refine.MoulinMajorityFull.Proof.AuditLink
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.LinkSendDefs
import Refine.MoulinMajorityFull.Proof.LinkShow
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.PackedRunFlow
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def partyViews (G : Setup) : Views G (Here G) where
  sid H := H.l.sid
  nu H := H.l.ditherSalt
  r3 H := H.reply 3
  word H := (H.reply 7).word
  seeds H := (H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []
  dr _ := []
  told _ := []
  dy _ := 0
  read _ := 0

namespace Party
structure Start (x : link.Link) (H : Here G) : Prop where
  (link : LinkIs x H .shows) (short : ShortLine x.line)
  (n : H.l.n = 1) (past : H.past.length = 1) (start : H.l.start = 0) (attempts : H.l.attempts = 0)
  (fits : LinkFits H.l.task) (packed : Packed.Ok H.l.task) (party : H.l.party ∈ H.l.task.parties) (arcs : ArcsGood H)
  (named : ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party))
  (runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
  (showLen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (seeded : H.l.party ∈ H.l.task.rounders → Audit.Seeded H)
  (keys : H.bare = false → ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
  (deals : ∀ d ∈ x.deals, Packed.DealsIs d.val H.l.task)
  (wide : System.Platform.numBits = 64)
structure Frame (H H' : Here G) : Prop where
  (t : H'.l.task = H.l.task) (party : H'.l.party = H.l.party) (attempts : H'.l.attempts = H.l.attempts) (start : H'.l.start = H.l.start)
  (sid : H'.l.sid = H.l.sid) (at' : H'.l.runBelow = H.l.runBelow) (parts : H'.l.parts = H.l.parts) (bare : H'.bare = H.bare)
  (keys : H'.keys = H.keys) (runs : H'.runs = H.runs) (seeds : H'.seeds = H.seeds) (named : H'.streams = H.streams)
  (sent : H'.sent = H.sent) (report : H'.report = H.report)
structure At (x₀ : link.Link) (H₀ : Here G) (n : ℕ) (x : link.Link) (H : Here G) : Prop where
  (link : LinkIs x H .shows) (short : ShortLine x.line) (frame : Frame H₀ H) (count : H.l.n + 1 = n ∧ 2 ≤ n)
  (past : H.past.length = H.l.n)
  (code : x.passed = x₀.passed ∧ x.keys = x₀.keys ∧ x.deals = x₀.deals ∧ (show Line from x.line).out = (show Line from x₀.line).out)
  (dither : 3 ≤ n → H.l.party ∈ H.l.task.rounders → ∀ c < H.l.task.candidates,
    H.dither c = Audit.dithersOf X.toTables H.l.task.roundingRow H.l.sid H.l.ditherSalt (H.seeds.getD c []) (H.l.task.number H.l.party) c)
  (audited : 4 ≤ n → H.l.audited = (H.reply 3).audited ∧ H.l.audited.card = H.l.task.audits ∧ ∀ c ∈ H.l.audited, c < H.l.task.candidates)
theorem Start.at {x : link.Link} {H : Here G} (h : Start x H) : At x H 2 x H :=
  ⟨h.link, h.short, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨by rw [h.n], le_rfl⟩, h.past.trans h.n.symm,
    ⟨rfl, rfl, rfl, rfl⟩, (absurd · (by omega)), (absurd · (by omega))⟩
end Party

def partySetting (x₀ : link.Link) (H₀ : Here G) (cls : params.Params) : Setting G link.Link (Here G) where
  I := link.Link.Insts.Moulin_majority_fullBatchPreparing
  line x := x.line
  p := partyRole X.K
  At := Party.At x₀ H₀
  Mid _ := Party.At x₀ H₀ 5
  t := H₀.l.task
  i := H₀.l.party
  cls := cls
  coord := none
  key := none
  party := true
  A := 0
  R := partyViews G
end Refine.MoulinMajorityFull.PackedRun
