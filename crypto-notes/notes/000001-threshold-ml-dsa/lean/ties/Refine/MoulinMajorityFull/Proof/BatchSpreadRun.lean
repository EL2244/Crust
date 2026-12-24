import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkRunning
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.OpenHalf
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
open MoulinMajority
open moulin_majority_full.link.received moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {m : ℕ} [Fact m.Prime]

omit X [Fact m.Prime] in
theorem fields_congr {l l' : Link G} (ht : l.task = l'.task) (hn : l.n = l'.n) (htr : l.attempts = l'.attempts)
    (hs : l.start = l'.start) (hl : l.live = l'.live) (hk : l.taken = l'.taken) : l.fields = l'.fields := by
  simp only [Link.fields, ht, hn, htr, hs, hl, hk]

def Coded (r : wire.Route) (fs : alloc.vec.Vec wire.Field) : Prop := ∃ f : wire.Field, fs.val = [f] ∧ f.kind.val = routeKind r

def SRel (s : Stage) (H₀ : Here G) (x : link.Link) (H : Here G) : Prop :=
  LinkRel s x H ∧ Kept H₀ H ∧ H₀.l.n ≤ H.l.n ∧ H.l.live = H₀.l.live

variable (s : Stage) (H₀ : Here G) (keep : OutputShares) (xv : OutputShares → Vals) (q' : Bool) (count : ℕ) (sp li : wire.Name)

def nOf (q' : Bool) (count : ℕ) : ℕ × ℕ := if q' then (0, count) else (count, 0)

def SRound (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G) (b : Message G)
    (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop :=
  LinkRoundK s fs dt H b echo lists spread step ∧ (∀ c, step ≠ .testValue c) ∧
  (Coded (.Spread sp) fs → H.l.n = H₀.l.n ∧ spread = true ∧ b = spreadBody H₀.l.task (nOf q' count) xv keep ∧
    H.l.taken = H₀.l.taken) ∧
  (Coded (.Echo li) fs → H.l.n = H₀.l.n + 1 ∧ spread = false)

variable {OpI : open.Opens F} (L : Laws OpI.fieldScalarInst m) (h : Half m) (points : secret.Secret (alloc.vec.Vec F))

def SpreadRowsAt (ld : Received) (y : Landing G) : Prop :=
  (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, groupsN count H₀.l.task.f ≤ k → y.lst j k = 0) ∧
  ∀ x' σ', SRel s H₀ x' σ' → link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows OpI.fieldScalarInst x' ld 0#usize
    (alloc.vec.Vec.deref points) ⦃ rows => Goods L rows.val ∧ rows.val.map L.val =
      (List.range H₀.l.task.partyList.length).flatMap fun k => rowAt h H₀.l.task y k (groupsN count H₀.l.task.f) ⦄

def ListRowsAt (cr : quorum.Quorum) (ld : Received) (y : Landing G) : Prop :=
  (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, groupsN count H₀.l.task.f ≤ k → y.lst j k = 0) ∧
  ∀ q : Usize, q.val < H₀.l.task.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val →
    out.val.length + groupsN count H₀.l.task.f ≤ Usize.max →
    open.append_entry OpI.fieldScalarInst out ld cr 0#usize 0#usize q ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
      l.map L.val = rowAt h H₀.l.task y q.val (groupsN count H₀.l.task.f) ⦄

def SOut (cr : quorum.Quorum) (fs : alloc.vec.Vec wire.Field) (ld : Received) (H : Here G) (y : Landing G) : Prop :=
  SendOut fs ld H y ∧ (Coded (.Spread sp) fs → SpreadRowsAt s H₀ count L h points ld y) ∧
    (Coded (.Echo li) fs → ListRowsAt H₀ count L h cr ld y)

omit X [Fact m.Prime] in
theorem coded_spread {count : Usize} {points : secret.Secret (alloc.vec.Vec F)} {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (hf : Formed OpI (.Spread sp) count points fs dt) : Coded (.Spread sp) fs := by
  obtain ⟨v, f, e, -, hfo, -, hfs, -⟩ := hf
  obtain ⟨u, hu, h1, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread sp) (alloc.vec.Vec.from [v] (by scalar_tac)))
  have : u = f := by rw [← Option.some_inj]; simpa [hu] using hfo
  exact ⟨f, hfs, this ▸ h1⟩

omit X [Fact m.Prime] in
theorem coded_symbols {cr : quorum.Quorum} {count : Usize} {sy : open.Symbols F} {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (hf : FormedSymbols OpI li cr count sy fs dt) : Coded (.Echo li) fs := by
  obtain ⟨v, f, e, -, hfo, -, hfs, -⟩ := hf
  obtain ⟨u, hu, h1, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Echo li) (alloc.vec.Vec.from [v] (by scalar_tac)))
  have : u = f := by rw [← Option.some_inj]; simpa [hu] using hfo
  exact ⟨f, hfs, this ▸ h1⟩

omit X [Fact m.Prime] in
theorem coded_apart {fs : alloc.vec.Vec wire.Field} (a : Coded (.Spread sp) fs) (b : Coded (.Echo li) fs) : False := by
  obtain ⟨f, hf, hk⟩ := a
  obtain ⟨g, hg, hk'⟩ := b
  rw [hf] at hg
  cases hg
  rw [hk] at hk'
  simp [routeKind] at hk'

omit X [Fact m.Prime] in
theorem quiet (K : Kem) (y : Landing G) (H : Here G) (h2 : 2 ≤ y.n) (hw : ¬ (y.n = 22 ∧ H.l.task matches .keygen _)) :
    (partyRole K).Quiet (SRel s H₀) y H := by
  refine ⟨_, party_quiet K y H h2 hw, fun x ⟨⟨hL, hn, hb, hs⟩, hk, hle, hlive⟩ => ⟨⟨?_, hn, hb, hs⟩, ?_, hle, hlive⟩⟩
  · exact ⟨hL.group, hL.place, hL.keys, hL.sid, hL.digest, hL.round, hL.runs, hL.erased, hL.early, hL.seeds, hL.mode,
      hL.showing⟩
  · exact ⟨hk.t, hk.party, hk.attempts, hk.start, hk.sid, hk.bare, hk.keys, hk.runs, hk.seeds, hk.at'⟩

end Spread
end Refine.MoulinMajorityFull
