import Refine.MoulinMajorityFull.Proof.LinkSendSpec
import Rust.MoulinMajorityFull.Funs.Prep
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def LinkRelAt (s : Stage) (bare : Bool) (x : link.Link) (H : Here G) : Prop :=
  LinkIs x H s ∧ H.l.n ≠ 0 ∧ H.bare = bare ∧ ShortLine x.line
def LinkRel (s : Stage) (x : link.Link) (H : Here G) : Prop := LinkRelAt s false x H
def LinkRound (s : Stage) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G) (b : Message G)
    (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop :=
  Round X.toTables fs dt H b echo lists spread step ∧ RoundOk H s b echo lists spread step ∧
    FormFits fs H step ∧ H.l.task.Ok ∧ NewPoints H.l.task ∧ Small H.l.task

def LinkRoundK (s : Stage) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G) (b : Message G)
    (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop :=
  LinkRound s fs dt H b echo lists spread step ∧ TradeFits fs H s step

theorem Link.runningCoreKAt (ok : G.Ok) (s : Stage) (bare : Bool) :
    RunningCore X.toTables link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole (G := G) X.K) (LinkRelAt s bare) (fun H => H.l.sid)
      (fun H => H.l.task) true (LinkRoundK s) SendOut := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x H fs dt b echo lists spread step ⟨hx, hn, hb, hsl⟩ ⟨⟨hF, hok, hfit, ht, hnp, hs⟩, htf⟩
    refine meets_weaken (send_kept_spec ok hx hn ht hnp hs hF hok hfit htf hsl) (fun _ _ h => h) ?_
    rintro t x' ⟨v, H'⟩ ⟨hx', hsl', ld, y, rfl, hv, hout, hfr, -, -⟩
    exact ⟨⟨hx', by rw [hfr.next]; omega, hfr.bare.trans hb, hsl'⟩, ld, y, rfl, hv, hout⟩
  ·
    intro x H c o ⟨hx, hn, hb, hsl⟩ hc
    obtain ⟨r, hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec x c hc o)
    refine ⟨r.2, ?_, ?_, ?_⟩
    · show link.Link.note x c o = _
      rw [hr, ← h1]
    · rw [h2]
      exact ⟨⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round, hx.runs, hx.erased, hx.early, hx.seeds, hx.mode,
        hx.showing⟩, hn, hb, hsl⟩
    · rw [h2]
  ·
    rintro x H ⟨hx, hn, -, -⟩
    exact ⟨x.rid, rfl, hx.sid hn⟩
  ·
    rintro x H ⟨hx, -, -, -⟩
    exact ⟨x.quorum, rfl, hx.group⟩
  ·
    intro x H _
    exact ⟨some x, rfl, rfl⟩

end Refine.MoulinMajorityFull
