import Refine.MoulinMajorityFull.Proof.LinkRunning
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Aeneas Aeneas.Std moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {s : Stage} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
  {H : Here G} {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {st : Step}

omit X in
theorem staged_idem (H : Here G) (st : Step) : (H.staged st).staged st = H.staged st := by
  cases st <;> first | rfl | (simp only [Here.staged]; split <;> rfl)
omit X in
theorem tradeFits_staged (h : TradeFits fs (H.staged st) s st) : TradeFits fs H s st := by
  have e := staged_idem H st
  have t3 := h.pieces; have t4 := h.forms; have t7 := h.first; have t8 := h.sorted; have t9 := h.keys; have t10 := h.tagN
  simp only [e] at t3 t4 t7 t8 t9 t10
  exact ⟨h.fromParty, h.newRounders, t3, t4, h.shows, h.runs, t7, t8, t9, t10⟩
omit X in
theorem round_staged {Y : Tables} (h : Round Y fs dt (H.staged st) b echo lists spread st) : Round Y fs dt H b echo lists spread st := by
  have e := staged_idem H st
  have f1 := h.fields; have f2 := h.sent; have f3 := h.sizes; have f4 := h.tags; have f5 := h.rows; have f6 := h.named
  simp only [e] at f1 f2 f3 f4 f5 f6
  exact ⟨f1, h.length, f2, f3, f4, f5, f6⟩
theorem linkRound_staged (h : LinkRound s fs dt (H.staged st) b echo lists spread st) :
    LinkRound s fs dt H b echo lists spread st := by
  obtain ⟨hF, hO, hfit, ht, hnp, hs⟩ := h
  have e := staged_idem H st
  have o1 := hO.reply; have o2 := hO.tagged; have o3 := hO.listed; have o4 := hO.echoes; have o5 := hO.listsPass
  have g2 := hfit.vecs; have g3 := hfit.octets; have g4 := hfit.total
  simp only [e] at o1 o2 o3 o4 g2 g3 g4
  unfold ListsPass sentRun at o5
  simp only [e] at o5
  refine ⟨round_staged hF, ⟨o1, o2, o3, o4, ?_, ?_⟩, ⟨hfit.small, g2, g3, g4⟩, ht, hnp, hs⟩
  · unfold ListsPass sentRun; exact o5
  · have o6 := hO.shows
    cases st <;> exact o6
theorem linkRoundK_staged (h : LinkRoundK s fs dt (H.staged st) b echo lists spread st) :
    LinkRoundK s fs dt H b echo lists spread st := ⟨linkRound_staged h.1, tradeFits_staged h.2⟩
end Refine.MoulinMajorityFull
