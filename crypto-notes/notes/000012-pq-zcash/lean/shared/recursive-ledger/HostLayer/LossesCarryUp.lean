import HostLayer.NonUnitDiskGames
/-! Losses carry up: a win on the diskless core, on an admitted play, is a win on the cached core by the same moves. -/
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.ChainCircuits
variable {W : Type} {c : Core W} {Y : Cached c}
def upM : Move c → Move Y.core
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem re_up (m : Move c) : reM (upM (Y := Y) m) = m := by cases m <;> rfl
theorem theft_up (m : Move c) : theft (upM (Y := Y) m) = theft m := by cases m <;> first | rfl | (rename_i x; cases x <;> rfl)
variable [DecidableEq W] {priv I} {E : Env W}
theorem win_up (L : Y.Law priv I) {ms v mde g} (hg : g ∉ [Game.stateless, .reprove, .bump, .refork]) (a : adm priv ms)
    (r : run E (World.start c) ms = some v) (z : win mde E v g = true) : ∃ w, run E (World.start Y.core) (ms.map upM) = some w ∧ win mde E w g = true := by
  have := run_sim (E := E) L Ok.start (ms.map upM) (fun p => forall_mem_map.2 fun m q => (theft_up m).trans (a p m q)) []
  rw [map_map, show reM ∘ upM (Y := Y) = id from funext re_up, map_id, put_start, r] at this
  generalize run E (World.start Y.core) _ = x at this
  cases this with | some q =>
  obtain ⟨k, Z, rfl⟩ := q
  refine ⟨_, rfl, ?_⟩
  simp only [win, fair_put, fair0_put, Bool.and_eq_true, any_eq_true] at z ⊢
  obtain ⟨y, ⟨n, t⟩, m, z⟩ := z
  obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 ((put_node t).symm.trans (mem_zipIdx_iff_getElem?.1 m))
  exact ⟨y, (n, t), mem_zipIdx_iff_getElem?.2 e, (winAt_put L (sim L) k e g hg).symm.trans z⟩
theorem on_up {D : Design} (X : Fam D) {priv} (L : X.Law priv) {mde g} (hg : g ∉ [Game.stateless, .reprove, .bump, .refork])
    (h : LedgerRules.Solo X.design mde g) : MeetsOn priv D mde g := fun lt a r ms v t ad e => Bool.eq_false_iff.2 fun z =>
  let ⟨_, L⟩ := L Term (symOps lt); let ⟨w, e, z⟩ := win_up L hg ad e z; Bool.eq_false_iff.1 (h lt a r _ w t e) z
theorem met_of {D : Design} {mde g} (p : Params (D Term symOps) = true) (m : Meets D mde g) (d : HasDisk D) (l : g = .sync → Meets D mde .syncList) : Met D mde g :=
  ⟨p, m, by cases g <;> first | exact trivial | exact d | exact l rfl⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.on_up
