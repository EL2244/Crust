import Refine.MoulinMajorityFull.Proof.CoordinatorLateOnline
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator.Committed

theorem loaded_of (step : Step) (forms : Forms) (closes : Closes) : Loaded := by
  intro G k X key U D i word told s b κ v c past fuel n log l hU eU hi h17 h0 ht due kp few st wh lg len two W cb R x
  have S : Indexed k D.l.task i := eU ▸ hU.after
  have Fr : Committed.Frame k U U D.l.task i past := ⟨hU, eU, fun n u => (stage_late (by omega)).trans eU.symm⟩
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  have A : At D.l.task i 17 D := ⟨rfl, hi, ⟨_, .inl ⟨ht, h17.symm, le_rfl, rfl⟩⟩, h17.ge, fun z => (z due).elim, fun _ => h0,
    S.plain,    ht.le.trans (by omega), by omega, by omega⟩
  obtain rfl := cb.unique A.boarding
  have ex : Exits X k.K (fun _ h => some h) U U D.l.task i False (fun o p => o = some p ∧ ∀ τ, p.image τ ≠ none → τ < 32) readied
      (fun y => (·, y.2.2) <$> beyond ofModel U i (model k.K key) y.1 y.2.1 n)
      (fun | .inr (some p, l', c) => ByteBlame.signingSessions l' U.partyList c n p false | y => pure (y.getLeft?, false))
      (fun _ y z => Alike U y.1.1 z.1 ∧ y.1.2 = z.2 ∧ past <+: y.2) log past := by
    refine ⟨fun log y z c past' _ h2 h3 => trk_pure ⟨.some h3, rfl, h2⟩, ?_, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩
    rintro log' _ p e D' s' F v c past' m - h2 ⟨rfl, few⟩ A' due' calm w R'
    have op : s'.opened ≠ 0 := by rw [w.opened]; omega
    refine landed_sends calm w (indexed_inj S) S.batch.1.2.1 (Fr.stage _ (h2.length_le.trans (Nat.le_succ _))) (runOn_ready calm.live (A'.t.trans calm.t.symm) R') (advance_done op rfl rfl rfl) ?_
    dsimp only
    rw [pure_bind]
    simp only [beyond, map_eq_pure_bind, LawfulMonad.bind_assoc]
    have eU' : D'.l.task = U.afterCommit := A'.t.trans eU
    have ready : Ready { s' with tape := s'.tape ++ (some (F.b.cargo s'.t F.m)).toList, live := false, ready := some (D', p), done := none } U D'.l p :=
      ⟨calm.t.trans A'.t.symm, ⟨D', rfl, rfl, due'⟩, op, calm.round, calm.inquiry, calm.found, calm.noted, calm.failed, few, A'.n, calm.whole⟩
    have pre := h2.trans (List.prefix_append past' [v.common])
    refine (closes G k X key _ (some p) _ U D'.l D'.l p i v c _ hU eU' ready rfl).bind ?_
    rintro log'' ⟨_ | y, r⟩ z - ⟨h3, h4⟩
    · obtain ⟨rfl, rfl⟩ := h4 rfl
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      exact trk_tail (phases_of step forms closes G k X key U D'.l i c n _ p false _ hU eU' A'.party ready) fun _ _ _ h => ⟨h.1, h.2, pre⟩
    · obtain ⟨u, rfl, h5⟩ := alike_left h3
      exact trk_pure ⟨.some h5, rfl, pre⟩
  have P := pair_load S.batch.1.2.1 (indexed_mem S) key word few
  rw [loading_eq, spread_bind] at P R ⊢
  rw [lateP_send] at R
  have R' := R.send (step := .other) A.boarding
  cases P with
  | send he echo spread lists gv next =>
    rw [← due]
    exact round_mid (l := D.l) step forms Fr ex he echo spread lists (fun r l u => lands step forms Fr ex (next r l u)) A rfl
      List.suffix_rfl List.prefix_rfl (by omega) ⟨by omega, by omega⟩ st wh lg (by
        rw [len, stagedBy, h17, h0, kp, Road.lockAt]; by_cases z : U.slots = 0 <;> simp [z, show D.l.attempts = 0 from ht]) { W with rest := R' }
end Refine.MoulinMajorityFull.Coordinator
