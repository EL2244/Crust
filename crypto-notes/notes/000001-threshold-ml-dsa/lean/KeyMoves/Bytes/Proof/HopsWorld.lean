import KeyMoves.Bytes.Proof.HopsSteps

/-! # The real world asks for no coins of a slot while all strings differ and all encapsulations open -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {Γ : Ground F} {st : State (On T)} {C : Picks (On T)} {k : ℕ → T.V} {α : Type}

theorem sure_same (h : Fine Γ st.place) {x : Act (On T)} (hx : match x with
      | .bear .. | .takeGenesis .. | .dropSetup .. | .grow .. | .see .. | .erase .. | .restart .. | .lose .. | .point .. => True
      | _ => False) : Sure Γ (same (KeyMoves.step F.design C k x st)) fun r => Fine Γ r.2.2.place := by
  refine .map ((Sure.need _).mono fun r e => ?_)
  obtain ⟨o, s⟩ := r
  cases Did.of_val e <;> first | exact hx.elim | exact h | exact h.same rfl | exact h.none rfl
section
attribute [local irreducible] Sure Fine
set_option maxHeartbeats 1000000 in
theorem sure_step (h : Fine Γ st.place) (ok : Opens Γ.keys Γ.coins) (no : ¬ Clash Γ.G) (x ev) :
    Sure Γ (step Γ.P C k x ev st) fun r => Fine Γ r.2.2.place := by
  cases x
  case invite => exact sure_invite h ok ..
  case hear => exact sure_hear h ..
  case openCoins => exact sure_openCoins h no ..
  case bear | takeGenesis | dropSetup | grow | see | erase | restart | lose | point => exact sure_same h trivial
  all_goals
    simp only [step, enter, keepFirst, badPoint, publish, takeTask, disclose, complain, send, roots, accept, Bytes.admit, deal, Bytes.bind, openCoin, combine,
      commit, openShare, echoShare, passOffset, confirm, store, askLine, answer, file, testCell, mend, bare, vouch, holdBare, drawSalt, sendTerm, sendVerdict,
      testVerdict, holdPadded]
    repeat' first
      | with_reducible first
        | apply Sure.bind (sure_run h _) | apply Sure.bind (sure_rowsRun h _) | apply Sure.bind (sure_setupRun h _)
        | apply Sure.bind (Sure.orElse (sure_rowsRun h _) (sure_rowsRun h _)) | apply Sure.seq | apply Sure.ite | intro _
        | apply sure_keepRow h | apply sure_hold h | apply Sure.failure
        | apply calm_pure | apply calm_guard | apply calm_need | apply calm_val | apply calm_str | apply calm_hash | apply calm_prf | apply calm_nonce
        | apply calm_decaps | apply calm_encaps | apply calm_signed | apply calm_value | apply calm_mac | apply calm_cover | apply calm_tagged
        | apply calm_fresh | apply calm_saltOf | apply calm_tags | apply calm_hears | apply calm_pairKey | apply calm_stream | apply calm_nodeKey
        | apply calm_entry | apply calm_suOf | apply calm_kid | apply calm_seat | apply calm_member | apply calm_admitted | apply calm_seedAt
        | apply calm_dealt | apply calm_pads | apply calm_seedHash | apply calm_sealOf | apply calm_passing | apply calm_drawn | apply calm_padding
        | apply calm_barePoint | apply calm_claim | apply calm_map | apply calm_mapM | apply calm_all
      | (with_reducible apply Sure.pure
         first | exact h.run rfl ‹_› | exact h.drop rfl | exact h.same rfl | exact h | exact Fine.same (h.drop (by rfl)) (by rfl))
      | (with_reducible apply sure_keepRow); exact h.drop rfl
      | split
end
theorem obeys_world (ok : Opens Γ.keys Γ.coins) (no : ¬ Clash Γ.G) (m : @Move T) (z : State (On T) × (ℕ → T.V)) (h : Fine Γ z.1.place) :
    Obeys (Safe Γ.G Γ.keys) (Ok Γ.G Γ.keys Γ.coins Γ.links) (world (step Γ.P C) m z) fun r => Fine Γ r.2.1.place := by
  cases m
  case act x ev =>
    simp only [world]; split
    · exact Obeys.bind (sure_step h ok no x ev) fun | none, _ => h | some a, e => e a rfl
    · exact h
  case str o => cases o <;> first | exact h | exact ⟨trivial, fun _ _ => h⟩
  case check => exact Obeys.bind (calm_signed ..) fun _ _ => h
  all_goals exact ⟨trivial, fun _ _ => h⟩
/-- The code asks for no coins of a slot, and signs no dispute on a leaf that opens. -/
def Obeying (code : Public → Prog (Call F) Call.Ans Prop) : Prop := ∀ Γ : Ground F, Opens Γ.keys Γ.coins → ¬ Clash Γ.G →
  Obeys (Safe Γ.G Γ.keys) (Ok Γ.G Γ.keys Γ.coins Γ.links) (code Γ.P) fun _ => True
theorem obeying_world (C : Public → Picks (On T)) (A : @Network T α) (f : Public → α × State (On T) × (ℕ → T.V) → Prop) :
    Obeying (F := F) fun P => f P <$> (A P).serve (world (step P (C P))) ({}, 0) := fun Γ ok no =>
  (Obeys.serve (I := fun z => Fine Γ z.1.place) (obeys_world ok no) (A Γ.P) fun _ _ _ e => by cases e).bind fun _ _ => trivial

end KeyMoves.Bytes
