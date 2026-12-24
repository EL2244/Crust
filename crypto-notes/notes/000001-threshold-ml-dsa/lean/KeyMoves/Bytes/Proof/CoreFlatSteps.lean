import KeyMoves.Bytes.Proof.CoreFlatStill

/-! # The steps on bytes draw nothing -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (P : Public) (C : Picks (On T)) (k : ℕ → T.V)

set_option maxHeartbeats 1000000 in
theorem still_steps (x ev) : (∀ st, Still (step (F := F) P C k x ev st)) ∧ ∀ z, (∀ st, Still (step (F := F) P C 0 x ev st)) →
    Still (idealStep (F := F) P C k x ev z) := by
  refine ⟨fun st => ?_, fun z h => ?_⟩ <;> cases x
  all_goals
    simp only [idealStep, step, enter, keepFirst, badPoint, publish, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept, Bytes.admit,
      deal, Bytes.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store, askLine, answer, file, testCell, mend, bare, vouch,
      holdBare, drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded]
    repeat' first
      | with_reducible first
        | apply Still.bind | apply Still.ite | apply Still.orElse | intro _
        | apply still_pure | apply still_failure | apply still_guard | apply still_need | apply still_ask | apply still_str | apply still_hash
        | apply still_prf | apply still_nonce | apply still_halves | apply still_sentLeaf | apply still_decaps | apply still_encaps
        | apply still_coins | apply still_signed | apply still_sign | apply still_value | apply still_mac | apply still_cover | apply still_tagged
        | apply still_fresh | apply still_saltOf | apply still_tags | apply still_hears | apply still_pairKey | apply still_stream
        | apply still_nodeKey | apply still_entry | apply still_suOf | apply still_kid | apply still_seat | apply still_member | apply still_admitted
        | apply still_seedAt | apply still_dealt | apply still_pads | apply still_seedHash | apply still_sealOf | apply still_passing
        | apply still_drawn | apply still_padding | apply still_barePoint | apply still_run | apply still_rowsRun | apply still_setupRun
        | apply still_keepRow | apply still_hold | apply still_same | apply still_ownValue | apply still_namedPoints | apply still_map
        | apply still_mapM | apply still_all
      | split
theorem still_midB (i x ev z) : Still (midB (F := F) C i P k x ev z) :=
  .ite _ ((still_steps P C k x ev).2 z (still_steps P C 0 x ev).1) (still_map ((still_steps P C k x ev).1 _))

end KeyMoves.Bytes
