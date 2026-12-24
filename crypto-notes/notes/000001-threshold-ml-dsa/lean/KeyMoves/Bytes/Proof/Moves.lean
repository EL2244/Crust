import KeyMoves.Bytes.Proof.ActsBasic
import KeyMoves.Bytes.Proof.ActsKeys
import KeyMoves.Bytes.Proof.ActsSetup
import KeyMoves.Bytes.Proof.ActsRows
import KeyMoves.Bytes.Proof.ActsRepair
import KeyMoves.Bytes.Proof.ActsLoads
import KeyMoves.Bytes.Proof.Calls
import KeyMoves.Bytes.Proof.PlanJoin

/-! # Each move keeps the relation between bytes and symbols -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {C : Picks (On T)}

theorem Case.moveOk (X : Case F) (i : Bool) (hC : i = true → PicksOk F X.G.P C) (m : @Move T) : X.MoveOk C i m := by
  rcases m with ⟨x, ev⟩ | o | ⟨s, d⟩ | d | ⟨K, j, w, σ⟩
  · cases x
    case look | unwrap | openSeal | weights => exact move_barred X C i rfl ev
    case point => exact Case.moveOk_act rfl (step_point X C i _ _) (fun h _ => read_point X C (hC h) _ _) ev
    case piece => exact Case.moveOk_act rfl (step_piece X C i _ _ _) (fun h _ => read_piece X C (hC h) _ _ _) ev
    case stream => exact Case.moveOk_act rfl (step_stream X C i _ _ _ _) (fun h _ => read_stream X C (hC h) _ _ _ _) ev
    case link => exact Case.moveOk_act rfl (step_link X C i _ _ _ _) (fun h _ => read_link X C (hC h) _ _ _ _) ev
    case enter => exact Case.moveOk_act rfl (step_enter X C i _ _ _) (fun _ => nofun) ev
    case bear => exact Case.moveOk_act rfl (step_bear X C i _ _ _) (fun _ => nofun) ev
    case keepFirst => exact Case.moveOk_act rfl (step_keepFirst X C i _ _) (fun _ => nofun) ev
    case badPoint => exact Case.moveOk_act rfl (step_badPoint X C i _ _ _) (fun _ => nofun) ev
    case publish => exact Case.moveOk_act rfl (step_publish X C i _ _) (fun _ => nofun) ev
    case takeGenesis => exact Case.moveOk_act rfl (step_takeGenesis X C i _) (fun _ => nofun) ev
    case invite => exact Case.moveOk_act rfl (step_invite X C i _ _ _) (fun _ => nofun) ev
    case hear => exact Case.moveOk_act rfl (step_hear X C i _ _ _ _) (fun _ => nofun) ev
    case openCoins => exact Case.moveOk_act rfl (step_openCoins X C i _ _ _) (fun _ => nofun) ev
    case takeTask => exact Case.moveOk_act rfl (step_takeTask X C i _ _ _) (fun _ => nofun) ev
    case disclose => exact Case.moveOk_act rfl (step_disclose X C i _ _) (fun _ => nofun) ev
    case complain => exact Case.moveOk_act rfl (step_complain X C i _ _ _) (fun _ => nofun) ev
    case send => exact Case.moveOk_act rfl (step_send X C i _ _) (fun _ => nofun) ev
    case roots => exact Case.moveOk_act rfl (step_roots X C i _ _ _) (fun _ => nofun) ev
    case accept => exact Case.moveOk_act rfl (step_accept X C i _ _ _) (fun _ => nofun) ev
    case admit => exact Case.moveOk_act rfl (step_admit X C i _ _ _ _ _) (fun _ => nofun) ev
    case dropSetup => exact Case.moveOk_act rfl (step_dropSetup X C i _ _) (fun _ => nofun) ev
    case deal => exact Case.moveOk_act rfl (step_deal X C i _ _) (fun _ => nofun) ev
    case bind => exact Case.moveOk_act rfl (step_bind X C i _ _ _ _) (fun _ => nofun) ev
    case openCoin => exact Case.moveOk_act rfl (step_openCoin X C i _ _ _) (fun _ => nofun) ev
    case combine => exact Case.moveOk_act rfl (step_combine X C i _ _ _) (fun _ => nofun) ev
    case commit => exact Case.moveOk_act rfl (step_commit X C i _ _ _ _) (fun _ => nofun) ev
    case openShare => exact Case.moveOk_act rfl (step_openShare X C i _ _) (fun _ => nofun) ev
    case echoShare => exact Case.moveOk_act rfl (step_echoShare X C i _ _ _) (fun _ => nofun) ev
    case passOffset => exact Case.moveOk_act rfl (step_passOffset X C i _ _ _) (fun _ => nofun) ev
    case confirm => exact Case.moveOk_act rfl (step_confirm X C i _ _) (fun _ => nofun) ev
    case store => exact Case.moveOk_act rfl (step_store X C i _ _ _ _) (fun _ => nofun) ev
    case ask => exact Case.moveOk_act rfl (step_ask X C i _ _ _ _) (fun _ => nofun) ev
    case answer => exact Case.moveOk_act rfl (step_answer X C i _ _) (fun _ => nofun) ev
    case file => exact Case.moveOk_act rfl (step_file X C i _ _ _) (fun _ => nofun) ev
    case testCell => exact Case.moveOk_act rfl (step_testCell X C i _ _ _ _) (fun _ => nofun) ev
    case mend => exact Case.moveOk_act rfl (step_mend X C i _ _ _ _) (fun _ => nofun) ev
    case bare => exact Case.moveOk_act rfl (step_bare X C i _ _ _) (fun _ => nofun) ev
    case vouch => exact Case.moveOk_act rfl (step_vouch X C i _ _ _ _) (fun _ => nofun) ev
    case holdBare => exact Case.moveOk_act rfl (step_holdBare X C i _ _ _ _ _ _) (fun _ => nofun) ev
    case drawSalt => exact Case.moveOk_act rfl (step_drawSalt X C i _ _ _) (fun _ => nofun) ev
    case sendTerm => exact Case.moveOk_act rfl (step_sendTerm X C i _ _) (fun _ => nofun) ev
    case sendVerdict => exact Case.moveOk_act rfl (step_sendVerdict X C i _ _ _) (fun _ => nofun) ev
    case testVerdict => exact Case.moveOk_act rfl (step_testVerdict X C i _ _ _) (fun _ => nofun) ev
    case holdPadded => exact Case.moveOk_act rfl (step_holdPadded X C i _ _ _ _) (fun _ => nofun) ev
    case grow => exact Case.moveOk_act rfl (step_grow X C i _ _) (fun _ => nofun) ev
    case see => exact Case.moveOk_act rfl (step_see X C i _ _) (fun _ => nofun) ev
    case erase => exact Case.moveOk_act rfl (step_erase X C i _ _ _ _) (fun _ => nofun) ev
    case restart => exact Case.moveOk_act rfl (step_restart X C i _) (fun _ => nofun) ev
    case lose => exact Case.moveOk_act rfl (step_lose X C i _ _) (fun _ => nofun) ev
    case sign => exact Case.moveOk_act rfl (step_sign X C i _ _ _) (fun _ => nofun) ev
    case showSeed => exact Case.moveOk_act rfl (step_showSeed X C i _ _ _) (fun _ => nofun) ev
  exacts [move_str X C i o, move_val X C i s d, move_weights X C i d, move_check X C i K j w σ]

end KeyMoves.Bytes
