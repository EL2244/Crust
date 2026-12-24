import Refine.MoulinMajority.Proof.Oracles
import Rust.MoulinMajority.Funs.Suite
/-! # The labels of suite.rs are those of the model -/
namespace Refine.Moulin
open moulin_majority
theorem label_source : Labels suite.SOURCE "source" := by unfold suite.SOURCE; exact names_toStr _ _
theorem label_record : Labels suite.RECORD "record" := by unfold suite.RECORD; exact names_toStr _ _
theorem label_message : Labels suite.MESSAGE "message" := by unfold suite.MESSAGE; exact names_toStr _ _
theorem label_draw : Labels suite.DRAW "draw" := by unfold suite.DRAW; exact names_toStr _ _
theorem label_committee : Labels suite.COMMITTEE "cohort" := by unfold suite.COMMITTEE; exact names_toStr _ _
theorem label_task : Labels suite.TASK "task" := by unfold suite.TASK; exact names_toStr _ _
theorem label_session : Labels suite.SESSION "rid" := by unfold suite.SESSION; exact names_toStr _ _
theorem label_view : Labels suite.VIEW "view" := by unfold suite.VIEW; exact names_toStr _ _
theorem label_sign : Labels suite.SIGN "sign" := by unfold suite.SIGN; exact names_toStr _ _
theorem label_key_hash : Labels suite.KEY_HASH "key" := by unfold suite.KEY_HASH; exact names_toStr _ _
theorem label_image : Labels suite.IMAGE "image" := by unfold suite.IMAGE; exact names_toStr _ _
theorem label_pair : Labels suite.PAIR "pair" := by unfold suite.PAIR; exact names_toStr _ _
theorem label_session_key : Labels suite.SESSION_KEY "run" := by unfold suite.SESSION_KEY; exact names_toStr _ _
theorem label_echo : Labels suite.ECHO "echo" := by unfold suite.ECHO; exact names_toStr _ _
theorem label_pad : Labels suite.PAD "pad" := by unfold suite.PAD; exact names_toStr _ _
theorem label_seed : Labels suite.SEED "seed" := by unfold suite.SEED; exact names_toStr _ _
theorem label_point : Labels suite.POINT "point" := by unfold suite.POINT; exact names_toStr _ _
theorem label_deal : Labels suite.DEAL "deal" := by unfold suite.DEAL; exact names_toStr _ _
theorem label_open_pad : Labels suite.OPEN_PAD "show pad" := by unfold suite.OPEN_PAD; exact names_toStr _ _
theorem label_round_pad : Labels suite.ROUND_PAD "round pad" := by unfold suite.ROUND_PAD; exact names_toStr _ _
theorem label_field_pad : Labels suite.FIELD_PAD "field pad" := by unfold suite.FIELD_PAD; exact names_toStr _ _
theorem label_dither : Labels suite.DITHER "dither" := by unfold suite.DITHER; exact names_toStr _ _
theorem label_audit : Labels suite.AUDIT "audit" := by unfold suite.AUDIT; exact names_toStr _ _
theorem label_tie : Labels suite.TIE "tie" := by unfold suite.TIE; exact names_toStr _ _
end Refine.Moulin
