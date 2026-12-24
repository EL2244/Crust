import Refine.GlazeLasting.Statement.Group
import Rust.GlazeJoinedTossed.Funs
/-! # The five strings of the tossed form, in their own translation -/
namespace Refine.GlazeLasting.Tossed
open glaze_joined Glaze

/-- Five of the calls that the translation of glaze-joined leaves outside are the functions of its translation GlazeJoinedTossed. -/
def Bodies [Ext] : Prop := tossed.early_commit = glaze_joined_tossed.tossed.early_commit ∧ tossed.early = glaze_joined_tossed.tossed.early ∧
  tossed.call_secret = glaze_joined_tossed.tossed.call_secret ∧ tossed.half = glaze_joined_tossed.tossed.half ∧ tossed.node = glaze_joined_tossed.tossed.node
/-- **The five functions are the hashes of the law.** -/
def Claim : Prop := ∀ [Ext], Bodies → Laws
/-- **Each choice of the outside calls of glaze and moulin-unaided goes with these five.** -/
def Met : Prop := ∀ X : Ext, ∃ Y : Ext, @Bodies Y ∧ Y.toGlaze = X.toGlaze ∧ Y.toMoulinUnaided = X.toMoulinUnaided

end Refine.GlazeLasting.Tossed
