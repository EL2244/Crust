import MoulinMajority.Counted.Proof.Programs.Rep
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora)
variable {G : Setup}

def noOra : (z : Ora) → z.Ans | .h _ => 0 | .a _ => 0 | .tie .. => 0
def noFun : (f : Fun) → f.Ans | .hash _ => 0 | .g .. => 0 | .prf .. => 0
def noReal : (x : ByteMove G) → x.Reply
  | .ora z => noOra z | .fn f => noFun f | .committee .. => none | .outside .. => none | .start .. => none | .reply .. => none
  | .abort _ => none | .sign .. => none | .hedge .. => none | .refused .. => none
def noMove : (x : Move G) → x.Reply
  | .start .. => .quiet | .reply .. => .quiet | .abort _ => .quiet | .look => ([], 0) | .online (.ora z) => noOra z
  | .online .look => ([], [], []) | .online (.next ..) => .quiet | .online (.sign ..) => .quiet
def noSec : (x : SecretCall G) → x.Reply
  | .ask f => noFun f | .hash _ => List.replicate 64 0 | .nonce => List.replicate 64 0 | .outside .. => [] | .tag .. => []
  | .commitHash .. => [] | .disclose .. => [] | .hedge .. => () | .source => () | .seed => 0 | .pair .. => 0 | .run .. => 0
  | .enc _ => none | .check .. => false | .onlinePad .. => 0 | .draws .. => 0 | .dither .. => 0 | .wideMask => 0 | .refused .. => []
def noBeneath : (x : StepCall G ⊕ SecretCall G) → Beneath G x
  | .inl (.move y) => noMove y | .inl (.reply ..) => Response.quiet | .inl (.next ..) => Response.quiet | .inr y => noSec y
def noRing : (x : KemCall G) → x.Reply | .enc _ => none | .dec .. => ([], false)
def noBox : (x : IdealSigner.Call) → x.Reply | .ora z => noOra z | .key _ => none | .under .. => none
def noAsk : (x : Reduction.Ask) → x.Reply | .hashCall _ => 0 | .publish .. => none | .use _ => none
end MoulinMajority.Counted.Programs
