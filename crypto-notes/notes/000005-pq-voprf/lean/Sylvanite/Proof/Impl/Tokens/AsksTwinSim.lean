import Sylvanite.Proof.Impl.Tokens.AsksTwinDefs
import Sylvanite.Proof.Impl.Tokens.IndStep
/-!
Lemmas for one step of the simulator on two related models: bounds for `Small`, the byte vector `vec`, the Rust forms
of read and swap actions, and `plain` of small bytes.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Visits.Twin
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind Tok.Ind

variable {c : Client.Config L} {u u' t₀ n n' : ℕ} {p p' : Pos} {a a' : Act}

theorem small_times {x l} (h : Rec.readTimes x = some l) : Small x := by
  obtain ⟨rfl, -⟩ | ⟨k, rfl⟩ := (Rec.readTimes_iff ..).1 h
  · exact Nat.zero_le _
  · exact (Rec.length_encTimes k).trans (by norm_num)
theorem Small.max {x} (h : Small x) : x.length ≤ Usize.max := le_trans h (by scalar_tac)
def vec (x : Bytes) (h : Small x) : Cl.V := .from (x.map fun y => ⟨y⟩) (by simpa using h.max)
theorem vec_val {x} (h : Small x) : bytesV (vec x h).val = x := by simpa [vec] using Un.bytesV_from x

theorem rust_rd (r : U8) : rust (.read r.val) = .Read r := rust_of rfl
theorem rust_sw (r : U8) (n : r.val ≠ 2) {o w} (h : Small o) (h' : Small w) :
    rust (.swap r.val o w) = .Swap r (vec o h) (vec w h') := rust_of (by
  simp only [Pub.seeB, Client.Action.map, Client.Action.bytes, Pub.redact, if_neg n, actionV, vV, vec_val])
theorem plain_small {x} (h : Small x) : Ind.plain (ofBytes (some x)) = .bytes x := by
  have : eventV (ofBytes (some x)) = .bytes x := by rw [Un.ofBytes_view]; simp [Pub.ofBytes, h.max, Option.filter]
  rw [Ind.plain, this]; rfl

end Sylvanite.Tok.Visits.Twin
