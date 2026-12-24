import Rime.BoundSessions.Proof.Encoding.OneParts
import Rime.Proof.Encoding.One
open Common
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (MaskedForm Wire box_inj byte_inj bytes_inj deal_inj digs_inj flatKeys_inj frame frame_head frame_parts le16_inj name_inj padded params_inj public_inj role party_inj setNo_inj)
end Rime.BoundSessions.Encoding
noncomputable section
namespace Rime.BoundSessions.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G}
def heads : List String := ["rime/keygen/identity", "rime/keygen/description", "rime/keygen/run", "rime/keygen/draw",
  "rime/keygen/entry", "rime/keygen/round", "rime/keygen/view", "rime/keygen/pair",
  "rime/keygen/pad", "rime/keygen/tag", "rime/keygen/give", "rime/keygen/group",
  "rime/keygen/public", "rime/keygen/mac", "rime/keygen/box", "rime/keygen/certify",
  "rime/open-65/" ++ "id", "rime/open-65/" ++ "piece", "rime/open-65/" ++ "piece/key", "rime/open-65/" ++ "dkg/draw",
  "rime/open-65/" ++ "root/key", "rime/open-65/" ++ "dkg/coin", "rime/open-65/" ++ "dkg/deal", "rime/open-65/" ++ "dkg/rho",
  "rime/open-65/" ++ "dkg/pairkey", "rime/open-65/" ++ "dkg/image", "rime/masked-65/" ++ "id", "rime/masked-65/" ++ "piece",
  "rime/masked-65/" ++ "piece/key", "rime/masked-65/" ++ "dkg/draw", "rime/masked-65/" ++ "root/key", "rime/masked-65/" ++ "dkg/coin",
  "rime/masked-65/" ++ "dkg/deal", "rime/masked-65/" ++ "dkg/rho", "rime/masked-65/" ++ "dkg/pairkey", "rime/masked-65/" ++ "dkg/image",
  "rime/open-65/offer", "rime/open-65/nonce-seed", "rime/open-65/coin-seed", "rime/open-65/handle",
  "rime/open-65/token", "rime/open-65/nonce", "rime/open-65/commit", "rime/open-65/session",
  "rime/keygen/open",
  "rime/masked-65/" ++ "handle", "rime/masked-65/" ++ "token", "rime/masked-65/" ++ "nonce", "rime/masked-65/" ++ "coin",
  "rime/masked-65/" ++ "mask", "rime/masked-65/" ++ "commit", "rime/masked-65/" ++ "session", "rime/masked-65/" ++ "challenges",
  "rime/flags-65/" ++ "id", "rime/flags-65/" ++ "piece", "rime/flags-65/" ++ "piece/key", "rime/flags-65/" ++ "dkg/draw",
  "rime/flags-65/" ++ "root/key", "rime/flags-65/" ++ "dkg/coin", "rime/flags-65/" ++ "dkg/deal", "rime/flags-65/" ++ "dkg/rho",
  "rime/flags-65/" ++ "dkg/pairkey", "rime/flags-65/" ++ "dkg/image",
  "rime/flags-65/" ++ "handle", "rime/flags-65/" ++ "token", "rime/flags-65/" ++ "nonce", "rime/flags-65/" ++ "coin",
  "rime/flags-65/" ++ "mask", "rime/flags-65/" ++ "commit", "rime/flags-65/" ++ "session", "rime/flags-65/" ++ "challenges"]
def head (k : ℕ) : String := heads.getD k ""
theorem heads_apart : ∀ i < 71, (padded (head i)).length = 64 ∧ ∀ j < 71, padded (head i) = padded (head j) → i = j := by
  decide +kernel
theorem same_head {i j : ℕ} (hi : i < 71) (hj : j < 71) {p p' : List Bytes} (e : frame (head i) p = frame (head j) p') : i = j :=
  (heads_apart i hi).2 j hj (frame_head (heads_apart i hi).1 (heads_apart j hj).1 e)
def no (b : ℕ) : Point G → ℕ
  | .identity _ => 0 | .description _ => 1 | .run .. => 2 | .draw .. => 3 | .entry _ => 4 | .round .. => 5 | .view .. => 6
  | .pair .. => 7 | .pad _ => 8 | .tag .. => 9 | .give _ => 10 | .group .. => 11 | .publicValues _ => 12
  | .mac .. => 13 | .box .. => 14 | .certify .. => 15
  | .id _ => b + 0 | .piece .. => b + 1 | .pieceKey .. => b + 2 | .dealDraw .. => b + 3 | .rootKey _ => b + 4
  | .coin .. => b + 5 | .dealDigest .. => b + 6 | .rho .. => b + 7 | .pairKey _ => b + 8 | .image .. => b + 9 | .other _ => 0
  | .lock .. => 44
theorem framedMasked (h : MaskedForm w.pre) (x : Point G) (hx : ∀ z, x ≠ .other z) : let k := no (role w.pre) x
    (k < 63 ∧ (k < 16 ∨ 26 ≤ k ∧ k < 36 ∨ k = 44 ∨ 53 ≤ k)) ∧ ∃ p, input w x = frame (head k) p := by
  rcases h with h | h
  · rw [show role w.pre = 26 from if_neg (by rw [h]; decide)]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no], _, by rw [input]; (try rw [h]); rfl⟩
  · rw [show role w.pre = 53 from if_pos h]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no], _, by rw [input]; (try rw [h]); rfl⟩
theorem key_inj (f : w.Fits) (hn : G.n ≤ 5) (b : ℕ) (hb : b = 26 ∨ b = 53) {x y : Point G} (hx : Sized x) (hy : Sized y) (t : no b x = no b y)
    (l : (input w x).length < 2 ^ 64) (e : input w x = input w y) : x = y := by
  cases x <;> (try exact hx.elim) <;> cases y <;> (try exact hy.elim) <;> simp only [no] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case identity => rw [e]
  case description => rw [params_inj f hx hy e]
  case run => rw [e.1, e.2.1, e.2.2]
  case draw =>
    rw [e.1, e.2.1, name_inj f (by rintro _ _ rfl; exact hx) (by rintro _ _ rfl; exact hy) e.2.2]
  case entry => rw [entry_inj f hx hy e]
  case round => rw [e.1, le16_inj hx.1 hy.1 e.2.1, le16_inj hx.2 hy.2 e.2.2.1, e.2.2.2]
  case view => rw [e.1, le16_inj hx hy e.2.1, digs_inj e.2.2.1, e.2.2.2]
  case pair => rw [e.1, e.2.1, le16_inj hx.1 hy.1 e.2.2.1, le16_inj hx.2 hy.2 e.2.2.2.1, f.ct e.2.2.2.2]
  case pad => rw [e]
  case tag => rw [e.1, flatKeys_inj e.2]
  case give => rw [e]
  case group => rw [e.1, e.2.1, e.2.2]
  case publicValues => rw [public_inj f hx hy e]
  case mac => rw [e.1, e.2.1, le16_inj hx hy e.2.2.1, e.2.2.2]
  case box => rw [e.1, e.2]
  case certify => rw [e.1, le16_inj hx hy e.2.1, box_inj e.2.2]
  case id => rw [e]
  case piece => rw [e.1, Subtype.ext (setNo_inj hn e.2.1), byte_inj e.2.2]
  case pieceKey => rw [e.1, e.2.1, Subtype.ext (setNo_inj hn e.2.2)]
  case dealDraw => rw [e.1, deal_inj hn e.2]
  case rootKey => rw [e]
  case coin => rw [e.1, party_inj hn e.2.1, e.2.2]
  case dealDigest => rw [e.1, party_inj hn e.2.1, party_inj hn e.2.2.1, flatKeys_inj e.2.2.2]
  case rho => rw [e.1, List.ofFn_injective (flatKeys_inj e.2)]
  case pairKey => rw [e]
  case image => rw [e.1, party_inj hn e.2.1, e.2.2]
  case lock => rw [e.1, e.2]
theorem role_cases (pre : String) : role pre = 26 ∨ role pre = 53 := by unfold role; split_ifs <;> simp
theorem not_other {x : Point G} (h : Sized x) (z) : x ≠ .other z := by rintro rfl; exact h
end Rime.BoundSessions.Encoding
