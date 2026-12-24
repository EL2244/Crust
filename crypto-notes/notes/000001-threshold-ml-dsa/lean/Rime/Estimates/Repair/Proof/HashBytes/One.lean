import Rime.Estimates.Proof.HashBytes.One
import Rime.Estimates.Repair.Proof.HashBytes.OneParts
open Common Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G} {ρ : Row} {W' : World ρ.n}
def Shared : Point G → Prop
  | .piece .. | .pieceKey .. | .dealDraw .. | .coin .. | .dealDigest .. | .rho .. | .partyKey .. | .image .. => False
  | _ => True
theorem same_head {i j : ℕ} (hi : i < 35) (hj : j < 35) {p p' : List Bytes} (e : frame (head i) p = frame (head j) p') : i = j :=
  (heads_apart i hi).2 j hj (frame_head (heads_apart i hi).1 (heads_apart j hj).1 e)
def no (b : ℕ) : Point G → ℕ
  | .identity _ => 0 | .description _ => 1 | .run .. => 2 | .draw .. => 3 | .entry _ => 4 | .round .. => 5 | .view .. => 6
  | .pair .. => 7 | .pad _ => 8 | .tag .. => 9 | .give _ => 10 | .group .. => 11 | .publicValues _ => 12
  | .mac .. => 13 | .box .. => 14 | .certify .. => 15 | .mend .. => 16 | .wrap .. => 17
  | .piece .. => b + 0 | .pieceKey .. => b + 1 | .dealDraw .. => b + 2 | .coin .. => b + 3 | .dealDigest .. => b + 4
  | .rho .. => b + 5 | .partyKey .. => b + 6 | .image .. => b + 7 | .other _ => 0
export Rime.Estimates.Encoding (noFlags)
theorem framedFlags (h : w.pre = "rime/flags-65/") (x : Point G) (hx : ∀ z, x ≠ .other z) :
    (no 18 x < 26 ∧ (no 18 x < 18 ↔ Shared x)) ∧ ∃ p, input w x = frame (head (no 18 x)) p := by
  cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
theorem sessionFlags (x : Masked.Point ρ W') : (26 ≤ noFlags x ∧ noFlags x < 35) ∧ ∃ p, inputFlags x = frame (head (noFlags x)) p := by
  cases x <;> exact ⟨by simp [noFlags], _, rfl⟩
export Rime.Estimates.Encoding (name_inj deal_inj box_inj byte_inj)
theorem mend_inj (f : w.Fits) {s s' : Key} {g g' : Dig} {x y : Mend G} (hx : Sized (.mend s g x)) (hy : Sized (.mend s' g' y))
    (e : mendParts w x = mendParts w y) : x = y := by
  cases x <;> cases y <;> simp only [mendParts, List.cons.injEq, and_true, true_and] at e
  · rw [le16_inj hx hy e]
  · have := congrArg List.length e.2.2; simp [f.ekLen] at this
  · have := congrArg List.length e.2.2; simp [f.ekLen] at this
  · rw [le16_inj hx.1 hy.1 e.1, le16_inj hx.2 hy.2 e.2.1, f.ek e.2.2]
theorem key_inj (f : w.Fits) (hn : G.n ≤ 10) (b : ℕ) (hb : 18 ≤ b) {x y : Point G} (hx : Sized x) (hy : Sized y) (t : no b x = no b y)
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
  case publicValues => rw [public_inj hx hy e]
  case mac => rw [e.1, e.2.1, le16_inj hx hy e.2.2.1, e.2.2.2]
  case box => rw [e.1, e.2]
  case certify => rw [e.1, le16_inj hx hy e.2.1, box_inj e.2.2]
  case mend => rw [e.1, e.2.1, mend_inj f hx hy e.2.2]
  case wrap => rw [e.1, e.2.1, le16_inj hx.1 hy.1 e.2.2.1, le16_inj hx.2 hy.2 e.2.2.2.1, f.ct e.2.2.2.2]
  case piece => rw [e.1, Subtype.ext (setNo_inj hn e.2.1), byte_inj e.2.2]
  case pieceKey => rw [e.1, e.2.1, Subtype.ext (setNo_inj hn e.2.2)]
  case dealDraw => rw [e.1, deal_inj hn e.2]
  case coin => rw [e.1, party_inj hn e.2.1, e.2.2]
  case dealDigest => rw [e.1, party_inj hn e.2.1, party_inj hn e.2.2.1, flatKeys_inj e.2.2.2]
  case rho => rw [e.1, List.ofFn_injective (flatKeys_inj e.2)]
  case partyKey => rw [e.1, setNo_inj hn e.2.1, List.map_injective_iff.2 (fun _ _ h => bytes_inj.1 h) e.2.2]
  case image => rw [e.1, party_inj hn e.2.1, e.2.2]
export Rime.Estimates.Encoding (index_inj)
theorem injFlags (hn : ρ.n ≤ 10) (hK : ρ.K < 1000) {x y : Masked.Point ρ W'} (hx : SizedFlags x) (hy : SizedFlags y)
    (t : noFlags x = noFlags y) (l : (inputFlags x).length < 2 ^ 64) (e : inputFlags x = inputFlags y) : x = y := by
  have seat {i j : Party (Masked.setting ρ W')} := party_inj (G := Masked.setting ρ W') hn (i := i) (j := j)
  cases x <;> cases y <;> simp only [noFlags] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case handle => rw [e]
  case token => rw [e.1, seat e.2.1, e.2.2.1, e.2.2.2]
  case nonce => rw [e.1, index_inj hK e.2]
  case coin => rw [e.1, e.2.1, index_inj hK e.2.2]
  case mask => rw [e.1, index_inj hK e.2]
  case commit => rw [e.1, seat e.2.1, e.2.2]
  case session =>
    obtain ⟨rfl, rfl, s, m, v⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    rw [members_inj _ m, wraps_inj (by decide) v]
  case challenges c d c' d' =>
    have : (List.finRange ρ.K).flatMap d = (List.finRange ρ.K).flatMap d' := by
      simpa only [List.flatMap_def, ← List.ofFn_eq_map] using e.2
    rw [e.1, funext fun k => each_eq _ _ _ (fun k => (hx k).trans (hy k).symm) this k (List.mem_finRange _)]
  case estimate => rw [e]
theorem not_other {x : Point G} (h : Sized x) (z) : x ≠ .other z := by rintro rfl; exact h
theorem oneFlags : OneFlags := by
  intro ρ hρ W w f hp x ⟨sx, lx⟩ y ⟨sy, _⟩ e
  obtain ⟨hn, hK⟩ := (by decide : ∀ ρ ∈ rows, ρ.n ≤ 10 ∧ ρ.K < 1000) ρ hρ
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨a, p, u⟩ := framedFlags hp x (not_other sx); obtain ⟨b, q, v⟩ := framedFlags hp y (not_other sy)
    rw [key_inj f hn 18 le_rfl sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
  · obtain ⟨a, p, u⟩ := framedFlags hp x (not_other sx); obtain ⟨b, q, v⟩ := sessionFlags y
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionFlags x; obtain ⟨b, q, v⟩ := framedFlags hp y (not_other sy)
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionFlags x; obtain ⟨b, q, v⟩ := sessionFlags y
    rw [injFlags hn hK sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
end Rime.Estimates.Repair.Encoding
