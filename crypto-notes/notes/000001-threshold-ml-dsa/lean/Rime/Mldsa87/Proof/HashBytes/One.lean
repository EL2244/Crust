import Rime.Mldsa87.Proof.HashBytes.OneParts
open Common
noncomputable section
namespace Rime.Mldsa87.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G}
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
theorem framedStamped (h : w.pre = "rime/stamped-87/") (x : Point G) (hx : ∀ z, x ≠ .other z) :
    (no 16 x < 26 ∧ (no 16 x < 16 ↔ Shared x)) ∧ ∃ p, input w x = frame (head (no 16 x)) p := by
  cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
theorem role_ge (pre : String) : 26 ≤ role pre := by unfold role; split <;> omega
theorem MaskedForm.short {pre : String} (h : MaskedForm pre) : pre.length ≤ 16 := by rcases h with rfl | rfl <;> decide
theorem framedMasked (h : MaskedForm w.pre) (x : Point G) (hx : ∀ z, x ≠ .other z) : let k := no (role w.pre) x
    (k < 63 ∧ (k < 16 ∨ 26 ≤ k ∧ k < 36 ∨ 53 ≤ k) ∧ (k < 16 ↔ Shared x)) ∧ ∃ p, input w x = frame (head k) p := by
  rcases h with h | h
  · rw [show role w.pre = 26 from if_neg (by rw [h]; decide)]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
  · rw [show role w.pre = 53 from if_pos h]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
theorem name_inj (f : w.Fits) {x y : DrawName G} (hx : ∀ j k, x = .m j k → j < 2 ^ 16) (hy : ∀ j k, y = .m j k → j < 2 ^ 16)
    (e : nameParts w x = nameParts w y) : x = y := by
  cases x <;> cases y <;> simp only [nameParts, List.cons.injEq, and_true, reduceCtorEq, and_false] at e <;>
    first | rfl | exact absurd e (by decide) | skip
  rw [le16_inj (hx _ _ rfl) (hy _ _ rfl) e.2.1, f.ek e.2.2]
theorem deal_inj (hn : G.n ≤ 8) {x y : Deal G} (e : dealParts x = dealParts y) : x = y := by
  cases x <;> cases y <;> simp only [dealParts, List.cons.injEq, and_true, true_and] at e <;>
    first | rfl | exact absurd e (by decide) | exact absurd e.1 (by decide) | skip
  · rw [Subtype.ext (setNo_inj hn e)]
  · rw [bytes_inj.1 e]
theorem box_inj {b b' : Box} (e : boxBytes b = boxBytes b') : b = b' := by
  obtain ⟨u, v⟩ := List.append_inj' e (by simp); exact Prod.ext u (bytes_inj.1 v)
theorem byte_inj {r r' : Fin 64} (e : (Fin.ofNat 256 r.val) = Fin.ofNat 256 r'.val) : r = r' := by
  simp only [Fin.ext_iff, Fin.val_ofNat] at e ⊢; omega
theorem key_inj (f : w.Fits) (hn : G.n ≤ 8) (b : ℕ) (hb : 16 ≤ b) {x y : Point G} (hx : Sized x) (hy : Sized y) (t : no b x = no b y)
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
theorem index_inj {K : ℕ} (hK : K ≤ 2 ^ 16) {k k' : Fin K} (e : le16 k = le16 k') : k = k' :=
  Fin.ext (le16_inj (by have := k.2; omega) (by have := k'.2; omega) e)
theorem not_other {x : Point G} (h : Sized x) (z) : x ≠ .other z := by rintro rfl; exact h
theorem needsSizes (G : Setting) (w : Wire G) : ∃ e e' : Entry G, e ≠ e' ∧ input w (.entry e) = input w (.entry e') :=
  ⟨.three ⟨[0], 0, [], none, none⟩, .three ⟨[], 0, [0], none, none⟩, by simp,
    by simp [input, entryBytes, idsBytes, digs]⟩
end Rime.Mldsa87.Encoding
