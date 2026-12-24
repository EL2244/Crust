import Rime.Proof.Encoding.OneParts
open Common Rime.Masked Rime.Open
noncomputable section
namespace Rime.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G} {ℓ : Line} {W : World ℓ.n} {ρ : Row} {W' : World ρ.n}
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
  "rime/open-65/excuse",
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
def noOpen : Open.Point ℓ W → ℕ
  | .offer .. => 36 | .ns .. => 37 | .cs .. => 38 | .handle .. => 39 | .tau .. => 40 | .nonce .. => 41 | .cm .. => 42 | .ct .. => 43 | .floor .. => 44
def noMasked (b : ℕ) : Masked.Point ρ W' → ℕ
  | .handle .. => b + 0 | .token .. => b + 1 | .nonce .. => b + 2 | .coin .. => b + 3 | .mask .. => b + 4 | .commit .. => b + 5
  | .session .. => b + 6 | .challenges .. => b + 7
def role (pre : String) : ℕ := if pre = "rime/flags-65/" then 53 else 26
def sess (pre : String) : ℕ := if pre = "rime/flags-65/" then 63 else 45
theorem role_ge (pre : String) : 26 ≤ role pre := by unfold role; split <;> omega
theorem MaskedForm.short {pre : String} (h : MaskedForm pre) : pre.length ≤ 16 := by rcases h with rfl | rfl <;> decide
theorem framedOpen (h : w.pre = "rime/open-65/") (x : Point G) (hx : ∀ z, x ≠ .other z) :
    (no 16 x < 26 ∧ (no 16 x < 16 ↔ Shared x)) ∧ ∃ p, input w x = frame (head (no 16 x)) p := by
  cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
theorem framedMasked (h : MaskedForm w.pre) (x : Point G) (hx : ∀ z, x ≠ .other z) : let k := no (role w.pre) x
    (k < 63 ∧ (k < 16 ∨ 26 ≤ k ∧ k < 36 ∨ 53 ≤ k) ∧ (k < 16 ↔ Shared x)) ∧ ∃ p, input w x = frame (head k) p := by
  rcases h with h | h
  · rw [show role w.pre = 26 from if_neg (by rw [h]; decide)]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
  · rw [show role w.pre = 53 from if_pos h]
    cases x <;> first | exact absurd rfl (hx _) | exact ⟨by simp [no, Shared], _, by rw [input]; (try rw [h]); rfl⟩
theorem sessionOpen (x : Open.Point ℓ W) : (36 ≤ noOpen x ∧ noOpen x < 45) ∧ ∃ p, inputOpen x = frame (head (noOpen x)) p := by
  cases x <;> exact ⟨by simp [noOpen], _, rfl⟩
theorem sessionMasked {pre : String} (h : MaskedForm pre) (x : Masked.Point ρ W') : let k := noMasked (sess pre) x
    (45 ≤ k ∧ k < 71 ∧ (k < 53 ∨ 63 ≤ k)) ∧ ∃ p, inputMasked pre x = frame (head k) p := by
  rcases h with rfl | rfl
  · rw [show sess "rime/masked-65/" = 45 from if_neg (by decide)]
    cases x <;> exact ⟨by simp [noMasked], _, rfl⟩
  · rw [show sess "rime/flags-65/" = 63 from if_pos rfl]
    cases x <;> exact ⟨by simp [noMasked], _, rfl⟩
theorem name_inj (f : w.Fits) {x y : DrawName G} (hx : ∀ j k, x = .m j k → j < 2 ^ 16) (hy : ∀ j k, y = .m j k → j < 2 ^ 16)
    (e : nameParts w x = nameParts w y) : x = y := by
  cases x <;> cases y <;> simp only [nameParts, List.cons.injEq, and_true, reduceCtorEq, and_false] at e <;>
    first | rfl | exact absurd e (by decide) | skip
  rw [le16_inj (hx _ _ rfl) (hy _ _ rfl) e.2.1, f.ek e.2.2]
theorem deal_inj (hn : G.n ≤ 5) {x y : Deal G} (e : dealParts x = dealParts y) : x = y := by
  cases x <;> cases y <;> simp only [dealParts, List.cons.injEq, and_true, true_and] at e <;>
    first | rfl | exact absurd e (by decide) | exact absurd e.1 (by decide) | skip
  · rw [Subtype.ext (setNo_inj hn e)]
  · rw [bytes_inj.1 e]
theorem box_inj {b b' : Box} (e : boxBytes b = boxBytes b') : b = b' := by
  obtain ⟨u, v⟩ := List.append_inj' e (by simp); exact Prod.ext u (bytes_inj.1 v)
theorem byte_inj {r r' : Fin 64} (e : (Fin.ofNat 256 r.val) = Fin.ofNat 256 r'.val) : r = r' := by
  simp only [Fin.ext_iff, Fin.val_ofNat] at e ⊢; omega
theorem key_inj (f : w.Fits) (hn : G.n ≤ 5) (b : ℕ) (hb : 16 ≤ b) {x y : Point G} (hx : Sized x) (hy : Sized y) (t : no b x = no b y)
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
theorem index_inj {K : ℕ} (hK : K < 1000) {k k' : Fin K} (e : le16 k = le16 k') : k = k' :=
  Fin.ext (le16_inj (by have := k.2; omega) (by have := k'.2; omega) e)
theorem open_inj (hn : ℓ.n ≤ 5) (ht : 0 < ℓ.t) (hK : ℓ.K + 4 < 1000) {x y : Open.Point ℓ W} (t : noOpen x = noOpen y)
    (l : (inputOpen x).length < 2 ^ 64) (e : inputOpen x = inputOpen y) : x = y := by
  have place {i j : Party (Open.setting ℓ W)} := party_inj (G := Open.setting ℓ W) hn (i := i) (j := j)
  cases x <;> cases y <;> simp only [noOpen] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case offer => rw [e.1, place e.2.1, e.2.2]
  case ns => rw [e.1, place e.2.1, index_inj hK e.2.2.1, e.2.2.2]
  case cs => rw [e.1, place e.2.1, index_inj hK e.2.2.1, e.2.2.2]
  case handle => rw [listBytes_inj e]
  case tau => rw [e.1, place e.2.1, e.2.2.1, e.2.2.2.1, Subtype.ext (setNo_inj hn e.2.2.2.2)]
  case nonce => rw [e.1, index_inj hK e.2]
  case cm => rw [e.1, place e.2.1, Subtype.ext (setNo_inj hn e.2.2.1), e.2.2.2]
  case ct =>
    obtain ⟨rfl, rfl, s, rfl, m, v⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    rw [members_inj _ m, wraps_inj ht v]
  case floor => rw [e.1, place e.2.1, index_inj hK e.2.2]
theorem masked_inj (hn : ρ.n ≤ 5) (ht : 0 < ρ.t) (hK : ρ.K < 1000) {x y : Masked.Point ρ W'} (hx : SizedMasked x) (hy : SizedMasked y)
    {b pre} (t : noMasked b x = noMasked b y) (l : (inputMasked pre x).length < 2 ^ 64) (e : inputMasked pre x = inputMasked pre y) : x = y := by
  have place {i j : Party (Masked.setting ρ W')} := party_inj (G := Masked.setting ρ W') hn (i := i) (j := j)
  cases x <;> cases y <;> simp only [noMasked] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case handle => rw [e]
  case token => rw [e.1, place e.2.1, e.2.2.1, e.2.2.2]
  case nonce => rw [e.1, index_inj hK e.2]
  case coin => rw [e.1, e.2.1, index_inj hK e.2.2]
  case mask => rw [e.1, index_inj hK e.2]
  case commit => rw [e.1, place e.2.1, e.2.2]
  case session =>
    obtain ⟨rfl, rfl, s, m, v⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    rw [members_inj _ m, wraps_inj Nat.one_pos v]
  case challenges c d c' d' =>
    have : (List.finRange ρ.K).flatMap d = (List.finRange ρ.K).flatMap d' := by
      simpa only [List.flatMap_def, ← List.ofFn_eq_map] using e.2
    rw [e.1, funext fun k => each_eq _ _ _ (fun k => (hx k).trans (hy k).symm) this k (List.mem_finRange _)]
theorem not_other {x : Point G} (h : Sized x) (z) : x ≠ .other z := by rintro rfl; exact h
theorem oneOpen : OneOpen := by
  intro ℓ hℓ W w f hp x ⟨sx, lx⟩ y ⟨sy, _⟩ e
  obtain ⟨hn, ht, hK⟩ := (by decide : ∀ ℓ ∈ lines, ℓ.n ≤ 5 ∧ 0 < ℓ.t ∧ ℓ.K + 4 < 1000) ℓ hℓ
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨a, p, u⟩ := framedOpen hp x (not_other sx); obtain ⟨b, q, v⟩ := framedOpen hp y (not_other sy)
    rw [key_inj f hn 16 le_rfl sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
  · obtain ⟨a, p, u⟩ := framedOpen hp x (not_other sx); obtain ⟨b, q, v⟩ := sessionOpen y
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionOpen x; obtain ⟨b, q, v⟩ := framedOpen hp y (not_other sy)
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionOpen x; obtain ⟨b, q, v⟩ := sessionOpen y
    rw [open_inj hn ht hK (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
theorem oneMasked : OneMasked := by
  intro ρ hρ W w f hp x ⟨sx, lx⟩ y ⟨sy, _⟩ e
  obtain ⟨hn, ht, hK⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ 0 < ρ.t ∧ ρ.K < 1000) ρ hρ
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨a, p, u⟩ := framedMasked hp x (not_other sx); obtain ⟨b, q, v⟩ := framedMasked hp y (not_other sy)
    rw [key_inj f hn _ ((by omega : 16 ≤ 26).trans (role_ge w.pre)) sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
  · obtain ⟨a, p, u⟩ := framedMasked hp x (not_other sx); obtain ⟨b, q, v⟩ := sessionMasked hp y
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionMasked hp x; obtain ⟨b, q, v⟩ := framedMasked hp y (not_other sy)
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionMasked hp x; obtain ⟨b, q, v⟩ := sessionMasked hp y
    rw [masked_inj hn ht hK sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
def strings (n : ℕ) (h : 0 < n) (a b : ℕ) : World n := ⟨∅, ⟨0, h⟩, ⟨B a, Unit, Unit, fun _ => (0, ()), fun _ _ _ _ => none, fun _ _ _ _ => false⟩,
  ⟨B b, Unit, B b, fun _ => (0, ()), fun _ => true, fun _ _ => (0, 0), fun _ _ => 0⟩, fun _ _ _ _ => 0, 0, 0, 0, 0, 0⟩
theorem bytes_injective (n : ℕ) : Injective (B.bytes (n := n)) := fun _ _ => bytes_inj.1
end Rime.Encoding
