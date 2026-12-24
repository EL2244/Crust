import Refine.RimeEarned.Witness.Keys.Fixed.Board
/-! # The run of a party at the toy functions -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Fixed
open Classical Rust Fips204 Finset FixedSet
open RimeCapped (num split boxLen unpacked entries closeBox)
open Rime (ascii xorBytes)
set_option maxRecDepth 100000

def A : Matrix one.P := expands.choose
theorem matrix_A : FixedSet.matrix one.P (Z 32) = .ok A := congrArg (must .nobody) expands.choose_spec
def x : ℕ → ℤ := (piece_toy [] [] [] 0).choose
theorem piece_x (k sid U : Bytes) (r : ℕ) : piece toy one k sid U r = some x := (piece_toy [] [] [] 0).choose_spec.1
theorem values_x : ∀ p < 2816, x p = if p < 1280 then -1098 else -609 := (piece_toy [] [] [] 0).choose_spec.2
theorem short_x : Short one x := short values_x
/-- The image of each party. -/
def t : Vector Rq 6 := image A x
attribute [irreducible] A x

theorem pub_eq : pub t = Z 2976 ++ (List.replicate 9 (packQ t)).flatten := rfl
theorem pub_length : (pub t).length = 42720 := by simp [pub_eq, packQ_length]
theorem pub_image {l : ℕ} (h : l < 9) : part (pub t) ((pub t).length - 4416 * (l + 1)) 4416 = packQ t := by
  rw [pub_length, show 42720 - 4416 * (l + 1) = 2976 + 4416 * (9 - l - 1) by omega, pub_eq, part_right _ _ (Z_length _),
    part_copy _ (packQ_length t) (by omega)]
attribute [local irreducible] packQ desc key seed FixedSet.image
/-- What the group of the run holds. -/
structure Good (m : Made) : Prop where
  (row : m.g.ρ = one) (gid : m.g.gid = Z 64) (images : ∀ i, 1 ≤ i → i ≤ 9 → packQ (image m.g.A x) = packQ m.g.images[i - 1]!)
  (ids : ∀ i l, 1 ≤ i ∧ i ≤ 9 → 1 ≤ l ∧ l ≤ 9 → m.keyId i l = Z 64)
theorem grouped (v : Bytes) : ∃ m, D.made toy v (pub t) = .ok m ∧ Good m := by
  have r : (pub t).take 32 = Z 32 := by rw [pub, List.take_append_of_le_length (by simp)]; simp
  rw [Description.made]
  simp only [one_T, one_image, show D.ρ.T = 9 from rfl, show imageLen D.ρ = 4416 from rfl]
  rw [need_pos fun l hl p hp => by rw [pub_image hl, unpacked_packQ t hp]; exact_mod_cast entries_lt t p, r,
    show FixedSet.matrix D.ρ.P (Z 32) = .ok A from matrix_A]
  refine ⟨_, rfl, rfl, keyName_toy .., fun i a b => ?_, fun i l a b => ?_⟩
  · dsimp only
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, pub_image (by omega)]
    exact congrArg packQ (repacked t).symm
  · have s : ∀ l < 9, 96 + 64 * ∑ m ∈ range l, (9 - m) + 64 * (9 - l) ≤ 2976 := by decide
    rw [Made.keyId]
    dsimp only
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, pub, part_zero _ (s _ (by omega)), part_Z (by omega)]
theorem loaded {m : Made} (h : Good m) {i : ℕ} (a : 1 ≤ i) (b : i ≤ 9) :
    load toy m i (Z 321) = .ok ⟨m.g, i, Z 32, fun _ => [], fun _ => some ⟨x, (x · >>> (10 : ℕ))⟩⟩ := by
  have p (k sid U r) : piece toy m.g.ρ k sid U r = some x := by rw [h.row, piece_x]
  have pair (l : ℕ) (hl : 1 ≤ l ∧ l ≤ 9) : m.Matches toy i (Z 321) l := (keyId_toy ..).trans (h.ids i l ⟨a, b⟩ hl).symm
  rw [load]
  simp only [show m.g.ρ.T = 9 by rw [h.row]; rfl, keyId_toy, ownKey_toy, num_Z, p, must_some]
  rw [need_pos ⟨(h.ids i i ⟨a, b⟩ ⟨a, b⟩).symm, by decide, fun l hl => pair l (by rw [mem_Ioc] at hl; omega)⟩]
  show (need _ _ >>= _) = _
  rw [need_pos (h.images i a b)]
  show (need _ _ >>= _) = _
  rw [need_pos fun l hl => pair l (by rw [mem_Ico] at hl; omega)]; rfl
theorem opened (s gid : Bytes) (i : ℕ) : openBox toy s gid i (Z 385) = .ok (Z 321) := by
  rw [openBox]
  simp only [Z_length, HK_box, HK_mac, Z_take, Z_drop]
  rw [need_pos trivial, xor_zero _ (by simp)]; rfl
theorem recovered : ∃ g : Group, g.ρ = one ∧ ∀ i, 1 ≤ i → i ≤ 9 → ∃ a, recover toy (seed i) desc (data t) = .ok a ∧ a.g = g ∧ a.i = i := by
  have lh : (le 4 desc.length ++ desc).length = 23402 := by rw [List.length_append, le_length, keys_facts.2.1]
  have e : data t = (le 4 desc.length ++ desc) ++ (Z 64 ++ (pub t ++ Z (9 * 5012))) := by simp only [data, List.append_assoc]
  have lp : (pub t).length = publicLen one := pub_length
  have p : part (data t) (23402 + 64) (publicLen one) = pub t := by
    rw [e, part_right _ _ lh, ← Nat.add_zero 64, part_right _ _ (Z_length _), part_left _ _ lp]
  obtain ⟨m, em, hm⟩ := grouped (part (data t) 23402 64)
  refine ⟨m.g, hm.row, fun i a b => ⟨⟨m.g, i, Z 32, fun _ => [], fun _ => some ⟨x, (x · >>> (10 : ℕ))⟩⟩, ?_, rfl, rfl⟩⟩
  have box : part (data t) (23402 + 64 + publicLen one + (i - 1) * (boxLen 9 + 4627)) (boxLen 9) = Z 385 := by
    rw [e, Nat.add_assoc, Nat.add_assoc, part_right _ _ lh, part_right _ _ (Z_length _), part_right _ _ lp,
      show boxLen 9 = 385 from rfl, part_Z (by omega)]
  rw [recover, check, described]
  simp only [bind, Except.bind, D_row, one_T, lh]
  rw [need_pos (e ▸ List.prefix_append _ _), need_pos (by rw [e]; simp only [List.length_append, lh, Z_length, pub_length]; rfl), p, em]
  simp only [pure, Except.pure]
  rw [need_pos fun _ _ => signed_toy ..]
  simp only [unboxed, bind, Except.bind, party a b, box, opened, loaded hm a b, Except.mapError]

/-- The run of party i before reply k, and with the message of round k held. -/
def run (k i : ℕ) : Run := ⟨board t k, seed i, i, Z 64, Z 64, Z 64, if 4 ≤ k then Z (32 * (i - 1)) else [],
  if 3 ≤ k then Z (32 * (9 - i)) else [], 0, listed t k i, sent t 1 i⟩
def held (k i : ℕ) : Pending := ⟨run k i, Z 64, sent t k i⟩
def search (i : ℕ) : Search := ⟨{ run 2 i with t := board t 3 }, 0, x⟩
@[simp] theorem mark_toy (u : Run) : u.mark toy = Z 64 := H_zero ..
variable {i : ℕ}
theorem started (a : 1 ≤ i) (b : i ≤ 9) : Run.start toy (seed i) desc (seed 10) = .ok (held 1 i) := by
  have f : seed 10 ≠ List.replicate 32 0 ∧ seed 10 ≠ seed i := by interval_cases i <;> decide +kernel
  rw [Run.start, described]
  simp only [bind, Except.bind, party a b, need_pos f]
  have d : Board.dealDigest toy (board t 1) i = fun _ => Z 64 := funext fun _ => HR_zero ..
  simp only [pure, Except.pure, Run.draw, Run.above, Board.coinDigest, board_start t, HK_draw, HK_run, HR_zero, d, flat_zero, Z_eq,
    Z_append, List.length_range', board_d, D_row, one_T, run, held, Run.hold, mark_toy, sent, listed, entry]
  simp [Nat.mul_comm]
theorem taken {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) (a : 1 ≤ i) (b : i ≤ 9) : (run k i).take toy (reply t k i) =
    .ok { run k i with t := board t (k + 1), lower := if 3 ≤ k then Z (32 * (i - 1)) else [] } := by
  have s : split ((List.range' 1 9).map (board t k).listedLen ++ List.replicate (if (board t k).round = 3 then i - 1 else 0) 1568)
      (reply t k i) = some (all (listed t k) ++ List.replicate (if k = 3 then i - 1 else 0) (Z 1568)) :=
    split_flatten _ (by simp [all, Function.comp_def, listed_length t hk]; rfl) (by
      rw [List.flatten_append, flat_copies, reply]; split <;> rfl)
  have n (j) (a : 1 ≤ j) (b : j ≤ 9) (l) : (all (listed t k) ++ l)[j - 1]! = listed t k j := by
    rw [← all_at (listed t k) a b]; simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by simp; omega)]
  rw [Run.take]
  dsimp +instances only [run, board_d, D_row, one_T]
  rw [s]
  simp only [must_some, bind, Except.bind, tag_toy, pairKey_toy]
  rw [need_pos (n i a b _), quiet_ok, List.take_left' (all_length _), closed t hk]
  · by_cases c : k = 3
    · subst c; simp [pure, Except.pure, flat_zero, Nat.mul_comm]
    · simp only [pure, Except.pure, board_round, if_neg c, show (4 ≤ k) = (3 ≤ k) from propext (by omega)]
  · intro j p q
    have c : k = 3 := by by_contra c; rw [if_neg (show ¬ (board t k).round = 3 from c)] at q; omega
    subst c
    rw [if_pos (board_round ..)] at q
    rw [n j p (by omega), listed, if_neg (by decide), entry, part_zero _ (by omega)]
theorem first_reply (a : 1 ≤ i) (b : i ≤ 9) : Run.reply toy (run 1 i) (reply t 1 i) = .ok (.round (held 2 i)) := by
  rw [Run.reply, taken (by omega) a b]
  have : toy.ek (Z 64) = Z 1568 := rfl
  simp [bind, Except.bind, Run.second, Run.draw, Run.deal, pure, Except.pure, run, held, Run.hold, sent, listed, this]
theorem search_now (φ : Fns) (u : Run) {y} (h : piece φ u.t.d.ρ (u.key φ) u.t.sid u.U 0 = some y) (s : Short u.t.d.ρ y) :
    u.search φ 0 = .ok (.check ⟨u, 0, y⟩) := by
  rw [Run.search, show List.range' 0 (64 - 0) = 0 :: List.range' 1 63 from rfl,
    List.find?_cons_of_pos]
  · simp only [must_some, bind, Except.bind, h, pure, Except.pure]
  · exact decide_eq_true fun z hz => by cases h.symm.trans hz; exact s
theorem reply_search (φ : Fns) {u v : Run} {b} (h : u.take φ b = .ok v) (r : v.t.round = 3) : Run.reply φ u b = v.search φ 0 := by
  rw [Run.reply, h]
  simp only [bind, Except.bind, r]
theorem second_reply (a : 1 ≤ i) (b : i ≤ 9) : Run.reply toy (run 2 i) (reply t 2 i) = .ok (.check (search i)) :=
  (reply_search toy (taken (by omega) a b) rfl).trans (search_now toy _ (piece_x ..) short_x)
theorem finish_now (φ : Fns) (s : Search) (n : ℕ) (hn : n = s.u.t.d.ρ.nc) (h : ∀ k l a e z, hits φ s.u.t.d.ρ s.x k l a e z = 0) :
    s.finish φ [Search.part φ s 0 n] = s.u.third φ s.r s.x := by
  have T : s.Tiles φ 0 [Search.part φ s 0 n] := by simp [Search.Tiles, Search.part, hn]
  rw [Search.finish, need_pos T]
  exact if_pos fun z _ => by simp [Search.part, h]
theorem third_now (u : Run) (r : ℕ) (y : ℕ → ℤ) {M} (hm : FixedSet.matrix u.t.d.ρ.P u.t.rho = .ok M) (hT : u.t.d.ρ.T = 9)
    (hi : imageLen u.t.d.ρ = 4416) {s : Vector Rq 6} (hs : packQ (image M y) = packQ s) :
    u.third toy r y = .ok (.round ⟨{ u with upper := Z (32 * (9 - u.i)), kept := r, mine := entry s 3 u.i }, Z 64,
      entry s 3 u.i ++ Z (1568 * (9 - u.i))⟩) := by
  have e (u v : Bytes) : toy.enc u v = (Z 1568, Z 32) := rfl
  have h : xorBytes (Z (64 + 4416)) (Z 64 ++ packQ s) = Z 64 ++ packQ s := xor_zero _ (by simp [packQ_length])
  have n : (9 - u.i) * 64 + 64 + (9 - u.i) * 64 + 64 = 64 * (2 * (9 - u.i) + 1) + 64 := by omega
  rw [Run.third, hm]
  simp only [bind, Except.bind, pure, Except.pure, tag_toy, keyId_toy, pairKey_toy, e, flat_zero, Run.above, hs, hi, Run.hold, mark_toy,
    Board.imagePad, HR_zero, Z_eq, h, List.length_range', hT, entry, ← List.append_assoc, Z_append, n, Nat.mul_comm (9 - u.i) 32,
    Nat.mul_comm (9 - u.i) 1568]
theorem passed : (search i).finish toy [Search.part toy (search i) 0 one.nc] = .ok (.round (held 3 i)) := by
  rw [finish_now toy (search i) one.nc rfl (no_hits values_x),
    third_now (search i).u (search i).r (search i).x (s := t) (M := A) matrix_A rfl rfl (by rw [t]; rfl)]
  simp [search, run, held, sent, listed]
theorem third_reply (a : 1 ≤ i) (b : i ≤ 9) : Run.reply toy (run 3 i) (reply t 3 i) = .ok (.round (held 4 i)) := by
  rw [Run.reply, taken (by omega) a b]
  simp [bind, Except.bind, Run.opening, Run.deal, pure, Except.pure, run, held, Run.hold, sent, listed, entry]
theorem fourth_reply (a : 1 ≤ i) (b : i ≤ 9) : Run.reply toy (run 4 i) (reply t 4 i) = .ok (.certified (Z 64) (sent t 5 i)) := by
  rw [Run.reply, taken (by omega) a b]
  show Run.certify toy _ = _
  obtain ⟨m, em, hm⟩ := grouped (board t 5).view
  have z : le 1 0 = Z 1 := by rw [Z]; rfl
  have s : 32 + 32 * (i - 1) + 32 * (9 - i) + 32 + 1 = 321 := by omega
  have c (u v : Bytes) : closeBox toy u v i (Z 321) = Z 385 := by simp [closeBox, xor_zero]
  have p : (board t (4 + 1)).pub = pub t := rfl
  rw [Run.certify]
  simp only [run, board_d, p, em, bind, Except.bind, Run.deal, HR_zero, Nat.le_refl, if_true, show 3 ≤ 4 from by decide, z, s, c, opened,
    loaded hm a b, identitySign_toy, pure, Except.pure, mark_toy, sent, Z_append]
end Refine.RimeEarned.Witness.Keys.Fixed
