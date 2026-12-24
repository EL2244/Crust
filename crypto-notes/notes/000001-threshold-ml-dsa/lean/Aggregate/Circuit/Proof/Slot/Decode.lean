import Aggregate.Circuit.Proof.Gates.Linear
import Aggregate.Circuit.Proof.Slot.DecodeList

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ

theorem bit_xor (a b : WordExpr) (z : ℕ → W) (i : ℕ) :
    ((a ^^^ b).eval z).getLsbD i = ((a.eval z).getLsbD i ^^ (b.eval z).getLsbD i) := by
  rw [eval_xor, BitVec.getLsbD_xor]

theorem bit_kc (c : W) (z : ℕ → W) (i : ℕ) : ((kc c).eval z).getLsbD i = c.getLsbD i := by rw [eval_kc]

theorem bit_sp (j b : ℕ) (m : W) (z : ℕ → W) (i : ℕ) :
    ((sp j b m).eval z).getLsbD i = ((z j).getLsbD b && m.getLsbD i) := by
  rw [eval_sp]; cases (z j).getLsbD b <;> simp

theorem bit_wd (j : ℕ) (z : ℕ → W) (i : ℕ) : ((wd j).eval z).getLsbD i = (z j).getLsbD i := by rw [eval_wd]

theorem bit_mask (e : WordExpr) (m : W) (z : ℕ → W) (i : ℕ) :
    ((e.mask m).eval z).getLsbD i = ((e.eval z).getLsbD i && m.getLsbD i) := by
  rw [eval_mask, BitVec.getLsbD_and]

def stepS (t : ℕ) (mask : W) (o : WordExpr) : Term → WordExpr
  | .rot word mm r => if mm.getLsbD ((t + 64 - r % 64) % 64) then o ^^^ sp word ((t + 64 - r % 64) % 64) mask else o
  | .spread word bit mm => if mm.getLsbD t then o ^^^ sp word bit mask else o

theorem spreadExpr_eq (e : WordExpr) (t : ℕ) (mask : W) :
    spreadExpr e t mask = e.terms.foldl (stepS t mask) (if e.konst.getLsbD t then kc mask else kc 0) := by
  unfold spreadExpr
  rfl

theorem stepS_bit (t : ℕ) (ht : t < 64) (mask : W) (z : ℕ → W) (o : WordExpr) (term : Term) (i : ℕ) :
    ((stepS t mask o term).eval z).getLsbD i = ((o.eval z).getLsbD i ^^ ((term.eval z).getLsbD t && mask.getLsbD i)) := by
  cases term with
  | rot word mm r =>
    have hb : (t + (64 - r % 64)) % 64 = (t + 64 - r % 64) % 64 := by
      have := Nat.mod_lt r (show 64 > 0 by norm_num); congr 1; omega
    simp only [stepS, Term.eval]
    rw [getLsbD_rotl _ _ _ ht, BitVec.getLsbD_and, hb]
    by_cases h : mm.getLsbD ((t + 64 - r % 64) % 64) = true
    · rw [if_pos h, bit_xor, bit_sp, h, Bool.and_true]
    · rw [if_neg h]
      simp only [Bool.not_eq_true] at h
      simp [h]
  | spread word bit mm =>
    simp only [stepS, Term.eval]
    by_cases h : mm.getLsbD t = true
    · rw [if_pos h, bit_xor, bit_sp]
      cases hz : (z word).getLsbD bit <;> simp [h]
    · rw [if_neg h]
      simp only [Bool.not_eq_true] at h
      cases hz : (z word).getLsbD bit <;> simp [h]

theorem foldl_stepS_bit (t : ℕ) (ht : t < 64) (mask : W) (z : ℕ → W) (i : ℕ) :
    ∀ (l : List Term) (o : WordExpr), ((l.foldl (stepS t mask) o).eval z).getLsbD i =
      ((o.eval z).getLsbD i ^^ ((evalTerms z l).getLsbD t && mask.getLsbD i))
  | [], o => by simp [evalTerms]
  | term :: l, o => by
      rw [List.foldl_cons, foldl_stepS_bit t ht mask z i l, stepS_bit t ht, evalTerms, BitVec.getLsbD_xor]
      cases (o.eval z).getLsbD i <;> cases (term.eval z).getLsbD t <;> cases (evalTerms z l).getLsbD t <;>
        cases mask.getLsbD i <;> rfl

theorem bit_spreadExpr (e : WordExpr) (t : ℕ) (ht : t < 64) (mask : W) (z : ℕ → W) (i : ℕ) :
    ((spreadExpr e t mask).eval z).getLsbD i = (((e.eval z).getLsbD t) && mask.getLsbD i) := by
  have he : (e.eval z).getLsbD t = (e.konst.getLsbD t ^^ (evalTerms z e.terms).getLsbD t) := by
    unfold WordExpr.eval; rw [BitVec.getLsbD_xor]
  rw [spreadExpr_eq, foldl_stepS_bit t ht, he]
  by_cases hk : e.konst.getLsbD t = true
  · rw [if_pos hk, hk, bit_kc]
    cases (evalTerms z e.terms).getLsbD t <;> cases mask.getLsbD i <;> rfl
  · rw [if_neg hk]
    simp only [Bool.not_eq_true] at hk
    rw [hk, bit_kc]
    cases (evalTerms z e.terms).getLsbD t <;> cases mask.getLsbD i <;> simp

theorem bit_foldl_xor (z : ℕ → W) (i : ℕ) : ∀ (l : List WordExpr) (o : WordExpr),
    ((l.foldl (· ^^^ ·) o).eval z).getLsbD i = l.foldl (fun b e => b ^^ (e.eval z).getLsbD i) ((o.eval z).getLsbD i)
  | [], o => rfl
  | e :: l, o => by rw [List.foldl_cons, bit_foldl_xor z i l, List.foldl_cons, bit_xor]

theorem bit_xorL (z : ℕ → W) (l : List WordExpr) (i : ℕ) :
    ((xorL l).eval z).getLsbD i = l.foldl (fun b e => b ^^ (e.eval z).getLsbD i) false := by
  rw [xorL, bit_foldl_xor, bit_kc]; simp

theorem bit_view0 (j : ℕ) (m : W) (z : ℕ → W) (i : ℕ) : ((view j m 0).eval z).getLsbD i = ((z j).getLsbD i && m.getLsbD i) := by
  simp [view, eval_rot, eval_mask, rotl_zero_r, BitVec.getLsbD_and]

theorem dW_ok (j : ℕ) (m : W) (a b r : WordExpr) (z : ℕ → W) (h : (dW j m a b r).Ok z) (i : ℕ) (hm : m.getLsbD i = true) :
    (z j).getLsbD i = ((((a.eval z).getLsbD i) && ((b.eval z).getLsbD i)) ^^ (r.eval z).getLsbD i) := by
  have := congrArg (fun v => BitVec.getLsbD v i) h
  simp only [dW, pushW] at this
  rw [BitVec.getLsbD_and, bit_mask, bit_mask, bit_mask, bit_xor, bit_view0, hm] at this
  simp only [Bool.and_true] at this
  rw [this]
  cases (z j).getLsbD i <;> cases (r.eval z).getLsbD i <;> rfl

section Facts
variable (z : ℕ → W)

structure DecOk : Prop where
  q : ∀ k < 4, (qAnd k).Ok z
  hi : ∀ x < 3, ∀ y < 3, (hiAnd x y).Ok z
  row : ∀ y < 3, (hiRow y).Ok z
  col : ∀ x < 4, (hiCol x).Ok z
  s1 : ∀ x < 3, (s1And x).Ok z
  lo : ∀ grp < 25, (loAnd grp).Ok z
  pr : ∀ w < 16, ∀ grp < 25, (prAnd w grp).Ok z
  lin : ∀ k < 8, (linAnd k).Ok z

theorem decOk_of (h : ∀ x ∈ decodeList, x.Ok z) : DecOk z where
  q k hk := by
    apply h
    unfold decodeList
    interval_cases k
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right; simp
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right; simp
    · repeat apply List.mem_append_left
      simp
    · repeat apply List.mem_append_left
      simp
  hi x hx y hy := by
    apply h
    unfold decodeList
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_map.2 ⟨x + 3 * y, List.mem_range.2 (by omega), ?_⟩
    congr 1 <;> omega
  row y hy := by
    apply h
    unfold decodeList
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩
  col x hx := by
    apply h
    unfold decodeList
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩
  s1 x hx := by
    apply h
    unfold decodeList
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩
  lo grp hg := by
    apply h
    unfold decodeList
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.2 ⟨grp, List.mem_range.2 hg, rfl⟩
  pr w hw grp hg := by
    apply h
    unfold decodeList
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_append_left _ (List.mem_map.2 ⟨grp, List.mem_range.2 hg, rfl⟩)⟩
  lin k hk := by
    apply h
    unfold decodeList
    by_cases h7 : k = 7
    · subst h7; apply List.mem_append_right; simp
    · apply List.mem_append_left
      apply List.mem_append_right
      refine List.mem_flatMap.2 ⟨2 * k + 2, List.mem_range.2 (by omega), List.mem_append_right _ ?_⟩
      rw [if_pos (by omega), show (2 * k + 2) / 2 - 1 = k by omega]
      simp

end Facts

section Onehot
variable (z : ℕ → W)

def pb (b t : ℕ) : Bool := (z (pW b)).getLsbD t

theorem on49_bit (t : ℕ) (ht : t < 49) : on49.getLsbD t = true := by
  rw [on49, getLsbD_low _ _ (by norm_num)]; simp [ht]

theorem q_bit (h : DecOk z) (k : ℕ) (hk : k < 4) (t : ℕ) (ht : t < 49) :
    (z (qW k)).getLsbD t = (pb z (2 * k) t && pb z (2 * k + 1) t) := by
  rw [dW_ok _ _ _ _ _ z (h.q k hk) t (on49_bit t ht), bit_wd, bit_wd, bit_kc]
  simp [pb]

def ohV (k x t : ℕ) : Bool := decide ((pb z (2 * k) t).toNat + 2 * (pb z (2 * k + 1) t).toNat = x)

theorem oh_bit (h : DecOk z) (k : ℕ) (hk : k < 4) (x : ℕ) (hx : x < 4) (t : ℕ) (ht : t < 49) :
    ((oh k x).eval z).getLsbD t = ohV z k x t := by
  have hq := q_bit z h k hk t ht
  simp only [pb] at hq
  unfold oh onehot2 ohV pb
  interval_cases x <;>
  · simp only [bit_mask, bit_xor, bit_kc, bit_wd, on49_bit t ht, Bool.and_true, hq]
    cases (z (pW (2 * k))).getLsbD t <;> cases (z (pW (2 * k + 1))).getLsbD t <;> simp

theorem hi_bit (h : DecOk z) (hh : ℕ) (hhl : hh < 16) (t : ℕ) (ht : t < 49) :
    (z (hiW hh)).getLsbD t = (ohV z 2 (hh % 4) t && ohV z 3 (hh / 4) t) := by
  have base : ∀ x < 3, ∀ y < 3, (z (hiW (x + 4 * y))).getLsbD t = (ohV z 2 x t && ohV z 3 y t) := by
    intro x hx y hy
    rw [dW_ok _ _ _ _ _ z (h.hi x hx y hy) t (on49_bit t ht), oh_bit z h 2 (by norm_num) x (by omega) t ht,
      oh_bit z h 3 (by norm_num) y (by omega) t ht, bit_kc]
    simp
  have hr : ∀ y < 3, (z (hiW (3 + 4 * y))).getLsbD t = (ohV z 2 3 t && ohV z 3 y t) := by
    intro y hy
    have b0 := base 0 (by norm_num) y hy
    have b1 := base 1 (by norm_num) y hy
    have b2 := base 2 (by norm_num) y hy
    simp only [zero_add] at b0
    rw [dW_ok _ _ _ _ _ z (h.row y hy) t (on49_bit t ht)]
    simp only [bit_kc, bit_xor, bit_wd]
    rw [oh_bit z h 3 (by norm_num) y (by omega) t ht, b0, b1, b2]
    unfold ohV
    cases pb z 4 t <;> cases pb z 5 t <;> cases pb z 6 t <;> cases pb z 7 t <;> simp
  have hc : ∀ x < 4, (z (hiW (x + 12))).getLsbD t = (ohV z 2 x t && ohV z 3 3 t) := by
    intro x hx
    rw [dW_ok _ _ _ _ _ z (h.col x hx) t (on49_bit t ht)]
    simp only [bit_kc, bit_xor, bit_wd]
    rw [oh_bit z h 2 (by norm_num) x hx t ht]
    have e0 : (z (hiW x)).getLsbD t = (ohV z 2 x t && ohV z 3 0 t) := by
      rcases (show x < 3 ∨ x = 3 by omega) with hx3 | rfl
      · have := base x hx3 0 (by norm_num); simpa using this
      · have := hr 0 (by norm_num); simpa using this
    have e1 : (z (hiW (x + 4))).getLsbD t = (ohV z 2 x t && ohV z 3 1 t) := by
      rcases (show x < 3 ∨ x = 3 by omega) with hx3 | rfl
      · have := base x hx3 1 (by norm_num); simpa using this
      · have := hr 1 (by norm_num); simpa [show (3 : ℕ) + 4 = 7 by rfl] using this
    have e2 : (z (hiW (x + 8))).getLsbD t = (ohV z 2 x t && ohV z 3 2 t) := by
      rcases (show x < 3 ∨ x = 3 by omega) with hx3 | rfl
      · have := base x hx3 2 (by norm_num); simpa using this
      · have := hr 2 (by norm_num); simpa using this
    rw [e0, e1, e2]
    unfold ohV
    cases pb z 4 t <;> cases pb z 5 t <;> cases pb z 6 t <;> cases pb z 7 t <;> simp
  rcases (show hh % 4 < 3 ∧ hh / 4 < 3 ∨ hh % 4 = 3 ∧ hh / 4 < 3 ∨ hh / 4 = 3 by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
  · have := base (hh % 4) h1 (hh / 4) h2
    rwa [show hh % 4 + 4 * (hh / 4) = hh by omega] at this
  · have := hr (hh / 4) h2
    rw [show 3 + 4 * (hh / 4) = hh by omega] at this
    rw [h1]; exact this
  · have := hc (hh % 4) (Nat.mod_lt _ (by norm_num))
    rw [show hh % 4 + 12 = hh by omega] at this
    rw [h3]; exact this

end Onehot

section LowNibble
variable (z : ℕ → W)

def sgV (sg t : ℕ) : Bool := if sg = 1 then pb z 8 t else !pb z 8 t

theorem s1E_bit (h : DecOk z) (x : ℕ) (hx : x < 4) (t : ℕ) (ht : t < 49) :
    ((s1E x).eval z).getLsbD t = (ohV z 0 x t && pb z 8 t) := by
  have hs : ∀ x < 3, (z (s1W x)).getLsbD t = (ohV z 0 x t && pb z 8 t) := by
    intro x hx
    rw [dW_ok _ _ _ _ _ z (h.s1 x hx) t (on49_bit t ht), oh_bit z h 0 (by norm_num) x (by omega) t ht, bit_wd, bit_kc]
    simp [pb]
  unfold s1E
  split_ifs with h3
  · rw [bit_view0, hs x h3, on49_bit t ht, Bool.and_true]
  · have : x = 3 := by omega
    subst this
    simp only [bit_xor, bit_wd, bit_view0, on49_bit t ht, Bool.and_true, hs 0 (by norm_num), hs 1 (by norm_num),
      hs 2 (by norm_num)]
    unfold ohV pb
    cases (z (pW 0)).getLsbD t <;> cases (z (pW 1)).getLsbD t <;> cases (z (pW 8)).getLsbD t <;> simp

theorem ohS_bit (h : DecOk z) (x : ℕ) (hx : x < 4) (sg : ℕ) (t : ℕ) (ht : t < 49) :
    ((ohS x sg).eval z).getLsbD t = (ohV z 0 x t && sgV z sg t) := by
  unfold ohS sgV
  split_ifs with h1
  · exact s1E_bit z h x hx t ht
  · rw [bit_xor, oh_bit z h 0 (by norm_num) x hx t ht, s1E_bit z h x hx t ht]
    cases ohV z 0 x t <;> cases pb z 8 t <;> rfl

end LowNibble

theorem u_rot_bit : ∀ r ∈ [0, 2], ∀ j < 64, (uMask.rotateLeft r).getLsbD j = decide (2 ≤ (j + 64 - r) % 64 % 4) := by
  decide +kernel

theorem mx_rot_bit : ∀ r ∈ [0, 2], ∀ k < 8, ∀ j < 64, ((mxM (k / 2) (k % 2)).rotateLeft r).getLsbD j =
    (decide (2 ≤ (j + 64 - r) % 64 % 4) && decide (k = 2 * ((j + 64 - r) % 64 / 4 % 4) + ((j + 64 - r) % 64 % 4 - 2))) := by
  decide +kernel

theorem my_rot_bit : ∀ r ∈ [0, 2], ∀ y < 4, ∀ j < 64, ((myM y).rotateLeft r).getLsbD j =
    (decide (2 ≤ (j + 64 - r) % 64 % 4) && decide (y = (j + 64 - r) % 64 / 16)) := by
  decide +kernel

theorem ones_bit (j : ℕ) (hj : j < 64) : ones.getLsbD j = true := by
  unfold ones; rw [BitVec.getLsbD_allOnes]; simp [hj]

def xorR (f : ℕ → Bool) (n : ℕ) : Bool := (List.range n).foldl (fun b k => b ^^ f k) false

theorem xorR_succ (f : ℕ → Bool) (n : ℕ) : xorR f (n + 1) = (xorR f n ^^ f n) := by
  unfold xorR; rw [List.range_succ, List.foldl_append]; rfl

theorem xorR_pick (g : ℕ → Bool) (K : ℕ) : ∀ n, xorR (fun k => g k && decide (k = K)) n = (decide (K < n) && g K)
  | 0 => by simp [xorR]
  | n + 1 => by
      rw [xorR_succ, xorR_pick g K n]
      by_cases h : n = K
      · subst h; simp
      · by_cases h2 : K < n
        · simp [h, h2, show K < n + 1 by omega]
        · simp [h, h2, show ¬ K < n + 1 by omega]

theorem foldl_congr' {α β : Type} {f g : β → α → β} : ∀ {l : List α} {b : β}, (∀ b, ∀ a ∈ l, f b a = g b a) →
    l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
      simp only [List.foldl_cons]
      rw [h b a (by simp)]
      exact foldl_congr' fun b a ha => h b a (by simp [ha])

theorem xorR_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ k < n, f k = g k) : xorR f n = xorR g n := by
  unfold xorR
  exact foldl_congr' fun b k hk => by rw [h k (List.mem_range.1 hk)]

section Bits
variable (z : ℕ → W)

def bitL (i : ℕ) (l : List WordExpr) : Bool := l.foldl (fun b e => b ^^ (e.eval z).getLsbD i) false

theorem foldl_xor_start (i : ℕ) : ∀ (l : List WordExpr) (b : Bool),
    l.foldl (fun b e => b ^^ (e.eval z).getLsbD i) b = (b ^^ bitL z i l)
  | [], b => by simp [bitL]
  | e :: l, b => by
      simp only [List.foldl_cons, bitL]
      rw [foldl_xor_start i l, foldl_xor_start i l (false ^^ _)]
      cases b <;> simp

theorem bitL_append (i : ℕ) (a b : List WordExpr) : bitL z i (a ++ b) = (bitL z i a ^^ bitL z i b) := by
  unfold bitL; rw [List.foldl_append, foldl_xor_start z i b]; rfl

theorem bitL_map_range (i : ℕ) (f : ℕ → WordExpr) : ∀ n, bitL z i ((List.range n).map f) = xorR (fun k => ((f k).eval z).getLsbD i) n
  | 0 => by simp [bitL, xorR]
  | n + 1 => by rw [List.range_succ, List.map_append, bitL_append, bitL_map_range i f n, xorR_succ]; simp [bitL]

end Bits

section LO
variable (z : ℕ → W)

def loV (i t : ℕ) : Bool := ohV z 0 (i / 4 % 4) t && sgV z (i % 4 - 2) t && ohV z 1 (i / 16) t

theorem loA_step (h : DecOk z) (t r : ℕ) (ht : t < 49) (hr : r ∈ [0, 2]) (j : ℕ) (hj : j < 64) :
    bitL z j ((List.range 8).map fun k => spreadExpr (ohS (k / 2) (k % 2)) t ((mxM (k / 2) (k % 2)).rotateLeft r)) =
    (decide (2 ≤ (j + 64 - r) % 64 % 4) &&
      (ohV z 0 ((j + 64 - r) % 64 / 4 % 4) t && sgV z ((j + 64 - r) % 64 % 4 - 2) t)) := by
  rw [bitL_map_range]
  have e : ∀ k < 8, ((spreadExpr (ohS (k / 2) (k % 2)) t ((mxM (k / 2) (k % 2)).rotateLeft r)).eval z).getLsbD j =
      (decide (2 ≤ (j + 64 - r) % 64 % 4) && ((ohV z 0 (k / 2) t && sgV z (k % 2) t) &&
        decide (k = 2 * ((j + 64 - r) % 64 / 4 % 4) + ((j + 64 - r) % 64 % 4 - 2)))) := by
    intro k hk
    rw [bit_spreadExpr _ _ (by omega), ohS_bit z h _ (by omega) _ t ht, mx_rot_bit r hr k hk j hj]
    cases decide (2 ≤ (j + 64 - r) % 64 % 4) <;> simp
  rw [xorR_congr e]
  by_cases hc : 2 ≤ (j + 64 - r) % 64 % 4
  · simp only [hc, decide_true, Bool.true_and]
    rw [xorR_pick (fun k => ohV z 0 (k / 2) t && sgV z (k % 2) t)]
    have hK : 2 * ((j + 64 - r) % 64 / 4 % 4) + ((j + 64 - r) % 64 % 4 - 2) < 8 := by omega
    simp only [hK, decide_true, Bool.true_and]
    rw [show (2 * ((j + 64 - r) % 64 / 4 % 4) + ((j + 64 - r) % 64 % 4 - 2)) / 2 = (j + 64 - r) % 64 / 4 % 4 by omega,
      show (2 * ((j + 64 - r) % 64 / 4 % 4) + ((j + 64 - r) % 64 % 4 - 2)) % 2 = (j + 64 - r) % 64 % 4 - 2 by omega]
  · simp only [hc, decide_false, Bool.false_and]
    rfl

theorem loB_step (h : DecOk z) (t r : ℕ) (ht : t < 49) (hr : r ∈ [0, 2]) (j : ℕ) (hj : j < 64) :
    bitL z j ((List.range 4).map fun y => spreadExpr (oh 1 y) t ((myM y).rotateLeft r)) =
    (decide (2 ≤ (j + 64 - r) % 64 % 4) && ohV z 1 ((j + 64 - r) % 64 / 16) t) := by
  rw [bitL_map_range]
  have e : ∀ y < 4, ((spreadExpr (oh 1 y) t ((myM y).rotateLeft r)).eval z).getLsbD j =
      (decide (2 ≤ (j + 64 - r) % 64 % 4) && (ohV z 1 y t && decide (y = (j + 64 - r) % 64 / 16))) := by
    intro y hy
    rw [bit_spreadExpr _ _ (by omega), oh_bit z h 1 (by norm_num) y hy t ht, my_rot_bit r hr y hy j hj]
    cases decide (2 ≤ (j + 64 - r) % 64 % 4) <;> cases ohV z 1 y t <;> simp
  rw [xorR_congr e]
  by_cases hc : 2 ≤ (j + 64 - r) % 64 % 4
  · simp only [hc, decide_true, Bool.true_and]
    rw [xorR_pick (fun y => ohV z 1 y t)]
    have hK : (j + 64 - r) % 64 / 16 < 4 := by omega
    simp only [hK, decide_true, Bool.true_and]
  · simp only [hc, decide_false, Bool.false_and]
    rfl

theorem bitL_flatMap_two (i : ℕ) (g : ℕ × ℕ → List WordExpr) (a b : ℕ × ℕ) :
    bitL z i ([a, b].flatMap g) = (bitL z i (g a) ^^ bitL z i (g b)) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [bitL_append]

theorem bitL_flatMap_one (i : ℕ) (g : ℕ × ℕ → List WordExpr) (a : ℕ × ℕ) : bitL z i ([a].flatMap g) = bitL z i (g a) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem zero_bit (i : ℕ) : (0 : W).getLsbD i = false := by simp

theorem lo_bit (h : DecOk z) (grp : ℕ) (hg : grp < 25) (i : ℕ) (hi : i < 64) (hu : 2 ≤ i % 4) :
    (z (loW grp)).getLsbD i = loV z i (2 * grp) ∧
    (grp < 24 → (z (loW grp)).getLsbD ((i + 2) % 64) = loV z i (2 * grp + 1)) := by
  have hA : ∀ j, ((loA grp).eval z).getLsbD j = bitL z j ((grpSteps grp).flatMap fun tr =>
      (List.range 8).map fun k => spreadExpr (ohS (k / 2) (k % 2)) tr.1 ((mxM (k / 2) (k % 2)).rotateLeft tr.2)) :=
    fun j => by unfold loA; rw [bit_xorL]; rfl
  have hB : ∀ j, ((loB grp).eval z).getLsbD j = bitL z j ((grpSteps grp).flatMap fun tr =>
      (List.range 4).map fun y => spreadExpr (oh 1 y) tr.1 ((myM y).rotateLeft tr.2)) :=
    fun j => by unfold loB; rw [bit_xorL]; rfl
  have i0 : (i + 64 - 0) % 64 = i := by omega
  have i2 : (i + 64 - 2) % 64 % 4 < 2 := by omega
  have j0 : (((i + 2) % 64) + 64 - 0) % 64 % 4 < 2 := by omega
  have j2 : (((i + 2) % 64) + 64 - 2) % 64 = i := by omega
  have nd : ∀ n : ℕ, n < 2 → decide (2 ≤ n) = false := fun n hn => by simp; omega
  have hm : ∀ j < 64, grp < 24 → (loM grp).getLsbD j = true := fun j hj h24 => by
    unfold loM; rw [if_pos h24]; exact ones_bit j hj
  refine ⟨?_, fun h24 => ?_⟩
  · have hm0 : (loM grp).getLsbD i = true := by
      by_cases h24 : grp < 24
      · exact hm i hi h24
      · unfold loM; rw [if_neg h24]
        have := u_rot_bit 0 (by simp) i hi
        rw [i0, rotl_zero_r] at this
        rw [this]; simpa using hu
    rw [dW_ok _ _ _ _ _ z (h.lo grp hg) i hm0, bit_kc, zero_bit, Bool.xor_false, hA, hB]
    unfold grpSteps
    split_ifs with h24
    · rw [bitL_flatMap_two, bitL_flatMap_two]
      simp only
      rw [loA_step z h _ 0 (by omega) (by simp) i hi, loA_step z h _ 2 (by omega) (by simp) i hi,
        loB_step z h _ 0 (by omega) (by simp) i hi, loB_step z h _ 2 (by omega) (by simp) i hi, i0, nd _ i2]
      simp only [decide_eq_true hu, Bool.true_and, Bool.false_and, Bool.xor_false, loV]
    · rw [bitL_flatMap_one, bitL_flatMap_one]
      simp only
      have hg24 : grp = 24 := by omega
      subst hg24
      rw [loA_step z h _ 0 (by norm_num) (by simp) i hi, loB_step z h _ 0 (by norm_num) (by simp) i hi, i0]
      simp only [decide_eq_true hu, Bool.true_and, loV]
  · have hj : (i + 2) % 64 < 64 := Nat.mod_lt _ (by norm_num)
    rw [dW_ok _ _ _ _ _ z (h.lo grp hg) _ (hm _ hj h24), bit_kc, zero_bit, Bool.xor_false, hA, hB]
    unfold grpSteps
    rw [if_pos h24, bitL_flatMap_two, bitL_flatMap_two]
    simp only
    rw [loA_step z h _ 0 (by omega) (by simp) _ hj, loA_step z h _ 2 (by omega) (by simp) _ hj,
      loB_step z h _ 0 (by omega) (by simp) _ hj, loB_step z h _ 2 (by omega) (by simp) _ hj, j2, nd _ j0]
    simp only [decide_eq_true hu, Bool.true_and, Bool.false_and, Bool.false_xor, loV]

end LO

section Sums
variable (z : ℕ → W)

theorem bitL_map_two {α : Type} (i : ℕ) (f : α → WordExpr) (a b : α) :
    bitL z i ([a, b].map f) = (((f a).eval z).getLsbD i ^^ ((f b).eval z).getLsbD i) := by
  simp [bitL]

theorem bitL_map_one {α : Type} (i : ℕ) (f : α → WordExpr) (a : α) : bitL z i ([a].map f) = ((f a).eval z).getLsbD i := by
  simp [bitL]

theorem prA_bit (w grp : ℕ) (hg : grp < 25) (i : ℕ) (hi : i < 64) (hu : 2 ≤ i % 4) :
    ((prA w grp).eval z).getLsbD i = (z (hiW w)).getLsbD (2 * grp) ∧
    ((prA w grp).eval z).getLsbD ((i + 2) % 64) = (decide (grp < 24) && (z (hiW w)).getLsbD (2 * grp + 1)) := by
  have i0 : (i + 64 - 0) % 64 = i := by omega
  have i2 : (i + 64 - 2) % 64 % 4 < 2 := by omega
  have hj : (i + 2) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have j0 : (((i + 2) % 64) + 64 - 0) % 64 % 4 < 2 := by omega
  have j2 : (((i + 2) % 64) + 64 - 2) % 64 = i := by omega
  have nd : ∀ n : ℕ, n < 2 → decide (2 ≤ n) = false := fun n hn => by simp; omega
  have hP : ∀ j, ((prA w grp).eval z).getLsbD j = bitL z j ((grpSteps grp).map fun tr => sp (hiW w) tr.1 (uMask.rotateLeft tr.2)) :=
    fun j => by unfold prA; rw [bit_xorL]; rfl
  rw [hP, hP]
  unfold grpSteps
  split_ifs with h24
  · rw [bitL_map_two, bitL_map_two]
    simp only [bit_sp]
    rw [u_rot_bit 0 (by simp) i hi, u_rot_bit 2 (by simp) i hi, u_rot_bit 0 (by simp) _ hj, u_rot_bit 2 (by simp) _ hj,
      i0, j2, nd _ i2, nd _ j0, decide_eq_true hu]
    simp [h24]
  · rw [bitL_map_one, bitL_map_one]
    simp only [bit_sp]
    rw [u_rot_bit 0 (by simp) i hi, u_rot_bit 0 (by simp) _ hj, i0, nd _ j0, decide_eq_true hu]
    have : grp = 24 := by omega
    subst this
    simp

theorem sum_bit (h : DecOk z) (w : ℕ) (hw : w < 16) (j : ℕ) (hj : j < 64) :
    ∀ g < 25, (z (prW w g)).getLsbD j =
      xorR (fun g' => ((prA w g').eval z).getLsbD j && (z (loW g')).getLsbD j) (g + 1)
  | 0, _ => by
      rw [dW_ok _ _ _ _ _ z (h.pr w hw 0 (by norm_num)) j (ones_bit j hj)]
      simp [xorR, bit_wd]
  | g + 1, hg => by
      rw [dW_ok _ _ _ _ _ z (h.pr w hw (g + 1) hg) j (ones_bit j hj), xorR_succ, ← sum_bit h w hw j hj g (by omega)]
      simp only [bit_wd, show g + 1 - 1 = g by omega, if_neg (show g + 1 ≠ 0 by omega)]
      cases ((prA w (g + 1)).eval z).getLsbD j <;> cases (z (loW (g + 1))).getLsbD j <;> cases (z (prW w g)).getLsbD j <;> rfl

theorem tgE_bit (w : ℕ) (j : ℕ) (hj : j < 64) :
    ((tgE w).eval z).getLsbD j = (decide (2 ≤ j % 4) &&
      ((z (cBase + w)).getLsbD j ^^ (z (prW w 24)).getLsbD j ^^ (z (prW w 24)).getLsbD ((j + 2) % 64))) := by
  have hj2 : (j + 2) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have u0 := u_rot_bit 0 (by simp) j hj
  have u2 := u_rot_bit 2 (by simp) _ hj2
  rw [rotl_zero_r, show (j + 64 - 0) % 64 = j by omega] at u0
  rw [show ((j + 2) % 64 + 64 - 2) % 64 = j by omega] at u2
  unfold tgE
  simp only [bit_xor, bit_mask, bit_wd, eval_rot, eval_mask, eval_wd]
  rw [show ((0 : ℤ) % 64).toNat = 0 by rfl, show ((-2 : ℤ) % 64).toNat = 62 by rfl, rotl_zero_r,
    getLsbD_rotl _ _ _ hj, show (j + (64 - 62 % 64)) % 64 = (j + 2) % 64 by omega]
  simp only [BitVec.getLsbD_and, u0, u2]
  cases decide (2 ≤ j % 4) <;> simp

theorem lin_bits (h : DecOk z) (k : ℕ) (hk : k < 8) (i : ℕ) (hi : i < 64) (hu : 2 ≤ i % 4) :
    (z (cBase + 2 * k)).getLsbD i = ((z (prW (2 * k) 24)).getLsbD i ^^ (z (prW (2 * k) 24)).getLsbD ((i + 2) % 64)) ∧
    (z (cBase + (2 * k + 1))).getLsbD i =
      ((z (prW (2 * k + 1) 24)).getLsbD i ^^ (z (prW (2 * k + 1) 24)).getLsbD ((i + 2) % 64)) := by
  have hz : ∀ j < 64, ((tgE (2 * k) ^^^ (tgE (2 * k + 1)).rot 2).eval z).getLsbD j = false := by
    intro j hj
    have := congrArg (fun v => BitVec.getLsbD v j) (h.lin k hk)
    simp only [linAnd, pushW, AndW.Ok, eval_mask, eval_kc, BitVec.getLsbD_and, ones_bit j hj, Bool.and_true] at this
    rw [← this]; simp
  have rot2 : ∀ e : WordExpr, ∀ j < 64, ((e.rot 2).eval z).getLsbD j = (e.eval z).getLsbD ((j + 62) % 64) := by
    intro e j hj
    rw [eval_rot, show ((2 : ℤ) % 64).toNat = 2 by rfl, getLsbD_rotl _ _ _ hj, show (j + (64 - 2 % 64)) % 64 = (j + 62) % 64 by omega]
  have hj : (i + 2) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have a := hz i hi
  have b := hz _ hj
  rw [bit_xor, rot2 _ i hi, tgE_bit z _ i hi, tgE_bit z _ _ (Nat.mod_lt _ (by norm_num))] at a
  rw [bit_xor, rot2 _ _ hj, tgE_bit z _ _ hj, show ((i + 2) % 64 + 62) % 64 = i by omega, tgE_bit z _ i hi] at b
  have n1 : decide (2 ≤ (i + 62) % 64 % 4) = false := by simp; omega
  have n2 : decide (2 ≤ (i + 2) % 64 % 4) = false := by simp; omega
  rw [n1, decide_eq_true hu] at a
  rw [n2, decide_eq_true hu] at b
  simp only [Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor] at a b
  constructor
  · revert a; cases (z (cBase + 2 * k)).getLsbD i <;> cases (z (prW (2 * k) 24)).getLsbD i <;>
      cases (z (prW (2 * k) 24)).getLsbD ((i + 2) % 64) <;> simp
  · revert b; cases (z (cBase + (2 * k + 1))).getLsbD i <;> cases (z (prW (2 * k + 1) 24)).getLsbD i <;>
      cases (z (prW (2 * k + 1) 24)).getLsbD ((i + 2) % 64) <;> simp

end Sums

section Final
variable (z : ℕ → W)

theorem xorR_split (f : ℕ → Bool) : ∀ m, xorR f (2 * m + 1) = (xorR (fun g => f (2 * g)) (m + 1) ^^ xorR (fun g => f (2 * g + 1)) m)
  | 0 => by simp [xorR]
  | m + 1 => by
      have e1 : xorR f (2 * (m + 1) + 1) = ((xorR f (2 * m + 1) ^^ f (2 * m + 1)) ^^ f (2 * m + 1 + 1)) := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, xorR_succ, xorR_succ]
      have e2 : xorR (fun g => f (2 * g)) (m + 1 + 1) = (xorR (fun g => f (2 * g)) (m + 1) ^^ f (2 * m + 1 + 1)) := by
        rw [xorR_succ]; rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      have e3 : xorR (fun g => f (2 * g + 1)) (m + 1) = (xorR (fun g => f (2 * g + 1)) m ^^ f (2 * m + 1)) := xorR_succ _ _
      rw [e1, xorR_split f m, e2, e3]
      generalize xorR (fun g => f (2 * g)) (m + 1) = A
      generalize xorR (fun g => f (2 * g + 1)) m = B
      generalize f (2 * m + 1) = c
      generalize f (2 * m + 1 + 1) = d
      cases A <;> cases B <;> cases c <;> cases d <;> rfl

theorem target_bit (h : DecOk z) (w : ℕ) (hw : w < 16) (i : ℕ) (hi : i < 64) (hu : 2 ≤ i % 4) :
    (z (cBase + w)).getLsbD i = xorR (fun t => (z (hiW w)).getLsbD t && loV z i t) 49 := by
  have hj : (i + 2) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hT : (z (cBase + w)).getLsbD i = ((z (prW w 24)).getLsbD i ^^ (z (prW w 24)).getLsbD ((i + 2) % 64)) := by
    rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
    · exact (lin_bits z h k (by omega) i hi hu).1
    · exact (lin_bits z h k (by omega) i hi hu).2
  have hE : (z (prW w 24)).getLsbD i = xorR (fun g => (z (hiW w)).getLsbD (2 * g) && loV z i (2 * g)) 25 := by
    rw [sum_bit z h w hw i hi 24 (by norm_num)]
    exact xorR_congr fun g hg => by rw [(prA_bit z w g hg i hi hu).1, (lo_bit z h g hg i hi hu).1]
  have hO : (z (prW w 24)).getLsbD ((i + 2) % 64) = xorR (fun g => (z (hiW w)).getLsbD (2 * g + 1) && loV z i (2 * g + 1)) 24 := by
    rw [sum_bit z h w hw _ hj 24 (by norm_num), xorR_succ]
    rw [(prA_bit z w 24 (by norm_num) i hi hu).2]
    simp only [show ¬ (24 < 24) by omega, decide_false, Bool.false_and, Bool.xor_false]
    exact xorR_congr fun g hg => by
      rw [(prA_bit z w g (by omega) i hi hu).2, (lo_bit z h g (by omega) i hi hu).2 hg, decide_eq_true hg, Bool.true_and]
  rw [hT, hE, hO, show (49 : ℕ) = 2 * 24 + 1 by norm_num, xorR_split]

def posOf (t : ℕ) : ℕ := ∑ b : Fin 8, if (z (240 + b)).getLsbD t then 2 ^ (b : ℕ) else 0

theorem if_pow (c : Bool) (k : ℕ) : (if c = true then 2 ^ k else 0) = c.toNat * 2 ^ k := by cases c <;> simp

theorem term_eq (h : DecOk z) (n : ℕ) (hn : n < 256) (sg : ℕ) (hsg : sg < 2) (t : ℕ) (ht : t < 49) :
    ((z (hiW (n / 16))).getLsbD t && loV z (4 * (n % 16) + 2 + sg) t) =
      decide (posOf z t = n ∧ pb z 8 t = decide (sg = 1)) := by
  rw [hi_bit z h _ (by omega) t ht]
  have hpos : posOf z t = ((z 240).getLsbD t).toNat * 2 ^ 0 + ((z 241).getLsbD t).toNat * 2 ^ 1 +
      ((z 242).getLsbD t).toNat * 2 ^ 2 + ((z 243).getLsbD t).toNat * 2 ^ 3 + ((z 244).getLsbD t).toNat * 2 ^ 4 +
      ((z 245).getLsbD t).toNat * 2 ^ 5 + ((z 246).getLsbD t).toNat * 2 ^ 6 + ((z 247).getLsbD t).toNat * 2 ^ 7 := by
    unfold posOf
    rw [Fin.sum_univ_eq_sum_range (fun i => if (z (240 + i)).getLsbD t = true then 2 ^ i else 0) 8]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_pow, zero_add]
  have d1 : (4 * (n % 16) + 2 + sg) / 4 % 4 = n % 4 := by omega
  have d2 : (4 * (n % 16) + 2 + sg) % 4 - 2 = sg := by omega
  have d3 : (4 * (n % 16) + 2 + sg) / 16 = n % 16 / 4 := by omega
  have b0 := Bool.toNat_le ((z 240).getLsbD t)
  have b1 := Bool.toNat_le ((z 241).getLsbD t)
  have b2 := Bool.toNat_le ((z 242).getLsbD t)
  have b3 := Bool.toNat_le ((z 243).getLsbD t)
  have b4 := Bool.toNat_le ((z 244).getLsbD t)
  have b5 := Bool.toNat_le ((z 245).getLsbD t)
  have b6 := Bool.toNat_le ((z 246).getLsbD t)
  have b7 := Bool.toNat_le ((z 247).getLsbD t)
  unfold loV ohV sgV
  rw [d1, d2, d3, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hpos]
  rcases (show sg = 0 ∨ sg = 1 by omega) with rfl | rfl <;>
  rcases Bool.eq_false_or_eq_true (pb z 8 t) with hs | hs <;>
  · simp only [hs, Nat.zero_ne_one, if_false, if_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false, decide_true, decide_false, and_true, and_false, true_and, false_and, iff_false, not_and]
    all_goals (simp only [pb, pW, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]; omega)

theorem decode_xor (h : ∀ x ∈ decodeList, x.Ok z) (n : ℕ) (hn : n < 256) (sg : ℕ) (hsg : sg < 2) :
    (z (cBase + n / 16)).getLsbD (4 * (n % 16) + 2 + sg) =
      xorR (fun t => decide (posOf z t = n ∧ pb z 8 t = decide (sg = 1))) 49 := by
  have hd := decOk_of z h
  rw [target_bit z hd (n / 16) (by omega) _ (by omega) (by omega)]
  exact xorR_congr fun t ht => term_eq z hd n hn sg hsg t ht

end Final

end Aggregate.Circuit.Rounds.Circ.Slot
