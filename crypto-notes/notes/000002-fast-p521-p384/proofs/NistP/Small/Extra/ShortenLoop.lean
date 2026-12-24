import NistP.Small.Extra.ShortenParts
import NistP.Small.Extra.ShortenMath
import NistP.Edge.Sym.WpSound
/-! # shorten ends on numbers below 2^574, and computes its model -/
namespace NistP.Small.Shorten
open NistP.Edge
set_option exponentiation.threshold 700
set_option maxRecDepth 8000

/-- The memory with the two pairs at u and v -/
def laid (m : Mem) (u v : Ptr) (x : Pairs) : Mem :=
  (((m.write u (bytes (le 72 x.u₀))).write { u with off := u.off + 72 } (bytes (le 72 x.u₁))).write v (bytes (le 72 x.v₀))).write { v with off := v.off + 72 } (bytes (le 72 x.v₁))
def Fits (x : Pairs) : Prop := x.u₀ < 2 ^ 574 ∧ x.u₁ < 2 ^ 574 ∧ x.v₀ < 2 ^ 576 ∧ x.v₁ < 2 ^ 576

theorem once {P X body next v m Q J} (h : Wp P X body v m (fun _ v m => Wp P X next v m (fun _ v m => Wp P X (.loop body next) v m Q J) Never) (onTurn (fun _ _ => False) (Jump.leave Q J))) :
    Wp P X (.loop body next) v m Q J :=
  Wp.unroll (h.mono (fun _ _ _ => id) fun j _ _ k => by cases j <;> first | exact k.elim | exact ⟨nofun, k⟩)
set_option hygiene false in
/-- One turn of a loop, up to the next loop -/
macro "round" : tactic => `(tactic| (refine once ?_; edge calls [sub hP, under hP, negative hP, negate hP, length_of hP, bits_at hP, combine hP]))
set_option hygiene false in
macro "on" : tactic => `(tactic| edge calls [sub hP, under hP, negative hP, negate hP, length_of hP, bits_at hP, combine hP])

set_option hygiene false in
/-- The memory within a call -/
local macro "mem% " a:term:max b:term:max c:term:max d:term:max w:term:max : term => `((((((m.write u (bytes (le 72 $a))).write { u with off := u.off + 72 } (bytes (le 72 $b))).write v (bytes (le 72 $c))).write
  { v with off := v.off + 72 } (bytes (le 72 $d))).push ⟨(parts (.ptr u) ++ parts (.ptr v)).toArray, true, 8, none⟩).push ⟨List.toArray $w, true, 8, none⟩)

/-- A difference of small numbers in int, and a test on it -/
theorem diff {a b : ℕ} (ha : a < 1000) (hb : b < 1000) : ∃ z, Op.eval .sub ⟨32, true, false⟩ a b = some z ∧ (b ≤ a → z = a - b) ∧
    ∀ c < 1000, Op.eval .gt ⟨32, true, false⟩ z c = some (decide (b + c < a)).toNat := by
  by_cases h : b ≤ a
  · exact ⟨_, Ar.sub_small (N := 4294967296) rfl ⟨h, by omega⟩, fun _ => rfl, fun c hc => (Ar.gt_small (t := ⟨32, true, false⟩) (N := 4294967296) rfl (by omega)).trans (by congr 3; apply propext; omega)⟩
  · refine ⟨_, Ar.sub_below (N := 4294967296) rfl rfl ⟨by omega, by omega⟩, fun k => absurd k h, fun c hc => ?_⟩
    simp only [Op.eval, Ty.val, true_and]
    rw [if_pos (by omega), if_neg (by omega)]; congr 3; apply propext; omega

set_option hygiene false in
local macro "mem'% " a:term:max b:term:max c:term:max d:term:max w:term:max s:term:max s':term:max t:term:max t':term:max : term =>
  `(((mem% $a $b $c $d $w).push ⟨(bytes (le 8 $s ++ le 8 $s')).toArray, true, 8, none⟩).push ⟨(bytes (le 8 $t ++ le 8 $t')).toArray, true, 8, none⟩)

theorem shifted {x l r : ℕ} (e : x * 2 ^ l % 2 ^ 576 = r) : comb (2 ^ min l 63) x 0 x * 2 ^ (l - 63) % 2 ^ 576 = r := by
  rw [← e, comb, less, zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mul_mod, mul_comm _ x, mul_assoc, ← pow_add]; congr 3; omega
theorem twice {w a b : List Cell} (ha : a.length = 72) (hb : b.length = 72) : splice (splice w 0 a) 0 b = splice w 0 b := by
  simp [splice, ha, hb]
theorem both {w : List Cell} {a b : ℕ} (hw : w.length = 144) : splice (splice w 0 (bytes (le 72 a))) 72 (bytes (le 72 b)) = bytes (le 72 a ++ le 72 b) := by
  simp [splice, bytes_append, List.drop_append, hw]
theorem less_mod (a b : ℕ) : less a (b % 2 ^ 576) = less a b := by rw [less, less, Nat.mod_mod]

set_option hygiene false in
/-- The loop that shifts x, in next[0], by j places; then the state is s. -/
local macro "shifting " a:term:max c:term:max x:term:max s:term:max : tactic => `(tactic| (
  on
  edge_loop (fun z : ℕ × ℕ × ℕ => [(19, .int z.2.1)]) (fun z : ℕ × ℕ × ℕ => mem'% $a b $c d (splice w 0 (bytes (le 72 z.2.2))) 1 0 0 1)
    (fun z => z.1 ≤ j ∧ z.2.2 < 2 ^ 576 ∧ z.2.2 * 2 ^ z.1 % 2 ^ 576 = $x * 2 ^ j % 2 ^ 576 ∧ Op.eval .gt ⟨32, true, false⟩ z.2.1 0 = some (decide (0 < z.1)).toNat ∧ (0 < z.1 → z.2.1 = z.1)) (fun z => z.1)
  · edge_again (j, j, $x)
    all_goals first | exact Ar.gt_small (N := 4294967296) rfl (by omega) | exact fun _ => rfl
  edge_turn ⟨l, z, y⟩ ⟨lj, ly, ey, gt, ez⟩
  edge
  try (refine Opt.intro gt ?_; edge)
  edge_split go
  · obtain rfl := ez go
    have p : (1 <<< if z < 63 then z else 63) % 18446744073709551616 = 2 ^ min z 63 ∧ 2 ^ min z 63 < 2 ^ 64 := by
      have : 2 ^ min z 63 < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two (by omega)
      rw [show (if z < 63 then z else 63) = min z 63 by split <;> omega, Nat.one_shiftLeft]
      exact ⟨Nat.mod_eq_of_lt this, this⟩
    edge
    rw [p.1]
    have p := p.2
    on
    obtain ⟨z', z1, z2, z3⟩ := diff (a := z) (b := 63) (by omega) (by omega)
    try (refine Opt.intro z1 ?_; edge)
    edge_again (z - 63, z', comb (2 ^ min z 63) y 0 y)
    exacts [twice (by simp) (by simp), comb_lt .., shifted ey, (z3 0 (by decide)).trans (by congr 3; apply propext; omega), fun _ => z2 (by omega)]
  obtain rfl : l = 0 := by omega
  rw [pow_zero, mul_one, Nat.mod_eq_of_lt ly] at ey
  on
  rw [ey, less_mod]
  edge_again $s))

set_option maxHeartbeats 2000000 in
/-- STATUS: on numbers below 2^574 shorten ends, writes its two arrays alone and leaves in them what the model gives. -/
theorem loop {P : Program} {X : Outside} {ρ γ} (hP : P.Has text ρ γ) {m : Mem} {u v : Ptr} {h : ℕ} {x : Pairs} (hl : P.Loaded m) (hu : m.room u 144 8 = true) (hv : m.room v 144 8 = true)
    (uv : u.blk ≠ v.blk ∨ u.off + 144 ≤ v.off ∨ v.off + 144 ≤ u.off) (h1 : 63 ≤ h) (h2 : h ≤ 574) (s : Fits x) :
    Ran P X (ρ "curve.c:shorten") [.ptr u, .ptr v, .int h] (laid m u v x) .unset (laid m u v (turns h 400 x)) := by
  unfold laid
  edge_enter hP
  edge
  edge_loop (fun a : ℕ × Pairs × List Cell => [(5, .int (400 - a.1))]) (fun a : ℕ × Pairs × List Cell => mem% a.2.1.u₀ a.2.1.u₁ a.2.1.v₀ a.2.1.v₁ a.2.2)
    (fun a => a.1 ≤ 400 ∧ Fits a.2.1 ∧ a.2.2.length = 144 ∧ turns h a.1 a.2.1 = turns h 400 x) (fun a => a.1)
  · edge_again (400, x, List.replicate 144 .unset)
  edge_turn ⟨n, ⟨a, b, c, d⟩, w⟩ ⟨hn, ⟨ha, hb, hc, hd⟩, hw, e⟩
  dsimp only at ha hb hc hd
  have ha' : a < 2 ^ 576 := ha.trans (by norm_num)
  have hb' : b < 2 ^ 576 := hb.trans (by norm_num)
  on
  edge_split n0
  swap
  · on <;> (obtain rfl : n = 0 := by omega) <;> rw [← e] <;> rfl
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  on
  edge_loop (fun z : ℕ × Pairs × List Cell => [(7, .int z.1)]) (fun z : ℕ × Pairs × List Cell => mem% z.2.1.u₀ z.2.1.u₁ z.2.1.v₀ z.2.1.v₁ z.2.2)
    (fun z => z.2.2.length = 144 ∧ (z.1 = 0 ∧ z.2.1 = ⟨a, b, c, d⟩ ∨ a < b ∧ (z.1 = 1 ∧ z.2.1 = ⟨b, a, c, d⟩ ∨ z.1 = 2 ∧ z.2.1 = ⟨b, a, d, c⟩))) (fun z => 2 - z.1)
  · edge_again (0, ⟨a, b, c, d⟩, w)
  edge_turn ⟨i, y, w⟩ ⟨hw, hy⟩
  on
  edge_split sw
  · rcases hy with ⟨rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · on
      edge_again (1, ⟨b, a, c, d⟩, _)
    · on
      edge_again (2, ⟨b, a, d, c⟩, _)
    · simp at sw
  have ey : y = Pairs.sorted ⟨a, b, c, d⟩ := by
    rcases hy with ⟨rfl, rfl⟩ | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all [Pairs.sorted]
  have fy : Fits y ∧ y.u₁ ≤ y.u₀ := by rw [ey, Pairs.sorted]; split <;> exact ⟨⟨‹_›, ‹_›, ‹_›, ‹_›⟩, by dsimp only at *; omega⟩
  rw [turns, ← ey] at e
  clear ey hy sw ha hb hc hd ha' hb'
  obtain ⟨a, b, c, d⟩ := y
  obtain ⟨⟨ha, hb, hc, hd⟩, ba⟩ := fy
  dsimp only at ha hb hc hd ba e ⊢
  have ha' : a < 2 ^ 576 := ha.trans (by norm_num)
  have hb' : b < 2 ^ 576 := hb.trans (by norm_num)
  have sa : size a ≤ 574 ∧ size b ≤ size a ∧ a < 2 ^ size a ∧ b < 2 ^ size b := ⟨size_le.2 ha, size_mono ba, size_le.1 le_rfl, size_le.1 le_rfl⟩
  on
  edge_split done
  · rw [if_pos done] at e
    on <;> rw [← e]
  rw [if_neg done] at e
  obtain ⟨k, ek⟩ : ∃ k, size a = k + 63 := ⟨size a - 63, by omega⟩
  have ak : a < 2 ^ (k + 64) := sa.2.2.1.trans (ek ▸ Nat.pow_lt_pow_right one_lt_two (by omega))
  have bk : b < 2 ^ (k + 64) := by omega
  edge [ek] calls [length_of hP, bits_at hP]
  obtain ⟨z, z1, -, z2⟩ := diff (a := h) (b := k) (by omega) (by omega)
  refine Opt.intro z1 ?_
  on
  refine Opt.intro (z2 _ (by decide)) ?_
  on
  obtain ⟨j, j1, j2, -⟩ := diff (a := k + 62) (b := size b) (by omega) (by omega)
  refine Opt.intro j1 ?_
  on
  have el : (1 <<< if k + 32 < h then h - k else 32) % 18446744073709551616 = 2 ^ max (h - k) 32 ∧ 2 ^ 32 ≤ 2 ^ max (h - k) 32 ∧ 2 ^ max (h - k) 32 < 2 ^ 63 := by
    have : 2 ^ max (h - k) 32 < 2 ^ 63 := Nat.pow_lt_pow_right one_lt_two (by omega)
    rw [show (if k + 32 < h then h - k else 32) = max (h - k) 32 by split <;> omega, Nat.one_shiftLeft]
    exact ⟨Nat.mod_eq_of_lt (this.trans (by norm_num)), Nat.pow_le_pow_right two_pos (by omega), this⟩
  have small := turn_small (x := ⟨a, b, c, d⟩) h1 ba ha (Nat.lt_of_not_le done)
  have top := top_lt (x := a) (by omega)
  have long := long_size ba (Nat.lt_of_not_le done)
  simp only [turn, ek, Nat.add_sub_cancel] at e small top long
  rw [el.1]
  have ll := el.2
  clear el z1 z2 j1
  generalize 2 ^ max (h - k) 32 = least at *
  have st := Steps.start (Nat.div_le_div_right ba) top
  generalize a / 2 ^ k = a₀ at *
  generalize b / 2 ^ k = b₀ at *
  generalize eJ : k + 62 - size b = J at *
  have b0 := st.le.1
  edge_loop (fun z : ℕ × ℕ × ℕ × List Cell => [(16, .int z.1)]) (fun z : ℕ × ℕ × ℕ × List Cell => mem'% z.2.1 b z.2.2.1 d z.2.2.2 1 0 0 1)
    (fun z => z.2.2.2.length = 144 ∧ (z.1 = 0 ∧ z.2.1 = a ∧ z.2.2.1 = c ∨ b₀ < least ∧ z.2.1 = less a (b * 2 ^ J) ∧ (z.1 = 1 ∧ z.2.2.1 = c ∨ z.1 = 2 ∧ z.2.2.1 = less c (d * 2 ^ J)))) (fun z => 2 - z.1)
  · edge_again (0, a, c, w)
  edge_turn ⟨i, a', c', w⟩ ⟨hw, hy⟩
  on
  edge_split sw
  · obtain rfl := j2 (long sw.2)
    have lt := less_lt a (b * 2 ^ j)
    have jk : j ≤ k + 62 := by omega
    rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · shifting a' c' b (1, less a' (b * 2 ^ j), c', _)
    · shifting (less a (b * 2 ^ j)) c' d (2, less a (b * 2 ^ j), less c' (d * 2 ^ j), _)
    · simp at sw
  on
  have ey : a' = (if b₀ < least then less a (b * 2 ^ J) else a) ∧ c' = if b₀ < least then less c (d * 2 ^ J) else c := by
    rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all
  have la : a' < 2 ^ 576 ∧ c' < 2 ^ 576 := by rw [ey.1, ey.2]; split <;> simp only [less_lt, ha', hc, and_self]
  rw [← ey.1, ← ey.2] at e small
  clear ey hy sw long j2 eJ
  edge_loop (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => [(11, .int z.1), (12, .int z.2.1)]) (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => mem'% a' b c' d w z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (fun z => Steps a₀ b₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 ∧ factors (least - 1) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 = factors (least - 1) a₀ b₀ 1 0 0 1) (fun z => z.2.1)
  · edge_again (a₀, b₀, 1, 0, 0, 1)
  edge_turn ⟨p, q, s₀, s₁, t₀, t₁⟩ ⟨st, ef⟩
  have n0 := st.near.1.le
  have n1 := st.near.2.le
  have pq := st.le
  rw [factors] at ef
  edge
  edge_split go
  · obtain ⟨m0, m1, st'⟩ := st.next (by omega)
    have dm := Nat.div_add_mod' p q
    have ml := Nat.mod_lt p (show 0 < q by omega)
    rw [if_pos (by omega)] at ef
    edge
    edge_again (q, p % q, s₁, s₀ + p / q * s₁, t₁, t₀ + p / q * t₁)
  rw [if_neg (by omega)] at ef
  rw [← ef] at e small
  dsimp only at e small
  edge
  round; round; round; round
  all_goals rw [both hw]
  swap; · exact before_bytes ..
  round; round; round; round
  round
  have l0 := comb_lt s₀ a' t₀ b
  have l1 := comb_lt s₁ a' t₁ b
  have l2 := comb_lt s₀ c' t₀ d
  have l3 := comb_lt s₁ c' t₁ d
  generalize comb s₀ a' t₀ b = A at *
  generalize comb s₁ a' t₁ b = B at *
  generalize comb s₀ c' t₀ d = C at *
  generalize comb s₁ c' t₁ d = D at *
  round
  edge_split g0 <;> on <;> round <;> edge_split g1 <;> on <;> round <;> edge_again (n, ⟨upright A A, upright B B, upright A C, upright B D⟩, bytes (le 72 C ++ le 72 D))
  all_goals first | exact small | ((try rw [not_not] at g0); (try rw [not_not] at g1); simp [upright, Mem.write_adjoin, bytes_append, g0, g1, -Nat.reducePow, -not_lt])
end NistP.Small.Shorten
