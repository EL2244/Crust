import NistP.Vartime.Lattice.Turn
import NistP.Cert.Shell.VtMath
/-! # The two loops of the lattice reduction, turn by turn -/
namespace NistP.Vartime.Lattice
open Isa NistP.Shell

def InitIs (x y l g pl pg e z : W) : Prop :=
  let o := (lz y).ult (lz x)
  let x' := x <<< ((lz x).toNat % 64)
  let y' := y <<< ((lz y).toNat % 64)
  l = (if o then y' else x') ∧ g = (if o then x' else y') ∧ pl = (if o then 0x100000000 else 1) ∧ pg = (if o then 1 else 0x100000000) ∧
  e = (if o then lz x - lz y else lz y - lz x) ∧ z = lz x + lz y

def CoreIs (l g pl pg e z l' g' pl' pg' e' z' : W) : Prop :=
  let d := if l.ult g then g - l else l - g
  let w := if l.ult g then pg <<< (e.toNat % 64) - pl else pl - pg <<< (e.toNat % 64)
  let c := lz (d ||| 1)
  let o := e.ult c
  let d' := d <<< (c.toNat % 64)
  l' = (if o then g else d') ∧ g' = (if o then d' else g) ∧ pl' = (if o then pg else w) ∧ pg' = (if o then w else pg) ∧
  e' = (if o then c - e else e - c) ∧ z' = z + c

/-- After `j` turns of the loop of steps. -/
def Going (x y : ℤ) (lim j : ℕ) (live l g pl pg e z : W) : Prop :=
  ∃ st i, Reach x y lim i st ∧ Rep st l g pl pg e z.toNat ∧ (live = 0 → st.G < 2 ^ (64 - lim)) ∧ (live ≠ 0 → i = j)

theorem lz_le (v : W) : (lz v).toNat ≤ 64 := by
  by_cases h : v = 0
  · rw [h, lz_zero]; decide
  · have := (top_lz h).2; omega

theorem nat_range (v : W) : 0 ≤ (v.toNat : ℤ) ∧ (v.toNat : ℤ) < 2 ^ 64 := ⟨Int.natCast_nonneg _, by exact_mod_cast v.isLt⟩

theorem Going.start {x y l g pl pg e z : W} {lim : ℕ} (h : 2 ^ 63 ≤ max (x.toNat : ℤ) y.toNat) (i : InitIs x y l g pl pg e z) :
    Going x.toNat y.toNat lim 0 1 l g pl pg e z := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := i
  obtain ⟨st, a, b⟩ := start_words h
  have := lz_le x
  have := lz_le y
  exact ⟨st, 0, .start a, by rwa [BitVec.toNat_add, Nat.mod_eq_of_lt (show (lz x).toNat + (lz y).toNat < 2 ^ 64 by omega)], fun c => absurd c (by decide), fun _ => rfl⟩

theorem Going.turn {x y : W} {lim j : ℕ} {live l g pl pg e z limit over live1 l' g' pl' pg' e' z' : W} {r s : List W} (l1 : 1 ≤ lim) (hl : lim ≤ 31)
    (h : Going x.toNat y.toNat lim j live l g pl pg e z) (el : limit.toNat = 2 * lim) (eo : over = ~~~mask ((z + e).ult limit))
    (s1 : Sel (0 < over.toNat) live1 0 live) (c : CoreIs l g pl pg e z l' g' pl' pg' e' z')
    (s2 : Sel (0 < live1.toNat) r [l', g', pl', pg', e', z'] [l, g, pl, pg, e, z]) (s3 : Sel (0 < live.toNat) s (live1 :: r) [live, l, g, pl, pg, e, z]) :
    Going x.toNat y.toNat lim (j + 1) (word s 0) (word s 1) (word s 2) (word s 3) (word s 4) (word s 5) (word s 6) := by
  obtain ⟨st, i, re, rep, dead, cnt⟩ := h
  by_cases lv : live = 0
  · rw [s3.2 (by rw [lv]; decide)]
    exact ⟨st, i, re, rep, dead, fun k => absurd lv k⟩
  have pos : 0 < live.toNat := Nat.pos_of_ne_zero fun k => lv (BitVec.eq_of_toNat_eq k)
  have inv := (re.inv (nat_range x).1 (nat_range x).2 (nat_range y).1 (nat_range y).2).1
  have more := rep.more inv l1 hl
  have sm := rep.small
  have cond : (z + e).ult limit = true ↔ 2 ^ (64 - lim) ≤ st.G := by
    rw [← more, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), el]
  rw [s3.1 pos]
  by_cases go : 2 ^ (64 - lim) ≤ st.G
  · rw [cond.2 go] at eo
    obtain rfl : live1 = live := s1.2 (by rw [eo]; decide)
    rw [s2.1 pos]
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := c
    obtain ⟨st', a, b⟩ := step_words rep inv (nat_range x).2 (nat_range y).2 ((pow33 hl).trans go)
      (c := lz ((if l.ult g then g - l else l - g) ||| 1)) lz_or_one (fun k => .inl (by rw [k]; decide))
    have := lz_le ((if l.ult g then g - l else l - g) ||| 1)
    refine ⟨st', i + 1, re.step go a, ?_, fun k => absurd k lv, fun _ => by rw [cnt lv]⟩
    simp only [word, List.getD_cons_succ, List.getD_cons_zero]
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
  · rw [Bool.eq_false_iff.2 (mt cond.1 go)] at eo
    obtain rfl : live1 = 0 := s1.1 (by rw [eo]; decide)
    rw [s2.2 (by decide)]
    exact ⟨st, i, re, rep, fun _ => not_le.1 go, fun k => absurd rfl k⟩

theorem Reach.ends {x y : W} {lim j : ℕ} {st} (hl : lim ≤ 31) (h : Reach x.toNat y.toNat lim j st) (go : 2 ^ (64 - lim) ≤ st.G) : j ≤ 60 := by
  obtain ⟨inv, k⟩ := h.inv (nat_range x).1 (nat_range x).2 (nat_range y).1 (nat_range y).2
  have := (inv.top go).le_of ((pow33 hl).trans go)
  have := inv.le
  omega

theorem Going.done {x y : W} {lim : ℕ} {live l g pl pg e z : W} (hl : lim ≤ 31) (h : Going x.toNat y.toNat lim 64 live l g pl pg e z) :
    ∃ st, Stage x.toNat y.toNat lim st ∧ pl = pack st.u1 st.u2 ∧ pg = pack st.w1 st.w2 := by
  obtain ⟨st, i, re, rep, dead, cnt⟩ := h
  refine ⟨st, ⟨⟨i, re⟩, ?_⟩, rep.pl, rep.pg⟩
  by_contra c
  have := re.ends hl (not_lt.1 c)
  have := cnt fun k => c (dead k)
  omega

/-- The three top words of the two numbers; `k` counts the places above `2 ^ l` up to the end of the top word. -/
def TopIs (l : ℕ) (A B : ℤ) (a2 a1 a0 b2 b1 b0 k : W) : Prop := 2 ^ l ≤ B → ∃ (j : ℕ) (ra rb : ℤ),
  A = (a2.toNat * 2 ^ 128 + a1.toNat * 2 ^ 64 + a0.toNat) * 2 ^ j + ra ∧ B = (b2.toNat * 2 ^ 128 + b1.toNat * 2 ^ 64 + b0.toNat) * 2 ^ j + rb ∧
  (0 ≤ ra ∧ ra < 2 ^ j ∧ 0 ≤ rb ∧ rb < 2 ^ j) ∧ a2 ||| b2 ≠ 0 ∧ k.toNat + l = j + 192

def WindowsAre (a2 a1 a0 b2 b1 b0 k x x1 y y1 down limit : W) : Prop :=
  let up := lz (a2 ||| b2)
  x = win a2 a1 up ∧ x1 = win a1 a0 up ∧ y = win b2 b1 up ∧ y1 = win b1 b0 up ∧ down = k - up ∧ limit = limitOf down

theorem head_of {l : ℕ} {A B : ℤ} {a2 a1 a0 b2 b1 b0 k x x1 y y1 down limit : W} (t : TopIs l A B a2 a1 a0 b2 b1 b0 k)
    (w : WindowsAre a2 a1 a0 b2 b1 b0 k x x1 y y1 down limit) : HeadIs l A B x x1 y y1 down := fun hB => by
  obtain ⟨j, ra, rb, ea, eb, ⟨r1, r2, r3, r4⟩, nz, ek⟩ := t hB
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := w
  obtain ⟨⟨-, t2⟩, u⟩ := or_top nz
  obtain ⟨c1, c2⟩ := max_lt_iff.1 t2
  have j0 : (0 : ℤ) < 2 ^ j := by positivity
  have low {a1 a0 : W} {r : ℤ} (h0 : 0 ≤ r) (h1 : r < 2 ^ j) : 0 ≤ (a1.toNat * 2 ^ 64 + a0.toNat : ℤ) * 2 ^ j + r ∧
      (a1.toNat * 2 ^ 64 + a0.toNat : ℤ) * 2 ^ j + r < 2 ^ (128 + j) := by
    obtain ⟨p1, p2⟩ := nat_range a1
    obtain ⟨q1, q2⟩ := nat_range a0
    have a : (0 : ℤ) ≤ a1.toNat * 2 ^ 64 + a0.toNat := by linarith
    have b : (a1.toNat * 2 ^ 64 + a0.toNat + 1 : ℤ) ≤ 2 ^ 128 := by linarith
    have := mul_le_mul_of_nonneg_right b j0.le
    have := mul_nonneg a j0.le
    rw [pow_add]
    exact ⟨by linarith, by linarith⟩
  have top := three_top (A := A) (B := B) (j := 128 + j) nz (by rw [ea, pow_add]; ring) (by rw [eb, pow_add]; ring)
    (low (a1 := a1) (a0 := a0) r1 r2).1 (low r1 r2).2 (low (a1 := b1) (a0 := b0) r3 r4).1 (low r3 r4).2
  have := top.le_of (le_max_of_le_right hB)
  have := k.isLt
  refine ⟨j + 192 - (lz (a2 ||| b2)).toNat, by rwa [show j + 192 - (lz (a2 ||| b2)).toNat - 1 = 63 - (lz (a2 ||| b2)).toNat + (128 + j) by omega],
    three u ea r1 r2 c1, three u eb r3 r4 c2, by rw [BitVec.toNat_sub]; omega⟩

def WideIs (r x x1 y y1 p q hi lo : W) : Prop :=
  let s := sign r x x1 y y1
  p = (low32 r ^^^ s) - s ∧ q = (high32 r ^^^ s) - s ∧ hi = hi128 r x x1 y y1 ^^^ s ∧ lo = lo128 r x x1 y y1 ^^^ s

variable {n e : ℤ} {bits l h : ℕ}

/-- After `r` turns of the loop of rounds. -/
def Rounds (n e : ℤ) (bits l h r : ℕ) (live : W) (A B s t : ℤ) : Prop := Holds n e bits l h r A B s t ∧ (live = 0 → B < 2 ^ l)

/-- What comes out: the shorter vector `(B, t)`. -/
structure Result (n e : ℤ) (l : ℕ) (B t : ℤ) : Prop where
  B0 : 0 ≤ B
  Bn : B < n
  t0 : t ≠ 0
  cong : t * e ≡ B [ZMOD n]
  v : |t| * 2 ^ l < 8 * n
  uv : B * |t| ≤ 10 * n
  odd : B % 2 = 1 ∨ |t| % 2 = 1
  u : Large n e l ∨ B < 2 ^ (l + 1)
  cut : 2 ^ 27 * B ≤ n
  det : ∃ A s, |t * A - s * B| = n

theorem Holds.result (o : Order n bits l) {r : ℕ} {A B s t : ℤ} (k : Holds n e bits l h r A B s t) (hr : bits ≤ l + 1 + 29 * r) :
    ∃ t', t ≡ t' [ZMOD 2 ^ (64 * h)] ∧ Result n e l B t' := by
  obtain ⟨_, t', b, _, c, p, q⟩ := k
  have l1 := o.le
  refine ⟨t', c, b.B0, b.Bn, b.t_ne, b.cB, (b.result o).1, (b.result o).2.1, (b.result o).2.2, p.imp_right (·.done hr), ?_, _, _, b.shape.det⟩
  rcases q with q | q | q
  · omega
  · linarith [o.room (j := l) (by omega)]
  · exact q

end NistP.Vartime.Lattice
