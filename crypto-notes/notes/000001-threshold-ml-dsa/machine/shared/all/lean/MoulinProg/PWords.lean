import MoulinProg.PDealVal
/-! Words at scattered places, and contracts with numbers as arguments. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {p : Nat} [FermatPrime p]
/-- The words with S, from place o on, are f. -/
def Cells (a : Vec) (o : Nat) (f : Nat → Nat) (S : Nat → Prop) : Prop := ∀ x, S x → Num.le a.toList (o + 8 * x) 8 = f x
theorem le_keep {a b : Vec} {y s : Nat} (h : ∀ k, k < s → rd b (y + k) = rd a (y + k)) : Num.le b.toList y s = Num.le a.toList y s :=
  le_same fun k hk => by rw [getD_toList, getD_toList, h k hk]
theorem le_put {a b : Vec} {y : Nat} (hb : b.size = 8) (h : y + 8 ≤ a.size) : Num.le (splice a y b).toList y 8 = Num.le b.toList 0 8 :=
  le_same fun k hk => by rw [getD_toList, getD_toList, rd_splice_add (by omega) (by omega), Nat.zero_add]
theorem Cells.put {a b : Vec} {o k : Nat} {f : Nat → Nat} {S S' : Nat → Prop} (h : Cells a o f S) (hb : b.size = 8) (hs : o + 8 * k + 8 ≤ a.size)
    (e : Num.le b.toList 0 8 = f k) (hS : ∀ x, S' x → S x ∨ x = k) : Cells (splice a (o + 8 * k) b) o f S' := fun x hx => by
  by_cases c : x = k
  · subst c; rw [le_put hb hs, e]
  · rw [← h x ((hS x hx).resolve_right c)]
    exact le_keep fun j hj => rd_splice_out (by omega)
theorem Cells.but {a b : Vec} {o : Nat} {f : Nat → Nat} {S q : Nat → Prop} (h : Cells a o f S) (hb : But q a b)
    (e : ∀ x k, S x → k < 8 → ¬ q (o + 8 * x + k)) : Cells b o f S := fun x hx => by
  rw [← h x hx]; exact le_keep fun k hk => hb.same _ (e x k hx hk)
theorem Cells.mono {a : Vec} {o : Nat} {f : Nat → Nat} {S S' : Nat → Prop} (h : Cells a o f S) (hS : ∀ x, S' x → S x) : Cells a o f S' :=
  fun x hx => h x (hS x hx)
theorem but_st8 {a0 a b : Vec} {q : Nat → Prop} {y : Nat} (h : But q a0 a) (hb : b.size = 8) (bb : Bnd b 256) (hs : y + 8 ≤ a.size)
    (e : ∀ k, y ≤ k → k < y + 8 → q k) : But q a0 (splice a y b) :=
  but_trans h (but_splice h.bnd bb (by omega)) fun x hx => hx.elim id fun c => e x c.1 (by have := c.2; omega)
theorem md_pos (hp : Md p) : 256 < p := by rcases hp with e | e <;> omega
theorem md_lt (hp : Md p) (v : Zp p) : v.val < 2 ^ 44 := by have := val_lt v; rcases hp with e | e <;> omega
theorem place_at {R : Par} {i : Place} {hd : Vec} (hh : Params R i hd) {k : Nat} (hk : k < R.places.length) : rd hd (16 + k) = R.places[k]!.val := by
  rw [hh.places.get (by simpa using hk), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, getElem!_pos R.places k hk]; rfl
theorem pt_val (hp : Md p) (j : Place) : j.val % 128 + 1 = (ptZ p j).val := (val_nat (by have := md_pos hp; omega)).symm
theorem pos_eq {l : List Place} {i : Place} (hn : l.Nodup) (hi : i ∈ l) {k : Nat} (hk : k < l.length) : l[k]! = i ↔ k = l.idxOf i := by
  rw [getElem!_pos l k hk]
  refine ⟨fun e => ?_, fun e => by subst e; exact List.getElem_idxOf _⟩
  subst e; exact (hn.idxOf_getElem k hk).symm
theorem take_at {l : List Place} {n k : Nat} (hk : k < n) (hn : n ≤ l.length) : (l.take n)[k]! = l[k]! := by
  rw [getElem!_pos _ k (by rw [List.length_take]; omega), getElem!_pos l k (by omega), List.getElem_take]
theorem side_pos {l : List Place} {i : Place} (n : Nat) :
    (i ∈ l.take n ∧ l.idxOf i = (l.take n).idxOf i) ∨ (i ∉ l.take n ∧ (l.take n).length ≤ l.idxOf i) := by
  have e : l.idxOf i = (l.take n ++ l.drop n).idxOf i := by rw [List.take_append_drop]
  rw [List.idxOf_append] at e
  by_cases c : i ∈ l.take n
  · rw [if_pos c] at e; exact .inl ⟨c, e⟩
  · rw [if_neg c] at e; exact .inr ⟨c, by omega⟩
theorem succ_mod {n d : Nat} (hn : 0 < n) : (if d % n + 1 = n then 0 else d % n + 1) = (d + 1) % n := by
  have := Nat.mod_lt d hn
  rw [Nat.add_mod]
  by_cases c : n = 1
  · subst c; simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
    split
    · next e => rw [e, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show d % n + 1 < n by omega)]
theorem cell_lt {n d k nd : Nat} (hd : d < nd) (hk : k < n) : n * d + k < nd * n := by
  rw [Nat.mul_comm nd n]; exact Index.divmod_lt hk hd
theorem row_le {n d nd : Nat} (hd : d < nd) : n * d + n ≤ nd * n := by
  rw [Nat.mul_comm nd n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd
theorem strmN {o : Ops} (hO : Tied O o) (hp : Md p) (l : E2E.Lab) (x y : Place) (st : Nat → Zp p) (a key : Vec) (lab xn yn b : Nat)
    (ha : a.size = 512) (hk : key.size = 64) (h : Src o key.toList (.strm l x y (decide (p = 8380417))) st) (e1 : lab = labByte l) (e2 : xn = x.val)
    (e3 : yn = y.val) (hb : b < 8192) : j_strm.Does O [lab, xn, yn, p, b] [a, key] fun _ out => IsV (out 0) 512 fun t => st (512 * b + t) := by
  subst e1 e2 e3; exact strm_spec O hO hp ha hk h hb
theorem powersN (hp : Md p) (x : Zp p) (w : Vec) (xn : Nat) (e : xn = x.val) :
    j_powers.Does O [xn, p] [w] fun _ out => IsV (out 0) w.size fun k => sc p * x ^ k := by
  subst e; exact powers_spec O hp
theorem numsN (hp : Md p) {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → Zp p} {G : List ι} (hG : Distinct pt G) (hn : G.length < 2 ^ 30)
    (y : Zp p) (w d x : Vec) (yn : Nat) (hx : IsPts x pt G) (hw : w.size = G.length) (hd : IsV d G.length fun k => sc p * den pt G G[k]!)
    (e : yn = y.val) : j_nums.Does O [yn, p] [w, d, x] fun _ out => IsV (out 0) G.length fun k => sc p * lag pt G G[k]! y := by
  subst e; exact nums_spec O hp hx hG hw hd hn
theorem dotN (hp : Md p) (m : Nat) (u f : Nat → Zp p) (w a : Vec) (hw : IsV w m fun k => sc p * u k) (ba : Bnd a p) (hm : m ≤ 128) (hs : m ≤ a.size)
    (ha : ∀ k, k < m → rd a k = (f k).val) (sa : a.size < 2 ^ 40) :
    j_dot1.Does O [0, 1, p] [w, a] fun r _ => r = (lsum (List.range m) fun k => u k * f k).val :=
  (dot1_spec O hp hw (IsV.of_bnd rfl ba) hm (by omega) sa).mono fun r _ h => by
    rw [h]; congr 1
    exact lsum_congr fun k hk => by rw [Nat.zero_add, Nat.one_mul, ha k (List.mem_range.1 hk), nat_val]
theorem ldN (hp : Md p) (f : Nat → Zp p) (n o N k : Nat) (s0 a s : Vec) (ha : a.size = n) (hs : Wd 8 s0 o N f) (bs : Bnd s0 256) (hk : k + n ≤ N)
    (e : s = slice s0 (o + 8 * k) (8 * n)) (hn : n < 2 ^ 40) : j_ld.Does O [] [a, s] fun _ out => IsV (out 0) n fun t => f (k + t) := by
  subst e
  have h := (hs.sub hk).slice (u := o + 8 * k) (l := 8 * n) (Nat.le_refl _) (Nat.le_refl _) (by have := hs.1; omega)
  rw [Nat.sub_self] at h
  exact ld_spec O hp ha h bs.slice hn
end Threshold.JPf.Pk
