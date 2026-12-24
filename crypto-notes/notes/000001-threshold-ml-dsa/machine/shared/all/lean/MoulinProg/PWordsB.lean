import MoulinProg.PWords
/-! Lists, rows and weights in arrays. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
/-- The first entries of a are g of the entries of l. -/
def Lists (a : Vec) (l : List Nat) (g : Nat → Nat) : Prop := ∀ k, k < l.length → rd a k = g l[k]!
theorem Lists.push {a : Vec} {l : List Nat} {g : Nat → Nat} {j n x : Nat} (h : Lists a l g) (hn : n = l.length) (hs : n < a.size) (hx : x = g j) :
    Lists (wr a n x) (l ++ [j]) g := fun k hk => by
  subst hn hx
  rw [List.length_append, List.length_singleton] at hk
  by_cases c : k = l.length
  · subst c; rw [rd_wr_same hs]; simp
  · rw [rd_wr_ne c, h k (by omega), getElem!_pos l k (by omega), getElem!_pos _ k (by simp; omega), List.getElem_append_left]
theorem wd_row {p : Nat} [FermatPrime p] {a b : Vec} {o N k n : Nat} {f g : Nat → Zp p} (h : Wd 8 a o N f) (hk : k + n ≤ N) (hb : b.size = 8 * n)
    (hg : Wd 8 b 0 n g) : Wd 8 (splice a (o + 8 * k) b) o N fun x => if k ≤ x ∧ x < k + n then g (x - k) else f x := by
  have := h.1
  refine ⟨by simpa using this, fun x hx => ?_⟩
  dsimp only
  split
  · rw [← hg.2 (x - k) (by omega)]
    exact le_same fun j hj => by rw [getD_toList, getD_toList, rd_splice_in (by omega) (by omega) (by omega)]; congr 1; omega
  · rw [← h.2 x hx]; exact le_keep fun j hj => rd_splice_out (by omega)
theorem map_at {α : Type} [Inhabited α] {l : List Nat} (g : Nat → α) {k : Nat} (hk : k < l.length) : (l.map g)[k]! = g l[k]! := by
  rw [getElem!_pos _ k (by simpa using hk), getElem!_pos l k hk, List.getElem_map]
theorem at_mem {l : List Nat} {k : Nat} (hk : k < l.length) : l[k]! ∈ l := by rw [getElem!_pos l k hk]; exact List.getElem_mem _
variable {p : Nat} [FermatPrime p]
theorem val_zero : (0 : Zp p).val = 0 := by
  have := (IsV.zeros (p := p) (n := 1)).get (i := 0) (by omega)
  rw [rd_zeros] at this; exact this.symm
/-- The first c rows of w hold the weights of G at the points y. -/
def Wts {ι : Type} [Inhabited ι] [DecidableEq ι] (w : Vec) (s : Nat) (pt : ι → Zp p) (G : List ι) (y : Nat → Zp p) (c : Nat) : Prop :=
  ∀ r, r < c → IsV (slice w (s * r) G.length) G.length fun k => sc p * lag pt G G[k]! (y r)
theorem Wts.push {ι : Type} [Inhabited ι] [DecidableEq ι] {w b : Vec} {s c : Nat} {pt : ι → Zp p} {G : List ι} {y : Nat → Zp p}
    (h : Wts w s pt G y c) (hs : G.length ≤ s) (hw : s * c + G.length ≤ w.size) (hb : IsV b G.length fun k => sc p * lag pt G G[k]! (y c)) :
    Wts (splice w (s * c) b) s pt G y (c + 1) := fun r hr => by
  by_cases e : r = c
  · subst e; rw [slice_splice_same hb.size hw]; exact hb
  · have : s * r + s ≤ s * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [slice_splice_out (by omega)]; exact h r (by omega)
end Threshold.JPf.Pk
