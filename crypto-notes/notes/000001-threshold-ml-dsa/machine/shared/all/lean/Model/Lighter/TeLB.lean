import Model.Lighter.TeDef
import Model.Lighter.TeLB2
import Model.Lighter.TeLB3
/-! The admitted values form an interval. -/
namespace Lighter.TeL
open Sig
theorem le_fold : ∀ (l : List Int) (x : Int), x ∈ l → x ≤ l.foldr max 0
  | a :: l, x, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_fold l x h; omega
theorem fold_mem : ∀ l : List Int, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => .inl rfl
  | a :: l => by
    rw [List.foldr_cons]
    by_cases c : a ≤ l.foldr max 0
    · rw [Int.max_eq_right c]; exact (fold_mem l).imp id (List.mem_cons_of_mem _)
    · rw [Int.max_eq_left (by omega)]; exact .inr List.mem_cons_self
variable {R : Row}
theorem g_cast : ((𝐠 : Nat) : Int) = 134217728 := by omega
theorem adm_iff (v r : Int) : R.Admits v r ↔ Adm R.wlo R.whi v (r / 134217728) := by
  unfold Row.Admits Adm; simp only [g_cast]
theorem adm_at (v : Int) (m : Nat) : R.Admits v (m * 𝐠 : Nat) ↔ Adm R.wlo R.whi v m := by
  rw [adm_iff, show ((m * 𝐠 : Nat) : Int) / 134217728 = m by omega]
def arcs (R : Row) (v : Nat) : List Int := (List.range 122).map fun m : Nat => if R.Admits v (m * 𝐠 : Nat) then (v - (m * 𝐠 : Nat)) % 𝐩 else 0
theorem top_eq (R : Row) (v : Nat) : R.top v = (arcs R v).foldr max 0 := by unfold Row.top arcs; with_reducible rfl
theorem mem_arcs {v : Nat} {y : Int} : y ∈ arcs R v ↔ ∃ m : Nat, m < 122 ∧ (if R.Admits v (m * 𝐠 : Nat) then (v - (m * 𝐠 : Nat)) % 𝐩 else 0) = y := by
  unfold arcs; simp only [List.mem_map, List.mem_range]
attribute [local irreducible] Row.top arcs Adm Row.Admits Row.off
theorem top_ge {v : Nat} {m : Nat} (hm : m < 122) (h : Adm R.wlo R.whi v m) : (v - m * 134217728 : Int) % 16291530649 ≤ R.top v := by
  rw [top_eq]
  refine le_fold _ _ (mem_arcs.2 ⟨m, hm, ?_⟩)
  rw [if_pos ((adm_at _ m).2 h), show ((m * 𝐠 : Nat) : Int) = m * 134217728 by omega]
theorem top_cases (R : Row) (v : Nat) : R.top v = 0 ∨ ∃ m : Nat, m < 122 ∧ Adm R.wlo R.whi v m ∧ R.top v = (v - m * 134217728 : Int) % 16291530649 := by
  rw [top_eq]
  rcases fold_mem (arcs R v) with h | h
  · exact .inl h
  · obtain ⟨m, hm, e⟩ := mem_arcs.1 h
    by_cases c : R.Admits v (m * 𝐠 : Nat)
    · rw [if_pos c, show ((m * 𝐠 : Nat) : Int) = m * 134217728 by omega] at e
      exact .inr ⟨m, hm, (adm_at _ m).1 c, e.symm⟩
    · rw [if_neg c] at e; exact .inl e.symm
theorem adm_lt {w W v m : Int} (h : Adm w W v m) : (v - m * 134217728) % 16291530649 < W := by unfold Adm at h; exact h.2.2
theorem off_cast (R : Row) (v : Nat) : (R.off v : Int) = (v + 1 - R.wlo) % 16291530649 % 134217728 := by unfold Row.off; omega
theorem off_lt (R : Row) (v : Nat) : R.off v < 134217728 := by have := off_cast R v; omega
theorem window (h : R.Ok) : 0 < R.wlo ∧ R.wlo + 268435456 ≤ R.whi ∧ R.whi ≤ 16291530649 := by have := h.window; omega
theorem nat_range {v : Nat} (hv : v < 𝐩ₙ) : (0 : Int) ≤ v ∧ (v : Int) < 16291530649 := by omega
theorem top_range (h : R.Ok) {v : Nat} (hv : v < 𝐩ₙ) : R.whi - 134217728 ≤ R.top v ∧ R.top v < R.whi := by
  have hw := window h
  obtain ⟨m, hm, a, b⟩ := arc_top (w := R.wlo) (W := R.whi) (v := v) (nat_range hv) hw.1 hw.2
  refine ⟨Int.le_trans b (top_ge hm a), ?_⟩
  rcases top_cases R v with e | ⟨m, _, a, e⟩
  · rw [e]; clear a b e; omega
  · rw [e]; exact adm_lt a
theorem div_nat {r : Int} (hr : 0 ≤ r ∧ r < 16291530649) :
    ∃ m : Nat, r / 134217728 = m ∧ m < 122 ∧ (m : Int) * 134217728 ≤ r ∧ r < m * 134217728 + 134217728 := ⟨(r / 134217728).toNat, by omega⟩
theorem not_zero {w a y : Int} (hw : 0 < w) (h1 : w + a % 134217728 ≤ y) (h2 : y ≤ 0) : False := by omega
theorem admits_iff (h : R.Ok) {v : Nat} (hv : v < 𝐩ₙ) {r : Int} (hr : 0 ≤ r ∧ r < 16291530649) :
    R.Admits v r ↔ R.wlo + R.off v ≤ (v - r) % 16291530649 ∧ (v - r) % 16291530649 ≤ R.top v := by
  have hw := window h
  obtain ⟨m, hm, h122, hr'⟩ := div_nat hr
  rw [adm_iff, off_cast, hm]
  constructor
  · intro a
    have := arc_in (r := r) (nat_range hv) hr hr' hw.1 hw.2.2 a
    exact ⟨this.1, Int.le_trans this.2 (top_ge h122 a)⟩
  · intro ⟨a, b⟩
    rcases top_cases R v with e | ⟨m1, h1, a1, e⟩
    · rw [e] at b; exact (not_zero hw.1 a b).elim
    · rw [e] at b
      exact arc_out (m1 := m1) (r := r) (nat_range hv) hr hr' hw.1 hw.2 ⟨Int.natCast_nonneg m1, Int.ofNat_lt.2 h1⟩ (adm_lt a1) a b
theorem above_le (l : List Nat) (u : Nat) : above l u ≤ l.length := List.length_filter_le _ _
theorem level_some {u d n : Nat} (h : R.level u d = some n) : 0 < above R.F u ∧ n = 134217728 * (above R.F u - 1) + d := by
  unfold Row.level at h
  split at h
  · cases h
  · exact ⟨by omega, (Option.some.inj h).symm⟩
theorem any_some (f : Nat → Bool) (n : Nat) : (some n).any f = f n := rfl
theorem any_none (f : Nat → Bool) : (none : Option Nat).any f = false := rfl
theorem bit_none (t : Int) (v : Nat) : R.bit t none v = false :=
  any_none fun e => decide (R.Admits v ((v - t - e) % 16291530649))
theorem bit'_none (t : Int) (v : Nat) : R.bit' t none v = false :=
  any_none fun e => decide (R.wlo + R.off v ≤ t + e ∧ t + e ≤ R.top v)
theorem bit_some (t : Int) (n v : Nat) : R.bit t (some n) v = decide (R.Admits v ((v - t - n) % 16291530649)) :=
  any_some (fun e => decide (R.Admits v ((v - t - e) % 16291530649))) n
theorem bit'_some (t : Int) (n v : Nat) : R.bit' t (some n) v = decide (R.wlo + R.off v ≤ t + n ∧ t + n ≤ R.top v) :=
  any_some (fun e => decide (R.wlo + R.off v ≤ t + e ∧ t + e ≤ R.top v)) n
theorem wrap {w W o T y : Int} (hw : 0 < w ∧ w + 268435456 ≤ W ∧ W ≤ 16291530649) (ho : 0 ≤ o) (hT : T < W) (h1 : W - 16291530649 ≤ y)
    (h2 : y < 16291530649 + w) : (w + o ≤ y % 16291530649 ∧ y % 16291530649 ≤ T) ↔ (w + o ≤ y ∧ y ≤ T) := by omega
theorem mod_range (a : Int) : 0 ≤ a % 16291530649 ∧ a % 16291530649 < 16291530649 := by omega
theorem bit_eq (h : R.Ok) {v : Nat} (hv : v < 𝐩ₙ) {t : Int} (h1 : R.whi - 𝐩 ≤ t) (h2 : t + (R.F.length * 𝐠 + 2 * 𝐒 : Nat) ≤ 𝐩 + R.wlo)
    (u : Nat) {d : Nat} (hd : d < 150994944) : R.bit t (R.level u d) v = R.bit' t (R.level u d) v := by
  cases e : R.level u d with
  | none => rw [bit_none, bit'_none]
  | some n =>
    have a := level_some e
    have b := above_le R.F u
    have g : R.whi - 16291530649 ≤ t + n ∧ t + n < 16291530649 + R.wlo := by omega
    rw [bit_some, bit'_some]
    refine decide_eq_decide.2 ((admits_iff h hv (mod_range ((v : Int) - t - n))).trans ?_)
    rw [Int.sub_emod_emod, show (v : Int) - (v - t - n) = t + n by omega]
    exact wrap (window h) (Int.natCast_nonneg _) (top_range h hv).2 g.1 g.2
theorem lt_of_above : ∀ (l : List Nat), l.Pairwise (· > ·) → ∀ u m, m < above l u → u < l.getD m 0
  | [], _, _, _, h => by simp [above] at h
  | a :: l, hp, u, m, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    by_cases c : u < a
    · cases m with
      | zero => exact c
      | succ m =>
        have : above (a :: l) u = above l u + 1 := by simp [above, c]
        exact lt_of_above l h2 u m (by omega)
    · have : above (a :: l) u = 0 := by
        unfold above
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using c
        · have := h1 x hx; simp; omega
      omega
end Lighter.TeL
