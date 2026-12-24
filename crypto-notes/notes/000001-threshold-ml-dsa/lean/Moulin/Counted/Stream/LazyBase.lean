import Cost.Statement.Sponge
import Moulin.Counted.Absorb.Facts
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Circuit.Lazy
open Cost.Val Cost.Circuit.Shape Cost.Circuit.Ab'
variable {d e D E F : Need} {n m w w' : ℕ} {A B : Ab'} {t u : Shape}

theorem none_le' (D : Need) : Need.none.Le' D := by cases D <;> trivial
theorem le_refl' : ∀ d : Need, d.Le' d
  | .none | .all => trivial | .part _ a b => ⟨le_rfl, le_refl' a, le_refl' b⟩
theorem le_trans' : ∀ {d e f : Need}, d.Le' e → e.Le' f → d.Le' f
  | .none, _, f, _, _ => none_le' f | d, _, .all, _, _ => d.le_all'
  | .part .., .part .., .part .., h, h' => ⟨h.1.trans h'.1, le_trans' h.2.1 h'.2.1, le_trans' h.2.2 h'.2.2⟩
  | .all, .all, .none, _, h | .all, .all, .part .., _, h | .part .., .all, .none, _, h | .part .., .all, .part .., _, h
  | .part .., .part .., .none, _, h => h.elim
  | .all, .none, .none, h, _ | .all, .none, .part .., h, _ | .all, .part .., .none, h, _ | .all, .part .., .part .., h, _
  | .part .., .none, .none, h, _ | .part .., .none, .part .., h, _ => h.elim
theorem fst_le' (h : d.Le' D) : d.fst.Le' D.fst := by
  cases d <;> cases D <;> first | exact h.2.1 | exact h.elim | exact none_le' _ | exact Need.le_all' _
theorem snd_le' (h : d.Le' D) : d.snd.Le' D.snd := by
  cases d <;> cases D <;> first | exact h.2.2 | exact h.elim | exact none_le' _ | exact Need.le_all' _
theorem cut_le' (h : d.Le' D) (hw : w ≤ w') : d.cut w ≤ D.cut w' := by
  cases d <;> cases D <;> simp only [Need.cut, Need.Le'] at h ⊢ <;> omega
theorem cut_most' (d : Need) (w : ℕ) : d.cut w ≤ w := by cases d <;> simp only [Need.cut] <;> omega
theorem union_le' : ∀ {d e F : Need}, d.Le' F → e.Le' F → (d.union e).Le' F
  | .none, e, _, _, h => by cases e <;> exact h
  | .all, .none, _, h, _ | .part .., .none, _, h, _ | .all, .all, _, h, _ | .all, .part .., _, h, _ => h
  | .part .., .all, _, _, h => h | .part .., .part .., .all, _, _ => trivial | .part .., .part .., .none, h, _ => h.elim
  | .part .., .part .., .part .., h, h' => ⟨max_le h.1 h'.1, union_le' h.2.1 h'.2.1, union_le' h.2.2 h'.2.2⟩
theorem le_left' : ∀ d e : Need, d.Le' (d.union e)
  | .none, _ => none_le' _ | .all, .none | .all, .all | .all, .part .. | .part .., .all => trivial | .part .., .none => le_refl' _
  | .part .., .part .. => ⟨le_max_left .., le_left' .., le_left' ..⟩
theorem le_right' : ∀ d e : Need, e.Le' (d.union e)
  | _, .none => none_le' _ | .none, .all | .all, .all | .all, .part .. | .part .., .all => trivial | .none, .part .. => le_refl' _
  | .part .., .part .. => ⟨le_max_right .., le_right' .., le_right' ..⟩
theorem union_mono' (h : d.Le' D) (h' : e.Le' E) : (d.union e).Le' (D.union E) :=
  union_le' (le_trans' h (le_left' ..)) (le_trans' h' (le_right' ..))
theorem low_le' (h : n ≤ m) : (Need.low n).Le' (Need.low m) := by
  unfold Need.low; split_ifs
  exacts [trivial, trivial, by omega, ⟨h, trivial, trivial⟩]
def ask' : Need → Need → Need | .none, _ => .none | _, X => X
theorem ask_le' {X Y : Need} (h : d.Le' D) (hd : d ≠ .none) (e : X.Le' Y) : X.Le' (ask' D Y) := by
  cases D with
  | none => cases d; exacts [absurd rfl hd, h.elim, h.elim]
  | _ => exact e
theorem gate_le' (h : d.Le' D) (hd : d ≠ .none) (e : n ≤ m) : n ≤ D.gate' m := by
  cases D with
  | none => cases d; exacts [absurd rfl hd, h.elim, h.elim]
  | _ => exact e
theorem span_succ (k n : ℕ) (d : Need) : d.span k (n + 1) = if d.snd.span k n = 0 then d.fst.cut (k + 1) - 1 else k + d.snd.span k n := by
  cases d with
  | none => cases n <;> rfl
  | _ => simp only [Need.span]; split <;> simp_all
theorem span_le {k : ℕ} : ∀ (n : ℕ) {d D : Need}, d.Le' D → d.span k n ≤ D.span k n
  | 0, d, D, _ => by cases d <;> cases D <;> exact le_rfl
  | n + 1, d, D, h => by
    have a := span_le (k := k) n (snd_le' h); have b := cut_le' (fst_le' h) (Nat.le_refl (k + 1)); have c := cut_most' d.fst (k + 1)
    rw [span_succ, span_succ]; split_ifs <;> omega

def up' : Need → Need | .none => .none | .all => .all | .part n x y => .part (max 1 n) (up' x) (up' y)
theorem le_up' : ∀ D : Need, D.Le' (up' D) | .none | .all => trivial | .part _ x y => ⟨le_max_right .., le_up' x, le_up' y⟩
theorem up_fst (D : Need) : (up' D).fst = up' D.fst := by cases D <;> rfl
theorem up_snd (D : Need) : (up' D).snd = up' D.snd := by cases D <;> rfl
theorem cut_up (D : Need) (w : ℕ) : (up' D).cut w ≤ max 1 (D.cut w) := by cases D <;> simp only [up', Need.cut] <;> omega
theorem trim_up' : ∀ (u : Shape) {d D : Need}, d.Le' D → (u.trim d).Le' (up' D)
  | u, .none, _, _ => by cases u <;> exact none_le' _
  | .known _, .all, _, _ | .known _, .part .., _, _ | .table .., .all, _, _ | .table .., .part .., _, _ => none_le' _
  | _, _, .all, _ => Need.le_all' _
  | .node .., .all, .none, h | .node .., .all, .part .., h | .node .., .part .., .none, h
  | .cell .., .all, .none, h | .cell .., .all, .part .., h | .cell .., .part .., .none, h => h.elim
  | .node x y, .part .., .part .., h => ⟨Nat.zero_le _, trim_up' x h.2.1, trim_up' y h.2.2⟩
  | .cell _ x y, .part .., .part .., h => ⟨max_le_max le_rfl ((min_le_left ..).trans h.1), trim_up' x h.2.1, trim_up' y h.2.2⟩
theorem span_up {k : ℕ} : ∀ (n : ℕ) (D : Need), (up' D).span k n ≤ D.span k n
  | 0, D => by cases D <;> exact le_rfl
  | n + 1, D => by
    have := span_up (k := k) n D.snd; have := cut_up D.fst (k + 1); have := cut_most' D.fst (k + 1)
    rw [span_succ, span_succ, up_fst, up_snd]; split_ifs <;> omega

theorem has_width' (h : A.Has t) : t.width ≤ A.wid ∧ ∀ v, t.value = some v → v.nat.size ≤ A.lit := ⟨h.width, fun _ e => h.lit e⟩
theorem has_text (h : A.Has t) : t.text ≤ A.txt ∧ t.size ≤ A.siz := ⟨h.text, h.size⟩
theorem has_reads' (h : A.Has t) (e : d.Le' D) : t.reads d ≤ A.rd D := h.reads e
theorem rd_nat' {s : ℕ} (d : Need) : (Ab'.nat w s).rd d ≤ d.cut (w + 1) + 1 := by
  cases d with
  | none => exact Nat.zero_le _
  | all => exact le_rfl
  | part n x y => cases x <;> cases y <;> exact le_rfl
theorem rd_reg (d : Need) : (reg w).rd d ≤ d.cut (w + 1) + 1 := by cases d; exacts [Nat.zero_le _, le_rfl, le_rfl]
theorem has_both (h : A.Has t) (h' : B.Has u) : (Ab'.node A B).Has (both t u) := by
  unfold both; split
  exacts [⟨trivial, h, h'⟩, ⟨trivial, h, h'⟩]
theorem has_bits' {s : ℕ} (h : w ≤ w') : (Ab'.nat w' s).Has (bits w) := by
  cases w with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ w => exact ⟨h, rfl, rfl⟩
end Cost.Circuit.Lazy
