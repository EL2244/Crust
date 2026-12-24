import Cost.Statement.Circuit
import Rime.Counted.Proof.Library.Tables.Plan
import Rime.Counted.Proof.Library.Tables.Thin
open Cost Cost.Circuit
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Tables
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Cost.Circuit (apart keyBits)
open Rime.Counted.Library.Tables.Thin (Open)
variable {κ κ' b b' n n' : ℕ} {w₀ w₁ w k : Val}

theorem Since.refl (κ : ℕ) (w : Val) : Since κ w w := ⟨le_rfl, ∅, Nat.zero_le _, nofun, fun _ _ => rfl⟩
theorem Since.trans (h : Since κ w₀ w₁) (h' : Since κ w₁ w) : Since κ w₀ w := by
  obtain ⟨a, K, c, d, e⟩ := h; obtain ⟨a', K', c', d', e'⟩ := h'
  refine ⟨a.trans a', K ∪ K', (card_union_le ..).trans (by omega), fun k m => (mem_union.1 m).elim (d k) (d' k), fun k m => ?_⟩
  rw [mem_union, not_or] at m
  exact (e k m.1).trans (e' k m.2)
theorem Since.mono (h : Since κ w₀ w) (e : κ ≤ κ') : Since κ' w₀ w :=
  let ⟨a, K, c, d, f⟩ := h; ⟨a, K, c, fun k m => (d k m).trans e, f⟩
theorem Tab.mono (h : Tab κ b n w) (e : κ ≤ κ') (e' : b ≤ b') (e'' : n ≤ n') : Tab κ' b' n' w :=
  let ⟨⟨m, l, u⟩, a, c, d⟩ := h
  ⟨⟨m, l.trans e'', u⟩, a, fun k => let ⟨i, x, y⟩ := c k; ⟨i, x, y.trans e'⟩, d.mono e⟩
theorem Tab.count (h : Tab κ b n w) : w.fst.nat ≤ n := let ⟨⟨m, l, u⟩, _⟩ := h; by rw [u]; exact l
theorem Tab.empty (h : w.fst = num 0) (h' : w.snd = num 0) : Tab κ b n w :=
  ⟨⟨0, Nat.zero_le _, h⟩, h' ▸ Thin.lean_zero _, fun k => ⟨0, by rw [h', get_zero], Nat.zero_le _⟩,
    Nat.zero_le _, ∅, Nat.zero_le _, nofun, fun k _ => by rw [h']; rfl⟩
namespace Grow

def wrote (w k x : Val) : Val := pair (num (w.fst.nat + 1)) (w.snd.put k.path x)
def write : Code := .pair (.comp (.op .add) (.pair (.comp .fst .fst) (.num 1))) (.comp (.op .put) (.pair (.comp .snd .fst) .snd))
instance : Sized write 16 := ⟨by simp [write, Code.size]⟩
theorem run_write (E : Library) (w k x : Val) : run E write (pair w (pair k x)) = pure (wrote w k x, w.fst.nat.size + 2 * k.size + 16) :=
  congrArg (fun n => Prog.ret (wrote w k x, n)) (by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one]; omega)
theorem get_wrote (w k k' x : Val) : (wrote w k x).snd.get k'.path = if k' = k then x else w.snd.get k'.path := get_put ..
theorem since_wrote (w x : Val) (h : k.size ≤ κ) : Since κ w (wrote w k x) :=
  ⟨Nat.le_succ _, {k}, by simp [wrote, Val.fst, Val.nat], fun _ m => mem_singleton.1 m ▸ h,
    fun k' m => by rw [get_wrote, if_neg (notMem_singleton.1 m)]⟩
end Grow
open Rime.Counted.Library.Tables.Grow
theorem Since.wrote (h : Since κ w₀ w) (x : Val) (l : k.size ≤ κ) : Since κ w₀ (Tables.Grow.wrote w k x) := h.trans (since_wrote w x l)
theorem Tab.wrote {i : ℕ} (h : Tab κ b n w) (l : k.size ≤ κ) (z : 0 < i) (s : i.size ≤ b) : Tab κ b (n + 1) (Tables.Grow.wrote w k (num i)) :=
  ⟨⟨_, Nat.succ_le_succ h.count, rfl⟩, h.2.1.put k fun e => z.ne' (Val.num.inj e), fun k' => by
    rw [get_wrote]; split_ifs; exacts [⟨i, rfl, s⟩, h.2.2.1 k'], h.2.2.2.wrote _ l⟩
namespace Grow

variable {T T' : Val}
theorem apart_numbers (h : Lean [] T) (h' : Lean [] T') (N : ∀ k : Val, ∃ i, T'.get k.path = num i) {K : Finset Val}
    (H : ∀ k ∉ K, T.get k.path = T'.get k.path) :
    ∀ (x : Val) (p : List Bool), T'.get p = x → Open p → apart (T.get p) x ≤ ∑ k ∈ K with p <+: k.path, (k.path.length - p.length + 1) := by
  intro x
  have some (x : Val) (p : List Bool) (ex : T'.get p = x) (ho : Open p) (d : T.get p ≠ x) : ∃ k ∈ K, p <+: k.path := by
    by_contra c
    exact d ((Thin.same_under h h' _ p le_rfl List.nil_prefix ho fun k u => H k fun m => c ⟨k, m, u⟩).trans ex)
  induction x with
  | num n =>
    intro p ex ho
    rw [apart]
    split_ifs with d
    · exact Nat.zero_le _
    obtain ⟨k, m, u⟩ := some _ p ex ho d
    have := single_le_sum (f := fun k : Val => k.path.length - p.length + 1) (fun _ _ => Nat.zero_le _)
      ((mem_filter (p := fun k : Val => p <+: k.path)).2 ⟨m, u⟩)
    omega
  | pair x y ihx ihy =>
    intro p ex ho
    rw [apart]
    split_ifs with d
    · exact Nat.zero_le _
    obtain ⟨k, m, u⟩ := some _ p ex ho d
    have e (k : Val) (q : k.path = p) : False := by
      obtain ⟨i, z⟩ := N k
      rw [q, ex] at z; cases z
    have a := ihx (p ++ [false]) (by rw [Thin.get_append, ex]; rfl) (ho.step e _)
    have c := ihy (p ++ [true]) (by rw [Thin.get_append, ex]; rfl) (ho.step e _)
    rw [Thin.get_append] at a c
    have turn (k : Val) (u : p <+: k.path) : ∃ t r, k.path = p ++ t :: r := by
      obtain ⟨_ | ⟨t, r⟩, q⟩ := u
      exacts [absurd (by rw [← q, List.append_nil]) (e k), ⟨t, r, q.symm⟩]
    have split : ∑ k ∈ K with p ++ [false] <+: k.path, (k.path.length - (p ++ [false]).length + 1) +
        ∑ k ∈ K with p ++ [true] <+: k.path, (k.path.length - (p ++ [true]).length + 1) +
        ∑ k ∈ K with p <+: k.path, 1 ≤ ∑ k ∈ K with p <+: k.path, (k.path.length - p.length + 1) := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      by_cases u : p <+: k.path
      · obtain ⟨t, r, q⟩ := turn k u
        have l : k.path.length = p.length + r.length + 1 := by rw [q]; simp; omega
        have f (c : Bool) : p ++ [c] <+: k.path ↔ c = t := by
          rw [q, List.prefix_append_right_inj]; simp
        rw [if_pos u, if_pos u]; simp only [f, List.length_append, List.length_singleton]
        cases t <;> simp <;> omega
      · have n (c : Bool) : ¬ p ++ [c] <+: k.path := fun z => u ((List.prefix_append _ _).trans z)
        simp only [n, u, if_false]; omega
    have one := single_le_sum (f := fun _ : Val => 1) (fun _ _ => Nat.zero_le _) ((mem_filter (p := fun k : Val => p <+: k.path)).2 ⟨m, u⟩)
    change apart (T.get p).fst x ≤ _ at a; change apart (T.get p).snd y ≤ _ at c
    omega
theorem whole_bits (l : b ≤ 2 ^ 64) : (Shape.bits b).whole ≤ b + 6 := by
  cases b with
  | zero => decide
  | succ b =>
    have : (b + 1) / 2 ^ 64 ≤ 1 := Nat.div_le_of_le_mul (by omega)
    simp only [Shape.bits, Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero]
    omega
theorem holds_bits {i : ℕ} (l : i.size ≤ b) : (Shape.bits b).Holds (num i) := by
  cases b with
  | zero => exact congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 l))
  | succ b => exact l
end Grow
theorem Since.writes {κ₀ κ₁ b₀ b₁ n₀ n₁ : ℕ} (h : Since κ w₀ w) (h₀ : Tab κ₀ b₀ n₀ w₀) (h₁ : Tab κ₁ b₁ n₁ w) (l : b ≤ 2 ^ 64) (T : Val) :
    (Shape.table T (.bits b)).Writes keyBits w₀.snd w.snd ((w.fst.nat - w₀.fst.nat) * (4 * κ + b + 8)) := by
  obtain ⟨-, K, c, d, e⟩ := h
  refine ⟨K, fun k m _ => e k m, ?_⟩
  have a := (apart_numbers h₀.2.1 h₁.2.1 (fun k => let ⟨i, u, _⟩ := h₁.2.2.1 k; ⟨i, u⟩) e _ [] rfl Thin.open_nil).trans
    (sum_le_sum_of_subset (filter_subset _ _))
  refine (Nat.add_le_add_right a _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul K _ (4 * κ + b + 8) fun k m => ?_).trans (Nat.mul_le_mul_right _ c)
  have := Thin.length_path k; have := d k m; have := whole_bits l
  omega
theorem Tab.holds (h : Tab κ b n w) (l : b ≤ b') (T : Val) : ((Shape.table T (.bits b')).fill w.snd).Holds w.snd :=
  ⟨rfl, fun k => let ⟨i, u, s⟩ := h.2.2.1 k; u ▸ holds_bits (s.trans l)⟩
end Rime.Counted.Library.Tables
