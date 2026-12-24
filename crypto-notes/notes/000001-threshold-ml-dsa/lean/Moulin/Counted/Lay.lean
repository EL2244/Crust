import Common.Hops.Proof.Eval
import Cost.Statement.Sponge
import Quantum.Proof.WalkChainRuleCut
import Moulin.Counted.GameAAnswer
import Moulin.Counted.GameAOpen
import Moulin.Counted.MainLow
import Moulin.Counted.PhiKept
import Moulin.Counted.ToAllLead
import Moulin.Counted.ToAllMemberAnswer
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Finset
open Cost.Circuit.Shape (known node bits)
open Cost.Data (code)

theorem reads_none : ∀ t : Shape, t.reads .none = 0 | .known _ | .node .. | .cell .. | .table .. => rfl
theorem reads_known (v : Val) : ∀ d : Need, (known v).reads d = 0 | .none | .all | .part .. => rfl
theorem reads_word (w : ℕ) (d : Need) : (bits w).reads d ≤ d.cut (w + 1) + 1 := by
  cases w with
  | zero => cases d <;> exact Nat.zero_le _
  | succ w => cases d <;> simp [Shape.bits, Shape.reads, Need.fst, Need.snd, reads_none, reads_known]
theorem width_word (w : ℕ) : (bits w).width = w := by cases w <;> rfl
theorem reads_node (x y : Shape) (d : Need) : (node x y).reads d ≤ x.reads d.fst + y.reads d.snd + 1 := by
  cases d; exacts [Nat.zero_le _, le_rfl, le_rfl]
theorem cut_le (d : Need) (k : ℕ) : d.cut k ≤ k ∧ d.cut (k + 1) ≤ d.cut k + 1 ∧ ∀ j ≤ k, d.cut j ≤ d.cut k := by
  cases d <;> refine ⟨?_, ?_, fun j hj => ?_⟩ <;> simp only [Need.cut] <;> omega
theorem span_succ (k n : ℕ) (d : Need) : d.span k (n + 1) = if d.snd.span k n = 0 then d.fst.cut (k + 1) - 1 else k + d.snd.span k n := by
  cases d with
  | none => cases n <;> simp [Need.span, Need.snd, Need.fst, Need.cut]
  | all => rw [Need.span]; swap; · simp
           split <;> simp_all
  | part => rw [Need.span]; swap; · simp
            split <;> simp_all
theorem reads_list {k w e : ℕ} (h : w + 3 ≤ k + e) (he : 3 ≤ e) (h' : w ≤ k ∨ w = k + 1 ∧ 4 ≤ e) : ∀ (n : ℕ) (d : Need),
    (rows n (bits w)).reads d ≤ d.span k n + e * n
  | 0, d => by cases d <;> exact Nat.zero_le _
  | n + 1, d => by
    have a := reads_node (bits w) (rows n (bits w)) d
    have b := reads_list h he h' n d.snd
    have c := reads_word w d.fst
    have ⟨c1, c2, c3⟩ := cut_le d.fst (k + 1)
    have c4 := (cut_le d.fst (w + 1)).1
    rw [span_succ, Nat.mul_succ]
    change (node (bits w) (rows n (bits w))).reads d ≤ _
    obtain h' | ⟨rfl, h'⟩ := h'
    · have := c3 (w + 1) (by omega); split_ifs <;> omega
    · split_ifs <;> omega
theorem reads_rows (t : Shape) : ∀ (n : ℕ) (d : Need), (rows n t).reads d ≤ n + ∑ i ∈ range n, t.reads (d.at i)
  | 0, d => by cases d <;> exact Nat.zero_le _
  | n + 1, d => by
    have a := reads_node t (rows n t) d
    have b := reads_rows t n d.snd
    rw [sum_range_succ']
    change (node t (rows n t)).reads d ≤ n + 1 + (∑ i ∈ range n, t.reads (d.snd.at i) + t.reads d.fst)
    omega
theorem reads_matrix (ρ : ℕ) (u : Shape) (d : Need) : (answer ρ 1).reads d ≤ 23076 + 1344 * squeezed 1 u d := by
  have one (e : Need) : (rows 256 (bits 23)).reads e ≤ 768 + 1344 * ((e.span 24 256 + 1343) / 1344) := by
    have := reads_list (k := 24) (w := 23) (e := 3) (by omega) le_rfl (.inl (by omega)) 256 e; omega
  have row (e : Need) : (rows 5 (rows 256 (bits 23))).reads e ≤ 3845 + 1344 * ∑ i ∈ range 5, ((e.at i).span 24 256 + 1343) / 1344 := by
    refine (reads_rows _ 5 e).trans ((Nat.add_le_add_left (sum_le_sum fun i _ => one (e.at i)) 5).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]; omega
  refine (reads_rows _ 6 d).trans ((Nat.add_le_add_left (sum_le_sum fun i _ => row (d.at i)) 6).trans (le_of_eq ?_))
  simp only [squeezed, sum_range_succ, range_zero, sum_empty, Nat.reduceDiv, Nat.reduceMod]
  omega

variable {L : Lent} {a g m m' : ℕ} {b c c' : Code} {t u u' : Shape} {n : Need → ℕ} {v : Val}
variable (L a g) in
def Flows (c : Code) (t u : Shape) (n : Need → ℕ) : Prop := ∃ x ∈ lay L a g c t, x.out = u ∧ ∀ d, x.pre + (x.back d).1 ≤ n d
theorem laid_le {k : Need → ℕ × Need} (h : ∀ d, m + 1 + (k d).1 ≤ n d) : ∃ x ∈ laid u m k, x.out = u ∧ ∀ d, x.pre + (x.back d).1 ≤ n d :=
  ⟨_, rfl, rfl, fun d => by have := h d; dsimp only; split <;> (try dsimp only) <;> omega⟩
theorem Flows.comp (h : Flows L a g c' t u' fun _ => m) (h' : Flows L a g c u' u n) : Flows L a g (.comp c c') t u fun d => n d + m + 1 := by
  obtain ⟨x, e, rfl, p⟩ := h; obtain ⟨y, e', rfl, q⟩ := h'
  unfold Flows; rw [lay, Option.mem_def.1 e, Option.bind_eq_bind, Option.bind_some, Option.mem_def.1 e', Option.bind_some]
  exact laid_le fun d => by have := p (y.back d).2; have := q d; dsimp only at *; omega
theorem Flows.pair (h : Flows L a g c t u fun _ => m) (h' : Flows L a g c' t u' fun _ => m') :
    Flows L a g (.pair c c') t (Shape.both u u') fun _ => m + m' + 1 := by
  obtain ⟨x, e, rfl, p⟩ := h; obtain ⟨y, e', rfl, q⟩ := h'
  unfold Flows; rw [lay, Option.mem_def.1 e, Option.bind_eq_bind, Option.bind_some, Option.mem_def.1 e', Option.bind_some]
  exact laid_le fun d => by have := p d.fst; have := q d.snd; dsimp only at *; omega
theorem Flows.test (h : Flows L a g b t (known v) fun _ => m) (h' : Flows L a g (if v = num 0 then c' else c) t u n) :
    Flows L a g (.ite b c c') t u fun d => n d + m + 1 := by
  obtain ⟨x, e, ex, p⟩ := h; obtain ⟨y, e', rfl, q⟩ := h'
  have p : x.pre ≤ m := le_of_add_le_left (p .none)
  unfold Flows; rw [lay, Option.mem_def.1 e, Option.bind_eq_bind, Option.bind_some, ex]
  rcases v with (_ | k) | _ <;> simp only [if_true, reduceCtorEq, num.injEq, Nat.succ_ne_zero, if_false] at e' <;>
    simp only [Option.mem_def.1 e', Option.bind_eq_bind, Option.bind_some] <;> exact laid_le fun d => by have := q d; omega
theorem flows_fst : Flows L a g .fst (node u u') u fun _ => 1 := laid_le fun _ => le_rfl
theorem flows_snd : Flows L a g .snd (node u u') u' fun _ => 1 := laid_le fun _ => le_rfl
theorem flows_left : Flows L a g .fst (known v) (known v.fst) fun _ => 1 := laid_le fun _ => le_rfl
theorem flows_right : Flows L a g .snd (known v) (known v.snd) fun _ => 1 := laid_le fun _ => le_rfl
theorem flows_num (i : ℕ) : Flows L a g (.num i) t (known (num i)) fun _ => 1 := laid_le fun _ => le_rfl
theorem Flows.le {n' : Need → ℕ} (h : Flows L a g c t u n) (e : ∀ d, n d ≤ n' d) : Flows L a g c t u n' :=
  let ⟨x, h1, h2, h3⟩ := h; ⟨x, h1, h2, fun d => (h3 d).trans (e d)⟩
theorem flows_called {j : Option ℕ} (e : L.out j t = some u) : ∃ x ∈ called L g j t, x.out = u ∧ ∀ d, x.pre + (x.back d).1 ≤
    1 + t.whole + L.fee j t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t u d)) := by
  rw [called, e, Option.bind_some]; exact laid_le fun d => by dsimp only; omega
end Cost.Circuit
