import Flurry.Proof.PoolLaw
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.Dist
import Common.Tools.Mean
/-! # The pool: runs before the reduction's turn, at it and after it -/
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function
open scoped ENNReal
variable {I α : Type} (row : I → Row) (A : Mat) (fin : α → ℝ≥0∞)
abbrev Game (I : Type) := Kernel (Call.Reply (I := I)) (State I)
abbrev Table := Bytes → Option Out
/-- The mean of fin over the results of a run. -/
def value (h : Game I) (p : Beside (Call.Reply (I := I)) α) (T : Table) (s : State I) : ℝ≥0∞ :=
  worth (both h) (fun a _ => fin a) p (T, s)
theorem value_ask (h : Game I) (x : Call I) (k) (T) (s) :
    value fin h (.ask (.inr x) k) T s = mean (h x s) fun r => value fin h (k r.1) T r.2 := by
  simp only [value, worth_ask, both, mean_map]
theorem value_hash (h : Game I) (y : Bytes) (k) (T) (s) :
    value fin h (.ask (.inl y) k) T s = mean (hashing y T) fun r => value fin h (k r.1) r.2 s := by
  simp only [value, worth_ask, both, mean_map]
/-- The reduction's answers. -/
def host (a1 a2 : ℝ) (ν : ℕ) (b : Vec 6 Fq) : Game I
  | .early i, s => if s.turn = ν then do
      let g := s.off i + 1; let r ← (row i).wide (g + 1)
      let v := (← rest (row i).σ1 a1 g r.1, ← rest (row i).σ2 a2 g r.2)
      pure (b + image A v, { s with turn := s.turn + 1, ahead := update s.ahead i (some r) })
    else world row ν A (.early i) s
  | x, s => world row ν A x s
theorem solver_eq (a1 a2 : ℝ) (D : Player I) (ν : ℕ) (b : Vec 6 Fq) :
    solver row a1 a2 D ν A b = beside (host row A a1 a2 ν b) (D A) .empty := by
  unfold solver; congr 1
/-- After turn ν the game puts nothing off. -/
def Late (ν : ℕ) (h : Game I) : Prop := ∀ x s, ν < s.turn → h x s = world row 0 A x s
theorem late_world {ν υ : ℕ} (h : υ ≤ ν + 1) : Late row A ν (world row υ A) := by
  rintro (i | i) s hs
  · simp only [world]; rw [if_neg (by omega), if_neg (by omega)]
  · rfl
theorem late_host (a1 a2 : ℝ) (ν : ℕ) (b : Vec 6 Fq) : Late row A ν (host row A a1 a2 ν b) := by
  rintro (i | i) s hs
  · simp only [host]; rw [if_neg (by omega)]; exact late_world row A (Nat.le_succ ν) _ _ hs
  · rfl
/-- The states agree, but that a sum drawn ahead may hold part of the nonces drawn. -/
def Like (s t : State I) : Prop := s.turn = t.turn ∧ ∀ j, (s.off j = t.off j ∧ s.sum j = t.sum j ∧ s.ahead j = t.ahead j) ∨
  ∃ a b, s.ahead j = some a ∧ t.ahead j = some b ∧ a + s.sum j = b + t.sum j
theorem same {ν : ℕ} {h h' : Game I} (l : Late row A ν h) (l' : Late row A ν h') (p : Beside (Call.Reply (I := I)) α)
    (T : Table) {s t : State I} (hs : ν < s.turn) (r : Like s t) : value fin h p T s = value fin h' p T t := by
  refine worth_eq_of_rel (fun s t : Table × State I => s.1 = t.1 ∧ ν < s.2.turn ∧ Like s.2 t.2)
    (fun a _ _ _ => (rfl : fin a = fin a)) ?_ p _ _ ⟨rfl, hs, r⟩
  rintro c ⟨T, s⟩ ⟨T', t⟩ F F' ⟨h1, hs, h2, h3⟩ hF
  dsimp only at h1 hs h2 h3
  subst h1
  rcases c with y | x
  · simp only [both, mean_map]; exact mean_congr _ fun a _ => hF _ _ _ ⟨rfl, hs, h2, h3⟩
  simp only [both, mean_map, l x s hs, l' x t (h2 ▸ hs)]
  rcases x with i | i
  · simp only [world, Nat.not_lt_zero, if_false, mean_map']
    refine mean_congr _ fun x _ => hF _ _ _ ⟨rfl, hs.trans (Nat.lt_succ_self _), congrArg (· + 1) h2, fun j => ?_⟩
    by_cases e : j = i
    · subst e
      simp only [update_self]
      rcases h3 j with ⟨e1, e2, e3⟩ | ⟨a, b, e1, e2, e3⟩
      · exact .inl ⟨e1, by rw [e2], e3⟩
      · exact .inr ⟨a, b, e1, e2, by rw [← add_assoc, e3, add_assoc]⟩
    · simpa only [update_of_ne e] using h3 j
  · have k : ∀ (x : Pair), F (x, T, { s with off := update s.off i 0, sum := update s.sum i 0, ahead := update s.ahead i none }) =
        F' (x, T, { t with off := update t.off i 0, sum := update t.sum i 0, ahead := update t.ahead i none }) := fun x =>
      hF _ _ _ ⟨rfl, hs, h2, fun j => by
        by_cases e : j = i
        · subst e; simp
        · simpa only [update_of_ne e] using h3 j⟩
    simp only [world, mean_map', k]
    rcases h3 i with ⟨e1, e2, e3⟩ | ⟨a, b, e1, e2, e3⟩
    · rw [e1, e2, e3]
    · simp only [e1, e2, Option.elim, mean_pure', e3]
/-- The draw at the call last may be made ahead. -/
theorem ahead (i : I) (p : Beside (Call.Reply (I := I)) α) : ∀ (T : Table) (s : State I), s.ahead i = none →
    value fin (world row 0 A) p T s = mean ((row i).wide (s.off i + 1)) fun r =>
      value fin (world row 0 A) p T { s with ahead := update s.ahead i (some r) } := by
  induction p with
  | ret a => intro T s _; simp [value]
  | draw q k ih =>
    intro T s h
    simp only [value, worth_draw] at ih ⊢
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b T s h
  | ask c k ih =>
    intro T s h
    rcases c with y | j | j
    · simp only [value_hash]; rw [mean_comm]; exact mean_congr _ fun a _ => ih _ _ _ h
    · simp only [value_ask, world, Nat.not_lt_zero, if_false, mean_map']
      rw [mean_comm]; exact mean_congr _ fun a _ => ih _ _ _ h
    · simp only [value_ask, world, mean_map']
      by_cases e : j = i
      · subst e; simp only [h, update_self, Option.elim, mean_pure', update_idem]
      · simp only [update_of_ne e]
        rw [mean_comm]
        refine mean_congr _ fun a _ => (ih _ _ _ ((update_of_ne (Ne.symm e) ..).trans h)).trans ?_
        simp only [update_of_ne (Ne.symm e), update_comm e]
/-- Up to turn ν the reduction answers as the game does, so what holds at turn ν holds from the start. -/
theorem upto (G : ℝ≥0∞ → ℝ≥0∞ → Prop) (refl : ∀ a, G a a)
    (means : ∀ (β : Type) (p : PMF β) (f f' : β → ℝ≥0∞), (∀ b, G (f b) (f' b)) → G (mean p f) (mean p f'))
    (a1 a2 : ℝ) {ν υ : ℕ} (hυ : ν ≤ υ) (μ : PMF (Vec 6 Fq))
    (crux : ∀ i k T (s : State I), s.turn = ν → s.ahead i = none → G (value fin (world row υ A) (.ask (.inr (.early i)) k) T s)
      (mean μ fun b => value fin (host row A a1 a2 ν b) (.ask (.inr (.early i)) k) T s))
    (p : Beside (Call.Reply (I := I)) α) : ∀ (T : Table) (s : State I), s.turn ≤ ν → (∀ j, s.ahead j = none) →
    G (value fin (world row υ A) p T s) (mean μ fun b => value fin (host row A a1 a2 ν b) p T s) := by
  induction p with
  | ret a => intro T s _ _; simpa [value] using refl _
  | draw q k ih =>
    intro T s h h'
    simp only [value, worth_draw] at ih ⊢
    rw [mean_comm]; exact means _ _ _ _ fun b => ih b T s h h'
  | ask c k ih =>
    intro T s h h'
    rcases c with y | j | j
    · simp only [value_hash]; rw [mean_comm]; exact means _ _ _ _ fun a => ih _ _ _ h h'
    · by_cases e : s.turn = ν
      · exact crux j k T s e (h' j)
      · have h1 : s.turn < ν := lt_of_le_of_ne h e
        simp only [value_ask, host, world, if_neg e, if_pos h1, if_pos (h1.trans_le hυ), mean_map']
        rw [mean_comm]; exact means _ _ _ _ fun a => ih _ _ _ h1 h'
    · simp only [value_ask, host, world, mean_map']
      rw [mean_comm]
      refine means _ _ _ _ fun a => ih _ _ _ h fun i => ?_
      show update s.ahead j none i = none
      by_cases e : i = j
      · subst e; exact update_self ..
      · exact (update_of_ne e ..).trans (h' i)
end Flurry.Pool
