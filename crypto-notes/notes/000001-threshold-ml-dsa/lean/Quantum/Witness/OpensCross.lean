import Common.OracleGames.Proof.CoinCountPure
import Quantum.Witness.OpensCrossRows
import Quantum.Proof.SquaredStem
import Quantum.Statement.Tell
import Quantum.Proof.BaseMean
import Common.Prog
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
/-! # A control for Opens: one phase call and 120 classical asks among 256 keys

The adversary marks the true key by one phase call, measures in the rows of a regular Hadamard matrix, and asks the 120
keys at which the row has the sign -1. It meets the key with chance 1215/2048, above (16 + 120)/256. -/
noncomputable section
namespace Quantum.Cross
open Classical Finset Matrix Common Common.Tell Quantum.Hiding.Wit
open scoped ENNReal

/-- some k asks at the key k, and none asks for the challenge. -/
abbrev Q := Option (Fin 256)
abbrev R : Q → Type := fun _ => Option Bool
abbrev T := Tree (regs 256) (Bool × Q) (fun c => R c.2) Bool
abbrev Ω := Unit × Bool × (Unit → Fin 256)
def o (x : Q) : Bool := x.isSome
/-- Asks each key of the list, keeps the secret if one shows it, and compares it with the challenge. -/
def scan : List (Fin 256) → Option Bool → T
  | [], a => .ask (false, none) fun r => .ret (a == r)
  | k :: L, a => .ask (true, some k) fun r => scan L (r.or a)
def routine (x : Fin 256) : Prog (Bool × Q) (fun c => R c.2) (ZMod 2) :=
  .ask (true, some x) fun r => .ret (if r.isSome then 1 else 0)
def tree (B : Fin 256 → Fin 256 → Bool) : T := .layer {0} routine (.act 256 (rows B)
  (Fin.cons (α := fun _ => T) (scan [] none) fun y => scan (block B y).toList none))
def G : Opening R Unit Bool Unit (Fin 256) Bool where
  names x := x.map fun k => ((), k)
  cell y _ := y
  read _ c := some c
  table _ _ _ := none
  shown _ := ∅
  safe _ Θ := Θ = ∅
  answer b _ y _ _ _ := some (if b then y else !y)
theorem law : G.Law := by
  refine ⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ h e => Set.subset_eq_empty h e, fun _ _ _ h => h, fun z k xs Θ h => ?_⟩
  cases (h : Θ = ∅)
  exact ⟨not, fun a b e => by simpa using e, fun y => ⟨fun _ h => h.elim, fun _ _ _ => rfl⟩⟩
def an (x : Q) (m : Unit) : Common.Coin.Prog Q R (R x × Unit) := .ask x fun r => .ret (r, m)
def H (b : Bool) (w : Ω) (c : Bool × Q) (s : List Q) : R c.2 × List Q :=
  if asks o c then (G.oracle w s c.2, s) else G.step b w c.2 s

theorem caps_scan (ok) (L : List (Fin 256)) (a) (n : ℕ) (hn : L.length ≤ n) : (scan L a).Caps (asks o) ok 0 0 n := by
  induction L generalizing a n with
  | nil => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | cons k L ih =>
    have : L.length + 1 ≤ n := hn
    exact ⟨show 1 ≤ n by omega, fun _ => ih _ _ (show L.length ≤ n - 1 by omega)⟩
variable {B : Fin 256 → Fin 256 → Bool}
theorem caps_tree (h : Regular B) : (tree B).Caps (asks o) (Stems (asks o) id · [] 1) 1 1 120 := by
  refine ⟨fun x => ⟨rfl, by simp [Stems]⟩, by simp, le_rfl, by convert rows_keep h, fun i => ?_⟩
  refine Fin.cases ?_ (fun y => ?_) i
  · exact caps_scan _ [] _ _ (Nat.zero_le _)
  · exact caps_scan _ _ _ _ (by rw [length_toList, card_block h])
theorem val_via {σ α : Type} (h : (c : Bool × Q) → σ → R c.2 × σ) (e : ∀ s, h (false, none) s = h (true, none) s)
    (g : α → σ → ℝ≥0∞) (D : Player R α) (s : σ) :
    Ahead.val h (fun a s => g a.1 s) (Tell.via o an D ()) s = Ahead.val h g D s := by
  unfold Tell.via
  induction D generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Common.mean p) (funext fun b => ih b s)
  | ask c k ih =>
    obtain ⟨b, x⟩ := c
    cases b
    · exact congrArg (Common.mean _) (funext fun r => ih r.1 r.2)
    · cases x
      · refine .trans ?_ (congrArg (fun y : Option Bool × σ =>
          Common.mean (PMF.pure y) fun r : Option Bool × σ => Ahead.val h g (k r.1) r.2) (e s))
        exact congrArg (Common.mean _) (funext fun r => ih r.1 r.2)
      · exact congrArg (Common.mean _) (funext fun r => ih r.1 r.2)
theorem tsum_pure {β : Type} (a : β) (F : β → ℝ≥0∞) : ∑' r, PMF.pure a r * F r = F a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
/-- The value of a routine at the draws w. -/
def val (b : Bool) (w : Ω) (s : List Q) (f : Prog (Bool × Q) (fun c => R c.2) (regs 256).V) : (regs 256).V :=
  Telling.readOff (fun c => (H b w c s).1) f
def form (b : Bool) (w : Ω) (t : T) (ψ : (regs 256).Basis → ℂ) (s : List Q) : ℝ≥0∞ :=
  t.form (fun c s => .pure (H b w c s)) (val b w) (fun y => ind (y.1 = true)) ψ s
theorem H_key (b w k s) : H b w (true, some k) s = (if k = w.2.2 () then some w.2.1 else none, s) := by
  by_cases h : k = w.2.2 () <;> simp [H, asks, o, Opening.oracle, G, h, Option.filter]
theorem form_scan (b : Bool) (w : Ω) (L : List (Fin 256)) (a : Option Bool) (ha : a = none ∨ a = some w.2.1) (ψ s) :
    form b w (scan L a) ψ s = if b = true ∧ (w.2.2 () ∈ L ∨ a = some w.2.1) then .ofReal (mass ψ) else 0 := by
  induction L generalizing a with
  | nil =>
    have e : H b w (false, none) s = (some (if b then w.2.1 else !w.2.1), none :: s) := rfl
    simp only [form, scan, Tree.form, tsum_pure, e]
    rcases ha with rfl | rfl <;> cases b <;> cases w.2.1 <;> simp [ind]
  | cons k L ih =>
    have := ih ((H b w (true, some k) s).1.or a)
    simp only [form, scan, Tree.form, tsum_pure, H_key] at this ⊢
    by_cases h : k = w.2.2 ()
    · rw [this (by simp [h])]; simp [h]
    · rw [this (by simpa [h] using ha)]; simp [h, Ne.symm h]
theorem form_tree (b : Bool) (w : Ω) : form b w (tree B) (vec (flat 256)) [] = ∑ y, if b = true ∧ B y (w.2.2 ()) = true then
    .ofReal (mass (proj (row B y) *ᵥ vec fun x => if decide (x = w.2.2 ()) then -flat 256 x else flat 256 x)) else 0 := by
  have v : (fun x : Fin 256 => val b w [] (routine x)) = fun x => if decide (x = w.2.2 ()) then 1 else 0 := by
    funext x
    by_cases h : x = w.2.2 () <;> simp [val, routine, Telling.readOff, H_key, h]
  have e := fun L ψ => form_scan b w L none (.inl rfl) ψ []
  simp only [form] at e
  simp only [form, tree, Tree.form]
  rw [v, shift_vec, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, e, rows]
  simp [block]
theorem chance_eq (h : Regular B) (i : Fintype Ω) (b : Bool) :
    @chanceOn _ _ _ _ _ i _ o (G.step b) G.oracle [] (Tell.via o an ((tree B).shadow (vec (flat 256))) ()) (fun a _ _ => a.1 = true) =
      if b then 1215 / 2048 else 0 := by
  obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
  have one (w : Ω) : Ahead.val (H b w) (fun a _ => ind (a.1 = true)) (Tell.via o an ((tree B).shadow (vec (flat 256))) ()) [] =
      ∑ y, if b = true ∧ B y (w.2.2 ()) = true then ENNReal.ofReal ((18 / 256) ^ 2) else 0 := by
    rw [val_via (H b w) (fun _ => rfl) (fun a _ => ind (a = true)), Telling.valued.1]
    have := formed _ _ _ _ _ (tree B) _ _ _ _ _ (fun c s => .pure (H b w c s)) (val b w) (fun y => ind (y.1 = true))
      (vec (flat 256)) [] (caps_tree h) fun f s hf =>
        Telling.valued.2.1 _ _ _ _ _ _ _ _ (H b w) f s (fun c s hc => by simp [H, hc]) hf
    rw [mass_flat, ENNReal.ofReal_one, mul_one] at this
    refine this.trans ((form_tree b w).trans (sum_congr rfl fun y _ => ?_))
    split_ifs with hy
    · rw [mass_marked h hy.2]
    · rfl
  have all : (Common.mean (unif Ω) fun w => Ahead.val (H b w) (fun a _ => ind (a.1 = true))
      (Tell.via o an ((tree B).shadow (vec (flat 256))) ()) []).toReal = if b then 1215 / 2048 else 0 := by
    simp only [one, Common.mean, tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum]
    cases b
    · simp
    · have c (y) : ∑ k : Unit → Fin 256, (if B y (k ()) = true then ENNReal.ofReal ((18 / 256) ^ 2) else 0) =
          120 * ENNReal.ofReal ((18 / 256) ^ 2) := by
        refine ((Equiv.funUnique Unit (Fin 256)).sum_comp
          fun x => if B y x = true then ENNReal.ofReal ((18 / 256) ^ 2) else 0).trans ?_
        rw [← sum_filter, sum_const, show (univ.filter fun x => B y x = true) = block B y from rfl, card_block h]
        simp
      simp only [true_and, Fintype.sum_prod_type]
      simp only [sum_comm (s := (univ : Finset (Unit → Fin 256))), c]
      simp [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (18 / 256) ^ 2 by positivity)]
      norm_num
  exact all
theorem opensFailsAtPair : OpensFailsAtPair := by
  obtain ⟨B, h⟩ := exists_regular
  refine ⟨Q, Bool, R, ⟨regs 256, vec (flat 256), fun _ => tree B⟩, o, 1, 1, 120, ⟨mass_flat, fun _ => caps_tree h⟩, fun r => ?_⟩
  have := r Q Unit Unit Bool Unit (Fin 256) Bool R o an () G (fun a _ => a.1 = true)
    (fun x m => ⟨fun _ => trivial, fun hx => ⟨hx, one_pos, fun _ => trivial⟩⟩) (fun _ _ _ => rfl) law
  simp only [Attacker.shadow] at this
  rw [chance_eq h, chance_eq h] at this
  norm_num at this
end Quantum.Cross
