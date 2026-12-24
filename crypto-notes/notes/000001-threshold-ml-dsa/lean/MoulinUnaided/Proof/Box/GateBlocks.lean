import MoulinUnaided.Proof.Box.GateGrow
import MoulinUnaided.Proof.Box.GateRun
open Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable (O : Table) (C : Caps) {l : List KeyState} {of : ℕ}

def boxTry (r : Proof.Row) (a : Fin 4 → Both Fp) (b : Drawn) (d : Fin 4 → Pair) (i : Fin 4) : Proof.Box.Attempt :=
  let x := Proof.slice b.1.nonce i; let e := residue r (modP x - a i) (d i); ⟨x, (b.2 i).1.gn, (b.2 i).2, a i, e, d i + e, .made⟩
abbrev Blocks := List (ℕ × (Fin 4 → Proof.Box.Attempt))
def addBlocks (k : KeyState) (L : Blocks) : KeyState := { k with tries := { k.tries with blocks := k.tries.blocks ++ L } }
def dither4 (r : Proof.Row) : PMF (Fin 4 → Pair) := each 4 fun _ => dither r
theorem run_block (h : of < l.length) {k : KeyState} {no : ℕ} (hl : k.live.isSome) (h1 : k.tries.blocks.lookup no = none)
    (h2 : k.tries.blocks.length < C.blocks) (a : Fin 4 → Both Fp) (F : (Fin 4 → Pair) × List KeyState → ℝ≥0∞) :
    run O C (under of (.use (.block no a)) 0) (l.set of k) F = avg (unif Drawn) fun b => avg (dither4 k.cls.row) fun d =>
      F (fun i => (boxTry k.cls.row a b d i).e, l.set of (addBlocks k [(no, boxTry k.cls.row a b d)])) := by
  obtain ⟨⟨pk, T⟩, e⟩ := Option.isSome_iff_exists.1 hl
  rw [run_under O C h, step]
  simp only [e]
  rw [at_map, Box.use, if_pos ⟨h1, h2⟩, at_bind, at_sample]
  refine congrArg _ (funext fun b => ?_)
  rw [at_bind, at_sample]
  refine congrArg _ (funext fun d => ?_)
  rw [at_pure, addBlocks, e]
  rfl
def blocksOf {n : ℕ} (c : Fin n → Prop) [DecidablePred c] (no : Fin n → ℕ) (τ : Fin n → Fin 4 → Proof.Box.Attempt) : Blocks :=
  (List.ofFn fun b => if c b then [(no b, τ b)] else []).flatten
theorem mem_blocksOf {n : ℕ} {c : Fin n → Prop} [DecidablePred c] {no : Fin n → ℕ} {τ : Fin n → Fin 4 → Proof.Box.Attempt} {x} :
    x ∈ blocksOf c no τ ↔ ∃ b, c b ∧ x = (no b, τ b) := by
  simp only [blocksOf, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, h⟩
    split_ifs at h with hb
    · exact ⟨b, hb, List.mem_singleton.1 h⟩
    · cases h
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, by simp [hb]⟩
theorem lookup_of_mem {γ : Type} {j : ℕ} {x : γ} : ∀ {L : List (ℕ × γ)}, (j, x) ∈ L → (∀ y, (j, y) ∈ L → y = x) →
    L.lookup j = some x
  | (i, z) :: L, h, h' => by
    by_cases e : j = i
    · subst e; rw [h' z List.mem_cons_self]; simp
    · have e' : (j == i) = false := by simpa using e
      rw [List.lookup_cons, e']
      exact lookup_of_mem ((List.mem_cons.1 h).resolve_left fun h => e (congrArg Prod.fst h))
        fun y hy => h' y (List.mem_cons_of_mem _ hy)
theorem mean_succ {α : Type} {n : ℕ} (μ : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    avg (each (n + 1) μ) g = avg (μ 0) fun a => avg (each n fun i => μ i.succ) fun v => g (Fin.cons a v) := by
  rw [each]
  simp only [mean_bind', mean_pure']
theorem run_succ {α : Type} {n : ℕ} (f : Fin (n + 1) → Boxed α) (F : (Fin (n + 1) → α) × List KeyState → ℝ≥0∞) :
    run O C (each (n + 1) f) l F = run O C (f 0) l fun r => run O C (each n fun i => f i.succ) r.2 fun r' =>
      F (Fin.cons r.1 r'.1, r'.2) := by
  rw [each]
  simp only [run_bind, run_pure]
theorem run_blocks (h : of < l.length) : ∀ (n : ℕ) (c : Fin n → Prop) [DecidablePred c] (no : Fin n → ℕ)
    (a : Fin n → Fin 4 → Both Fp) (k : KeyState), k.live.isSome → Injective no → (∀ b, k.tries.blocks.lookup (no b) = none) →
    k.tries.blocks.length + n ≤ C.blocks → ∀ F : (Fin n → Fin 4 → Pair) × List KeyState → ℝ≥0∞,
    run O C (each n fun b => if c b then under of (.use (.block (no b) (a b))) 0 else pure 0) (l.set of k) F =
      avg (each n fun _ => unif Drawn) fun b => avg (each n fun _ => dither4 k.cls.row) fun d =>
        F (fun j => if c j then fun i => (boxTry k.cls.row (a j) (b j) (d j) i).e else 0,
          l.set of (addBlocks k (blocksOf c no fun j => boxTry k.cls.row (a j) (b j) (d j))))
  | 0, c, _, no, a, k, _, _, _, _, F => by
    simp only [each, run_pure, mean_pure', blocksOf, List.ofFn_zero, List.flatten_nil, addBlocks, List.append_nil]
    exact congrArg (fun v => F (v, _)) (Subsingleton.elim _ _)
  | n + 1, c, _, no, a, k, hl, hi, h1, h2, F => by
    have hi' : Injective fun i : Fin n => no i.succ := hi.comp (Fin.succ_injective n)
    have cons (v : Fin 4 → Pair) (w : Fin n → Fin 4 → Pair) (x : Fin (n + 1) → Fin 4 → Pair) (e0 : x 0 = v)
        (e1 : ∀ i, x i.succ = w i) : Fin.cons v w = x := funext fun i => Fin.cases e0.symm (fun i => (e1 i).symm) i
    simp only [run_succ, mean_succ, mean_comm (each n fun _ => unif Drawn) (dither4 _), blocksOf,
      List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ]
    by_cases h0 : c 0
    · simp only [if_pos h0]
      rw [run_block O C h hl (h1 0) (by omega)]
      refine congrArg _ (funext fun b => congrArg _ (funext fun d => ?_))
      rw [run_blocks h n (fun i => c i.succ) _ _ (addBlocks k _) hl hi' (fun i => by
        rw [addBlocks, List.lookup_append, h1, lookup_none fun x hx => by
          rw [List.mem_singleton.1 hx]; exact fun e => Fin.succ_ne_zero i (hi e).symm]; rfl)
        (by simp only [addBlocks, List.length_append, List.length_singleton]; omega)]
      refine congrArg _ (funext fun b' => congrArg _ (funext fun d' => congrArg F (Prod.ext ?_ ?_)))
      · exact cons _ _ _ (if_pos h0) fun _ => rfl
      · simp only [addBlocks, blocksOf, List.append_assoc]
    · simp only [if_neg h0, run_pure, List.nil_append]
      rw [run_blocks h n (fun i => c i.succ) _ _ k hl hi' (fun i => h1 _) (by omega)]
      refine ((mean_congr _ fun b _ => (mean_congr _ fun d _ => ?_).trans (mean_const _ _)).trans (mean_const _ _)).symm
      refine congrArg _ (funext fun b' => congrArg _ (funext fun d' => congrArg F (Prod.ext ?_ rfl)))
      exact (cons _ _ _ (if_neg h0) fun _ => rfl).symm
end MoulinUnaided.Box.Gate
