import Refine.SeedEngineFirm.Proof.Honest.Account.Ends
/-! # A run is a function of its coins -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
variable {R : Type} [CommRing R] {β γ δ : Type → Type}

/-! ## Steps that may refuse -/
theorem bind_ok {α γ : Type} {x : Tried α} {f : α → Tried γ} {y} : (x >>= f).run = some (.ok y) ↔ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok y) := by
  rw [ExceptT.run_bind]
  rcases x.run with _ | a | a <;> simp
theorem map_ok {α γ : Type} {x : Tried α} {f : α → γ} {y} : (f <$> x).run = some (.ok y) ↔ ∃ a, x.run = some (.ok a) ∧ y = f a := by
  rw [map_eq_pure_bind, bind_ok]
  exact exists_congr fun a => and_congr_right fun _ => by simp [eq_comm, pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
theorem lift_ok {α : Type} {e} {x : Option α} {y} : orElse e x = .ok y ↔ x = some y := by cases x <;> simp [orElse]
theorem lift_run {α : Type} {x y : Except Abort α} : (liftM x : Tried α).run = some y ↔ x = y := Option.some_inj
theorem pure_ok {α : Type} {x y : α} : (pure x : Tried α).run = some (.ok y) ↔ x = y := by simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
theorem guard_ok {α : Type} {p : Prop} [Decidable p] {e} {f : PUnit → Tried α} {g : Tried α} {y} :
    (if p then (throw e : Tried PUnit) >>= f else g).run = some (.ok y) ↔ ¬ p ∧ g.run = some (.ok y) := by
  split_ifs with c <;> simp [c]
/-- A loop whose steps are functions of their coins. -/
theorem loop_ok {σ κ : Type} [Inhabited κ] {f : σ → ℕ → Tried σ} {g : ℕ → Tried κ} {F : ℕ → σ → κ → σ} (h : ∀ c l, f c l = F l c <$> g l) (n : ℕ) (c c' : σ) :
    ((List.range n).foldlM f c).run = some (.ok c') ↔ ∃ z : ℕ → κ, (∀ l < n, (g l).run = some (.ok (z l))) ∧
      c' = (List.range n).foldl (fun c l => F l c (z l)) c := by
  induction n generalizing c' with
  | zero => simp [pure_ok, eq_comm]
  | succ n ih =>
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, bind_ok, ih, h, map_ok, List.foldl_concat]
    constructor
    · rintro ⟨_, ⟨z, h1, rfl⟩, a, h2, rfl⟩
      refine ⟨Function.update z n a, fun l hl => ?_, ?_⟩
      · by_cases e : l = n
        · simpa [e] using h2
        · simpa [e] using h1 l (by omega)
      · rw [Function.update_self]
        exact congrArg (F n · a) (List.foldl_ext _ _ c fun c l hl => by rw [Function.update_of_ne (List.mem_range.1 hl).ne])
    · rintro ⟨z, h1, rfl⟩
      exact ⟨_, ⟨z, fun l hl => h1 l (by omega), rfl⟩, _, h1 n (by omega), rfl⟩
def units : Six fun _ => Unit := ⟨(), (), (), (), (), ()⟩
theorem inTurn_two {M : Type → Type} [Monad M] [LawfulMonad M] (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M (γ R))
    (g : ∀ {R : Type} [CommRing R], Checks R → ℕ → Unit → M (δ R)) (F : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → δ R → γ R) (x : Six β)
    (h : Both (fun C i p _ => f C i p = F C i p <$> g C i ()) x x) : inTurn f x = two F x <$> inTurn g units := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  simp only [inTurn, a, b, c, d, e, f, map_eq_pure_bind, bind_assoc, pure_bind, two, units]

/-! ## Weights -/
def draws (C : Checks R) (t : Tape) : List ℕ → ℕ → Option (List (List R) × ℕ)
  | [], i => some ([], i)
  | n :: l, i => (C.draw t n i).bind fun w => (draws C t l w.2).map fun u => (w.1 :: u.1, u.2)
theorem more_eq {α : Type} (C : Checks R) (t n) (step : α → List R → Check.Parts R → Check.Parts R) (l : List α) (c) : Book.more C t n step l c =
    (draws C t (l.map n) c.2).map fun u => ((l.zip u.1).foldl (fun p a => step a.1 a.2 p) c.1, u.2) := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    simp only [Book.more, List.foldlM_cons, List.map_cons, draws] at ih ⊢
    cases C.draw t (n a) c.2 <;> simp [ih, Function.comp_def]
theorem draws_length {C : Checks R} {t} : ∀ {l i u}, draws C t l i = some u → u.1.length = l.length
  | [], _, _, e => by cases e; rfl
  | _ :: _, _, _, e => by
    simp only [draws, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, -, _, e, rfl⟩ := e
    simp [draws_length e]
/-- The counts of weights, and the weights with the place before those of the stars. -/
def dims (y : Book) : List ℕ × List ℕ × List ℕ := ([y.k.lin.length, y.f.lin.length, y.p.lin.length, y.a.lin.length, y.b.lin.length, y.g.lin.length],
  y.grids.map fun g => g.rows * g.outer, y.stars.map fun s => 1 + upto s.lin.length 256)
def weights (d : List ℕ × List ℕ × List ℕ) (t : Tape) : Option Wts := do
  let k ← checkK.draw t d.1[0]! 0
  let f ← checkF.draw t d.1[1]! k.2
  let p ← checkP.draw t d.1[2]! f.2
  let u ← draws checkP t d.2.1 p.2
  let a ← (overTwo 17).draw t d.1[3]! u.2
  let v ← draws (overTwo 17).toChecks t d.2.2 a.2
  let b ← (overTwo 22).draw t d.1[4]! v.2
  let g ← checkLarge.draw t d.1[5]! b.2
  pure ⟨⟨k.1, f.1, p.1, a.1, b.1, g.1⟩, u.1, v.1⟩
theorem draws_zetas (t : Tape) : ∀ {l : List ℕ} {i u}, draws (overTwo 17).toChecks t (l.map (1 + ·)) i = some u → u.1.map (·.getD 0 0) =
    (List.range l.length).map fun n => (drawn 17 t 1 (i + 704 * ((l.take n).map (1 + ·)).sum)).getD 0 0
  | [], _, _, e => by cases e; rfl
  | a :: l, i, _, e => by
    simp only [List.map_cons, draws, fieldL, Option.bind_some, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    rw [List.map_cons, draws_zetas t e, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [drawn, Nat.add_comm 1, List.range_succ_eq_map]) (List.map_congr_left fun n _ => ?_)
    simp [Nat.mul_add, Nat.add_assoc]
theorem weigh_eq (y : Book) (t x) : (y.weigh t 0 x).map (fun c => (c.1, c.2.2)) =
    (weights (dims y) t).map fun w => (first y w x, w.stars.map (·.getD 0 0)) := by
  simp only [Book.weigh, weights, Book.drawn, more_eq, dims, Option.bind_eq_bind, Option.bind_map, Option.map_bind, Option.bind_assoc, Function.comp_def,
    Option.pure_def, Option.map_some]
  refine Option.bind_congr fun k _ => Option.bind_congr fun f _ => Option.bind_congr fun p _ => Option.bind_congr fun u _ =>
    Option.bind_congr fun a _ => Option.bind_congr fun v hv => Option.bind_congr fun b _ => Option.bind_congr fun g _ => congrArg some (Prod.ext rfl ?_)
  have := draws_zetas t (l := y.stars.map fun s => upto s.lin.length 256) (by simpa [Function.comp_def] using hv)
  simpa [Book.zetas, Function.comp_def, List.map_take] using this.symm
theorem weights_fit {y : Book} {t w} (h : weights (dims y) t = some w) : w.Fit y := by
  simp only [weights, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, e1, _, -, _, e2, _, -, _, -, rfl⟩ := h
  exact ⟨(draws_length e1).trans (List.length_map _), (draws_length e2).trans (List.length_map _)⟩
theorem weighed_ok {y : Book} {h x c} : (weighed y h x).run = some (.ok c) ↔ ∃ w, weights (dims y) (coinsAfter h) = some w ∧ c = first y w (sixOf x) := by
  have := congrArg (Option.map (·.1)) (weigh_eq y (coinsAfter h) (sixOf x))
  simp only [Option.map_map, Function.comp_def] at this
  rw [weighed, this]
  cases weights (dims y) (coinsAfter h) <;> simp [ExceptT.lift, ExceptT.mk, ExceptT.run, eq_comm]

/-! ## Levels and the end -/
/-- One coin in each ring where p holds. It refuses where q holds of a coin. -/
def coins (p : ℕ → Prop) [DecidablePred p] (test : Bool) (h : Bytes) : Tried (Six fun R => R) :=
  (inTurn (M := StateT ℕ Tried) (fun C i _ => if p i then do
    let z ← (C.draw (coinsAfter h) 1 (← get) : Option _)
    set z.2
    if test ∧ Meets C.nodes (z.1.getD 0 0) then throw .Test else pure (z.1.getD 0 0)
  else pure 0) units).run' 0
theorem run_map {α γ : Type} (f : α → γ) (x : StateT ℕ Tried α) : (f <$> x).run' 0 = f <$> x.run' 0 := by simp [StateT.run'_eq]
theorem folded_eq (s : Shape) (l kept h c) : folded s l kept h c = two (fun C i p z => if l < s.blocks[i]!.length then
    p.next C (s.blocks[i]!)[l]! false (C.values (kept i)) z else p) c <$> coins (l < s.blocks[·]!.length) true h := by
  rw [folded, coins, ← run_map, ← inTurn_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> simp only [map_bind, map_pure, true_and] <;>
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_ <;> split_ifs <;> rfl
theorem deltas_eq (s : Shape) (x shadow h f c) (busy : Both (fun _ i p _ => p.xw = [] ↔ s.blocks[i]! = []) c c) : deltas s x shadow h f c =
    (List.flatten ∘ asList) <$> two (δ := fun _ => Bytes) (fun C i p θ => if i ∈ s.rings then f i (C.wrap [gap p ((C.values (x i)).getD 0 0) shadow θ]) else []) c
      <$> coins (fun i => i ∈ s.rings ∧ s.blocks[i]! ≠ []) false h := by
  have one {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) (e : p.xw = [] ↔ s.blocks[i]! = []) :
      (if i ∈ s.rings then do
        let y ← (Prove.delta C p ((C.values (x i)).getD 0 0) shadow (coinsAfter h) (← get) : Option _)
        set y.2
        pure (f i (C.wrap [y.1])) else pure [] : StateT ℕ Tried Bytes) =
      (fun θ => if i ∈ s.rings then f i (C.wrap [gap p ((C.values (x i)).getD 0 0) shadow θ]) else []) <$> if i ∈ s.rings ∧ s.blocks[i]! ≠ [] then do
        let z ← (C.draw (coinsAfter h) 1 (← get) : Option _)
        set z.2
        if false ∧ Meets C.nodes (z.1.getD 0 0) then throw .Test else pure (z.1.getD 0 0) else pure 0 := by
    by_cases a : i ∈ s.rings <;> by_cases b : p.xw = [] <;> simp only [a, b, ← e, Prove.delta, gap, if_true, if_false, true_and, false_and, ne_eq,
      not_true, not_false_iff, map_pure, map_bind, Bool.false_eq_true]
    · rfl
    · refine bind_congr fun k => ?_
      cases C.draw (coinsAfter h) 1 k <;> rfl
  rw [deltas, coins, ← run_map (two _ c), ← inTurn_two]
  exact ⟨one _ _ _ busy.1, one _ _ _ busy.2.1, one _ _ _ busy.2.2.1, one _ _ _ busy.2.2.2.1, one _ _ _ busy.2.2.2.2.1, one _ _ _ busy.2.2.2.2.2⟩

end Refine.SeedEngineFirm.Honest.Account
