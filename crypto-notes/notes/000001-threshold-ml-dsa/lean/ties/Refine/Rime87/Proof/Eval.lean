import Refine.Rime87.Proof.Served
/-! # The model's programs at fixed functions

The value of a bind is a composition, so each step of the model becomes an expression in the values of the hash. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common

section
variable {Z Q α β δ ι : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (v : δ)
@[simp] theorem value_pure (a : α) : value g v (pure a : Prog Z V α) = a := rfl
@[simp] theorem value_ret (a : α) : value g v (.ret a : Prog Z V α) = a := rfl
@[simp] theorem value_call (z : Z) : value g v (call z) = g z := rfl
@[simp] theorem value_sample (p : PMF δ) : value g v (sample p : Prog Z V δ) = v := dif_pos rfl
@[simp] theorem value_bind (p : Prog Z V α) (f : α → Prog Z V β) : value g v (p >>= f) = value g v (f (value g v p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem value_map (f : α → β) (p : Prog Z V α) : value g v (f <$> p) = f (value g v p) := value_bind g v p _
@[simp] theorem value_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), value g v (each n f) = fun i => value g v (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    funext i; simp only [each, value_bind, value_pure, value_each n]; exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem value_ite (p : Prop) [Decidable p] (a b : Prog Z V α) :
    value g v (if p then a else b) = if p then value g v a else value g v b := by split <;> rfl
theorem value_via (τ : (x : Q) → Prog Z V (R x)) (p : Prog Q R α) :
    value g v (p.via τ) = value (fun x => value g v (τ x)) v p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask x k ih => exact (value_bind g v (τ x) _).trans (ih _)
/-- A program that draws nothing does not read the fresh bytes. -/
theorem value_noDraw {δ' : Type} (v' : δ') : ∀ p : Prog Z V α, NoDraw p → value g v p = value g v' p
  | .ret _, _ => rfl
  | .ask z k, h => value_noDraw v' (k (g z)) (h _)
end

/-! ## Steps that may fail -/
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) {α β δ ι : Type} (v : δ)
@[simp] theorem run_pure (a : α) : run O v (pure a) = some a := rfl
@[simp] theorem run_failure : run O v (failure : Y (T φ κ) α) = none := rfl
@[simp] theorem run_lift (p : X (T φ κ) α) : run O v (OptionT.lift p) = some (value (oracle O) v p) := value_bind _ v p _
@[simp] theorem run_bind (y : Y (T φ κ) α) (f : α → Y (T φ κ) β) : run O v (y >>= f) = (run O v y).bind fun a => run O v (f a) := by
  show value _ v (y.run >>= _) = _
  rw [value_bind]; cases h : value (oracle O) v y.run <;> simp only [run, h] <;> rfl
@[simp] theorem run_map (f : α → β) (y : Y (T φ κ) α) : run O v (f <$> y) = (run O v y).map f := by
  show run O v (y >>= fun a => pure (f a)) = _
  rw [run_bind]; cases run O v y <;> rfl
@[simp] theorem run_ite (p : Prop) [Decidable p] (a b : Y (T φ κ) α) :
    run O v (if p then a else b) = if p then run O v a else run O v b := by split <;> rfl
@[simp] theorem run_H (x : Point (G φ κ)) : run (α := no_index x.Ans) O v (H x) = some (hk O x) := rfl
@[simp] theorem run_expandA (rho : Key) : run O v (expandA rho) = some (O.matrix rho) := rfl
@[simp] theorem run_test (p : Prop) : run O v (test p) = if p then some () else none := by unfold test; split <;> rfl
@[simp] theorem run_need (o : Option α) : run O v (need o) = o := rfl
theorem run_discard (y : Y (T φ κ) α) : run O v (discard y) = (run O v y).map fun _ => () := by
  rw [show discard y = (fun _ => ()) <$> y from rfl, run_map]
theorem run_mapM (f : ι → Y (T φ κ) α) : ∀ l : List ι, run O v (l.mapM f) = l.mapM fun i => run O v (f i)
  | [] => by simp [List.mapM_nil]
  | i :: l => by
    rw [List.mapM_cons, List.mapM_cons, run_bind]; simp only [run_bind, run_pure, run_mapM f l]; rfl
theorem run_all (f : ι → Y (T φ κ) Unit) : ∀ l : List ι, run O v (all l f) = if ∀ i ∈ l, run O v (f i) = some () then some () else none
  | [] => by simp [all, List.forM]
  | i :: l => by
    have := run_all f l
    simp only [all, List.forM_eq_forM, List.forM_cons] at this ⊢
    rw [run_bind]; cases h : run O v (f i) <;> simp [h, this]
/-- A list of steps that all pass. -/
theorem run_mapM_some (l : List ι) (f : ι → Y (T φ κ) α) (w : ι → α) (h : ∀ i ∈ l, run O v (f i) = some (w i)) :
    run O v (l.mapM f) = some (l.map w) := by
  rw [run_mapM]; induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]
/-- A list of steps of which one fails. -/
theorem run_mapM_none (l : List ι) (f : ι → Y (T φ κ) α) (h : ∃ i ∈ l, run O v (f i) = none) : run O v (l.mapM f) = none := by
  rw [run_mapM]; induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨i, hi, hn⟩ := h
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [List.mapM_cons, hn]
    · simp [List.mapM_cons, ih ⟨i, hi, hn⟩]
theorem ite_some_iff (P : Prop) [Decidable P] : (if P then some () else none) = some () ↔ P := by split <;> simp [*]
theorem ite_bind (P : Prop) [Decidable P] (k : Unit → Option α) : (if P then some () else none).bind k = if P then k () else none := by
  split <;> rfl

/-! ## Small programs of key generation -/
def viewAt (V : Dig) (k : ℕ) (es : Party (G φ κ) → Entry (G φ κ)) : Dig :=
  hk O (.view V k ((parties _).map fun j => hk O (.entry (es j))) [])
@[simp] theorem run_view (V : Dig) (k : ℕ) (es : Party (G φ κ) → Entry (G φ κ)) : run O v (view V k es) = some (viewAt O V k es) := by
  unfold view; rw [run_bind, run_mapM_some O v _ _ (fun j => hk O (.entry (es j))) fun _ _ => rfl]; rfl
def seedsAt (rs : Dig) (i j : Party (G φ κ)) : List Key := (sent i j).map fun C => hk O (.dealDraw rs (.seed C))
@[simp] theorem run_dealSeeds (rs : Dig) (i j : Party (G φ κ)) : run O v (dealSeeds rs i j) = some (seedsAt O rs i j) :=
  run_mapM_some O v _ _ _ fun _ _ => run_H O v _
def keyIdAt (K : Key) (sid : Dig) (i j : Party (G φ κ)) : Dig := Prf.use φ.F K (.id (256 * pairNumber i j) (hk O (.id sid)))
@[simp] theorem run_keyId (K : Key) (sid : Dig) (i j : Party (G φ κ)) : run O v (keyId K sid i j) = some (keyIdAt O K sid i j) := rfl
@[simp] theorem run_identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) :
    run (α := no_index (B 4627)) O v (Model.identitySign (ρ := ρ) (W := φ.world87 κ) seed c m rnd) =
      φ.sign (hk O (.identity seed)) (context c) m.bytes rnd := rfl
/-- The bytes under the stream of a box. -/
def unmasked (seed : Key) (b : Box) : Bytes := xorBytes b.1 (hk O (.box seed b.2)).bytes
theorem run_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : run O v (unbox seed gid i b) =
    if hk O (.mac seed gid i (unmasked O seed b)) = b.2 then some (unmasked O seed b) else none := by
  simp only [unbox, run_bind, run_H, run_test, Option.bind_some, run_pure]
  by_cases h : hk O (.mac seed gid i (unmasked O seed b)) = b.2
  · rw [if_pos h, if_pos (by exact h)]; rfl
  · rw [if_neg h, if_neg (by exact h)]; rfl

/-! ## Steps of a signer -/
variable (a : Held (G φ κ))
@[simp] theorem runAs_pure (x : α) : runAs O a v (pure x) = x := rfl
@[simp] theorem runAs_bind (z : Masked.Z ρ (φ.world87 κ) α) (f : α → Masked.Z ρ (φ.world87 κ) β) :
    runAs O a v (z >>= f) = runAs O a v (f (runAs O a v z)) := by
  simp only [runAs, value_via, value_bind]
@[simp] theorem runAs_map (f : α → β) (z : Masked.Z ρ (φ.world87 κ) α) : runAs O a v (f <$> z) = f (runAs O a v z) :=
  runAs_bind O v a z _
@[simp] theorem runAs_each (n : ℕ) (f : Fin n → Masked.Z ρ (φ.world87 κ) α) :
    runAs O a v (each n f) = fun i => runAs O a v (f i) := by simp only [runAs, value_via, value_each]
@[simp] theorem runAs_ite (p : Prop) [Decidable p] (x y : Masked.Z ρ (φ.world87 κ) α) :
    runAs O a v (if p then x else y) = if p then runAs O a v x else runAs O a v y := by split <;> rfl
@[simp] theorem runAs_sample (p : PMF δ) : runAs O a v (sample p) = v := dif_pos rfl
end Rime.Mldsa87.MaskedForm.Tie
