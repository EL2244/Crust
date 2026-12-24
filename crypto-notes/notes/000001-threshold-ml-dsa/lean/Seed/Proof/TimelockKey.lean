import Seed.Statement.Timelock
import Seed.Proof.TimelockTools
/-! # The game on one key as a tree -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Timelock
open Classical Common Finset Seed.Keys Seed.Tree
open scoped ENNReal
variable {C Lb : Type} (k : Kem C)
attribute [local irreducible] secret

theorem ite_inst {X : Type} {P : Prop} (i j : Decidable P) (a b : X) : @ite X P i a b = @ite X P j a b := by congr
theorem join_ite {X Y : Type} (o : Option X) {P : Prop} (i : Decidable P) (j : Decidable (o.isSome ∧ P)) (v : Option Y) :
    (o.map fun _ => @ite _ P i v none).join = @ite _ (o.isSome ∧ P) j v none := by
  cases o <;> simp
/-- What the first call shows. -/
abbrev Info := (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec)
def info (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (t : Keys.Vec) : Info := (fun i => a i * a i, (secret a).map fun _ => (ω, t))
/-- The pair is not the challenge's. -/
def Free (x : Word × C) (β : Bool) (T : Tables Lb C) (h : Held Lb) (l : Lb) (b : Sent C) : Prop :=
  ∀ c ∈ h, (l, b) ≠ (c.1, sealMsg T x c.1 (if β then c.2.2 else c.2.1))
/-- The answers when the view has a key (on) and r gives the shared key of a ciphertext. -/
def reply (i : Info) (on : Prop) (r : C → Word) (x : Word × C) (β : Bool) (T : Tables Lb C) (h : Held Lb) :
    (u : Call Lb C) → u.Reply
  | .start => i
  | .challenge l M₀ M₁ => if on ∧ h = none then some (sealMsg T x l (if β then M₁ else M₀)) else none
  | .verdict l b => if on ∧ Free x β T h l b then openMsg T (r b.1) l b else none
  | .tag y => T.1 y
  | .mask y => T.2.1 y
  | .reject u => T.2.2 u
abbrev heldAt (xs : List (Call Lb C)) : Held Lb := after Call.step none xs
/-- The reader that takes κ for c. -/
def upto (r : C → Word) (c : C) (κ : Word) (c' : C) : Word := if c' = c then κ else r c'
/-- The chance of the event E on the guess and the calls. -/
def pv (𝒜 : Adversary Lb C) (i : Info) (on : Prop) (r : C → Word) (x : Word × C) (β : Bool) (T : Tables Lb C)
    (E : Bool → List (Call Lb C) → Prop) : ℝ :=
  (val (fun xs u => reply i on r x β T (heldAt xs) u) (fun a xs => if E a xs then 1 else 0) 𝒜 []).toReal
theorem pv_unit (𝒜 : Adversary Lb C) (i on r x β T E) : 0 ≤ pv 𝒜 i on r x β T E ∧ pv 𝒜 i on r x β T E ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using val_le_one _ _ _ _)⟩
theorem pv_off (𝒜 : Adversary Lb C) (i) {on : Prop} (ho : ¬ on) (r r' x x' β T E) :
    pv 𝒜 i on r x β T E = pv 𝒜 i on r' x' β T E := by
  unfold pv
  congr 2
  funext xs u
  cases u <;> simp [reply, ho]
theorem pv_or (𝒜 : Adversary Lb C) (i on r x β T) {E E₁ : Bool → List (Call Lb C) → Prop} (F : Prop)
    [Decidable F] (h : ∀ a xs, E a xs → E₁ a xs ∨ F) : pv 𝒜 i on r x β T E ≤ pv 𝒜 i on r x β T E₁ + if F then 1 else 0 := by
  split_ifs with hF
  · linarith [(pv_unit 𝒜 i on r x β T E).2, (pv_unit 𝒜 i on r x β T E₁).1]
  · rw [add_zero]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one _ _ _ _))
      (val_mono _ (fun a xs => ?_) _ _)
    by_cases hE : E a xs
    · simp [hE, (h a xs hE).resolve_right hF]
    · simp [hE]

theorem answer_eq (a ω t x β) (T : Tables Lb C) (h : Held Lb) (y : Fin 2 → Keys.Vec) (hy : ∀ y' ∈ secret a, y' = y)
    (u : Call Lb C) : answer k a ω t x β T h u = reply (info a ω t) ((secret a).isSome)
      (k.decaps (k.keyOf (rho ω) y) (T.2.2 (pack (y 0)))) x β T h u := by
  cases u with
  | verdict l b =>
    simp only [answer, reply]
    cases hs : secret a with
    | none => simp
    | some y' =>
      obtain rfl := hy y' hs
      simp only [Option.map_some, Option.bind_some, Option.isSome_some, true_and]
      exact ite_inst _ _ _ _
  | challenge l M₀ M₁ => exact ite_inst _ _ _ _
  | _ => rfl

/-- The state that run keeps. -/
def both : Call Lb C → Held Lb × List (Fin 205 → Zp) → Held Lb × List (Fin 205 → Zp)
  | .reject v, s => (s.1, v :: s.2)
  | u, s => (u.step s.1, s.2)
theorem both_fst (xs : List (Call Lb C)) : (after both (none, []) xs).1 = heldAt xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    show (both u (after both (none, []) xs)).1 = u.step (heldAt xs)
    rw [← ih]
    cases u <;> rfl
theorem both_snd (xs : List (Call Lb C)) (v) : v ∈ (after both (none, []) xs).2 ↔ .reject v ∈ xs := by
  induction xs with
  | nil => simp [after]
  | cons u xs ih =>
    show v ∈ (both u (after both (none, []) xs)).2 ↔ _
    rw [List.mem_cons, ← ih]
    cases u <;> simp [both]
variable [Fintype C] [Fintype Lb]
theorem sv_run (O : C → Word) (a ω ek) (read : C → Prog C (fun _ => Word) Word) (r : C → Word)
    (hr : ∀ c g, sv O g (read c) = g (r c)) (x β) (T : Tables Lb C) (𝒜 : Adversary Lb C)
    (E : Bool × List (Fin 205 → Zp) → Prop) (E' : Bool → List (Call Lb C) → Prop)
    (hE : ∀ b xs, E (b == β, (after both (none, []) xs).2) ↔ E' b xs) :
    (sv O (fun o => if E o then 1 else 0) (run k a ω ek read x β T 𝒜)).toReal =
      pv 𝒜 (info a ω ek.2) ((secret a).isSome) (upto r x.2 x.1) x β T E' := by
  unfold run pv
  rw [sv_bind]
  congr 1
  refine (sv_serve O _ both (none, []) (fun s u => reply (info a ω ek.2) ((secret a).isSome) (upto r x.2 x.1) x β T s.1 u)
    (fun u s g => ?_) _ 𝒜 []).trans ?_
  · cases u with
    | verdict l b =>
      have e : ∀ κ (i : Decidable (Free x β T s.1 l b)) j,
          ((secret a).map fun _ => @ite _ (Free x β T s.1 l b) i (openMsg T κ l b) none).join =
          @ite _ ((secret a).isSome ∧ Free x β T s.1 l b) j (openMsg T κ l b) none := fun κ _ _ =>
        join_ite _ _ _ _
      have e2 : both (.verdict l b) s = s := by
        obtain ⟨h, L⟩ := s
        cases h <;> rfl
      simp only [sv_map, reply, upto, e2]
      by_cases hc : b.1 = x.2
      · rw [if_pos hc, if_pos hc, sv_pure]
        exact congrArg g (Prod.ext (e _ _ _) rfl)
      · rw [if_neg hc, if_neg hc, hr]
        exact congrArg g (Prod.ext (e _ _ _) rfl)
    | challenge l M₀ M₁ => exact congrArg g (Prod.ext (ite_inst _ _ _ _) rfl)
    | _ => rfl
  · simp only [both_fst, sv_pure]
    exact val_congr _ (fun b xs => by rw [if_congr (hE b xs) rfl rfl]) _ _
end Seed.Timelock
