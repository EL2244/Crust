import QuantumEngine.ReadingLabels
/-! The reading of a proof, the history reading, the standard oracle and an instance. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]

variable {Pl L L' S : Type}
/-- Run f s for each s in the list. -/
def Tr.all (f : S → Tr Pl X Y L) : List S → Tr Pl X Y (List L)
  | [] => .ret []
  | s :: r => (f s).bind fun a => (Tr.all f r).bind fun l => .ret (a :: l)
theorem Tr.eval_all (lk : Pl → Y → WithTop X) (f : S → Tr Pl X Y L) (r : List S) :
    (Tr.all f r).eval lk = r.map fun s => (f s).eval lk := by
  induction r with
  | nil => rfl
  | cons s r ih => simp only [Tr.all, Tr.eval_bind, Tr.eval, ih, List.map_cons]
theorem Tr.count_all (lk : Pl → Y → WithTop X) (π : Pl) (f : S → Tr Pl X Y L) (r : List S) :
    (Tr.all f r).count lk π = (r.map fun s => (f s).count lk π).sum := by
  induction r with
  | nil => rfl
  | cons s r ih => simp only [Tr.all, Tr.count_bind, Tr.count, ih, List.map_cons, List.sum_cons, add_zero]
/-- History: run t, then Bd on the first n links that its value lists. -/
def hist (t : Tr Pl X Y L) (links : L → List S) (n : ℕ) (Bd : S → Tr Pl X Y L') : Tr Pl X Y (L × List L') :=
  t.bind fun a => (Tr.all Bd ((links a).take n)).bind fun l => .ret (a, l)
theorem hist_count (lk : Pl → Y → WithTop X) (π : Pl) (t : Tr Pl X Y L) (links : L → List S) (n : ℕ)
    (Bd : S → Tr Pl X Y L') {a b : ℕ} (h1 : t.count lk π ≤ a) (h2 : ∀ s, (Bd s).count lk π ≤ b) :
    (hist t links n Bd).count lk π ≤ a + n * b := by
  simp only [hist, Tr.count_bind, Tr.count, Tr.count_all, add_zero]
  refine add_le_add h1 ((List.sum_le_card_nsmul _ b fun x hx => ?_).trans ?_)
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; exact h2 s
  · rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (List.length_take_le _ _)
theorem hist_log [LinearOrder X] {pl : X → Pl} {log D : DB X Y} (c : Cons pl log D) (t : Tr Pl X Y L)
    (f : t.found (lk pl log)) (links : L → List S) {n : ℕ} (hn : (links (t.eval (lk pl log))).length ≤ n)
    (Bd : S → Tr Pl X Y L') : (hist t links n Bd).eval (lk pl D)
      = (t.eval (lk pl log), (links (t.eval (lk pl log))).map fun s => (Bd s).eval (lk pl D)) := by
  simp only [hist, Tr.eval_bind, Tr.eval, Tr.eval_all, t.eval_log c f, List.take_of_length_le hn]

/-- Stop with the value l0 when the budget of a place is spent. -/
def Tr.cap (l0 : L) : Tr Pl X Y L → (Pl → ℕ) → Tr Pl X Y L
  | .ret l, _ => .ret l
  | .ask π y k, bud => if bud π = 0 then .ret l0 else .ask π y fun x => (k x).cap l0 (Function.update bud π (bud π - 1))
theorem Tr.count_cap (lk : Pl → Y → WithTop X) (π : Pl) (l0 : L) (t : Tr Pl X Y L) :
    ∀ bud, (t.cap l0 bud).count lk π ≤ bud π := by
  induction t with
  | ret l => intro bud; simp [Tr.cap, Tr.count]
  | ask π' y k ih =>
    intro bud
    rw [Tr.cap]
    split_ifs with c
    · simp [Tr.count]
    · have := ih (lk π' y) (Function.update bud π' (bud π' - 1))
      rw [Tr.count]
      split_ifs with e
      · subst e; rw [Function.update_self] at this; omega
      · rw [Function.update_of_ne (Ne.symm e)] at this; omega
theorem Tr.eval_cap (lk : Pl → Y → WithTop X) (l0 : L) (t : Tr Pl X Y L) :
    ∀ bud, (∀ π, t.count lk π ≤ bud π) → (t.cap l0 bud).eval lk = t.eval lk := by
  induction t with
  | ret l => intro bud _; rfl
  | ask π' y k ih =>
    intro bud h
    have a := h π'
    rw [Tr.count, if_pos rfl] at a
    rw [Tr.cap, if_neg (by omega), Tr.eval, Tr.eval]
    refine ih _ _ fun π => ?_
    by_cases e : π' = π
    · subst e; rw [Function.update_self]; omega
    · have := h π
      rw [Tr.count, if_neg e] at this
      rw [Function.update_of_ne (Ne.symm e)]; omega
/-- Look up all fields of x and, in turn, of every call found, to depth n; the value is the set of calls found. -/
def down (fld : X → List (Pl × Y)) : ℕ → X → Tr Pl X Y (Finset X)
  | 0, _ => .ret ∅
  | n + 1, x => (Tr.all (fun κ : Pl × Y => .ask κ.1 κ.2 fun r => WithTop.recTopCoe (.ret ∅)
      (fun x' => (down fld n x').bind fun s => .ret (insert x' s)) r) (fld x)).bind fun l => .ret (l.foldr (· ∪ ·) ∅)
/-- Shared places: bud π₀ π bounds the uses of the place π below a call at the place π₀. -/
theorem down_bud [LinearOrder X] {pl : X → Pl} {fld : X → List (Pl × Y)} {bud : Pl → Pl → ℕ} (π : Pl)
    (h : ∀ x, ((fld x).map fun κ => (if κ.1 = π then 1 else 0) + bud κ.1 π).sum ≤ bud (pl x) π) (D : DB X Y) (n : ℕ) :
    ∀ x, (down fld n x).count (lk pl D) π ≤ bud (pl x) π := by
  induction n with
  | zero => intro x; simp [down, Tr.count]
  | succ n ih =>
    intro x
    simp only [down, Tr.count_bind, Tr.count, Tr.count_all, add_zero]
    refine (List.sum_le_sum fun κ _ => add_le_add le_rfl ?_).trans (h x)
    rcases e : lk pl D κ.1 κ.2 with _ | x'
    · exact Nat.zero_le _
    · show ((down fld n x').bind _).count _ _ ≤ _
      rw [Tr.count_bind, Tr.count, add_zero, ← (mem_filter.1 (Finset.mem_of_min e)).2.1]
      exact ih x'
theorem sub_foldr {s : Finset X} {l : List (Finset X)} (h : s ∈ l) : s ⊆ l.foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    exacts [subset_union_left, (ih h).trans subset_union_right]
/-- Under Cons a logged call x' that a field of x names is found, with all that is found below it. -/
theorem down_log [LinearOrder X] {pl : X → Pl} {fld : X → List (Pl × Y)} {log D : DB X Y} (c : Cons pl log D) {x x' : X}
    {y : Y} (f : (pl x', y) ∈ fld x) (e : log x' = some y) (n : ℕ) :
    insert x' ((down fld n x').eval (lk pl D)) ⊆ (down fld (n + 1) x).eval (lk pl D) := by
  simp only [down, Tr.eval_bind, Tr.eval, Tr.eval_all]
  refine sub_foldr (List.mem_map.2 ⟨_, f, ?_⟩)
  rw [c x' y e]
  exact Tr.eval_bind _ _ _
/-- Pf: rounds z are calls; the value lists the calls found below z and the coins of the other rounds found. -/
def pfR [LinearOrder X] {pl : X → Pl} {fld : X → List (Pl × Y)} {Γ : ℕ}
    (h : ∀ D n x π, (down fld n x).count (lk pl D) π ≤ Γ) (call : Pt → X) (depth : Pt → ℕ) :
    Reading pl Y Pt Val (Finset X × (Pt → Option Val)) Γ where
  rd z g := (down fld (depth z) (call z)).bind fun s =>
    .ret (s, fun z' => if call z' ∈ s ∧ z' ≠ z then some (g z') else none)
  own z g v := by
    congr; funext s; congr; funext z'
    split_ifs with c
    · rw [Function.update_of_ne c.2]
    · rfl
  few z g D π := by
    simp only [Tr.count_bind, Tr.count, add_zero]
    exact h _ _ _ _

/-- No place is shared: fld x lists the fields (place, digest) of the call x, empty if x is ill formed; sub π π' says that the
place π' can lie at or below π.  Fields lie strictly below their call, and apart from each other. -/
structure Places (pl : X → Pl) (Y : Type) where
  fld : X → List (Pl × Y)
  sub : Pl → Pl → Prop
  refl : ∀ π, sub π π
  below : ∀ x, ∀ κ ∈ fld x, ∀ π, sub κ.1 π → sub (pl x) π ∧ pl x ≠ π
  apart : ∀ x, (fld x).Pairwise fun κ κ' => ∀ π, sub κ.1 π → ¬ sub κ'.1 π
namespace Places
variable {pl : X → Pl} (P : Places pl Y)
abbrev down (n : ℕ) (x : X) : Tr Pl X Y (Finset X) := QueryEngine.down P.fld n x
theorem sum_apart {c : S → ℕ} {p : S → Prop} (h : ∀ s, c s ≤ if p s then 1 else 0) {r : List S}
    (a : r.Pairwise fun s s' => p s → ¬ p s') : (r.map c).sum ≤ if ∃ s ∈ r, p s then 1 else 0 := by
  induction r with
  | nil => simp
  | cons s r ih =>
    rw [List.pairwise_cons] at a
    have i := ih a.2
    have j := h s
    rw [List.map_cons, List.sum_cons]
    by_cases k : p s
    · rw [if_neg fun ⟨s', m, e⟩ => a.1 s' m k e] at i
      rw [if_pos k] at j
      rw [if_pos ⟨s, List.mem_cons_self, k⟩]; omega
    · rw [if_neg k] at j
      simp only [List.mem_cons, exists_eq_or_imp, k, false_or]; omega
theorem down_count [LinearOrder X] (D : DB X Y) (π : Pl) (n : ℕ) : ∀ x,
    (P.down n x).count (lk pl D) π ≤ if P.sub (pl x) π ∧ pl x ≠ π then 1 else 0 := by
  induction n with
  | zero => intro x; simp [down, QueryEngine.down, Tr.count]
  | succ n ih =>
    intro x
    simp only [down, QueryEngine.down, Tr.count_bind, Tr.count, Tr.count_all, add_zero]
    refine (sum_apart (p := fun κ : Pl × Y => P.sub κ.1 π) (fun κ => ?_) ((P.apart x).imp fun h => h π)).trans ?_
    · have r := P.refl π
      rcases e : lk pl D κ.1 κ.2 with _ | x'
      · show _ + 0 ≤ _
        split_ifs <;> simp_all
      · have m := (mem_filter.1 (Finset.mem_of_min e)).2.1
        have i := ih x'
        show _ + ((P.down n x').bind _).count _ _ ≤ _
        simp only [Tr.count_bind, Tr.count, add_zero]
        rw [m] at i
        split_ifs at i ⊢ <;> simp_all
    · split_ifs with a b
      · exact le_rfl
      · obtain ⟨κ, m, s⟩ := a; exact absurd (P.below x κ m π s) b
      all_goals simp
/-- What is found lies strictly below x. -/
theorem down_sub [LinearOrder X] (D : DB X Y) (n : ℕ) : ∀ x, ∀ x' ∈ (P.down n x).eval (lk pl D),
    P.sub (pl x) (pl x') ∧ pl x ≠ pl x' := by
  have mf : ∀ (l : List (Finset X)) x', x' ∈ l.foldr (· ∪ ·) ∅ → ∃ s ∈ l, x' ∈ s := fun l x' => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.foldr_cons, mem_union, List.mem_cons, exists_eq_or_imp]; exact Or.imp_right ih
  induction n with
  | zero => intro x x' h; simp [down, QueryEngine.down, Tr.eval] at h
  | succ n ih =>
    intro x x' h
    simp only [down, QueryEngine.down, Tr.eval_bind, Tr.eval, Tr.eval_all] at h
    obtain ⟨s, hs, h⟩ := mf _ _ h
    obtain ⟨κ, m, rfl⟩ := List.mem_map.1 hs
    refine P.below x κ m _ ?_
    rcases e : lk pl D κ.1 κ.2 with _ | x''
    · rw [e] at h; exact absurd h (Finset.notMem_empty _)
    · rw [e] at h
      have h' : x' ∈ ((P.down n x'').bind fun s => .ret (insert x'' s)).eval (lk pl D) := h
      rw [← (mem_filter.1 (Finset.mem_of_min e)).2.1]
      rw [Tr.eval_bind, Tr.eval, mem_insert] at h'
      rcases h' with rfl | h'
      exacts [P.refl _, (ih _ _ h').1]
end Places

/-- The matrix of a map σ on basis states. -/
def pm (σ : W → W) : Matrix W W ℂ := Matrix.of fun w w' => if w = σ w' then 1 else 0
theorem pm_uni {σ : W → W} (h : Function.Injective σ) : UniM (pm σ) := by
  have a : (pm σ).conjTranspose * pm σ = 1 := by
    ext w w'
    simp [pm, Matrix.mul_apply, Matrix.one_apply, h.eq_iff, eq_comm, apply_ite]
  exact ⟨a, mul_eq_one_comm.1 a⟩
theorem qm_pm {Z V : Type} (ad : W → Z) {σ : V → W → W} (k : ∀ v w, ad (σ v w) = ad w) (f : Z → V) :
    qm ad (fun v => pm (σ v)) f = pm fun w => σ (f (ad w)) w := by
  ext w w'
  simp only [qm, pm, Matrix.of_apply]
  by_cases c : ad w = ad w'
  · simp only [c, if_true]
  · rw [if_neg c, if_neg fun e => c (by rw [e, k])]
/-- A query that permutes W according to the value at the address (as adding it to a register) is allowed. -/
theorem qm_uni {Z V : Type} (ad : W → Z) {σ : V → W → W} (h : ∀ v, Function.Injective (σ v))
    (k : ∀ v w, ad (σ v w) = ad w) (f : Z → V) : UniM (qm ad (fun v => pm (σ v)) f) := by
  rw [qm_pm ad k]
  refine pm_uni fun w w' e => ?_
  have a : ad w = ad w' := by rw [← k (f (ad w)) w, ← k (f (ad w')) w']; exact congrArg ad e
  simp only [a] at e
  exact h _ e
theorem pm_single (σ : W → W) (w : W) : (pm σ).mulVec (fun w' => if w' = w then 1 else 0) = fun w' => if w' = σ w then 1 else 0 := by
  funext w'; simp [pm, Matrix.mulVec, dotProduct]

/-- One query is a layer of width 1. -/
theorem qm_loc (ad : W → Pt) (o : Val → Matrix W W ℂ) (g : Pt → Val) (z : Pt) (y : Val) (w w' : W)
    (h : z ∉ ({ad w'} : Finset Pt)) : qm ad o (Function.update g z y) w w' = qm ad o g w w' := by
  simp only [qm, Matrix.of_apply]
  split_ifs with c
  · rw [Function.update_of_ne fun e => h (by rw [← e, c]; exact mem_singleton_self _)]
  · rfl
/-- A toy: ask the name cell x, then ask the coin cell named by the digest, classically. -/
def toy (x : X) : Two (Option Y × Option Val) X Y (Option Y) Val where
  q := 2
  v _ := pm fun w => w
  asks t w := {w.1}
  o t := qm Prod.fst fun v => pm fun w => (w.1, if t = 1 then Equiv.swap none (some v) w.2 else w.2)
  loc t g z y w w' h := qm_loc _ _ g z y w w' h
  nad _ _ := x
  n t y := pm fun w => (if t = 0 then Equiv.swap none y w.1 else w.1, w.2)
  uv _ := pm_uni Function.injective_id
  uo t g := qm_uni Prod.fst (σ := fun v w => (w.1, if t = 1 then Equiv.swap none (some v) w.2 else w.2))
    (fun v w w' e => by by_cases c : t = 1 <;> simpa [c, Prod.ext_iff] using e) (fun _ _ => rfl) g
  un t D := qm_uni (fun _ => x) (fun v w w' e => by by_cases c : t = 0 <;> simpa [c, Prod.ext_iff] using e) (fun _ _ => rfl) D
  i w := if w = (none, none) then 1 else 0
  unit := by simp [apply_ite]
theorem toy_real (x : X) (H : X → Y) (g : Option Y → Val) :
    (toy x).real H g = fun w => if w = (some (H x), some (g (some (H x)))) then 1 else 0 := by
  have a := fun t => qm_pm (W := Option Y × Option Val) Prod.fst
    (σ := fun v w => (w.1, if t = 1 then Equiv.swap none (some v) w.2 else w.2)) (fun _ _ => rfl) g
  have b := fun t => qm_pm (W := Option Y × Option Val) (fun _ => x)
    (σ := fun y w => (if t = 0 then Equiv.swap none y w.1 else w.1, w.2)) (fun _ _ => rfl) fun x => some (H x)
  have s : ∀ (σ : Option Y × Option Val → Option Y × Option Val) w, (pm σ).mulVec (fun w' => if w' = w then 1 else 0)
      = fun w' => if w' = σ w then 1 else 0 := fun σ w => by convert pm_single σ w
  have a0 := a 0; have a1 := a 1; have b0 := b 0; have b1 := b 1
  show (pm _).mulVec ((qm (fun _ => x) _ _).mulVec ((qm Prod.fst _ _).mulVec ((pm _).mulVec ((qm (fun _ => x) _ _).mulVec
    ((qm Prod.fst _ _).mulVec ((pm _).mulVec fun w => if w = (none, none) then 1 else 0)))))) = _
  erw [a0, a1, b0, b1]
  simp only [s]
  simp
theorem toy_works (x : X) : (toy (Val := Val) x).True' (fun w x' => if x' = x then w.1 else (none : Option Y)) ∧
    (toy (Y := Y) (Val := Val) x).Pr (fun w g => w.1 ≠ none ∧ w.2 = some (g w.1)) = 1 := by
  constructor
  · intro H g w n x' y e
    rw [toy_real] at n
    obtain rfl : w = (some (H x), some (g (some (H x)))) := by by_contra c; exact n (if_neg c)
    by_cases c : x' = x <;> simp_all
  · rw [Two.Pr, div_eq_one_iff_eq (by positivity)]
    rw [Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun g _ => by
      rw [Finset.sum_eq_single (some (H x), some (g (some (H x)))) (fun w _ ne => by simp [toy_real, ne]) (by simp)]
      simp [toy_real]]
    simp

end QueryEngine
