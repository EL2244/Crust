import MoulinMajority.Sealed.Proof.TablesTop
/-! # Tables that agree under a growing one-to-one relation, and the box of hidden names with names in cells -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Many
open Classical Function Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (put_same both_ask serve_nest)
open Common hiding put put_self put_ne
open scoped ENNReal
variable {N H X Z Z' Q Q' Q'' α σ τ : Type} {Y : X → Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-! ## Twin tables -/
/-- The relation is one to one, and related cells hold values of one type. -/
structure Pairs (V : Z → Type) (V' : Z' → Type) (r : Z → Z' → Prop) : Prop where
  left : ∀ {z a b}, r z a → r z b → a = b
  right : ∀ {a b z}, r a z → r b z → a = b
  type : ∀ {z z'}, r z z' → V z = V' z'
/-- Related cells hold the same, and all other cells are empty. -/
structure Twin (r : Z → Z' → Prop) (T : Tab V) (T' : Tab V') : Prop where
  same : ∀ z z', r z z' → HEq (T z) (T' z')
  left : ∀ z, (∀ z', ¬ r z z') → T z = none
  right : ∀ z', (∀ z, ¬ r z z') → T' z' = none
variable {r r' : Z → Z' → Prop} {T : Tab V} {T' : Tab V'}
theorem heq_some {A B : Type} (e : A = B) {a : A} {b : B} (h : HEq a b) : HEq (some a) (some b) := by subst e; cases h; rfl
theorem heq_none {A B : Type} (e : A = B) : HEq (none : Option A) (none : Option B) := by subst e; rfl
theorem map_heq {A B : Type} (e : A = B) {c : A → B} (hc : ∀ v, HEq v (c v)) {a : Option A} {b : Option B} (h : HEq a b) : a.map c = b := by
  subst e; cases h; cases a
  exacts [rfl, congrArg some (eq_of_heq (hc _)).symm]
theorem Twin.put (p : Pairs V V' r) (h : Twin r T T') {z z'} (m : r z z') {v : V z} {v' : V' z'} (e : HEq v v') :
    Twin r (put T z v) (put T' z' v') := by
  refine ⟨fun y y' u => ?_, fun y u => ?_, fun y u => ?_⟩
  · by_cases c : y = z
    · subst c; cases p.left m u; rw [put_self, put_self]; exact heq_some (p.type m) e
    · rw [put_ne _ _ c, put_ne _ _ fun (w : y' = z') => c (p.right (w ▸ u) m)]; exact h.same _ _ u
  · rw [put_ne _ _ fun (w : y = z) => u z' (w ▸ m)]; exact h.left y u
  · rw [put_ne _ _ fun (w : y = z') => u z (w ▸ m)]; exact h.right y u
theorem Twin.grow (p : Pairs V V' r') (le : ∀ z z', r z z' → r' z z') (h : Twin r T T') : Twin r' T T' := by
  refine ⟨fun z z' m => ?_, fun z u => h.left z fun z' w => u z' (le _ _ w), fun z' u => h.right z' fun z w => u z (le _ _ w)⟩
  by_cases c : r z z'
  · exact h.same _ _ c
  · rw [h.left z fun y w => c (p.left m (le _ _ w) ▸ w), h.right z' fun y w => c (p.right m (le _ _ w) ▸ w)]; exact heq_none (p.type m)
theorem put_keeps {z y} {v : V z} {w : V y} (u : T z = none ∨ T z = some v) (h : T y = some w) : put T z v y = some w := by
  by_cases c : y = z
  · subst c; rcases u with u | u <;> rw [u] at h <;> cases h; exact put_self ..
  · rwa [put_ne _ _ c]
theorem Twin.ask {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (p : Pairs V V' r) (h : Twin r T T') {z z'} (m : r z z') (c : V z → V' z')
    (hc : ∀ v, HEq v (c v)) (law : (ν z).map c = ν' z') {k : V z → Prog Z V Bool} {k' : V' z' → Prog Z' V' Bool}
    (u : ∀ v T₁ T₁', T₁ z = some v → (∀ y w, T y = some w → T₁ y = some w) → Twin r T₁ T₁' → lazy ν (k v) T₁ true = lazy ν' (k' (c v)) T₁' true) :
    lazy ν (.ask z k) T true = lazy ν' (.ask z' k') T' true := by
  have same := map_heq (p.type m) hc (h.same _ _ m)
  rcases e : T z with _ | v <;> rw [e] at same
  · rw [lazy_new k e, lazy_new k' same.symm, ← law, avg_map]
    exact congrArg _ (funext fun v => u v _ _ (put_self ..) (fun _ _ => put_keeps (.inl e)) (h.put p m (hc v)))
  · rw [lazy_ask_some k e, lazy_ask_some k' same.symm]; exact u v T T' e (fun _ _ => id) h

/-! ## Runs to their end -/
/-- The output of p under the host h. -/
def runOut (p : Prog Q R α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Prog Q' R' α := p.serve h s >>= fun y => pure y.1
theorem runOut_ask (x : Q) (k : R x → Prog Q R α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    runOut (.ask x k) h s = h x s >>= fun y => runOut (k y.1) h y.2 := LawfulMonad.bind_assoc (h x s) ..
theorem runOut_bind {β : Type} (p : Prog Q R β) (k : β → Prog Q R α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    runOut (p >>= k) h s = p.serve h s >>= fun y => runOut (k y.1) h y.2 :=
  (congrArg (· >>= _) (Law.serve_bind ..)).trans (LawfulMonad.bind_assoc (p.serve h s) ..)
theorem runOut_twice (p : Prog Q R α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (s : σ) (t : τ) :
    runOut (runOut p h s) h' t = runOut p (Law.nest h h') (s, t) := by
  refine (runOut_bind ..).trans ?_
  rw [serve_nest, bind_map_left]; rfl
/-- Two hosts whose steps are one program, seen through the maps a and b of a common state. -/
theorem runOut_joint {Z₁ Z₂ ρ : Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {l : (y : Q') → ρ → Prog Z₁ V₁ (R' y × ρ)}
    {h' : (x : Q) → τ → Prog Z₂ V₂ (R x × τ)} {g : (z : Z₁) → Prog Z V (V₁ z)} {e : (z : Z₂) → Prog Z V (V₂ z)} {a : σ → ρ} {b : σ → τ}
    (u : ∀ x s, ∃ J : Prog Z V (R x × σ), ((h x s).serve l (a s)).via g = (fun y => (y, a y.2)) <$> J ∧ (h' x (b s)).via e = (fun y => (y.1, b y.2)) <$> J)
    (p : Prog Q R α) (s : σ) : (runOut (runOut p h s) l (a s)).via g = (runOut p h' (b s)).via e := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y s)
  | ask x k ih =>
    obtain ⟨J, e₁, e₂⟩ := u x s
    rw [runOut_ask, runOut_ask, runOut_bind, Hop.via_bind, Hop.via_bind, e₁, e₂, bind_map_left, bind_map_left]
    exact congrArg _ (funext fun y => ih y.1 y.2)

/-! ## The box, where a name is read from its cell each time it is shown -/
variable (may : H → X → Prop)
def inBox (late : Bool) : (c : Hop.Keyed.Call N may) → List (H × N) → Prog (Hop.Keyed.Cell N H X) (Hop.Keyed.Cell.Ans Y) (c.Reply Y may × List (H × N))
  | .ask n x, s => match if late then s.find? fun p => p.2 = n ∧ may p.1 x else none with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => if late then .ask (.own h x) fun y => .ret (y, s) else .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s ++ [(h, n)])
variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
def boxed (late : Bool) : Game Unit (Hop.Keyed.Call.Reply (N := N) Y may) Bool :=
  box (V := Hop.Keyed.Cell.Ans Y) (Hop.Keyed.Cell.law ν) ([] : List (H × N)) (inBox may late) fun _ => True
theorem box_le {μ : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {s t}
    {Rel : σ → Tab V → τ → Tab V → Prop} (step : Priced μ μ h h' Rel (fun _ => false) 0) (first : Rel s (fun _ => none) t fun _ => none) (B : Caller R) :
    (box μ s h fun _ => True).chance B ≤ (box μ t h' fun _ => True).chance B := by
  rw [Hop.box, Hop.box, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := Linking.Guess.counted step (l := fun b _ => b && @decide True (propDecidable _)) (l' := fun b _ => b && @decide True (propDecidable _)) (fun _ _ _ _ _ _ => rfl) (B ()) 0 s _ t _ (calls_none _) first
  rw [mul_zero, add_zero] at this
  exact this
theorem then_le {μ : (z : Z) → PMF (V z)} (p : Prog Z V α) {K K' : α → Prog Z V Bool} {d : ℝ≥0∞} (T : Tab V)
    (h : ∀ a T, lazy μ (K a) T true ≤ lazy μ (K' a) T true + d) : lazy μ (p >>= K) T true ≤ lazy μ (p >>= K') T true + d := by
  rw [lazy_then, lazy_then, ← avg_plus]; exact avg_le_avg fun y _ => h y.1 y.2
theorem boxed_early (B) : (boxed may ν false).chance B ≤ (Hop.Keyed.early (N := N) may ν).chance B := by
  refine box_le (Rel := fun _ T _ T' => T = T') (fun x s T t T' W W' d e h => ?_) rfl B
  subst e; rw [mul_zero, add_zero]
  rcases x with ⟨n, x⟩ | ⟨k, x, ok⟩ | k
  · exact then_le (call (Hop.Keyed.Cell.base n x)) T fun y T => h y s T t T rfl
  · exact then_le (call (Hop.Keyed.Cell.name k) >>= fun n => call (Hop.Keyed.Cell.base n x)) T fun y T => h y s T t T rfl
  · exact then_le (call (Hop.Keyed.Cell.name k)) T fun y T => h y _ T t T rfl
theorem find_again {A : Type} {l : List A} {a : A} (m : a ∈ l) (P : A → Bool) : (l ++ [a]).find? P = l.find? P := by
  rw [List.find?_append]
  cases e : l.find? P with
  | some b => rfl
  | none => simp [List.find?_eq_none.1 e a m]
theorem boxed_late (B) : (Hop.Keyed.late (N := N) may ν).chance B ≤ (boxed may ν true).chance B := by
  let Rel (s : List (H × N)) (T : Tab (Hop.Keyed.Cell.Ans (N := N) (H := H) Y)) (t : List (H × N)) (T' : Tab (Hop.Keyed.Cell.Ans (N := N) (H := H) Y)) : Prop :=
    (∀ c, (∀ h, c ≠ .name h) → T c = T' c) ∧ (∀ P, s.find? P = t.find? P) ∧ (∀ h, T' (.name h) = (s.find? (·.1 = h)).map (·.2)) ∧ s ⊆ t
  refine box_le (Rel := Rel) (fun x s T t T' W W' d e h => ?_) ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => id⟩ B
  rw [mul_zero, add_zero]
  have one (c : Hop.Keyed.Cell N H X) (n : ∀ h, c ≠ .name h) (v) : Rel s (put T c v) t (put T' c v) := by
    refine ⟨fun c' u => ?_, e.2.1, fun k => (put_ne _ _ (n k).symm).trans (e.2.2.1 k), e.2.2.2⟩
    by_cases w : c' = c
    · subst w; rw [put_self, put_self]
    · rw [put_ne _ _ w, put_ne _ _ w]; exact e.1 c' u
  have cell (c : Hop.Keyed.Cell N H X) (n : ∀ h, c ≠ .name h) (f : c.Ans Y → x.Reply Y may) :
      lazy (Hop.Keyed.Cell.law ν) (.ask c fun y => W (f y, s)) T true ≤ lazy (Hop.Keyed.Cell.law ν) (.ask c fun y => W' (f y, t)) T' true + d :=
    both_ask (fun v => v) (PMF.map_id _) (Option.map_id'.trans (e.1 c n)) fun v => h _ _ _ _ _ (one c n v)
  rcases x with ⟨n, x⟩ | ⟨k, x, ok⟩ | k
  · simp only [inBox, if_true, ← e.2.1]
    cases s.find? fun p => p.2 = n ∧ may p.1 x with
    | none => exact cell (.base n x) nofun id
    | some p => exact cell (.own p.1 x) nofun id
  · exact cell (.own k x) nofun id
  · have := e.2.2.1 k
    dsimp only
    cases u : s.find? (·.1 = k) with
    | some p =>
      rw [u] at this
      obtain rfl : p.1 = k := by simpa using List.find?_some u
      refine le_of_le_of_eq (h p.2 s T (t ++ [p]) T' ⟨e.1, fun P => ?_, e.2.2.1, List.subset_append_of_subset_left _ e.2.2.2⟩)
        (congrArg (· true + d) (lazy_ask_some (z := .name p.1) (fun n : N => W' (n, t ++ [(p.1, n)])) this).symm)
      rw [find_again (e.2.2.2 (List.mem_of_find?_eq_some u)), e.2.1]
    | none =>
      rw [u] at this
      refine (lazy_drawn ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + d) (lazy_new (z := .name k) (fun n : N => W' (n, t ++ [(k, n)])) this).symm))
      rw [← avg_plus]
      refine avg_le_avg fun n _ => h n _ T _ _ ⟨fun c w => (e.1 c w).trans (put_ne _ _ (w k)).symm, fun P => ?_, fun k' => ?_,
        List.append_subset.2 ⟨List.subset_append_of_subset_left _ e.2.2.2, List.subset_append_right ..⟩⟩
      · rw [List.find?_append, List.find?_append, e.2.1]
      · by_cases w : k' = k
        · subst w; rw [put_self, List.find?_append, u]; simp
        · rw [put_ne _ _ fun c => w (by cases c; rfl), e.2.2.1, List.find?_append]; simp [Ne.symm w]
end MoulinMajority.Adaptive.Sealed.OnBytes.Many
