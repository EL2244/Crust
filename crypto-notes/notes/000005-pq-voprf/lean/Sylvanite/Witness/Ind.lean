import Sylvanite.Proof.Math.Ind.Swap
/-!
A small client for the games of Spec/Ind/Machine.lean. It holds a secret and counts its messages. On the wire (class
`true`) it shows the count; to its user (class `false`) it shows both.
-/
open ENNReal
namespace Sylvanite.Ind.Toy
open Final Final.Model Tok
variable {Q : Type} {R : Q → Type} {M : Model Q R} {α : Type}

abbrev face : Face := ⟨Bool, ℕ × ℕ, ℕ, Empty, Empty⟩

def client (M : Model Q R) : Machine M Empty Empty.elim face where
  St := ℕ × ℕ
  Sh := Unit
  blank := (0, 0)
  init := ()
  step
    | true, s, h => pure ((0, s.2), (s.1, s.2 + 1), h)
    | false, s, h => pure (s, s, h)
  tell u s := (u, s.2)
  ask x := x.elim

/-- `p` says whether the user's class is declared apart from the wire, `q` whether actions name the client. -/
abbrev classes (p : Prop) (q : Prop := False) : Leakage face where
  Mode := Bool
  L _ := ℕ × ℕ
  admits m i _ := m = i
  total i := ⟨i, fun _ => rfl⟩
  named _ := q
  anon m := m
  apart w m := p ∧ w ∧ !m

/-- The wire class declares `f` of the count. -/
def leak (p : Prop) (f : ℕ → ℕ) (q : Prop := False) :
    ∀ m : (classes p q).Mode, (client M).Sh → (client M).St → (classes p q).L m
  | true, _, s => (0, f s.2)
  | false, _, s => s

def model : Abstract (classes False) where
  A := ℕ × ℕ
  blank := (0, 0)
  tell u a := (u, a.2)
  get | true, a => (0, a.2) | false, a => a
  Upd _ := Unit
  Rest _ := ℕ
  put | true, _, a => (a.1, a.2 + 1) | false, _, a => a
  rest | true, a => a.1 | false, _ => 0
  ext := by rintro (_ | _) - a a' <;> simp +contextual [Prod.ext_iff]
  get_put := by rintro (_ | _) - u a a' <;> simp
  rest_put := by rintro (_ | _) - u a <;> rfl
  apart_get := by simp
  apart_put := by simp

def sim (M : Model Q R) : Simulator M Empty Empty.elim model where
  σ := Unit
  init := ()
  step _ _ l s := pure (⟨l, by simp⟩, (), s)
  ask x := x.elim

/-- When the count is declared, the simulation is perfect. -/
theorem simulated (A : M.Adv (Obs (classes False)) (Obs.Ans _) α) :
    (client M).play (leak False id) A = (sim M).play A := by
  refine congrArg (Prod.fst <$> wrap · A _) (funext fun q => funext fun ⟨s, h⟩ => ?_)
  rcases q with ⟨n, _ | _, _ | _⟩ | ⟨n, u⟩ | x | ⟨n, _ | _⟩
  all_goals first | rfl | exact x.elim | simp [Machine.real, Simulator.ideal, client, sim, model]

/-- When the count is declared, no adversary gains in the interactive game. -/
theorem safe (A : M.Adv (Swap (classes False)) Swap.Ans α) :
    (client M).play (leak False id) (swapped false A) = (client M).play (leak False id) (swapped true A) := by
  rw [simulated, simulated, Simulator.play_swapped]

section
variable {p q : Prop}
abbrev Adv (M : Model Q R) (p q : Prop) := M.Adv (Swap (classes p q)) Swap.Ans
abbrev Seen := Option (Option (ℕ × ℕ) × Option ℕ)
def send (n : ℕ) (m : Bool) : Adv M p q Seen := call (RG := Swap.Ans) (.obs (.step n m m))
def tell (n u : ℕ) : Adv M p q (Option (Unit × Option ℕ)) := call (RG := Swap.Ans) (.obs (.tell n u))
def hide : Adv M p q Bool := call (RG := Swap.Ans) (.hide true [0, 1] (Equiv.swap 0 1))
def release : Adv M p q Bool := call (RG := Swap.Ans) (.release 0)

private theorem fixes : ∀ n : ℕ, ¬ n = 0 → ¬ n = 1 → Equiv.swap 0 1 n = n :=
  fun _ => Equiv.swap_apply_of_ne_of_ne
private theorem differ : ¬ @Eq ((classes p).L true) (0, 1) (0, 0) := by simp
end

/-- Gives client 0 a history, hides it and reads the count. -/
def readCount {p} : Adv M p False Bool := do
  let _ ← send 0 true
  let _ ← hide
  (decide <| · = some (some (0, 0), none)) <$> send 0 true

/-- (a) When the count is not declared, the adversary finds the bit. -/
theorem count_shows (p b) : (client M).play (leak p fun _ => 0) (swapped b readCount) = pure b := by
  cases b <;> simp [Machine.play, swapped, readCount, send, hide, hidden, route, level, Machine.real, client, leak,
    eq_true fixes] <;> rfl

/-- The outcome of a program that calls no oracle of a game. -/
noncomputable def chance (A : M.Adv Empty Empty.elim Bool) : ℝ≥0∞ :=
  M.run (Prod.fst <$> serve (fun q (_ : Unit) => q.elim) A ()) true

theorem chance_pure (b) : chance (M := M) (pure b) = if b then 1 else 0 := by
  change M.run (Comp.pure b) true = _
  cases b <;> simp

theorem count_wins (p) : gap (chance ((client M).play (leak p fun _ => 0) (swapped false readCount)))
    (chance ((client M).play (leak p fun _ => 0) (swapped true readCount))) = 1 := by
  rw [count_shows, count_shows, chance_pure, chance_pure]; simp [gap]

/-- No simulator works with that leakage: it is off by a half at least against one of two adversaries. -/
theorem count_not_simulated (p) {G RG} {B : Abstract (classes p)} (Y : Simulator M G RG B) 
    (ideal : M.Adv G RG Bool → ℝ≥0∞) {ε}
    (h : ∀ A, gap (chance ((client M).play (leak p fun _ => 0) A)) (ideal (Y.play A)) ≤ ε) : 1 ≤ 2 * ε :=
  (count_wins p).ge.trans (swap_le_two Y _ _ chance ideal _ fun _ => h _)

/-- Sends to the alias 0, then asks client 0 by name. -/
def askAside {p} : Adv M p False Bool := do
  let _ ← hide
  let _ ← send 0 true
  (decide <| · = some (some (0, 0), none)) <$> send 0 false

/-- (b) A class that reads the count and is declared apart gives the bit away. -/
theorem apart_shows (b) : (client M).play (leak True id) (swapped b askAside) = pure b := by
  cases b <;> simp [Machine.play, swapped, askAside, send, hide, hidden, route, level, Machine.real, client, leak,
    eq_true fixes] <;> rfl

/-- The challenger that releases without comparing. -/
noncomputable def careless (b : Bool) : ∀ q : Swap (classes False), Windows (classes False) →
    M.Adv (Obs (classes False)) (Obs.Ans _) (q.Ans × Windows (classes False))
  | .release _, _ => pure (true, fun _ => none)
  | q, s => hidden b q s

def askAfter : Adv M False False (Bool × Bool) := do
  let _ ← hide
  let _ ← send 0 true
  let r ← release
  (r, decide <| · = some (some (0, 0), none)) <$> send 0 false

/-- (c) Release with unequal leakage would give the bit away; the game refuses it. -/
theorem release_shows (b) :
    (client M).play (leak False id) (Prod.fst <$> wrap (careless b) askAfter fun _ => none) = pure (true, b) ∧
    (client M).play (leak False id) (swapped b askAfter) = pure (false, false) := by
  cases b <;> simp [Machine.play, swapped, askAfter, careless, send, hide, release, hidden, route, level, Machine.real,
    client, leak, eq_true fixes, differ] <;> exact ⟨rfl, rfl⟩

def whole : Adv M False False (Bool × Bool × Seen × Seen) := do
  let _ ← tell 0 5
  let _ ← tell 1 7
  let h ← hide
  let _ ← send 0 true
  let _ ← send 1 true
  let r ← release
  let x ← send 0 false
  (h, r, x, ·) <$> send 1 false

/-- (d) Clients with different secrets are hidden, driven, released, and then show their own secrets. -/
theorem whole_run (b) :
    (client M).play (leak False id) (swapped b whole) =
      pure (true, true, some (some (5, 1), none), some (some (7, 1), none)) := by
  cases b <;> simp [Machine.play, swapped, whole, tell, send, hide, release, hidden, route, level, Machine.real,
    client, leak, eq_true fixes] <;> rfl

def askName : Adv M False True Bool := do
  let _ ← hide
  (decide <| · = some (some (0, 0), some 1)) <$> send 0 true

/-- (e) An action that names the client gives the bit away under an alias. -/
theorem name_shows (b) : (client M).play (leak False id True) (swapped b askName) = pure b := by
  cases b <;> simp [Machine.play, swapped, askName, send, hide, hidden, route, level, Machine.real, client, leak,
    eq_true fixes] <;> rfl

/-! ### A client that keeps a mark of the adversary and shows it -/

abbrev marks : Face := ⟨Option ℕ, ℕ, Empty, Empty, Empty⟩

def echo (M : Model Q R) : Machine M Empty Empty.elim marks where
  St := ℕ
  Sh := Unit
  blank := 0
  init := ()
  step i s h := pure (s, i.getD s, h)
  tell u := u.elim
  ask x := x.elim

abbrev marked : Leakage marks := ⟨Unit, fun _ => ℕ, fun _ _ _ => True, fun _ => ⟨(), fun _ => trivial⟩,
  fun _ => False, fun _ => True, fun _ _ => False⟩

def markAbs : Abstract marked where
  A := ℕ
  blank := 0
  tell u := u.elim
  get _ a := a
  Upd _ := ℕ
  Rest _ := Unit
  put _ u _ := u
  rest _ _ := ()
  ext _ _ _ _ e _ := e
  get_put _ _ _ _ _ _ := rfl
  rest_put _ _ _ _ := rfl
  apart_get _ _ _ _ := False.elim
  apart_put _ _ _ _ _ := False.elim

def markSim (M : Model Q R) : Simulator M Empty Empty.elim markAbs where
  σ := Unit
  init := ()
  step _ i l s := pure (⟨l, fun _ => id⟩, i.getD l, s)
  ask x := x.elim

def twoMarks : M.Adv (Obs marked) (Obs.Ans _) (Unit × List ℕ) :=
  (fun _ => ((), [0, 1])) <$> call (RG := Obs.Ans marked) (.step 1 () (some 1))

/-- (f) With the mark in `L` the simulation is perfect, and the adversary splits two clients. -/
theorem echo_splits : (∀ A : M.Adv _ _ α, (echo M).play (Λ := marked) (fun _ _ s => s) A = (markSim M).play A) ∧
    (echo M).play (Λ := marked) (fun _ _ s => s) 
      (split (fun _ _ _ => True) (fun _ _ => True) (fun _ => 1) twoMarks) = pure true := by
  refine ⟨fun A => congrArg (Prod.fst <$> wrap · A _) (funext fun q => funext fun ⟨s, h⟩ => ?_), ?_⟩
  · rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
    exacts [by simp [Machine.real, Simulator.ideal, echo, markSim, markAbs]; rfl, u.elim, x.elim, rfl]
  · simp [Machine.play, split, noted, twoMarks, Machine.real, echo]; rfl

end Sylvanite.Ind.Toy
