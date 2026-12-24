import GyreHelped.Links.Proof.Follow.Calc
import GyreHelped.Engine.Witness.RunPath
/-! # One path of the game on real links

A positive chance needs one path alone. A path fixes one answer for each call of each oracle, inside the support of its law, and
one value for each draw. `Possible` says that a program can end so under a host that is a function, and it passes through hosts
below hosts and through private oracles. On the real links with a given table, the parties' code is such a function (`op`), and
a list of moves leads from the start to one state (`follow`), which the game reaches with a positive chance (`chance_pos`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine

section General
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- Under the host `h`, from the state `s`, the program can end with this result and state. -/
def Possible (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ → Prop
  | .ret a, s, y => y = (a, s)
  | .draw l k, s, y => ∃ b ∈ l.support, Possible h (k b) s y
  | .ask x k, s, y => Possible h (k (h x s).1) (h x s).2 y
variable {h : (x : Q) → σ → R x × σ}
theorem possible_exec (c : Prog Q R α) (s : σ) : Possible h c s (exec h c s) := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact ⟨_, l.support_nonempty.some_mem, ih _ s⟩
  | ask x k ih => exact ih _ _
theorem Possible.bind {c : Prog Q R α} {f : α → Prog Q R β} {s y z} (h1 : Possible h c s y) (h2 : Possible h (f y.1) y.2 z) :
    Possible h (c >>= f) s z := by
  induction c generalizing s with
  | ret a => obtain rfl : y = (a, s) := h1; exact h2
  | draw l k ih => obtain ⟨b, hb, h1⟩ := h1; exact ⟨b, hb, ih b h1⟩
  | ask x k ih => exact ih _ h1
theorem Possible.serve {k : (x : Q') → τ → Prog Q R (R' x × τ)} {c : Prog Q' R' α} {t s y}
    (h1 : Possible (fun x (u : τ × σ) => let r := exec h (k x u.1) u.2; (r.1.1, r.1.2, r.2)) c (t, s) y) :
    Possible h (c.serve k t) s ((y.1, y.2.1), y.2.2) := by
  induction c generalizing t s with
  | ret a => obtain rfl : y = (a, t, s) := h1; rfl
  | draw l f ih => obtain ⟨b, hb, h1⟩ := h1; exact ⟨b, hb, ih b h1⟩
  | ask x f ih => exact (possible_exec (k x t) s).bind (ih _ h1)
theorem Possible.via {k : (x : Q') → Prog Q R (R' x)} {c : Prog Q' R' α} {s y}
    (h1 : Possible (fun x s => exec h (k x) s) c s y) : Possible h (c.via k) s y := by
  induction c generalizing s with
  | ret a => exact h1
  | draw l f ih => obtain ⟨b, hb, h1⟩ := h1; exact ⟨b, hb, ih b h1⟩
  | ask x f ih => exact (possible_exec (k x) s).bind (ih _ h1)
/-- The host `h` beside a table `g`. -/
def beside (h : (x : Q) → σ → R x × σ) (g : (z : Z) → V z) : (x : Q ⊕ Z) → σ → Two R V x × σ
  | .inl x, s => h x s
  | .inr z, s => (g z, s)
theorem Possible.aside {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) {c : Prog (Q ⊕ Z) (Two R V) α}
    {s y} (h1 : Possible (beside h g) c s y) : Possible h (aside ν c) s y := by
  have key (T : Tab V) (hT : ∀ z v, T z = some v → v = g z) : ∃ T', Possible h (c.serve (keeps ν) T) s ((y.1, T'), y.2) := by
    induction c generalizing s T with
    | ret a => obtain rfl : y = (a, s) := h1; exact ⟨T, rfl⟩
    | draw l f ih => obtain ⟨b, hb, h1⟩ := h1; exact (ih b h1 T hT).imp fun _ e => ⟨b, hb, e⟩
    | ask x f ih =>
      rcases x with x | z
      · exact ih _ h1 T hT
      · cases e : T z with
        | some v =>
          obtain rfl := hT z v e
          refine (ih _ h1 T hT).imp fun T' k => ?_
          show Possible h (keeps ν (.inr z) T >>= _) s _
          simp only [keeps, e]; exact k
        | none =>
          refine (ih _ h1 (update T z (some (g z))) fun z' v hv => ?_).imp fun T' k => ?_
          · by_cases e' : z' = z
            · subst e'; rw [update_self] at hv; exact (Option.some.inj hv).symm
            · rw [update_of_ne e'] at hv; exact hT z' v hv
          · show Possible h (keeps ν (.inr z) T >>= _) s _
            simp only [keeps, e]; exact ⟨g z, hg z, k⟩
  obtain ⟨T', k⟩ := key (fun _ => none) fun _ _ e => by cases e
  exact k.bind rfl
/-- No calls. -/
def none₀ (x : Empty) (_ : Unit) : Nil x × Unit := x.elim
theorem Possible.pos {c : Prog Empty Nil Prop} {P : Prop} (h1 : Possible none₀ c () (P, ())) (hP : P) : 0 < Env.closed.Pr c := by
  refine Engine.Witness.closed_pos (P := P) ?_ hP
  induction c with
  | ret a => obtain rfl : P = a := congrArg Prod.fst h1; exact Engine.Witness.closed_pure _
  | draw l k ih =>
    obtain ⟨b, hb, h1⟩ := h1
    exact Engine.Witness.closed_bind (q := sample l) (by rw [Env.law_sample]; exact hb) (ih b h1)
  | ask x => exact x.elim
end General

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}
/-- The state of the real links. -/
abbrev Wires (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := (net p L).Ends κ × List (Run p)
/-- The start of the real links. -/
abbrev Wires.start : Wires p L κ := (fun _ _ => .idle, [])
/-- A table for a path: the seeds, and one answer for each input of the oracle. -/
structure Choice (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (S : ℕ) where
  (z : Seeds p L κ S) (own : Run p → Party p → Key × Key) (raw : (x : (net p L).Raw κ) → x.Out) (plain : (x : In p L) → x.Out)
variable (C : Choice p L κ S)
/-- The public keys. -/
def Choice.pub (k : (net p L).Pair S) : κ.EK := (C.z.keys k).1
/-- The answers of the KEM service and of the keyed oracle. -/
def Choice.below : (x : Kem.Ask κ ((net p L).Pair S) ((net p L).Link S) ⊕ (net p L).Raw κ) → Two Kem.Ask.Reply Net.Raw.Out x
  | .inl (.link x) => C.z.links x
  | .inl (.open k c) => κ.decaps (C.z.keys k).2 c
  | .inr x => C.raw x
/-- The answer to a call of the parties' code on the real links. -/
def op : (x : Call p L κ) → Wires p L κ → x.Reply × Wires p L κ
  | .inl x, b => eval C.below (Net.real C.pub C.own x b)
  | .inr (.inl x), b => (C.plain x, b)
  | .inr (.inr x), b => (x.own, b)
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
/-- The state of the parties and of their links. -/
abbrev Both (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := State p L × Wires p L κ
/-- One move. -/
def step (mv : Move p L κ) (u : Both p L κ) : mv.Reply × Both p L κ :=
  let r := exec (op C) (answerWith (fun _ => True) cap H E sl mv u.1) u.2; (r.1.1, r.1.2, r.2)
/-- The state after a list of moves. -/
def follow (l : List (Move p L κ)) (u : Both p L κ) : Both p L κ := l.foldl (fun u mv => (step C cap H E sl mv u).2) u
/-- The adversary that makes the moves in order, whatever the replies, and outputs `y`. -/
def script (y : Result p) : List (Move p L κ) → Prog (Move p L κ) Move.Reply (Result p)
  | [] => pure y
  | mv :: l => .ask mv fun _ => script y l
theorem exec_script (y : Result p) (l : List (Move p L κ)) (u) :
    exec (step C cap H E sl) (script y l) u = (y, follow C cap H E sl l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons mv l ih => exact ih _
theorem exec_eval {Z α σ : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prog Z V α) (s : σ) :
    exec (fun z s => (g z, s)) c s = (eval g c, s) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
theorem exec_unit₀ {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) (c : Prog Q R α) (s : σ × Unit) :
    exec (fun x (s : σ × Unit) => ((h x s.1).1, (h x s.1).2, ())) c s = ((exec h c s.1).1, (exec h c s.1).2, ()) := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact ih _ _
  | ask x k ih => exact ih _ _
theorem exec_unit {Q α σ τ : Type} {R : Q → Type} (h : (x : Q) → σ × τ → R x × σ × τ) (c : Prog Q R α) (s : σ) (t : τ) :
    exec (fun x (u : σ × τ × Unit) => ((h x (u.1, u.2.1)).1, (h x (u.1, u.2.1)).2.1, (h x (u.1, u.2.1)).2.2, ())) c (s, t, ()) =
      ((exec h c (s, t)).1, (exec h c (s, t)).2.1, (exec h c (s, t)).2.2, ()) := by
  induction c generalizing s t with
  | ret a => rfl
  | draw l k ih => exact ih _ _ _
  | ask x k ih => exact ih _ _ _
/-- The chance, on the real links and the real KEM, that the run ends with an output and a state that meet `φ`. -/
def reaches (S : ℕ) (𝒜 : Adversary p L κ) (φ : Result p → State p L → Prop) : ℝ :=
  Kem.chance (net p L).host false (Net.onKem S fun keys =>
    (fun y => φ y.1 y.2) <$> aside In.law ((served cap H E sl 𝒜 keys).via wired))
/-- **One path gives a positive chance**, for any adversary and any end of the game after the run. -/
theorem chance_pos_of (hz : C.z ∈ (Kem.seeds κ (net p L).host).support) (𝒜 : Adversary p L κ)
    (fin : Result p × State p L → Prog ((net p L).Ask κ) Net.Ask.Reply Prop) {P : Prop} {y : Result p} {u : Both p L κ}
    (hu : exec (step C cap H E sl) (𝒜 (Seeds.keys₀ C.z)) (.empty, .start) = (y, u)) (hf : fin (y, u.1) = pure P) (hP : P) :
    0 < Kem.chance (net p L).host false (Net.onKem S fun keys => aside In.law ((served cap H E sl 𝒜 keys).via wired) >>= fin) := by
  let k₀ : (x : Kem.Ask κ ((net p L).Pair S) ((net p L).Link S)) → Unit → x.Reply × Unit := fun x s => exec none₀ (Kem.real C.z x) s
  have e₀ : beside k₀ C.raw = fun x s => (C.below x, s) := by
    funext x s; rcases x with (x | _) | x <;> rfl
  refine Possible.pos (P := P) ⟨C.z, hz, Possible.via (h := none₀) ⟨C.own, PMF.mem_support_uniformOfFintype _, ?_⟩⟩ hP
  refine Possible.aside (g := C.raw) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) ?_
  refine Possible.bind (y := ((P, u.2), ())) (Possible.serve (y := (P, u.2, ())) ?_) rfl
  refine Possible.bind (y := ((y, u.1), u.2, ())) ?_ (by rw [show fin (y, u.1) = pure P from hf]; rfl)
  refine Possible.aside (g := C.plain) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) (Possible.via ?_)
  refine Possible.serve (y := (y, u.1, u.2, ())) ?_
  have e₁ : (fun (x : Call p L κ) s => exec (beside (fun x (u : Wires p L κ × Unit) =>
      let r := exec (beside k₀ C.raw) (Net.real (fun k => (C.z.keys k).1) C.own x u.1) u.2; (r.1.1, r.1.2, r.2)) C.plain) (wired x) s) =
      fun x s => ((op C x s.1).1, (op C x s.1).2, ()) := by
    funext x s
    rcases x with x | x | x
    · simp only [wired, exec_call, beside, e₀, exec_eval]; rfl
    · rfl
    · rfl
  have e₂ := possible_exec (h := fun x (u : State p L × Wires p L κ × Unit) =>
    ((step C cap H E sl x (u.1, u.2.1)).1, (step C cap H E sl x (u.1, u.2.1)).2.1, (step C cap H E sl x (u.1, u.2.1)).2.2, ()))
    (𝒜 (Seeds.keys₀ C.z)) (.empty, .start, ())
  rw [exec_unit (step C cap H E sl), hu] at e₂
  refine (congrArg (fun h => Possible h (𝒜 (Seeds.keys₀ C.z)) (State.empty, Wires.start, ()) (y, u.1, u.2, ())) ?_).mpr e₂
  funext x v
  exact congrArg (fun r => (r.1.1, r.1.2, r.2)) ((congrArg (fun h => exec h (answerWith (fun _ => True) cap H E sl x v.1) v.2) e₁).trans
    (exec_unit₀ (op C) _ _))
/-- The same for a list of moves. -/
theorem chance_pos (hz : C.z ∈ (Kem.seeds κ (net p L).host).support) (y : Result p) (l : List (Move p L κ))
    (fin : Result p × State p L → Prog ((net p L).Ask κ) Net.Ask.Reply Prop) {P : Prop}
    (hf : fin (y, (follow C cap H E sl l (.empty, .start)).1) = pure P) (hP : P) :
    0 < Kem.chance (net p L).host false (Net.onKem S fun keys =>
      aside In.law ((served cap H E sl (fun _ => script y l) keys).via wired) >>= fin) :=
  chance_pos_of C cap H E sl hz (fun _ => script y l) fin (exec_script ..) hf hP
theorem reaches_pos (hz : C.z ∈ (Kem.seeds κ (net p L).host).support) (y : Result p) (l : List (Move p L κ))
    {φ : Result p → State p L → Prop} (h : φ y (follow C cap H E sl l (.empty, .start)).1) :
    0 < reaches cap H E sl S (fun _ => script y l) φ := chance_pos C cap H E sl hz y l (fun r => pure (φ r.1 r.2)) rfl h
end GyreHelped.Links.Witness
