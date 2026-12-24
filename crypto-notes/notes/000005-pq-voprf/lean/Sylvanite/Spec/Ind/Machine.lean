import Sylvanite.Spec.Final.Model
/-!
Games on whole clients. The adversary drives any number of clients through any history, chooses
every input and every result of the host, and sees every action. Two games say that it learns no
more about a client than a leakage `L`: its view is simulated from `L` (`real` against `ideal`), and
clients with equal `L` can be exchanged behind its back (`hidden`). A third bounds how far it can
drive one class of `L` apart (`split`). The three do not bound lasting marks: one class with one bit can show
a mark of any length (Witness/IndMarks.lean), so instances state a concrete ideal client.
-/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' α : Type} {RG : G → Type} {RG' : G' → Type}

/-- What the adversary sends and sees. `In` holds all that reaches a client: calls, responses,
errors, clock readings, faults of the store, restarts. `Out` holds all that leaves it, refusals and
silence included. `Secret` is what a user gives its client, unseen. `Ask` and `Say` are the calls
of the honest parties that clients share. -/
structure Face where
  (In Out Secret Ask Say : Type)

/-- Clients, named by numbers. `Sh` is the state of the honest parties that they share, and numbers
the calls of `G`; it holds nothing that a client stores. A step may hash, toss coins and
call the oracles `G` (the OPRF). -/
structure Machine (M : Model Q R) (G : Type) (RG : G → Type) (F : Face) where
  (St Sh : Type)
  blank : St
  init : Sh
  step : F.In → St → Sh → M.Adv G RG (F.Out × St × Sh)
  tell : F.Secret → St → St
  ask : F.Ask → Sh → M.Adv G RG (F.Say × Sh)

/-- Classes of inputs, and for each class the type of what the actions of its steps may depend on. -/
structure Leakage (F : Face) where
  Mode : Type
  L : Mode → Type
  admits : ∀ m, F.In → L m → Prop
  total : ∀ i, ∃ m, ∀ l, admits m i l
  /-- Actions over a channel that names the client, and the classes in which clients can hide. -/
  named : F.Out → Prop
  anon : Mode → Prop
  /-- `apart w m`: steps of class `m` neither read nor change what `w` shows. -/
  apart : Mode → Mode → Prop

variable {F : Face} (Λ : Leakage F)

/-- The adversary names the class of each input, and may read the leakage. -/
inductive Obs
  | step (n : ℕ) (m : Λ.Mode) (i : F.In)
  | tell (n : ℕ) (u : F.Secret)
  | ask (x : F.Ask)
  | leak (n : ℕ) (m : Λ.Mode)

abbrev Obs.Ans : Obs Λ → Type
  | .step .. => Option F.Out
  | .tell .. => Unit
  | .ask _ => F.Say
  | .leak _ m => Λ.L m

variable {Λ}

open Classical in
/-- The clients of `K`, with the leakage `leak` of their states. The class serves only to refuse. -/
noncomputable def Machine.real (K : Machine M G RG F) (leak : ∀ m, K.Sh → K.St → Λ.L m) :
    ∀ q : Obs Λ, (ℕ → K.St) × K.Sh → M.Adv G RG (q.Ans × (ℕ → K.St) × K.Sh)
  | .step n m i, (s, h) => if Λ.admits m i (leak m h (s n)) then
      (fun o => (some o.1, Function.update s n o.2.1, o.2.2)) <$> K.step i (s n) h
    else pure (none, s, h)
  | .tell n u, (s, h) => pure ((), Function.update s n (K.tell u (s n)), h)
  | .ask x, (s, h) => (fun o => (o.1, s, o.2)) <$> K.ask x h
  | .leak n m, (s, h) => pure (leak m h (s n), s, h)

/-! ### The observational form -/

/-- Abstract clients: a state `A` that holds the user's secrets, its leakage `get`, and updates. A
step of a class `m` in which clients hide changes only what `m` shows, in a way that depends only on what `m` shows. -/
structure Abstract (Λ : Leakage F) where
  A : Type
  blank : A
  tell : F.Secret → A → A
  get : ∀ m, A → Λ.L m
  (Upd Rest : Λ.Mode → Type)
  put : ∀ m, Upd m → A → A
  /-- What `m` does not show. -/
  rest : ∀ m, A → Rest m
  ext : ∀ m, Λ.anon m → ∀ a a', get m a = get m a' → rest m a = rest m a' → a = a'
  get_put : ∀ m, Λ.anon m → ∀ u a a', get m a = get m a' → get m (put m u a) = get m (put m u a')
  rest_put : ∀ m, Λ.anon m → ∀ u a, rest m (put m u a) = rest m a
  apart_get : ∀ w m a a', Λ.apart w m → rest w a = rest w a' → get m a = get m a'
  apart_put : ∀ w m u a a', Λ.apart w m → get w (put m u a) = get w a ∧
    (rest w a = rest w a' → rest w (put m u a) = rest w (put m u a'))

/-- One simulator for all clients. It is given the class, the input and the leakage, and neither
the name of the client nor the secrets. Where clients can hide, its actions name nobody. -/
structure Simulator (M : Model Q R) (G : Type) (RG : G → Type) (B : Abstract Λ) where
  σ : Type
  init : σ
  step : ∀ m, F.In → Λ.L m → σ → M.Adv G RG ({o // Λ.anon m → ¬ Λ.named o} × B.Upd m × σ)
  ask : F.Ask → σ → M.Adv G RG (F.Say × σ)

open Classical in
noncomputable def Simulator.ideal {B : Abstract Λ} (Y : Simulator M G RG B) :
    ∀ q : Obs Λ, (ℕ → B.A) × Y.σ → M.Adv G RG (q.Ans × (ℕ → B.A) × Y.σ)
  | .step n m i, (a, s) => if Λ.admits m i (B.get m (a n)) then
      (fun o => (some o.1.1, Function.update a n (B.put m o.2.1 (a n)), o.2.2)) <$>
        Y.step m i (B.get m (a n)) s
    else pure (none, a, s)
  | .tell n u, (a, s) => pure ((), Function.update a n (B.tell u (a n)), s)
  | .ask x, (a, s) => (fun o => (o.1, a, o.2)) <$> Y.ask x s
  | .leak n m, (a, s) => pure (B.get m (a n), a, s)

/-- The adversary `A` with the clients, or with the simulator, as a program over their oracles. -/
noncomputable def Machine.play (K : Machine M G RG F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
    (A : M.Adv (Obs Λ) (Obs.Ans Λ) α) : M.Adv G RG α :=
  Prod.fst <$> wrap (K.real leak) A (fun _ => K.blank, K.init)
noncomputable def Simulator.play {B : Abstract Λ} (Y : Simulator M G RG B)
    (A : M.Adv (Obs Λ) (Obs.Ans Λ) α) : M.Adv G RG α :=
  Prod.fst <$> wrap Y.ideal A (fun _ => B.blank, Y.init)

/-! ### The interactive form -/

variable (Λ) in
inductive Swap
  | obs (q : Obs Λ)
  /-- From now on, in the second world, what is sent to `n` in class `w` reaches `π n`. -/
  | hide (w : Λ.Mode) (ns : List ℕ) (π : Equiv.Perm ℕ)
  /-- Ends this for `n` and the clients hidden with it. -/
  | release (n : ℕ)

/-- The number is the client's own, when its action names it. -/
abbrev Swap.Ans : Swap Λ → Type
  | .obs q => Option (q.Ans × Option ℕ)
  | _ => Bool

/-- For a hidden client: the class, the clients hidden with it, and the permutation. -/
abbrev Windows (Λ : Leakage F) := ℕ → Option (Λ.Mode × List ℕ × Equiv.Perm ℕ)

open Classical in
/-- The client that a query of class `m` for `n` reaches. A hidden client answers under its alias
in the class of its window, under its own name in a class apart from it, and otherwise not. -/
noncomputable def route (b : Bool) (s : Windows Λ) (n : ℕ) (m : Λ.Mode) : Option ℕ :=
  match s n with
  | none => some n
  | some (w, _, π) => if m = w then some (if b then π n else n) else if Λ.apart w m then some n else none

open Classical in
/-- Whether `f n` and `g n` have the same leakage, for all `n` in `ns`. -/
noncomputable def level (w : Λ.Mode) (f g : ℕ → ℕ) : List ℕ → M.Adv (Obs Λ) (Obs.Ans Λ) Bool
  | [] => pure true
  | n :: ns => do
    let l ← call (RG := Obs.Ans Λ) (.leak (f n) w)
    let l' ← call (RG := Obs.Ans Λ) (.leak (g n) w)
    (decide (l = l') && ·) <$> level w f g ns

open Classical in
/-- The challenger with bit `b`. Clients are hidden if each has the leakage of the one that takes
its place. Their leakage may differ later: the game goes on, and shows it under the aliases. They
get their names back only if it is equal again. A hidden client is told no secret. -/
noncomputable def hidden (b : Bool) :
    ∀ q : Swap Λ, Windows Λ → M.Adv (Obs Λ) (Obs.Ans Λ) (q.Ans × Windows Λ)
  | .obs (.step n m i), s => (route b s n m).elim (pure (none, s)) fun n =>
      (fun o => (some (o, if ∃ x ∈ o, Λ.named x then some n else none), s)) <$>
        call (RG := Obs.Ans Λ) (.step n m i)
  | .obs (.leak n m), s => (route b s n m).elim (pure (none, s)) fun n =>
      (fun o => (some (o, none), s)) <$> call (RG := Obs.Ans Λ) (.leak n m)
  | .obs (.tell n u), s => if (s n).isSome then pure (none, s) else
      (fun o => (some (o, none), s)) <$> call (RG := Obs.Ans Λ) (.tell n u)
  | .obs (.ask x), s => (fun o => (some (o, none), s)) <$> call (RG := Obs.Ans Λ) (.ask x)
  | .hide w ns π, s => if Λ.anon w ∧ (∀ n ∈ ns, s n = none) ∧ ∀ n ∉ ns, π n = n then
      (fun ok => (ok, fun n => if ok ∧ n ∈ ns then some (w, ns, π) else s n)) <$> level w id π ns
    else pure (false, s)
  | .release n, s => match s n with
    | none => pure (false, s)
    | some (w, ns, π) => let at' := fun n => if b then π n else n
      (fun ok => (ok, fun n => if ok ∧ n ∈ ns then none else s n)) <$> level w at' (at' ∘ π) ns

/-- The adversary of the interactive game as one of the observational game. -/
noncomputable def swapped (b : Bool) (A : M.Adv (Swap Λ) Swap.Ans α) : M.Adv (Obs Λ) (Obs.Ans Λ) α :=
  Prod.fst <$> wrap (hidden b) A fun _ => none

/-! ### How far clients can be driven apart -/

/-- What each client was given, newest first. -/
abbrev Given (F : Face) := List (F.Secret ⊕ F.In)

def noted : ∀ q : Obs Λ, (ℕ → Given F) → M.Adv (Obs Λ) (Obs.Ans Λ) (q.Ans × (ℕ → Given F))
  | q, g => (·, match q with
    | .step n _ i => Function.update g n (.inr i :: g n)
    | .tell n u => Function.update g n (.inl u :: g n)
    | _ => g) <$> call (RG := Obs.Ans Λ) q

open Classical in
/-- `A` names a class and clients. It wins if users and settings gave them the same (`kin`), they
are `ready` for an operation, and their leakages take more than `k` values. -/
noncomputable def split (kin : Λ.Mode → Given F → Given F → Prop) (ready : ∀ m, Λ.L m → Prop)
    (k : Λ.Mode → ℕ∞) (A : M.Adv (Obs Λ) (Obs.Ans Λ) (Λ.Mode × List ℕ)) :
    M.Adv (Obs Λ) (Obs.Ans Λ) Bool := do
  let ((m, ns), g) ← wrap noted A fun _ => []
  let ls ← ns.mapM fun n => call (RG := Obs.Ans Λ) (.leak n m)
  pure (decide ((ns.map g).Pairwise (kin m) ∧ (∀ l ∈ ls, ready m l) ∧ k m < ls.toFinset.card))

end Sylvanite.Ind
