import Sylvanite.Spec.Ind.Machine
import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Math.Passwords.BridgeDefs
/-!
Password clients as machines of Spec/Ind. A client and its simulator are written as parties, for any types of keys
and sessions. `machine` and `simulator` run them on the OPRF's parties; `game` is the same as a password game.
Secrets must come by `tell`: the simulator sees every input. Of side channels only the OPRF's log is shown.
-/
namespace Sylvanite.Ind
/-- Each answer also shows what the OPRF leaked during the step, newest first. -/
abbrev Face.shown (F : Face) (Leak : Type) : Face := { F with Out := F.Out × List Leak, Say := F.Say × List Leak }
abbrev Leakage.shown {F} (Λ : Leakage F) (Leak : Type) : Leakage (F.shown Leak) :=
  { Λ with named := fun o => Λ.named o.1 }
abbrev Abstract.shown {F} {Λ : Leakage F} (B : Abstract Λ) (Leak : Type) : Abstract (Λ.shown Leak) := { B with }
end Sylvanite.Ind

namespace Sylvanite.Pw
open Final Final.Model Ind
variable {F : Face} {Λ : Leakage F} {Leak α : Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)

/-- How a party's calls are answered, with keys and sessions as numbers. `lower` (Spec/Math/Passwords/BridgeDefs) calls the
servers and clients of Spec/Uc. -/
abbrev Low (M : Model Bytes H) (G : Type) (RG : G → Type) (Leak : Type) :=
  ∀ q : Call ℕ ℕ ℕ, Cnt Leak → M.Adv G RG (q.Ans × Cnt Leak)

/-- Only the clients of the OPRF are there. Calls of a server's key return nothing: for parties that make none. -/
noncomputable def onClients : Low M (Cli (List Bytes)) (Cli.Ans Leak) Leak
  | .block s, c => (·, c) <$> alone (hon (Comp.ask (R := H) (domain ++ s)))
  | .rand n, c => (·, c) <$> Comp.coin (bytes n)
  | .hard k salt y, c => pure (hard k salt y, c)
  | .oprf (.validate pk kref), c => (fun o => (o.2.map fun _ => c.nl, { c with nl := c.nl + 1, leaks := o.1 ++ c.leaks })) <$>
      Model.call (RG := Cli.Ans Leak) (.load (.full pk (some kref)))
  | .oprf (.blind k t x), c => (fun o => (o.2.map (·, c.ns), { c with ns := c.ns + 1, leaks := o.1 ++ c.leaks })) <$>
      Model.call (RG := Cli.Ans Leak) (.start k t [x])
  | .oprf (.finalize j r), c => (fun o => (o.2.bind List.head?, { c with leaks := o.1 ++ c.leaks })) <$>
      Model.call (RG := Cli.Ans Leak) (.finish j r)
  | .oprf .gen, c => pure (none, c)
  | .oprf (.corrupt _), c => pure ([], c)
  | .oprf (.evaluate ..), c => pure (none, c)

variable {G : Type} {RG : G → Type} (low : Low M G RG Leak)

/-- One step; the result holds what it leaked. -/
noncomputable def Low.step (p : Hon ℕ ℕ ℕ α) (c : Cnt Leak) : M.Adv G RG (α × Cnt Leak) := p.sim low { c with leaks := [] }

/-- Clients, the state that they share (honest servers among it), and the leakage of their states. -/
structure Clients (Λ : Leakage F) where
  (St Sh : (K St SK : Type) → Type)
  blank : ∀ {K T SK}, St K T SK
  init : ∀ {K T SK}, Sh K T SK
  step : ∀ {K T SK}, F.In → St K T SK → Sh K T SK → Hon K T SK (F.Out × St K T SK × Sh K T SK)
  tell : ∀ {K T SK}, F.Secret → St K T SK → St K T SK
  ask : ∀ {K T SK}, F.Ask → Sh K T SK → Hon K T SK (F.Say × Sh K T SK)
  leak : ∀ {K T SK} m, Sh K T SK → St K T SK → Λ.L m

namespace Clients
variable (C : Clients Λ)

@[reducible] noncomputable def machine : Machine M G RG (F.shown Leak) where
  St := C.St ℕ ℕ ℕ
  Sh := C.Sh ℕ ℕ ℕ × Cnt Leak
  blank := C.blank
  init := (C.init, ⟨0, 0, 0, []⟩)
  step i s h := (fun o => ((o.1.1, o.2.leaks), o.1.2.1, o.1.2.2, o.2)) <$> low.step (C.step i s h.1) h.2
  tell := C.tell
  ask x h := (fun o => ((o.1.1, o.2.leaks), o.1.2, o.2)) <$> low.step (C.ask x h.1) h.2

/-- The adversary with the clients. -/
noncomputable def play (A : M.Adv (Obs (Λ.shown Leak)) (Obs.Ans _) α) : M.Adv G RG α :=
  (C.machine low).play (Λ := Λ.shown Leak) (fun m h s => C.leak m h.1 s) A

open Classical in
noncomputable def game : Game (Obs Λ) (Obs.Ans Λ) Bool where
  σ K T SK := (ℕ → C.St K T SK) × C.Sh K T SK
  init := pure (fun _ => C.blank, C.init)
  step
    | .step n m i, (s, h) => if Λ.admits m i (C.leak m h (s n)) then
        (fun o => (some o.1, Function.update s n o.2.1, o.2.2)) <$> C.step i (s n) h else pure (none, s, h)
    | .tell n u, (s, h) => pure ((), Function.update s n (C.tell u (s n)), h)
    | .ask x, (s, h) => (fun o => (o.1, s, o.2)) <$> C.ask x h
    | .leak n m, (s, h) => pure (C.leak m h (s n), s, h)
  tick _ s := s
  judge b _ := b
end Clients

/-- A simulator that may run parties of the OPRF on inputs of its own. -/
structure Actor (B : Abstract Λ) where
  σ : (K St SK : Type) → Type
  init : ∀ {K T SK}, σ K T SK
  step : ∀ {K T SK} m, F.In → Λ.L m → σ K T SK → Hon K T SK ({o // Λ.anon m → ¬ Λ.named o} × B.Upd m × σ K T SK)
  ask : ∀ {K T SK}, F.Ask → σ K T SK → Hon K T SK (F.Say × σ K T SK)

namespace Actor
variable {B : Abstract Λ} (Y : Actor B)

noncomputable def simulator : Simulator M G RG (B.shown Leak) where
  σ := Y.σ ℕ ℕ ℕ × Cnt Leak
  init := (Y.init, ⟨0, 0, 0, []⟩)
  step m i l s := (fun o => (⟨(o.1.1.1, o.2.leaks), o.1.1.2⟩, o.1.2.1, o.1.2.2, o.2)) <$> low.step (Y.step m i l s.1) s.2
  ask x s := (fun o => ((o.1.1, o.2.leaks), o.1.2, o.2)) <$> low.step (Y.ask x s.1) s.2

open Classical in
noncomputable def game : Game (Obs Λ) (Obs.Ans Λ) Bool where
  σ K T SK := (ℕ → B.A) × Y.σ K T SK
  init := pure (fun _ => B.blank, Y.init)
  step
    | .step n m i, (a, s) => if Λ.admits m i (B.get m (a n)) then
        (fun o => (some o.1.1, Function.update a n (B.put m o.2.1 (a n)), o.2.2)) <$> Y.step m i (B.get m (a n)) s
      else pure (none, a, s)
    | .tell n u, (a, s) => pure ((), Function.update a n (B.tell u (a n)), s)
    | .ask x, (a, s) => (fun o => (o.1, a, o.2)) <$> Y.ask x s
    | .leak n m, (a, s) => pure (B.get m (a n), a, s)
  tick _ s := s
  judge b _ := b
end Actor

/-- The adversary of Spec/Ind in a password game: after a step or a call of the shared parties it reads what the log has gained. -/
noncomputable def reads (A : M.Adv (Obs (Λ.shown Leak)) (Obs.Ans _) α) : Adv M Leak (Obs Λ) (Obs.Ans Λ) α :=
  let ask q := Model.call (M := M) (RG := SumR (Obs.Ans Λ) fun _ : Unit => List Leak) q
  let gained (n : ℕ) := (fun l => (l.take (l.length - n), l.length)) <$> ask (.inr ())
  Prod.fst <$> wrap (fun
    | .step n m i, k => do
      let o ← ask (.inl (.step n m i))
      (fun l => (o.map (·, l.1), l.2)) <$> gained k
    | .tell n u, k => (·, k) <$> ask (.inl (.tell n u))
    | .ask x, k => do
      let o ← ask (.inl (.ask x))
      (fun l => ((o, l.1), l.2)) <$> gained k
    | .leak n m, k => (·, k) <$> ask (.inl (.leak n m))) A 0

end Sylvanite.Pw
