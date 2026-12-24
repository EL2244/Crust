import Spec.Dspr
/-! Two more forms of the property of Appendix H. -/
open Sylvanite Classical
namespace Upgrade.Dspr

/-! ### Kudinov's form: the attacker names a target and a bit -/
section
variable (S T M Y : Type)

/-- An attacker that names a target and a bit, which is `true` for "not lone". -/
abbrev Namer := Comp (Call S T M) (Answer S Y) ((T × M) × Bool)

/-- The same, with queries in superposition. -/
abbrev QNamer (G : Quantum.Reg (S × T × M)) := Quantum.Prog (fun _ => Y) G (Call S T M) (Answer S Y) ((T × M) × Bool)

variable {S T M Y} (D : Finset M) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]

/-- The game returns the attacker's bit and the true one, if a target is named. -/
noncomputable def bits (B : Namer S T M Y) : PMF (Option (Bool × Bool)) := do
  let H ← PMF.uniformOfFintype (S × T × M → Y)
  let P ← PMF.uniformOfFintype S
  let ((x, b), s) ← B.run (fun c s => pure (answer D H P c s)) {}
  pure (if x ∈ s.targets then some (b, decide (¬ Lone D H P x.1 x.2)) else none)

/-- The advantage over always answering "not lone". -/
noncomputable def advantage (B : Namer S T M Y) : ℝ :=
  let succ := (Pr (bits D B) fun o => ∃ b, o = some (b, b)).toReal
  let triv := (Pr (bits D B) fun o => ∃ b, o = some (b, true)).toReal
  max 0 (succ - triv)

/-- An output with the bit `false` is a claim. -/
def Namer.claims (B : Namer S T M Y) : Attacker S T M Y :=
  B.bind fun (x, b) => .pure (if b then none else some x)

/-- A quantum attacker as the game meets it. -/
noncomputable def QNamer.den {G : Quantum.Reg (S × T × M)} (B : QNamer S T M Y G) : Namer S T M Y :=
  Quantum.den (fun x => Comp.ask (R := Answer S Y) (.query x)) B
end

/-! ### DM-DSPR: the attacker chooses function keys and gets a random message for each -/
namespace Keys
variable (K M Y : Type)

/-- A call is a query to `H`, or asks for the message of a key. -/
abbrev Call := (K × M) ⊕ K

variable {K} in
abbrev Answer : Call K M → Type := SumR (fun _ => Y) fun _ => M

/-- An attacker may end by claiming that the message of a key is lone. -/
abbrev Attacker := Comp (Call K M) (Answer M Y) (Option K)

/-- The same, with queries in superposition. -/
abbrev QAttacker (G : Quantum.Reg (K × M)) := Quantum.Prog (fun _ => Y) G (Call K M) (Answer M Y) (Option K)

variable {K M Y}

/-- Queries are counted. -/
def cost : Call K M → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def answer (H : K × M → Y) (msg : K → M) : (c : Call K M) → Answer M Y c
  | .inl x => H x
  | .inr k => msg k

variable [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y]

/-- The game returns `some true` for a right claim and `some false` for a wrong one. -/
noncomputable def game (A : Attacker K M Y) : PMF (Option Bool) := do
  let H ← PMF.uniformOfFintype (K × M → Y)
  let msg ← PMF.uniformOfFintype (K → M)
  let claim ← A.eval (answer H msg)
  pure (claim.map fun k => decide (∀ m, H (k, m) = H (k, msg k) → m = msg k))

noncomputable def right (A : Attacker K M Y) : ℝ := (game A (some true)).toReal
noncomputable def wrong (A : Attacker K M Y) : ℝ := (game A (some false)).toReal

/-- A quantum attacker as the game meets it. -/
noncomputable def QAttacker.den {G : Quantum.Reg (K × M)} (A : QAttacker K M Y G) : Attacker K M Y :=
  Quantum.den (fun x => Comp.ask (R := Answer M Y) (.inl x)) A

end Keys
end Upgrade.Dspr
