import Quantum.Weak.Statement.Sharp
/-! # Two hosts under one control bit

A bit beta in the state (|0> + |1>)/sqrt 2 chooses which of two hosts answers the queries in layers. A classical call on
which the two hosts may differ stops the run, so that both halves follow one classical history. At the end a measurement
asks whether beta is in the state |0> - |1>, which happens with chance |psi0 - psi1|²/4 for the two runs. A reduction
that runs this circuit can read the gap between two games at any time, which is the tool of the double-sided lemma of
Bindel and others (TCC 2019, Lemma 5) and of Theorem K2 of proofs/adaptive-quantum-kem.md.

Limits. Bit compares runs that end at a classical call in the set, so the chance of such a call is a term of its own. It
bounds a distance and outputs no point of the set. The run needs the answers of both hosts on the set, and the test of the
set has no price. The claim is the bound alone, and the value |psi0 - psi1|²/4 is a step of its proof. The run in phases and the count of cuts are defined here, and the claims
on them are in Adaptive/Tables/Statement/Phases.lean. -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Puncture
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-- The registers with a copy of the bit in each input and in the memory. -/
abbrev twin (S : Regs) : Regs := { X := S.X × Bool, V := S.V, W := S.W × Bool, K := S.K }
/-- The copies of the bit. -/
abbrev Bits (S : Regs) := (Fin S.K → Bool) × Bool
/-- A basis state is an old basis state and the copies of the bit. -/
def apart : (twin S).Basis ≃ S.Basis × Bits S where
  toFun z := ((fun i => (z.1 i).1, z.2.1, z.2.2.1), (fun i => (z.1 i).2, z.2.2.2))
  invFun y := (fun i => (y.1.1 i, y.2.1 i), y.1.2.1, y.1.2.2, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
/-- All copies equal b. -/
def allBits (b : Bool) : Bits S := (fun _ => b, b)
/-- The vector ψ with each copy of the bit equal to b. -/
def copy (b : Bool) (ψ : S.Basis → ℂ) : (twin S).Basis → ℂ := Unrolled.beside apart (allBits b) ψ
/-- The two halves, with the bit in superposition. -/
def pair (u v : S.Basis → ℂ) : (twin S).Basis → ℂ := ((√2 : ℝ)⁻¹ : ℂ) • (copy false u + copy true v)
/-- An operation on the copies alone. -/
def onBits (m : Matrix (Bits S) (Bits S) ℂ) : Matrix (twin S).Basis (twin S).Basis ℂ :=
  fun z z' => if (apart z).1 = (apart z').1 then m (apart z).2 (apart z').2 else 0
/-- The projector on the state |0> - |1> of the copies that agree. -/
def minus : Matrix (Bits S) (Bits S) ℂ := fun c c' =>
  if (c = allBits false ∨ c = allBits true) ∧ (c' = allBits false ∨ c' = allBits true) then (1 / 2 : ℂ) * (if c = c' then 1 else -1) else 0
/-- The outcome 1 is the bit in the state |0> - |1>. -/
def readBit : Fin 2 → Matrix (twin S).Basis (twin S).Basis ℂ | 0 => 1 - onBits minus | 1 => onBits minus
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : σ → Q → Prop)
/-- The run with the bit. A layer's routine at the input (x, b) is served by h b. A classical call in halt, and the end,
read the bit. Other classical calls are answered by h false. -/
def dual : Tree S Q R α → σ → Tree (twin S) G RG Bool
  | .ret _, _ => .act 1 readBit fun o => .ret (o = 1)
  | .draw p k, s => .draw p fun b => dual (k b) s
  | .ask x k, s => if halt s x then .act 1 readBit fun o => .ret (o = 1) else after (h false x s) fun r => dual (k r.1) r.2
  | .act m op k, s => .act m (fun o => Unrolled.widen apart (op o)) fun o => dual (k o) s
  | .layer l f k, s => .layer l (fun xb => Prod.fst <$> (f xb.1).serve (h xb.2) s) (dual k s)

variable {I' Q' α' : Type} {R' : Q' → Type}
/-- The run with the bit in a game: the game's host for the bit 0 and the host h for the bit 1. -/
def dualRun {I} (L : Layer I R α I' R' α') (A : Attacker I Q R α) (h : Host L) (hit : L.σ → Q → Prop) : Over L Bool :=
  ⟨twin A.S, pair A.start A.start, fun i => after (L.first i) fun y =>
    dual (fun b => if b then h else L.host) hit (A.tree y.1) y.2⟩
/-- The run with the bit has the slots and layers of A, on registers with one more bit in each input and in the memory. Its
classical calls are among those of the game. -/
def Counts : Prop := Puncture.Each fun L _ i A o _ a k q d _ => ∀ (h : Host L) hit, Law.Pointwise o (Sum.elim a fun _ => true) k h →
  (dualRun L A h hit).Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 ∧ ∀ mark N,
    Law.Calls mark (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2) N → Law.Calls mark ((dualRun L A h hit).tree i).skel N
/-- Two hosts that agree off a set: with no test, the points of an event in the plane differ by at most twice the root of
the chance that the run with the bit reads |0> - |1>. -/
def Bit : Prop := Puncture.Each fun L E i A o _ a k _ _ _ => ∀ (h : Host L) hit V, Law.Pointwise o (Sum.elim a fun _ => true) k h →
  (∀ s x, ¬ hit s x → h x s = L.host x s) → ¬ V (.found true) →
  ‖Weak.point L E i A hit (fun _ _ => False) 1 V - Weak.point (withHost L h) E i A hit (fun _ _ => False) 1 V‖ ≤
    2 * √(chance L E i (dualRun L A h hit) (· = true))
def Claim : Prop := Counts ∧ Bit

section
variable (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ))
  (halt : ℕ → σ → Q → Prop) (cut touch : Q → Prop) (quit : Q → Prop) (P : ℕ)
/-- The run with the bit, in phases. A phase ends at a cut that comes after a layer or a touching call of that phase; cuts
at its start do not count. In phase p the bit chooses between the hosts ans p false and ans p true, and a classical call
in halt p reads the bit. The run reads the bit at the cut that would end phase P, or earlier at a call in halt or at the
end. It gives up, with output false, at a call in quit before that reading. -/
def phased : Tree S Q R α → σ → ℕ → Bool → Tree (twin S) G RG Bool
  | .ret _, _, _, _ => .act 1 readBit fun o => .ret (o = 1)
  | .draw p k, s, n, fr => .draw p fun b => phased (k b) s n fr
  | .ask x k, s, n, fr =>
      if cut x ∧ fr = true ∧ n = P then .act 1 readBit fun o => .ret (o = 1)
      else if quit x then .ret false
      else if halt n s x then .act 1 readBit fun o => .ret (o = 1)
      else after (ans n false x s) fun r =>
        phased (k r.1) r.2 (if cut x ∧ fr = true then n + 1 else n) (if cut x ∧ fr = true then false else fr || decide (touch x))
  | .act m op k, s, n, fr => .act m (fun o => Unrolled.widen apart (op o)) fun o => phased (k o) s n fr
  | .layer l f k, s, n, _ => .layer l (fun xb => Prod.fst <$> (f xb.1).serve (ans n xb.2) s) (phased k s n true)
/-- At most F cuts that count on each branch. -/
def Tree.Cuts : Tree S Q R α → Bool → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, fr, F => ∀ b ∈ p.support, Tree.Cuts (k b) fr F
  | .ask x k, fr, F => if cut x ∧ fr = true then 1 ≤ F ∧ ∀ r, Tree.Cuts (k r) false (F - 1) else ∀ r, Tree.Cuts (k r) (fr || decide (touch x)) F
  | .act _ _ k, fr, F => ∀ o, Tree.Cuts (k o) fr F
  | .layer _ _ k, _, F => Tree.Cuts k true F
end
end Quantum.Phases
