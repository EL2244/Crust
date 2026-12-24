import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Whole.KeyWhole
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type} (O : (z : Ora) → z.Ans)

abbrev duet (c : Moulin.Proof.Class) : Setup := ⟨5, 1, 1, 1, 2, ∅, (· / 3), (· % 3 + 1), fun _ => 2, fun _ => c, 2⟩
abbrev Hub (G : Setup) := OptionT (Prog (Call G) Call.Reply)
def Runs (A : Hub G α) (s : State G) (a : Option α) (s' : State G) : Prop :=
  (a, s') ∈ (fixed O (A.run.serve answer s)).support

def rowsOf : Msg → Ln → Moulin.F | .lines v _ => fun x => (v x).getD 0 | _ => 0
def listOf : Msg → Fin 21 → Fq | .lines _ (some y) | .listing y => y | _ => 0
def sigmaOf : Msg → Moulin.F | .opening σ => σ | _ => 0
def net (r : ℕ) (x : Item G) (j : Party G) : Hub G Msg := .mk (call (Call.net r j x))
variable (P : Finset (Party G)) (r : ℕ)
def round (f : Party G → Hub G Msg) : Hub G (Party G → Msg) := each G.n fun j => if j ∈ P \ G.C then f j else pure .quiet
def sums (f : Party G → Option First) (a : Mv Moulin.Fp) : Item G :=
  .sums (∑ j, (f j).elim 0 (·.key)) (fun i => ∑ j, ((f j).bind (·.attempts i)).elim 0 (·.1)) (∑ j, (f j).elim 0 (·.move) + a)
def check (yq : Listed G) : Hub G (Party G → Msg) := do
  let σ ← round P (net r (.coms {val := 0})); round P (net r (.opens {val := sigmaOf ∘ σ} yq))
def reveal (δ : Ln → Moulin.F) (v : Party G → Msg) (yc yq : Listed G) : Hub G (Party G → Msg) := do
  discard (round P (net r (.opened (∑ j, rowsOf (v j) + δ) (listOf ∘ v + yc)))); check P r yq
structure Choice (G : Setup) where (rid : Dig) (v : Points G) (x : Script G) (w : WideInputs G)
def named (ρ : ℕ) (y : Choice G) : Hub G (Named G) := do
  let g ← OptionT.mk (call (Call.toss ρ y.v)); pure ⟨ρ, y.x, y.w, g, 0, 0, fun i => said g (y.v (some i)), y.rid⟩
abbrev Passed (G : Setup) := Named G × (Party G → Option First)
def keyGate (y : Choice G) : Hub G (Passed G) := do
  let N ← named 0 y; let f ← OptionT.mk (call (Call.keygen N)); pure (N, f)
def Passed.sums (o : Passed G) : Item G :=
  Wit.sums o.2 (∑ c ∈ G.on 0 ∩ G.C, let w := o.1.loose.wide c; (fun i => -(w.1 i : Moulin.Fp), fun l => -(w.2 l : Moulin.Fp)))
def keyRun (o : Passed G) (δ : Ln → Moulin.F) : Hub G Unit := do
  let P := G.on 0; let v ← round P (net 0 o.sums)
  let g ← OptionT.lift (call (Call.ora (.tie o.1.rid (omegaOf (∑ j, rowsOf (v j) + δ)))))
  let yc (c : Party G) := if c ∈ G.C then listed g (o.1.heldQ P o.1.loose c) else 0
  discard (reveal P 0 δ (← reveal P 0 δ v 0 0) yc 0); discard (round P (net 0 .echo))

def Full (y : Choice G) (f : Party G → Option First) (s : State G) : Prop :=
  y.rid ≠ 0 ∧ (∀ ω, O (.tie y.rid ω) ≠ O (.tie 0 ω) ∧ ∀ l i, (O (.tie y.rid ω) l i).val ≠ 128) ∧
  (∀ j, (∀ i, (y.w.wide j).1 i ≠ 0) ∧ ∀ l, (y.w.wide j).2 l ≠ 0) ∧ ∀ j ∈ P \ G.C, ∃ x ∈ f j, ∃ z,
    ((∃ t, (s.place r j).stage = .made z t) ∨ ∃ k, (s.place r j).stage = .resharing k z) ∧
    (∀ i, x.move.1 i ≠ (z.sent (Least P j) 0).1 i) ∧ ∀ l, x.move.2 l ≠ (z.sent (Least P j) 0).2 l
def Keyed (s : State G) (key : StoredShare) (k : Pair) : Prop := key.run ∈ s.fair ∧ s.Whole (O (.a key.rho)) key k ∧
  (G.on key.home \ G.C).Nonempty ∧ ∀ j ∈ G.on key.home \ G.C, (j, key) ∈ s.reports
def Spread (s : State G) (key : StoredShare) (k : Pair) : Prop := ∀ j ∈ G.on key.home, s.sq key j ≠ modq k.1
def Makes (y : Choice G) (s : State G) (key : StoredShare) (k : Pair) : Prop := ∃ o s₀, Runs O (keyGate y) .init (some o) s₀ ∧
  Full O (G.on 0) 0 y o.2 s₀ ∧ Runs O (keyRun o 0) s₀ (some ()) s ∧ Keyed O s key k ∧ (O (.a key.rho)).app (modq k.1) ≠ 0

end MoulinUnaided.Box.Wit
