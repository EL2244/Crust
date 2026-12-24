import LargeTables.Statement.Engine.Simulator
import LargeTables.Statement.Engine.Supply

/-! # The engine for large groups: an honest batch, and four lanes in eight bits

An honest coordinator adds the corrections to what it gets, and hands out slices. Here new polynomials vanish on a set B of f holders. In
proofs/seed-engine-large.md they meet the correction there, so that these holders get nothing, which moves no value. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

namespace Setting
variable {G : Setting}
/-- The MACs in a message. -/
def Sent.macs : G.Sent → G.H → G.Mac | .deal m _ | .places m .. | .echo m | .form m .. | .last m _ => m | _ => 0
namespace Program
variable (P : G.Program) (B : Finset G.H) (c : G.H → G.Drafts) (m : G.H → G.Sent)
/-- What a value should hold, less its mask, from the messages m and the corrections c. -/
def missing (ρ : G.Rg) (v : G.Value ρ) (u : G.Kept ρ) : G.V ρ := match u.how with
  | .values _ => ∑ j, (match m j with | .places _ _ a _ => a ρ v | _ => 0) + (G.kind ρ).out (slotsOf ρ (fun j => (c j).1 ρ (.prog u.wire)) u.pos.1) u.pos.2
  | .elements l => (l.map fun t => t.1 * (G.kind ρ).out (slotsOf ρ
      (fun j => (match m j with | .places _ a .. => a ρ t.2.2 | _ => 0) + (c j).2.1 ρ (.prog t.2.2)) t.2.1.1) t.2.1.2).sum
/-- The root ϱ₁ of the square with the parity e, by slot and lane. -/
def roots (ρ : G.Rg) (l : G.Lift ρ) (s : G.σ) (b : (G.kind ρ).Lane) : G.V ρ :=
  let a (j : G.H) : G.P G.bit × G.P ρ := match m j with | .places _ _ _ a => a ρ l | _ => 0
  let e := if P.Formed l then (G.kind G.bit).out (slotsOf G.bit (fun j => (a j).1 - (c j).2.2 ρ l) s) ((G.down ρ l).lane b) else 0
  epsilon fun x => (x.val : G.V G.bit) = e ∧
    P.gap l * (x ^ 2 + x) = (G.kind ρ).out (slotsOf ρ (fun j => (a j).2 + P.gap l • (c j).2.1 ρ (.square l)) s) b
/-- The slices toward j. A party reads those of its round. -/
def slices (j : G.H) : G.Pts := fun ρ => fun
  | .prog x => (G.kind ρ).fill (P.shape ρ x).used B
      (∑ v, ((P.value ρ v).map fun u => if u.wire = x then missing c m ρ v u • u.unit else 0).getD 0) 0 j - (c j).1 ρ (.prog x)
  | .root l => (G.kind ρ).fill univ B (fun s => (G.kind ρ).inn (P.roots c m ρ l s)) 0 j
  | .iota l => (G.kind ρ).fill univ B (fun s => (G.kind ρ).inn fun b => Ring.inverse (-1 - 2 * P.roots c m ρ l s b)) 0 j
  | x => -(c j).1 ρ x
/-- **The reply** toward j, by the kind of its message. -/
def answer (j : G.H) : G.Reply := let sum := ∑ l ∈ univ.erase j, (m l).macs j
  match m j with
  | .note _ => .notes fun l => match m l with | .note n => n | _ => 0
  | .level _ => .level (∑ l, match m l with | .level a => a | _ => 0)
  | .echo _ => .echo sum
  | .form .. => .form sum (fun l => match m l with | .form _ a _ => a | _ => 0) fun ρ s => ∑ l, (G.kind ρ).right (weight ρ l s) *
      ((match m l with | .form _ _ o => o ρ | _ => 0) + (G.kind ρ).join ((c l).2.1 ρ <| .opened ·))
  | .blind _ => .blind (∑ l, match m l with | .blind a => a | _ => 0)
  | .last .. => .last sum fun l => match m l with | .last _ a => a | _ => 0
  | _ => .slices sum (P.slices B c m j)
end Program
/-- One call for each holder, in turn. -/
def all {β : Type} [Inhabited β] (f : G.H → Prog G.Call (Call.Ans G) β) : Prog G.Call (Call.Ans G) (G.H → β) :=
  (univ : Finset G.H).toList.foldlM (fun y j => update y j <$> f j) default
instance : Inhabited G.Sent := ⟨.stop⟩
/-- These many rounds of replies to the runs with the number n. -/
def rounds (P : G.Program) (B : Finset G.H) (c : G.H → G.Drafts) (n : ℕ) : ℕ → (G.H → G.Sent) → Prog G.Call (Call.Ans G) Unit
  | 0, _ => pure ()
  | i + 1, m => do rounds P B c n i (← all fun j => call (Call.reply j n (P.answer B c m j)))
/-- **An honest batch** of the program P, as run n of each holder: salts, the request, and all rounds. -/
def batch (P : G.Program) (B : Finset G.H) (fix : G.Dg → (G.H → G.Listed) → G.H → G.Drafts) (ask : (G.H → G.Dg) → G.Name) (priv : G.H → G.Priv) (n : ℕ) :
    Prog G.Call (Call.Ans G) (G.H → Option (G.Dg × G.Outs)) := do
  let salt : G.H → Option G.Dg ← all fun j => call (Call.draw j)
  let x := ask fun j => (salt j).getD (Classical.arbitrary _)
  let a : G.H → Option (G.Dg × G.Sent) ← all fun j => call (Call.start j x (priv j))
  let m (j : G.H) : G.Sent := ((a j).map (·.2)).getD .stop
  rounds P B (fun i => fix (((a i).map (·.1)).getD (Classical.arbitrary _)) (fun j => match m j with | .deal _ l => l | _ => 0) i) n (P.depth + P.height + 5) m
  all fun j => call (Call.result j n)
end Setting

/-- **An honest batch passes** at all holders, unless the coin of a level meets a node, whatever streams are named. The program reads stored wires, which are
stored first, and no carried wire. It is the first batch, no holder is corrupt, and the corrections come from any map fix.
Witness/Honest/Anywhere has later batches, carried wires and true outputs. -/
def Passes : Prop := ∀ (G : Setting) (C' B : Finset G.H) (X : G.Profile) (P : G.Program) fix (ask : (G.H → G.Dg) → G.Name) priv known
  (stores : List ((ρ : G.Rg) × G.Stored ρ × (G.H → G.P ρ))), G.Ok → P.Good → P.Corrects fix → #B = G.f → (∀ s, X (ask s) = some ⟨P, s⟩) →
  (∀ j ρ x, (P.given j (stores.foldl (fun t z => t.put z.1 z.2.1 z.2.2) fun _ _ => none) (fun _ _ _ => none) ρ x).isSome) →
  1 - 15 * G.top * P.load ≤ (Setting.real ∅ C' X).Pr do
    call (Setting.Call.fix known); stores.forM fun z => call (Setting.Call.store z.1 z.2.1 z.2.2)
    let r ← Setting.batch P B fix ask priv 1
    pure (∀ j, r j ≠ none)

/-- **Lemma 1 (four lanes in eight bits).** For each number of holders and slots up to 256 there are rings modulo each 2^n with points of eight digits and four
lanes, check rings with 2^256 residues, and reductions between them that keep points, slots and lanes. -/
def FourLanes : Prop := ∀ M κ : ℕ, M + κ ≤ 256 → ∃ k : ℕ → Kind (Fin M) (Fin κ),
  (∀ n, (k n).N = 2 ^ (n + 1) ∧ (k n).w = 8 ∧ Fintype.card (k n).Lane = 4 ∧ residues (k n).Λ = 2 ^ 256 ∧ Nonempty (Ring.Down (k n).toRing (k 0).toRing)) ∧
  ∀ m n, m ≤ n → ∃ (r : Ring.Map (k n).toRing (k m).toRing) (e : (k n).Lane ≃ (k m).Lane), r.map 1 = 1 ∧ (∀ x y, r.map (x * y) = r.map x * r.map y) ∧
    (∀ y b, (k m).out (r.map y) (e b) = ((k n).out y b).val) ∧ ∀ x, r.map ((k n).inn x) = (k m).inn fun b => (x (e.symm b)).val
/-- **Residues and shapes.** For up to 256 holders and slots there is a ring of residues modulo q with one lane and a check field of q^11 elements, and each ring
with a check ring has a shape with lanes and one with equal slots. -/
def OtherRings : Prop := (∀ M κ : ℕ, M + κ ≤ 256 → ∃ k : Kind (Fin M) (Fin κ), k.N = 8380417 ∧ k.w = 1 ∧ Fintype.card k.Lane = 1 ∧ Fintype.card k.P = 8380417 ∧
  residues k.Λ = 8380417 ^ 11) ∧ ∀ (H σ : Type) [Fintype σ] (k : Kind H σ), Nonempty σ → ∃ h h' : k.Shape, h.Laned ∧ h'.Plain

end LargeTables
