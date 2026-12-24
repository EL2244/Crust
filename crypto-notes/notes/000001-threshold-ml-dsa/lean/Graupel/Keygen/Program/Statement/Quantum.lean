import Graupel.Keygen.Program.Statement.Joined
import Quantum.Lift.Statement.Lift
/-! # Game 3 on ideal channels, against quantum adversaries

The adversary of OnNetwork may now make some calls of the later protocol H in superposition. A mark o names these calls, which
stand for the random oracles that H offers. All other moves are classical: the moves in the engine and the other calls of H.
The engine's digests, tosses, matrices, coins and pads are ideal here, so the engine calls no oracle and its terms do not grow
with the number of quantum calls. H names the later protocol here, and not the hash of FIPS 204.

This model lies between those of the paper proofs. Theorem 1 of proofs/graupel-keygen.md is classical. Lemma 3 and Theorem 2 of
proofs/graupel-quantum.md let the adversary call G in superposition too, and they have three more terms. So these claims are a
step toward that lemma, and they prove neither.

The bound of OnNetwork holds for each classical program, and so for the shadow of a quantum adversary. The claims below say
that this shadow has the chance of Born's rule, and that the reduction and the solvers around it are quantum programs. Each
such program is named: it has the adversary's registers, first vector, operations and layers, with the classical code of the
statement between them. The solvers hold the oracles of H as private random functions, and no term pays for that. So LWE is
assumed hard for quantum solvers with advice in their first vector and functions of their own. This is the usual assumption only
if the laws of these functions are uniform and the draws of H are short. A solver without them needs a hash family of
independence 2 q + k, or a PRF that is secure under calls in superposition. Each solver reads the state of H in superposition,
which takes a scan or quantum memory. Calls are counted, and gates, time and memory are not. The counts are those of routines
on live branches, and Quantum.Born, Unrolls and Trims give the step to the usual model. The bound names neither q nor d, which act
through the advantages and the last term. No claim of this file bounds the chance over the ideal engine under quantum calls.
Graupel.Keygen.Quantum.Statement.Ideal does so, and it shows that the later rounds of Graupel meet the premise on H. All that is ideal or left out is as Joined lists it. -/
noncomputable section
namespace Graupel.Keygen.Program.Quantum
open Classical Common Whole _root_.Quantum
open Moulin.Engine (Crs Move simulator forCk forRk forUk forSk soundnessError factor)

/-! ## Terms for any adversary -/
section
variable {I Q G Z α ι σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}
/-- The tree whose calls the classical code g answers, from the state s. -/
def under (t : Tree S Q R α) (g : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) : Tree S G RG α := t.serve g (fun a _ => .ret a) s
/-- The chance x is that of the tree t by Born's rule, on tables of the random oracles that are drawn whole at the start. -/
def ByBorn (ν : (z : Z) → PMF (V z)) (t : Tree S Z V Prop) (ψ : S.Basis → ℂ) (x : ℝ) : Prop :=
  Tabled (.random ν) (fun _ => true) ∧ ∀ M : Mixture (.random ν) fun _ => true, x = (∫⁻ ω, ∑' s, (M.part ω).start s *
    t.form (M.part ω).answer (_root_.Quantum.value (M.part ω).answer) (fun r => if r.1 then 1 else 0) ψ s ∂M.μ).toReal
variable (𝒜 : _root_.Quantum.Attacker I Q R α)
/-- The adversary makes at most q marked calls in superposition in d layers, h marked classical calls and M other moves. -/
def Counts (o : Q → Bool) (q d h M : ℕ) : Prop := 𝒜.Caps o 1 q d h ∧ Sends o 𝒜.shadow M
/-- The solver L around the adversary is a quantum program with the adversary's q calls in d layers. Each of these makes at most
one call of a private oracle, and the program makes at most k classical calls. -/
def Runs (L : Layer I R α ι Nothing Bool) (q d k : ℕ) : Prop :=
  (∀ i, Same (L.run 𝒜.shadow i) (aside L.ν ((𝒜.through L).shadow i))) ∧
  (𝒜.through L).Within (fun _ => true) (Law.Plain (fun _ => true) · 1) q d k
end

/-! ## The later protocol -/
variable {α : Type} (H : Host α) (o : H.Q → Bool)
/-- H answers a marked call by at most one call of its oracles, with no draw and no change of its state. -/
abbrev Answers : Prop := Law.Pointwise o (fun _ => true) 1 H.answer
/-- Besides, each other step of H makes at most w calls of its oracles. -/
structure Suits (w : ℕ) : Prop where
  marked : Answers H o
  init : Law.Calls (fun _ => true) H.init w
  other : ∀ x s, ¬ o x → Law.Calls (fun _ => true) (H.answer x s) w
  enter : ∀ rows s, Law.Calls (fun _ => true) (H.enter rows s) w
  last : ∀ a s, Law.Calls (fun _ => true) (H.last a s) w
/-- The premise passes to the protocol that takes the rows of the first session alone. -/
def Single : Prop := ∀ (α : Type) (H : Host α) o w, Suits H o w → Suits (single H) o w
/-- A quantum adversary over the ideal engine, and its marked calls. It names rows classically. -/
abbrev Ideal := _root_.Quantum.Attacker H.I (H.Q ⊕ Names) (Tamper.Named H.R Names) α
abbrev idealMark : H.Q ⊕ Names → Bool := Sum.elim o fun _ => false
/-- The codes of answers over the ideal engine, from the codes e of the replies that the network gives. -/
def idealCode {V : Type} [Zero V] (e : (x : H.Q) → Option (H.R x) → V) : (x : H.Q ⊕ Names) → Tamper.Named H.R Names x → V
  | .inl x, r => e x (some r)
  | .inr _, _ => 0

/-! ## The adversary, the games and the reduction -/
variable (T N : ℕ) (C : Finset Party) (R n : ℕ)
abbrev Adversary := _root_.Quantum.Attacker (H.I × Crs (setup T N C R)) (Move (rest H T N C R).face) Move.Reply α
abbrev real := ((rest H T N C R).after layout).real (rules T N C R n)
variable {H T N C R}
/-- The marked calls among the moves. -/
def mark : Move (rest H T N C R).face → Bool | .base (.inl x) => o x | _ => false
variable (𝒜 : Adversary H T N C R)
/-- The adversary in the real game, as a quantum program on the oracles of H. -/
def playing : Tree 𝒜.S H.Z H.V Prop := let G := real H T N C R n
  after (Hop.raise (G.first ())) fun y => (𝒜.tree y.1).serve (fun x s => Hop.raise (G.host x s))
    (fun a s => (· = true) <$> Hop.raise (G.last a s)) y.2
/-- **The quantum adversary over the ideal engine**: the steps of reduce, around the tree. -/
def lifted : Ideal H := let S := simulator (F := (rest H T N C R).face) (rules T N C R n)
  ⟨𝒜.S, 𝒜.start, fun i => under (under ((𝒜.through S).tree i) (keeps S.ν) fun _ => none) (translator H T N C R) []⟩

/-! ## Claims -/
/-- **The chance of a shadow is the chance by Born's rule**, in the real game and over the ideal engine. -/
def Played : Prop := ∀ (α : Type) (H : Host α) o, Answers H o →
  (∀ T N C R n (𝒜 : Adversary H T N C R) q d h, 𝒜.Caps (mark o) 1 q d h →
    ByBorn H.ν (playing n 𝒜) 𝒜.start ((real H T N C R n).chance 𝒜.shadow)) ∧
  ∀ N C (ℬ : Ideal H) q d h, ℬ.Caps (idealMark H o) 1 q d h →
    ByBorn H.ν (after H.init fun y => (ℬ.tree y.1).serve (every H N C) H.last y.2) ℬ.start (everyChance H N C ℬ.shadow)
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ (α : Type) (H : Host α) o T N C R (A : Attacker H T N C R) h M, (∀ i, Law.Calls (mark o) (A i) h) →
  Sends (mark o) A M → ∃ 𝒜 : Adversary H T N C R, 𝒜.shadow = A ∧ Counts 𝒜 (mark o) 0 0 h M
/-- **The reduction is a quantum program with the adversary's counts**, for any H. Alike gives one distribution and the same
calls under each host, so each count of Counted passes to it. If each slot of the adversary adds a fixed code of one answer,
as in the usual model, so does each slot of this program. -/
def Lifted : Prop := ∀ (α : Type) (H : Host α) o T N C R n (𝒜 : Adversary H T N C R) q d h M, Counts 𝒜 (mark o) q d h M →
  (∀ i, Alike (reduce H T N C R n 𝒜.shadow i) ((lifted n 𝒜).shadow i)) ∧ Counts (lifted n 𝒜) (idealMark H o) q d h M ∧
  ∀ enc, 𝒜.Usual (mark o) enc q d h → (lifted n 𝒜).Usual (idealMark H o) (idealCode H fun x => enc (.base (.inl x))) q d h
/-- **So is each solver in the engine's terms.** It adds w classical calls for each other move, for the start and for the verdict.
The claim does not show that a solver uses the adversary, which only the written code of the solver shows. -/
def Solvers : Prop := ∀ (α : Type) (H : Host α) o w T N C R n (𝒜 : Adversary H T N C R) q d h M, Suits H o w →
  Counts 𝒜 (mark o) q d h M → let ρ := rules T N C R n; let P := (draw H T N C R).after layout; let k := h + w * (M + 2)
  (∀ r, Runs 𝒜 (P.forTrapdoor ρ r) q d k) ∧ ∀ i back, Runs 𝒜 (P.solving ρ i back forCk) q d k ∧
    (∀ j, Runs 𝒜 (P.solving ρ i back (forRk j)) q d k) ∧ Runs 𝒜 (P.solving ρ i back forUk) q d k ∧
    Runs 𝒜 (P.solving ρ i back forSk) q d k
/-- **Game 3 for a quantum adversary.** It ends in the chance of the named adversary over the ideal engine. Played reads both
chances by Born's rule, where H meets Answers. -/
def Bound : Prop := ∀ (α : Type) (H : Host α) o T N C R n (𝒜 : Adversary H T N C R) q d h M, Sized T N C →
  Answers H o → Counts 𝒜 (mark o) q d h M → let ρ := rules T N C R n; let P := (draw H T N C R).after layout
  (real H T N C R n).chance 𝒜.shadow ≤ P.trapdoorTerms ρ 𝒜.shadow + soundnessError n +
    factor n * (P.hidingTerms ρ 𝒜.shadow + everyChance H N C (lifted n 𝒜).shadow)
end Graupel.Keygen.Program.Quantum
