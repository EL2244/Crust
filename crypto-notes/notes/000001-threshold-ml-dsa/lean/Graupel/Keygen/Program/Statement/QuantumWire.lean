import Graupel.Keygen.Program.Statement.Fixed
import Graupel.Keygen.Program.Statement.Quantum
/-! # Game 3 on real messages, against quantum adversaries

The network is that of Fixed: rounds 0 to 22 run on real messages, and a session need not deal. The adversary makes the marked
calls of the later protocol H in superposition, as in Quantum. All its other moves are classical, and so are all its calls of
the engine's random oracle G. The game, the compiler and the solvers fill their tables of G, keys, pads and streams as these
are read, which is sound for classical calls alone. No claim of this file covers quantum calls of G. Since G is public code,
these claims are a step, and they fit no quantum attacker of the real rounds (see Quantum). Graupel.Keygen.Quantum.Statement.Early
covers such calls. The labels of G in these rounds
are taken as independent of the oracles of H.

Each program below repeats the steps of a definition of Fixed around the adversary's tree. The solvers against the PRF and the
hash call the oracles of H in superposition, and the first calls the PRF's challenger classically. So the PRF is assumed secure
against quantum adversaries with classical calls, and the hash is assumed collision resistant against quantum finders, both
beside the random oracles of H. The hash is a fixed function, so its term can be small only for an adversary whose code and
first vector hold no collision. The LWE solvers are as Quantum describes them. Calls are counted, and the draws for G, gates,
time and memory are not. One whole call of G makes a solver draw up to 2 ^ 33.8 bits (computed), and a call for one part makes one small draw. All that is ideal or left out is as Fixed lists it. -/
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire
open Classical Common Common.Channels _root_.Quantum MoulinUnaided.EngineWire
open Graupel.Keygen.Program.Quantum (under ByBorn Runs Answers Suits Ideal idealMark idealCode)
open Moulin.Engine (Setup Face After Rules Crs Dealt soundnessError factor)
open MoulinUnaided.Engine.Shared (simulator forTrapdoor solving forCk forRk forUk forSk trapdoorTerms hidingTerms)
open Fixed (desk start)

/-! ## The named programs -/
section
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α)
abbrev Caller (F : Face G) (Γ : Suite G) (α : Type) := _root_.Quantum.Attacker (F.I × Crs G) (Move F Γ ⊕ Small Γ) (Asking F Γ) α
variable (𝒜 : Caller F Γ α)
/-- The steps of drawingParts. -/
def drawing : Caller F Γ α :=
  ⟨𝒜.S, 𝒜.start, fun x => under (under (𝒜.tree x) (paddingParts Φ) .init) (keeps fun _ => unif Pad) fun _ => none⟩
/-- The steps of wiredParts. -/
def wired (x : F.I × Crs G) := under (𝒜.tree x) (wiring L x.2.W) (desk L x.2.W)
/-- **The quantum adversary in the engine's network**: the steps of compileParts, after those of drawingParts. -/
def compiled : _root_.Quantum.Attacker (F.I × Crs (naming L G).N) (Moulin.Engine.Move F) Moulin.Engine.Move.Reply α :=
  ⟨𝒜.S, 𝒜.start, fun x => under (under (wired L (drawing Φ 𝒜) (x.1, (naming L G).str x.2 ⟨.make L.first⟩)) (compilingParts L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)) (keeping Parts.byParts) fun _ _ => none⟩
/-- **The solver against the PRF**: the steps of wholeGame. -/
def toPrf := _root_.Quantum.Attacker.mk 𝒜.S 𝒜.start fun _ : Unit => after (constants : Wide K Γ _) fun s =>
  after (K.init.via fun y => .ask (.inl y) .ret) fun y => (𝒜.tree (y.1, s)).serve
    (fun x (t : MoulinUnaided.EngineWire.Whole Γ × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2)
    (fun a t => (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret) (start L s, y.2)
/-- The steps of openParts. -/
def opened :=
  under (after constants fun s => after (toBase (K.init.via fun y => .ask (.inl y) .ret)) fun y => (wired L 𝒜 (y.1, s)).serve
    (belowParts ρ s K) (fun a z => (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret))
    ((⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _)) (keeping Parts.byParts) fun _ _ => none
abbrev Hashed (G : Setup) := (Name G ⊕ Moulin.Engine.Piece × Moulin.Engine.Common G) ⊕ Moulin.Engine.Common G
/-- The last step of toHash, which is a scan of the table of streams. -/
def found (T : Handle G × MoulinUnaided.EngineWire.Input G (Moulin.Engine.Digest G) (Name G) → Option (Γ.Tag × Dealt)) : Hashed G × Hashed G :=
  let Met y := ∃ x, T x ≠ none ∧ Γ.Hashes y x.2
  let y₀ := .inr ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
  if h : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Γ.hash p.1 = Γ.hash p.2 then h.choose else (y₀, y₀)
/-- **The finder of a collision of the hash**: the steps of toHash, after those of openParts and drawingParts. -/
def toCollision : _root_.Quantum.Attacker Unit K.Z K.V (Hashed G × Hashed G) :=
  ⟨𝒜.S, 𝒜.start, fun _ => (opened ρ L K (drawing Φ 𝒜)).serve (keeps fun _ => unif _) (fun _ T => pure (found T)) fun _ => none⟩
end
/-- The quantum program ℬ has the distribution of D. Each of its q calls in d layers makes at most one call, which a marks, and
it makes at most k classical calls. -/
def Solves {Q β : Type} {R : Q → Type} (ℬ : _root_.Quantum.Attacker Unit Q R β) (D : Prog Q R β) (a : Q → Bool) (q d k : ℕ) : Prop :=
  Same D (ℬ.shadow ()) ∧ ℬ.Within (fun _ => true) (Law.Plain a · 1) q d k

/-! ## The adversary and the reduction -/
variable {α : Type} {H : Whole.Host α} (o : H.Q → Bool) {T N : ℕ} {C : Finset Party} {R : ℕ} (n : ℕ) {Γ : Suite (setup T N C R)}
  (Φ : Wider Γ) (L : Limits) (𝒜 : Caller (rest H T N C R).face Γ α)
/-- The mark c on calls of H, and b on refused calls, replies and passes. -/
def marks (c : H.Q → Bool) (b : Bool) : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool
  | .inl (.base (.inl x)) => c x | .inl (.base (.inr _)) | .inl (.reply ..) | .inl (.pass ..) => b | _ => false
/-- The marked calls among the moves. -/
abbrev mark : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool := marks o false
/-- The other calls of H, refused calls, replies and passes. Calls of G, starts, lists of nonces and namings of keys are left out,
since they lead to no call of H, no naming of rows and no read of a stream. -/
abbrev other : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool := marks (!o ·) true
/-- The adversary makes at most q marked calls in superposition in d layers, h marked classical calls, and M moves of the second kind. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps (mark o) 1 q d h ∧ ∀ i, Law.Calls (other o) (𝒜.shadow i) M
/-- **The quantum adversary over the ideal engine**: the steps of Fixed.reduce. -/
def lifted : Ideal H := let S := simulator (F := (rest H T N C R).face) (naming L (setup T N C R)) (rules T N C R n)
  ⟨𝒜.S, 𝒜.start, fun i => under (under (((compiled Φ L 𝒜).through S).tree i) (keeps S.ν) fun _ => none) (translator H T N C R) []⟩

/-! ## Claims -/
/-- **The chance of the shadow on real messages is the chance by Born's rule.** -/
def Played : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d h, Answers H o → 𝒜.Caps (mark o) 1 q d h →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout
  ByBorn H.ν (under ((toPrf Φ ρ L K 𝒜).tree ()) (underKeys Φ.F) fun _ => none) 𝒜.start (Fixed.wholeChance Φ ρ L K 𝒜.shadow)
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R (Γ : Suite (setup T N C R)) (A : Asker (rest H T N C R).face Γ α) h M,
  (∀ i, Law.Calls (mark o) (A i) h) → (∀ i, Law.Calls (other o) (A i) M) →
  ∃ 𝒜 : Caller (rest H T N C R).face Γ α, 𝒜.shadow = A ∧ Counts o 𝒜 0 0 h M
/-- **The compiler and the reduction are quantum programs with the adversary's caps**, for any H. The reduction makes at most
M other moves, each count of Fixed.Counted passes to it, and it stays in the usual model. -/
def Lifted : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d h M, Counts o 𝒜 q d h M → let ℬ := lifted n Φ L 𝒜
  ((∀ x, Alike (Fixed.compileParts L (drawingParts Φ 𝒜.shadow) x) ((compiled Φ L 𝒜).shadow x)) ∧
    (compiled Φ L 𝒜).Caps (Quantum.mark o) 1 q d h) ∧
  (∀ i, Alike (Fixed.reduce H T N C R n Φ L 𝒜.shadow i) (ℬ.shadow i)) ∧ Quantum.Counts ℬ (idealMark H o) q d h M ∧
  ∀ enc, 𝒜.Usual (mark o) enc q d h → ℬ.Usual (idealMark H o) (idealCode H fun x => enc (.inl (.base (.inl x)))) q d h
/-- **So is each solver in the terms of Fixed.OnWire**: those for LWE, the one against the PRF and the finder of a collision. The
count for the PRF includes the calls of its challenger, at most 5 N for a move. -/
def Solvers : Prop := ∀ (α : Type) (H : Whole.Host α) o w T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d h M, Suits H o w → Counts o 𝒜 q d h M →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let ℬ := compiled Φ L 𝒜; let k := h + w * (2 * M + 2)
  ((∀ r, Runs ℬ (forTrapdoor ν ρ P r) q d k) ∧ ∀ i back, Runs ℬ (solving ν ρ P i back (forCk ν)) q d k ∧
    (∀ j, Runs ℬ (solving ν ρ P i back (forRk ν j)) q d k) ∧ Runs ℬ (solving ν ρ P i back (forUk ν)) q d k ∧
    Runs ℬ (solving ν ρ P i back (forSk ν)) q d k) ∧
  Solves (toPrf Φ ρ L K 𝒜) (Fixed.wholeGame Φ ρ L K 𝒜.shadow) Sum.isLeft q d (k + 5 * N * M) ∧
  Solves (toCollision Φ ρ L K 𝒜) (toHash K (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) (fun _ => true) q d k
/-- **Game 3 on real messages for a quantum adversary**, with m messages to honest parties and g classical calls of G. Each term
is the advantage or the chance of a named program. -/
def Bound : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d h m g, Sized T N C → Answers H o → 𝒜.Caps (mark o) 1 q d h → Asks 𝒜.shadow m g →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := (compiled Φ L 𝒜).shadow
  Fixed.wholeChance Φ ρ L K 𝒜.shadow ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + everyChance H N C (lifted n Φ L 𝒜).shadow) + (prfMany (.random H.ν) Φ.F ((toPrf Φ ρ L K 𝒜).shadow ()) +
    Common.collision (.random H.ν) (fun y => pure (Γ.hash y)) ((toCollision Φ ρ L K 𝒜).shadow ()) + guesses Γ m g)
end Graupel.Keygen.Program.QuantumWire
