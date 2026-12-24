import HelpedWhiteout.Statement.Rows
import Common.Hops.Statement.Reduction
/-! # Quantum adversaries

A quantum adversary calls the oracles in superposition and sends its moves classically. The game and the reductions run its classical
shadow. `Solvers` says that each reduction is then a quantum program around the adversary, in the sense of `Common.Hop.Reduction`: it runs
the adversary once, answers an oracle call with no draw and no change of state, and makes a counted number of calls in all for its other
steps. Lean counts calls and no gates. Two prices are in no bound: the private oracles of a reduction need a quantum-secure pseudorandom
function, and its tables need quantum-accessible memory (`Quantum.Statement.Built`). The step to the published form of SelfTargetMSIS is
joined by no claim. For quantum calls it needs a quantum-secure permutation, adds about `2^-56` at `2^96` calls of the adversary, and is void
near `2^125` (computed, at four calls of the solver for each call, from a lemma for solvers with no private oracles). -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Finset
variable {G : Setting} {w : ℕ}
abbrev Attacker (G : Setting) (w : ℕ) := Quantum.Attacker (Input G) (Move G) Move.Reply (Output w)
/-- **Unforgeability** against an adversary with `q` quantum calls in `d` layers, `h` classical calls and `qS` moves. -/
def UnforgeableQuantum : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w q d h qS : ℕ) (𝒜 : Attacker G w),
  𝒜.Caps Move.isAsk 1 q d h → Sends Move.isAsk 𝒜.shadow qS → let n := requests G qS; let v := Gains.quantum q d h
  odds 𝒜.shadow Wins ≤ twinTerm 𝒜.shadow +
    terms G qS w v (Sessions.terms G eS n w (v.under (max · 1) (qS + 1)) (Sessions.lattice η a1 a2 n (front 𝒜.shadow)))
/-- **The bound in numbers for quantum adversaries,** on the rows of `Rows`. Here `c` bounds all hash calls. The term in `c³` is for collisions
of 64-byte digests and for the pads, and the term in `d c` for the search for a pair key of 256 bits. The last three terms come to about
`2^-111` at `c = 2^96` and `2^-79` at `c = 2^128` for `d = 2^40`, and to `2^-87` and `2^-55` for `d = 2^64`. They pass 1 from `c = 2^169` on, and from
`c = 2^124` on if the depth has no bound. The search over challenges is part of the SelfTargetMSIS term. It succeeds with about `d c/2^225` by estimate, more than the term in `d c`, and voids the bound near `c = 2^113` if the depth has no bound. The claim covers the runs that `Rows.Figures` covers. -/
def Rows.QuantumFigures : Prop := ∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 100 →
  let G := Rows.setting N T f m most C pick
  ∀ (w q d h qS c : ℕ) (𝒜 : Attacker G w), 𝒜.Caps Move.isAsk 1 q d h → Sends Move.isAsk 𝒜.shadow qS →
  hashes G (q + h) qS w ≤ c → d ≤ q → requests G qS ≤ 2 ^ 64 → odds 𝒜.shadow Wins ≤ twinTerm 𝒜.shadow +
    1.63 * (|World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜.shadow))| + World.rom.stmsis65 (Sessions.toSis (front 𝒜.shadow))) +
    c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 247 + 1 / 2 ^ 155

/-- The types of the answers of private oracles. -/
def kinds (G : Setting) : List Type := [Out, Dig, Dig × Pad G.b, Pad G.b, Fin G.coins → Fin 256, Share G, Tag]
abbrev Runner (G : Setting) (w : ℕ) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) :=
  Layer (Input G) (Move.Reply (G := G)) (Output w) I' R' α'
/-- After the first step and `N` moves that are no oracle calls, the size is at most `N` on every path. -/
def Grows {I' Q' α' : Type} {R' : Q' → Type} (L : Runner G w I' R' α') (size : L.σ → ℕ∞) : Prop :=
  ∀ (β : Type) (𝒜 : Input G → Prog (Move G) Move.Reply β) (N : ℕ), (∀ i, (𝒜 i).Calls (!·.isAsk) N) →
    ∀ i, Leaves (fun r => size r.2 ≤ N) (L.first i >>= fun y => (𝒜 y.1).serve L.host y.2)
/-- The reduction `F` is the run of a layer whose private oracles are uniform on these types. It answers an oracle call from its data by at
most `k` calls, and makes at most `n (qS + 2)` further calls in all if the adversary makes at most `qS` other moves. The `size` of the data grows by at
most one a move, and data that are the `same` at a called point give one answer. -/
def Solves {I' α' T : Type} (F : Adversary G w → I' → World.rom.Prog α') (size : T → ℕ∞) (same : Move G → T → T → Prop) (k n : ℕ) : Prop :=
  ∃ (L : Runner G w I' _ α') (data : L.σ → T) (ans : _),
    Reduction L Move.isAsk (fun _ => true) F data (size · < ⊤) ans (kinds G) k n (2 * k) ∧ (Grows L fun s => size (data s)) ∧
    ∀ x s s', x.isAsk → same x (data s) (data s') → ans (data s) x = ans (data s') x
/-- The data of the front and the simulator: the pair keys, the written cells of commitments and the set points of `H`. -/
abbrev Tables (G : Setting) := (Party G × Party G → Key) × (Label G × Seed → Option (Dig × Pad G.b)) × (Bytes → Option Out)
def Tables.size (t : Tables G) : ℕ∞ := max {x | t.2.1 x ≠ none}.encard {x | t.2.2 x ≠ none}.encard
/-- Two sets of data agree at the point of a call: the key of the pair that it names, its cell, or its point of `H`. -/
def Tables.Same : Move G → Tables G → Tables G → Prop
  | .ask (.keyed _ x), t, t' => t.1 x.ends = t'.1 x.ends
  | .ask (.com x sd), t, t' => t.2.1 (x, sd) = t'.2.1 (x, sd)
  | .ask (.h y), t, t' => t.2.2 y = t'.2.2 y
  | _, _, _ => True
/-- **The reductions are quantum programs.** The solver of MSIS keeps no table. -/
def Solvers : Prop := ∀ (G : Setting) (w : ℕ), let n := (G.most + 4) * (G.N + 2) + 7 * w
  Solves (G := G) (w := w) toMsis (fun _ : Unit => 0) (fun _ _ _ => True) 1 n ∧
  (∀ a1 a2, Solves (G := G) (w := w) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Sessions.toKey a1 a2 (front 𝒜) i.1 i.2) Tables.size Tables.Same 2 n) ∧
  Solves (G := G) (w := w) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Sessions.toSis (front 𝒜) i.1 i.2) Tables.size Tables.Same 2 n
end HelpedWhiteout
