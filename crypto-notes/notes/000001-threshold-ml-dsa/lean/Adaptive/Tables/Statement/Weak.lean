import Adaptive.Tables.Statement
import Quantum.Weak.Statement.Sharp
/-! # Tables in place of encapsulated keys, by weak tests

The weak tests of Quantum.Weak carry the step of Adaptive.Tables with a factor of the order of (log d)² on the
advantages, in place of 4 d (on roots, of the order of log d in place of 2 sqrt d). This is Theorem K1 of proofs/adaptive-quantum-kem.md, for inputs that are
not named and cells of one encapsulation.

There is one reduction for each encapsulation e, each pass w and each of two games. It plays the game with its challenge
in place of the secret of e, tests each layer weakly on the calls that hold a hidden secret, measures after a find, and
accepts if the find holds the secret of e. It stops when e is exposed. The walk uses J + 1 passes with finds in layers
alone, and one more family at pass 1 counts the classical finds.

The game that reads every secret as its symbol stands for the real game, which it equals on coins with no clash, no
failure and no equal ciphertexts. On tangled coins it is the table game, and no call counts as hidden.

With e^(J s) = sqrt d the factor on the root of the advantages is 1 + J sigma (ln d / (2 J)), which is 11.26 at d = 2^32
and J = 7, and the search term is below 4 sqrt (d n q μ). A clash of secrets is paid for by the reductions, which accept on
it. The named form is in Statement/Named.lean, and cells of many encapsulations are in Statement/Cells.lean. The limits
are those of Adaptive/Tables/Statement.lean. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type} {M : Box K}
namespace Box

/-- Two secrets are equal, or two encapsulations have one ciphertext. A reduction can test this from its state. -/
def State.Tangled (s : M.State) : Prop := (∃ e, ∃ e' ≠ e, s.key e' = s.key e) ∨ ¬ Distinct s.pub
/-- The game that reads every secret as its symbol, exposed or not. A tangled state is read as the table game. -/
def symbols (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  if s.Tangled then s.entry else ({ s with seen := Set.univ } : M.State).entry
/-- The calls that hold a hidden secret. A tangled state holds no hidden call. -/
def hiddenCall (s : M.State) (c : M.Call G) : Prop := ¬ s.Tangled ∧ ∃ e, s.Holds e c
/-- The calls that expose e. -/
def exposes (e : M.E) (_ : M.State) (c : M.Call G) : Prop := c = .sender e ∨ c = .receiver (M.dest e)
/-- The chance that two secrets are equal. -/
def clashes : ℝ := Textbook.pr (unif M.Coins) fun z => let s := M.deal (fun b => (M.gen (z.1 b)).1) z
  ∃ e, ∃ e' ≠ e, s.key e' = s.key e
variable [Fintype K] [Nonempty K] (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X)
/-- The reduction for e at pass w, in the game whose points pt gives. It accepts at once on a clash with the challenge key,
and stops on equal ciphertexts. It reports classical finds if cl is set. -/
def wsolver (A : M.Player RG α) (e : M.E) (cl : Bool) (w : ℝ) :
    Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y)
      (Option (Set (M.Call G) × M.State)) :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => let s := plant e i z
    if ∃ e' ≠ e, s.key e' = s.key e then .ret (some (∅, s)) else if ¬ Distinct s.pub then .ret none else
    Weak.wreport (host pt (fun b c s => if b = M.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K))
        else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      cl hiddenCall (exposes e) w (A.tree s.pub) s⟩
/-- The reduction accepts. -/
def wins (e : M.E) : Option (Set (M.Call G) × M.State) → Prop
  | none => False
  | some (X, s) => (∃ e' ≠ e, s.key e' = s.key e) ∨ ∃ c ∈ X, s.Holds e c
variable (E : Env G RG) (A : M.Player RG α)
/-- Its advantage against the KEM. -/
def wadvantage (e : M.E) (cl : Bool) (w : ℝ) : ℝ := (M.kem G RG).cca E fun i =>
  wins e <$> aside (fun _ => unif M.Y) ((wsolver pt A e cl w).shadow i)
/-- The chance that it accepts, with the true key or with a uniform one. -/
def waccepts (e : M.E) (cl : Bool) (w : ℝ) (real : Bool) : ℝ :=
  E.Pr (.draw (unif M.Sd) fun sd => .draw (unif M.Cn) fun cn => .draw (unif K) fun u => let c := M.enc (M.gen sd).1 cn
    (wins e <$> aside (fun _ => unif M.Y) ((wsolver pt A e cl w).shadow ((M.gen sd).1, c.1, if real then c.2 else u))).via fun
      | .inl y => call y
      | .inr y => if y = c.1 then pure none else some <$> pure (M.dec (M.gen sd).2 y))
/-- The walk tests at the midpoints of J steps of length s, and at their end. -/
def Passes (s : ℝ) (J : ℕ) (φ : ℝ → Prop) : Prop := (∀ j < J, φ ((j + 1 / 2) * s)) ∧ φ (J * s)
/-- B bounds the sum of the advantages in each family of the walk. -/
def Walks (s : ℝ) (J : ℕ) (B : ℝ) : Prop := Passes s J fun y => ∑ e, wadvantage pt E A e false (Real.tanh y) ≤ B
/-- B bounds the sum of the advantages in the family that counts classical finds with no test. -/
def AtCalls (B : ℝ) : Prop := ∑ e, wadvantage pt E A e true 1 ≤ B
/-- The length of the walk, for a bound B on the finds that does not grow with the pass and a search weight W. -/
def reach (s : ℝ) (J d : ℕ) (B W : ℝ) : ℝ := (J * Weak.sigma s + √d * Real.exp (-(J * s))) * √B +
  2 * (√d + Real.exp (J * s) - 1) * √W
end Box
open Box

/-- The advantage is the gap between the two chances of acceptance. -/
def WTie : Prop := Box.Each fun _ E A _ _ _ _ => ∀ pt e cl w,
  wadvantage pt E A e cl w = waccepts pt E A e cl w true - waccepts pt E A e cl w false
/-- The finds of the tested run at pass w, in layers and, if cl is set, in classical calls, and the clashes are at most the
reductions' chances with the true keys. -/
def WFinds : Prop := Box.Each fun {_ _ α _ _ _} M E A _ _ _ _ => ∀ pt ∈ [symbols, State.entry], ∀ cl w, 0 ≤ w → w ≤ 1 →
  Weak.found (game pt α) E () A hiddenCall (fun _ _ => False) w +
    (if cl then Weak.calls (game pt α) E () A hiddenCall (fun _ _ => False) w else 0) + M.clashes ≤ ∑ e, waccepts pt E A e cl w true
/-- With a uniform key, a reduction of the walk accepts by a clash, or by a search in the layers that the weak test
amplifies by e^(2y). At pass 1 a reduction accepts by a clash or by a classical find, which in the table game is a guess. -/
def WBlind : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ e,
  let μ : ℝ := M.ν / Fintype.card K; let κ : ℝ := (Fintype.card M.E - 1) / Fintype.card K
  (∀ pt ∈ [symbols, State.entry], ∀ y, 0 ≤ y → waccepts pt E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * q * μ) ∧
  waccepts symbols E A e true 1 false ≤ κ + (√(h * μ) + 2 * √(d * q * μ)) ^ 2 ∧ waccepts State.entry E A e true 1 false ≤ κ + h * μ
/-- The reductions have the player's slots and layers, one call for each query, and at most one call for each classical
call. -/
def WCounts : Prop := Box.Each fun _ _ A a q d _ => ∀ pt e cl w, 0 ≤ w → w ≤ 1 →
  (wsolver pt A e cl w).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ N, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((wsolver pt A e cl w).tree i).skel N
/-- One side, for forgeries. p₀ is the chance in the table game when the run ends at a full test that finds, or at a
classical call that holds a hidden secret. These tests read all hidden secrets, so p₀ is the chance of a player with the
secrets as advice. A bound over ideal keys covers it only if no later step uses the secrecy of a KEM value or the freshness
of a ciphertext, keys and coins do not depend on the oracle, and later reductions run the tests. Else WBoth serves, at
twice the walk. With n encapsulations the real game is at most (sqrt p₀ + x)² and terms with no root. J + 2 families of
reductions play the symbol game. -/
def WOne : Prop := Box.Each fun {K _ α _ _ _} M E A _ q d h => ∀ (s : ℝ) (J : ℕ) (B : ℝ) P, 0 < s →
  Walks symbols E A s J B → AtCalls symbols E A B →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let B' := B + n * (n - 1) / Fintype.card K
  let p₀ := Weak.event (game State.entry α) E () A hiddenCall (fun _ _ => False) 0 P
  chance State.point E A P ≤ (√p₀ + reach s J d B' (n * q * μ)) ^ 2 + B' + n * (√(h * μ) + 2 * √(d * q * μ)) ^ 2 +
    n * M.fails + M.twins
/-- Both sides, for claims of secrecy. The real and the table game are within two walks, in roots and in chances.
2 J + 3 families of reductions play the two games. -/
def WBoth : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (s : ℝ) (J : ℕ) (B : ℝ) P, 0 < s →
  Walks symbols E A s J B → Walks State.entry E A s J B → AtCalls State.entry E A B →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let B' := B + n * (n - 1) / Fintype.card K
  let x := reach s J d B' (n * q * μ); let ε := B' + n * h * μ + n * M.fails + M.twins
  let p := chance State.point E A P; let p' := chance State.entry E A P
  √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε
def WClaim : Prop := WTie ∧ WFinds ∧ WBlind ∧ WCounts ∧ WOne ∧ WBoth
end Adaptive.Tables
