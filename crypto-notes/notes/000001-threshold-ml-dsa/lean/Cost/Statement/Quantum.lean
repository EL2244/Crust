import Cost.Statement.Programmed
import Quantum.Statement.Built
/-! # Each reduction of the machine is a quantum program around a quantum adversary

A bound for all classical programs covers the shadow of a quantum adversary (`Quantum.Statement.Model`). The reduction then
runs around that shadow, which is no efficient classical program. `Row` says that this run has the distribution of a quantum
program: the adversary's own operations, the reduction's classical code, and the routine `ans` in superposition. Its cost is
read as the adversary's cost, the `T` steps of `Costs`, the steps of `Quick` for each classical query, and twice the circuit of
`Wired` for each query in superposition (of `Ladder.Kept`, where the adversary keeps states of the sponge).

Three things stay outside Lean. A quantum program makes the private oracles as random functions. It reads tables in QRACM
at the price that `Wired` states. And Lean counts no gates of the adversary or of the whole program. -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum Matrix
open Data (code)
variable {I Q α I' Q' α' β σ : Type} {R : Q → Type} {R' : Q' → Type} [∀ x, Data (R' x)] {S : Regs}
  (E : Library) (ρ : ℕ) (c : Q' ⊕ ℕ × Val → Bool)

/-- A reply from below has at most `ρ` bits, and the private oracle gives a value that can occur. -/
def Fits : (z : Q' ⊕ ℕ × Val) → Two R' (fun _ => Val) z → Prop
  | .inl x, r => (code (α := R' x) r).size ≤ ρ | .inr z, v => v ∈ (E.law z.1 z.2).support
/-- Each path whose replies fit ends in `P`. The number counts the calls that `c` marks, from `m` on. -/
def Along : Low R' β → ℕ → (β → ℕ → Prop) → Prop
  | .ret a, m, P => P a m
  | .draw l k, m, P => ∀ b ∈ l.support, Along (k b) m P
  | .ask z k, m, P => ∀ r, Fits E ρ z r → Along (k r) (m + (c z).toNat) P
/-- The walk of `Tree.serve`, on the branches that the vector `ψ` and fitting replies make possible. Each state on the way meets
`ok`, and the count of classical calls ends at `n` or under. A layer may add the values of any answers to its queries. -/
def Live (ok : σ → Prop) (n : ℕ) (h : (x : Q) → σ → Low R' (R x × σ)) (fin : α → σ → Low R' β) :
    Tree S Q R α → (S.Basis → ℂ) → σ → ℕ → Prop := fun t ψ s m => ok s ∧ match t with
  | .ret a => Along E ρ c (fin a s) m fun _ m => m ≤ n
  | .draw p k => ∀ b ∈ p.support, Live ok n h fin (k b) ψ s m
  | .ask x k => Along E ρ c (h x s) m fun r m => Live ok n h fin (k r.1) ψ r.2 m
  | .act _ op k => ∀ i ∈ (born op ψ).support, Live ok n h fin (k i) (op i *ᵥ ψ) s m
  | .layer l f k => Leaves (fun v => Live ok n h fin k (shift l v ψ) s m) (every f)

variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [Data α']
  [Nonempty α'] (M : Reduction) (o : Q → Bool) (A : Attacker I Q R α) (i : I')
variable (R R') in
/-- For queries in superposition the reduction keeps its private oracles, its whole state and `ans`. -/
def keeps : Keeps R R' := ⟨ℕ × Val, fun _ => Val, fun z => E.law z.1 z.2, Val, fun _ => True,
  fun s x => (decode ·.1) <$> link E M.ans (.pair (code x) s)⟩
variable (I α α' R R') in
/-- The classical code of the reduction on the instance `i`. -/
def wrap : Wrap (keeps R R' E M) I α α' := let L : Layer I R α I' R' α' := M.layer E o; ⟨Val, L.first i, L.host, L.last, id⟩
variable (α' R')
/-- The reduction's run has the distribution of the quantum program `A.wrap w`, with the private oracles drawn aside. The counts
`q` of queries and `d` of layers stay, and a routine of `j` calls makes at most `j k` calls and no draw. The classical steps are
the reduction's code on those of `A`. At a layer in the state `s`, `ans` at `s` answers each query. -/
def Lifted (below : Q' → Bool) (k j q d : ℕ) : Prop := let K := keeps R R' E M; let w := wrap I α α' R R' E M o i
  Same ((M.layer E o).run A.shadow i) (aside K.ν ((A.wrap w).shadow ())) ∧
  (A.wrap w).Meets (fun _ => false) (Law.Plain (Sum.elim below fun _ => true) · (j * k)) q d 0 ∧
  (((A.wrap w).tree ()).skel = w.first >>= fun y => (A.tree y.1).skel.serve w.host y.2 >>= fun r => w.last r.1 r.2) ∧
  w.Ok o below k ∧ ∀ s (f : Prog Q R A.S.V), Law.Plain o f j → Prod.fst <$> f.serve w.host s = f.via (K.ans s)
/-- On the live branches of `A.wrap w` each state meets `ok`, and `c` marks at most `n` classical calls. -/
def Lives (ok : Val → Prop) (n : ℕ) : Prop := let w := wrap I α α' R R' E M o i
  Along E ρ c w.first 0 fun y m => Live E ρ c ok n w.host w.last (A.tree y.1) A.start y.2 m
/-- **The quantum row.** It holds for each library, each reduction whose `ans` draws nothing and makes at most `k` calls, each
instance and each quantum adversary. Where `Costs` holds at the shadow, its invariant holds on all live branches, and the
classical calls whose toll is `g` or more number at most `T / g + k h`. -/
def Row : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library) (M : Reduction) o below k (i : I')
  (A : Attacker I Q R α) j q d h, A.Caps o j q d h →
  Law.Pointwise o (Sum.elim below fun _ => true) k (M.layer E o : Layer I R α I' R' α').host →
  Lifted α' R' E M o A i below k j q d ∧ ∀ ρ b ι T ok, M.Costs I' α' R' E o ρ b A.shadow ι T ok → (code i).size ≤ ι →
    ∀ (c : _ → Bool) g, 0 < g → (∀ z, c z → g ≤ E.toll (z.map code id)) → Lives α' R' E ρ c M o A i ok (T / g + k * h)
/-- **The ladder theorems for quantum adversaries.** Their reductions keep the number of queries and of layers, and the
bounds on steps and circuits hold in each state that can occur. -/
def Ladders : Prop := ∀ (O : Ladder.Oracles) (I α I' α' : Type) [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α']
  (M : Reduction) (T j q d h : ℕ) (i : I'), (code i).size ≤ 2 ^ 18 → 0 < O.g → let all (_ : O.Q) := true
  (∀ A : Attacker I O.Q O.R α, A.Caps all j q d h → O.Runs I' α' M A.shadow T → Lifted α' O.R O.library M all A i all 1 j q d ∧
    Lives α' O.R O.library O.ρ (fun _ => true) M all A i (O.Forwards M) (T / O.g + h)) ∧
  ∀ (A : Attacker I O.Call O.Reply α) n, A.Caps Sum.isLeft j q d h → O.RunsProgrammed I' α' M A.shadow n T →
    Lifted α' O.R O.library M Sum.isLeft A i all 1 j q d ∧
    Lives α' O.R O.library O.ρ (fun _ => true) M Sum.isLeft A i (O.Programs M n) (T / O.g + h)
end Cost.Superposed
