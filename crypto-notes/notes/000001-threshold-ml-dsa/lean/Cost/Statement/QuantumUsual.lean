import Cost.Statement.Quantum
import Quantum.Statement.Shadow
/-! # From the quantum row to the usual model of queries

In the usual model a query is one call whose answer is added in a finite group. `Usual` unrolls the routine `ans` into such
calls, where all replies that can occur have one-to-one codes in one group. `Coded` gives the codes for short answers, and
`Wide` shows that answers of each length have none. Where `c` marks calls with no such codes, `Unrolls` says nothing. -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum
open Data (code)
variable {I Q α I' Q' : Type} (α' : Type) {R : Q → Type} (R' : Q' → Type) [∀ x, Data (R' x)] (E : Library) (ρ : ℕ)

/-- The replies that fit. -/
abbrev Fit (z : Q' ⊕ ℕ × Val) := {r : Two R' (fun _ => Val) z // Fits E ρ z r}
/-- The calls that `below` marks, and the private points whose answers have at most `B` bits. -/
def short (below : Q' → Bool) (B : ℕ) : Q' ⊕ ℕ × Val → Bool := Sum.elim below fun z => ∀ v ∈ (E.law z.1 z.2).support, v.size ≤ B
variable (c : Q' ⊕ ℕ × Val → Bool) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I']
  [Data Q'] [Data α'] [Nonempty α'] (M : Reduction) (o : Q → Bool) (A : Attacker I Q R α) (i : I')
variable (R) in
/-- In the state `s`, on paths whose replies fit, `ans` makes no call outside `c`. -/
def Within (s : Val) : Prop := ∀ x, o x → Along E ρ (!c ·) ((keeps R R' E M).ans s x) 0 fun _ m => m = 0
/-- Let one finite group code the replies that fit, one to one at the calls in `c`. Then a program of the usual model, with `q`
queries in `d` layers and `n` classical calls in `c`, has the distribution of `A.wrap w` under each host whose replies fit and
that answers `c` from fixed tables. -/
def Unrolls (q d n : ℕ) : Prop := ∀ (V : Type) [Fintype V] [AddCommGroup V] (enc : ∀ z, Fit R' E ρ z → V),
  (∀ z, c z → Function.Injective (enc z)) → ∃ (U : Attacker Unit _ (Fit R' E ρ) α') (e : V ≃+ U.S.V),
    U.Usual c (fun z r => e (enc z r)) q d n ∧ ∀ (σ : Type) host (t : σ), Still c host → lawWith host (U.shadow ()) t =
      lawWith (fun z t => (host z t).map fun r => (r.1.1, r.2)) ((A.wrap (wrap I α α' R R' E M o i)).shadow ()) t
/-- **The usual model,** at `2 j k` calls for each query and each layer. -/
def Usual : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library) (M : Reduction) o below k
  (i : I') (A : Attacker I Q R α) j q d h ρ c n, A.Caps o j q d h → Lifted α' R' E M o A i below k j q d →
  Lives α' R' E ρ c M o A i (Within R R' E ρ c M o) n → Unrolls α' R' E ρ c M o A i (2 * (j * k) * q) (2 * (j * k) * d) n
/-- **The ladder theorems in the usual model.** Their routines call only the oracles below, whose replies have such codes. So each
query of an adversary whose routines make at most `j` calls becomes at most `2 j` queries, half to compute and half to clear. -/
def LaddersUnroll : Prop := ∀ (O : Ladder.Oracles), (∃ enc : ∀ z, Fit O.R O.library O.ρ z → Fin (2 * O.ρ) → ZMod 2,
    ∀ z, z.isLeft → Function.Injective (enc z)) ∧
  ∀ (I α I' α' : Type) [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α'] (M : Reduction) (T j q d h : ℕ) (i : I'),
  (code i).size ≤ 2 ^ 18 → 0 < O.g →
  (∀ A : Attacker I O.Q O.R α, A.Caps (fun _ => true) j q d h → O.Runs I' α' M A.shadow T →
    Unrolls α' O.R O.library O.ρ Sum.isLeft M (fun _ => true) A i (2 * j * q) (2 * j * d) (T / O.g + h)) ∧
  ∀ (A : Attacker I O.Call O.Reply α) n, A.Caps Sum.isLeft j q d h → O.RunsProgrammed I' α' M A.shadow n T →
    Unrolls α' O.R O.library O.ρ Sum.isLeft M Sum.isLeft A i (2 * j * q) (2 * j * d) (T / O.g + h)
/-- Strings of bits code the replies, where the codes of `Data` are one to one below. -/
def Coded : Prop := ∀ (Q' : Type) (R' : Q' → Type) [∀ x, Data (R' x)] (E : Library) ρ below B,
  (∀ x, below x → Function.Injective (code : R' x → Val)) →
  ∃ enc : ∀ z, Fit R' E ρ z → Fin (2 * max ρ B) → ZMod 2, ∀ z, short E below B z → Function.Injective (enc z)
/-- Uniform bits of each length have no such codes in one finite group. -/
def Wide : Prop := ∀ (Q' V : Type) (R' : Q' → Type) [∀ x, Data (R' x)] [Fintype V] (E : Library) ρ (enc : ∀ z, Fit R' E ρ z → V),
  (∀ v, E.law 1 v = (unif (Fin (2 ^ v.snd.nat))).map fun i => .num i.val) → ∃ v, ¬ Function.Injective (enc (.inr (1, v)))

end Cost.Superposed
