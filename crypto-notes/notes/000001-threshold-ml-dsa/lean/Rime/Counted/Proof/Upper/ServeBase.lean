import Rime.Counted.Proof.Upper.Bill
import Rime.Counted.Proof.Upper.Rep
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

def _root_.Rime.Counted.Price.through (p : Price) (r : Rates) : Price :=
  ((((⟨p.a + p.bit * r.bit₀, p.β + p.long * r.bit₀, p.ψ, p.μ, p.γ, 0, 0, p.cell, p.bit * r.bit₁, p.long * r.bit₁, 0, 0⟩ : Price).add
    (r.call.times p.call)).add (r.big.times p.big)).add (r.op.times p.op)).add (r.req.times p.req)
omit U L in
theorem _root_.Rime.Counted.Price.through_at (p : Price) (r : Rates) : (p.through r).at φ = p.at (r.at φ) := by
  simp only [Price.through, Price.add_at, Price.times_at]; simp only [Price.at, Rates.at]; ring
def opening (x : Caps) : Mid x.T ((Party x.G → Option x.G.W.identity.VK) × Keygen.Up x.T) := do
  let xi ← each x.G.n fun i => if Honest i then (text (T := x.T) i 0 (H (.identity 0))).run else pure none
  let vk := fun i => (xi i).map fun y => (x.G.W.identity.gen y).1
  pure (vk, ⟨vk, none, [], [], [], none, none, [], fun _ => x.T.empty, []⟩)
omit U L in
theorem state.next {j : ℕ} {s : Keygen.Up x.T} {w} (h : state θ φ j s w) : state θ φ (j + 1) s w :=
  let ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃⟩ := h
  ⟨⟨k₁, k₂, k₃, k₄.trans (Nat.le_succ _), k₅.trans (Nat.le_succ _)⟩, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃.mono (by omega)⟩
omit U L in
theorem maybe_exact [_root_.Cost.Data α] {r : _root_.Cost.Rep α} [t : _root_.Cost.Sub r exact] : ∀ o w, maybe r o w → w = code o
  | none, _, g => g
  | some y, .num _, g => absurd g.1 (by simp [Val.fst])
  | some y, .pair _ _, g => by obtain rfl : _ = num 1 := g.1; obtain rfl : _ = code y := t.out _ _ g.2; rfl
instance subMaybe [_root_.Cost.Data α] {r : _root_.Cost.Rep α} [_root_.Cost.Sub r exact] : _root_.Cost.Sub (maybe r) exact := ⟨maybe_exact⟩
omit U L in
theorem held_call {z : Rime.Call x.T} {r : _root_.Cost.Rep (Rime.Call x.T)} {q o f} (h : (Library.Programs.port (R := Rime.Call.Reply) r q o f).call z (.inl v)) : r z v := by
  obtain ⟨_, e, g, -⟩ := h; cases e; exact g
omit U L in
theorem into {y : α} (r' : _root_.Cost.Rep α) {r} [h : Ev E v y r c n] [t : _root_.Cost.Sub r r'] : Ev E v y r' c n := h.into
omit U L in
theorem count_le (h : Ev E v m (sized a) c n) (g : m ≤ 2 ^ 290) : Ev E v m (sized 301) c n :=
  h.as fun _ e => ⟨e.1, e.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (g.trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))))⟩
section
omit U L
variable {Q : Type} {R : Q → Type} {K : Port Q R} {q : Prog Q R α} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β}
theorem thenP {f : α → Prog Q R β} (h : _root_.Cost.Ex E δ K v q r c n) (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ K (pair v z.w) (f z.a) r' c' n') :
    _root_.Cost.Ex E δ K v (q >>= f) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.bind (f := fun _ => r')
theorem mapP {f : α → β} (h : _root_.Cost.Ex E δ K v q r c n) (h' : ∀ z : _root_.Cost.Held r, Ev E (pair v z.w) (f z.a) r' c' n') :
    _root_.Cost.Ex E δ K v (f <$> q) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.map (s := fun _ => r')
theorem pureP {y : α} (h : Ev E v y r c n) : _root_.Cost.Ex E δ K v (pure y) r c n := Ex.pure
theorem viaP {Q' : Type} {R' : Q' → Type} {K' : Port Q' R'} {g : (z : Q) → Prog Q' R' (R z)} (H : Via E δ K' v g K c' c'' n') (h : _root_.Cost.Ex E δ K v q r c n) :
    _root_.Cost.Ex E δ K' v (q.via g) r (viaCode c c' c'') (n + n' + 6) := Ex.via
end
end Rime.Counted.Upper
