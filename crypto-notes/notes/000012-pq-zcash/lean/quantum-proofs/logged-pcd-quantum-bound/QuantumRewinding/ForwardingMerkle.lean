import QuantumRewinding.ForwardingProver
/-! The forwarding chain with a binary Merkle tree and arbitrary hashes.  A word holds the root and t openings. -/
open Finset
noncomputable section
namespace QuantumRewinding.Fwd
open Classical Sig
variable (K X Col D : Type) [Field K] [Fintype K] [CharP K 2] [Fintype X] [Inhabited X] [Fintype Col] [Fintype D]
  [Inhabited D] (k t n d : ℕ)
/-- A column or a pair of digests; the root message and t openings in a tree with 2^n columns. -/
abbrev Nd := Col ⊕ D × D
abbrev Short := Nd Col D × (Fin t → (Fin n → Bool) × (Fin (n + 2) → Nd Col D))
abbrev merkleShape : Shape :=
  { K := K, Pos := Fin n → Bool, Stmt := X, Str := Nd Col D ⊕ (Fin k → K), Dg := D, k := k, t := t, h := n + 1, d := d,
    iStr := ⟨.inr 0⟩ }
variable {K X Col D k t n d} {Nm : Type} [Fintype Nm] (e : Short Col D t n ↪ (Fin k → K))
  (ok : X → (Fin n → Bool) → Col → Prop) (hdg htr : Nd Col D ⊕ (Fin k → K) → D)
  (hnm : ((merkleShape K X Col D k t n d).sig Nm Unit).Cont → Nm)
def side (b : Bool) (m : Nd Col D ⊕ (Fin k → K)) : D :=
  m.elim (Sum.elim default fun x => if b then x.2 else x.1) default
instance : Nonempty (Short Col D t n) := ⟨(.inr default, fun _ => (default, fun _ => .inr default))⟩
/-- The embedding e writes a root message and t openings as a word. -/
abbrev merkle : Rules (merkleShape K X Col D k t n d) Nm where
  ok x p c := ∃ v, c = .inl (.inl v) ∧ ok x p v
  root := side false
  child p l := side (if h : l - 2 < n then p ⟨l - 2, h⟩ else false)
  hdg := hdg
  htr := htr
  hnm := hnm
  put := .inr
  word := Sum.elim (fun _ => 0) id
  word_put _ := rfl
  dec Ω := let x := Function.invFun e Ω
    (fun _ => .inl x.1, Fin.last _, fun p l => if h : ∃ j, (x.2 j).1 = p then .inl ((x.2 h.choose).2 l) else .inr 0)
  chk := True
variable (f : (Fin n → Bool) → Col)
def flip (p : Fin n → Bool) (l : ℕ) (b : Bool) : Fin n → Bool := fun i => if i = l then b else p i
/-- The node at depth l on the way to p, with j levels below it. -/
def nodeAt : ℕ → ℕ → (Fin n → Bool) → Nd Col D
  | 0, _, p => .inl (f p)
  | j + 1, l, p => .inr (htr (.inl (nodeAt j (l + 1) (flip p l false))), htr (.inl (nodeAt j (l + 1) (flip p l true))))
theorem nodeAt_loc : ∀ j l (p p' : Fin n → Bool), l + j = n → (∀ i : Fin n, i < l → p i = p' i) →
    nodeAt htr f j l p = nodeAt htr f j l p'
  | 0, l, p, p', e, h => by rw [show p = p' from funext fun i => h i (by omega)]
  | j + 1, l, p, p', e, h => by
    have := fun b => nodeAt_loc j (l + 1) (flip p l b) (flip p' l b) (by omega) fun i hi => by
      unfold flip; split_ifs
      exacts [rfl, h i (by omega)]
    simp only [nodeAt, this]
def merkleInput (x : X) : Input (merkleShape K X Col D k t n d) :=
  let m : Nd Col D := .inr (htr (.inl (nodeAt htr f n 0 default)), default)
  ⟨x, .inl m, fun ps => e (m, fun j => (ps j, fun l => nodeAt htr f (n - (l - 1)) (l - 1) (ps j)))⟩
theorem merkle_opens {x : X} (h : ∀ p, ok x p (f p)) : (merkle e ok hdg htr hnm).Opens (merkleInput e htr f x) := by
  intro ps
  have lk : ∀ j l, 0 < l → l ≤ n + 1 → link ((merkle e ok hdg htr hnm).dec ((merkleInput e htr f x).enc ps)) (ps j) l
      = .inl (nodeAt htr f (n - (l - 1)) (l - 1) (ps j)) := fun j l a b => by
    have ex : ∃ j', ps j' = ps j := ⟨j, rfl⟩
    simp only [link, merkleInput, Function.leftInverse_invFun e.injective _, Fin.val_last, min_eq_left b, if_neg a.ne',
      dif_pos ex, ex.choose_spec, cl, min_eq_left b]
  refine ⟨by simp only [msg, merkleInput, Function.leftInverse_invFun e.injective _], rfl, fun j => ⟨fun l (hl : l < n + 1) => ?_,
    f (ps j), by rw [lk j _ (by omega) le_rfl]; simp [nodeAt], h _⟩⟩
  rw [lk j _ (by omega) hl]
  rcases l with _ | l
  · simp only [link, msg, merkleInput, Function.leftInverse_invFun e.injective _]
    exact congrArg (fun y => htr (.inl y)) (nodeAt_loc htr f n 0 _ _ (by omega) nofun)
  · have c : l < n := by omega
    have : flip (ps j) l (ps j ⟨l, c⟩) = ps j := funext fun i => by
      unfold flip; split_ifs with u
      exacts [congrArg _ (Fin.ext u.symm), rfl]
    rw [lk j _ (by omega) (by omega), if_neg (by omega), show n - (l + 1 - 1) = n - (l + 1) + 1 by omega]
    show htr (.inl (nodeAt htr f (n - (l + 1)) (l + 1) (ps j))) = side (K := K) (k := k) (if h : l + 1 + 1 - 2 < n then ps j ⟨l + 1 + 1 - 2, h⟩ else false)
      (.inl (nodeAt htr f (n - (l + 1) + 1) l (ps j)))
    simp only [show l + 1 + 1 - 2 = l by omega, dif_pos c]; nth_rw 1 [← this]
    cases ps j ⟨l, c⟩ <;> rfl
end QuantumRewinding.Fwd
