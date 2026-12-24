import Gyre.Async.Quantum.Proof.Attackers.LazyRealKeep
import Gyre.Async.Quantum.Proof.Attackers.LazyRealNamed
open Gyre.Async.Game Gyre.Async.Hashed Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
section
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L)
  (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
abbrev forView : C L := Hashed.own p u h τ τ' π .init (p.circuit u H)
theorem entry_tab (D) (c d : C L) : entryOf D (tab c d) = entryOf D { c with strm := d.strm, colW := d.colW } := by
  funext j y
  cases y <;> rfl
theorem entry_own (D σ) : entryOf D (Hashed.own p u h τ τ' π σ (p.circuit u H)) = entryOf D (forView p u H h τ τ' π) := by
  unfold forView
  generalize p.circuit u H = z
  have e1 : (Hashed.own p u h τ τ' π σ z).strm = (Hashed.own p u h τ τ' π .init z).strm := rfl
  have e2 : (Hashed.own p u h τ τ' π σ z).colW = (Hashed.own p u h τ τ' π .init z).colW := rfl
  rw [own_tab p u h τ τ' π σ, own_tab p u h τ τ' π .init, entry_tab, entry_tab, e1, e2]
def close (K : Store L) (m : Rec L) (z : Option (State ℕ (V L) × Store L)) : Option (Hashed.View L) × Rec L × Store L :=
  z.elim (none, m, K) fun z => (some ((see p (digs p 0 0) (calm p u (p.circuit u H)) z.1).1, viewOf z.2 z.1), { m with σ := z.1 }, z.2)
def next (K : Store L) (m : Rec L) (a : Act ℕ (V L)) (way : Way (V L)) : Option (State ℕ (V L) × Store L) :=
  (move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ).map fun σ' =>
    (σ', fresh (digs p h h') (forView p u H h τ τ' π) K σ')
def keeping : (x : Hashed.Call (V L)) → Rec L × Store L → Game.Sim (x.Reply × Rec L × Store L)
  | .act a way, s => ahead p u H h h' τ τ' ς π s.1 a way >>= fun m => pure (close p u H s.2 m (next p u H h h' τ τ' ς π s.2 m a way))
  | x, s => (fun r => (r.1, r.2, s.2)) <$> answer p u H h h' τ τ' ς π x s.1
theorem serve_keeping {α : Type} (A : Coin.Prog (Hashed.Call (V L)) Hashed.Call.Reply α) (m K)
    (hK : Good (digs p h h') (forView p u H h τ τ' π) K) :
    Prod.fst <$> A.serve (keeping p u H h h' τ τ' ς π) (m, K) = Prod.fst <$> A.serve (answer p u H h h' τ τ' ς π) m := by
  induction A generalizing m K with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i m K hK)
  | ask x k ih =>
    show Prod.fst <$> (keeping p u H h h' τ τ' ς π x (m, K) >>= _) = Prod.fst <$> (answer p u H h h' τ τ' ς π x m >>= _)
    rw [_root_.map_bind, _root_.map_bind]
    rcases x with _ | x | x | ⟨a, way⟩
    · exact ih _ m K hK
    · exact ih _ m K hK
    · exact congrArg (Coin.Prog.ask _) (funext fun r => ih r m K hK)
    · simp only [keeping, answer, LawfulMonad.bind_assoc, pure_bind]
      refine bind_congr fun m => ?_
      unfold next
      cases move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ with
      | none => exact ih _ m K hK
      | some σ' =>
        have e : see p (digs p h h') (Hashed.own p u h τ τ' π σ' (p.circuit u H)) σ' = ((see p (digs p 0 0) (calm p u (p.circuit u H)) σ').1,
            viewOf (fresh (digs p h h') (forView p u H h τ τ' π) K σ') σ') :=
          Prod.ext rfl (by rw [hK.view, see_eq, entry_own])
        simp only [Option.map_some, e]
        exact ih _ _ _ hK.fresh
end
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (hB : Dealing L) (hF : Fields L) (hp : p.Ok)
  {h h' : ((i : ι) → X i) → In (V L) → Ans L} {τ τ' : ((i : ι) → X i) → Place (V L) → V L}
  {π : ((i : ι) → X i) → PadName L → V L} {ς : ((i : ι) → X i) → SaltName (V L) → ℕ}
  (hh : Flat h) (hh' : Flat h') (hτ : Flat τ) (hτ' : Flat τ') (hπ : Flat π) (hς : Flat ς)
  {I : State ℕ (V L) → Prop} (held : ∀ σ, I σ → ∀ x ∈ σ.procs, Held (Ranged p) x)
  (kept : ∀ σ σ' m a τ τ' ς π h h' way, I σ → move p τ ς (play p u H h h' τ τ' π m way) a σ = some σ' →
    I σ' ∧ ∃ new : List (Tag L), new.length ≤ 129 ∧ new.countP (·.1 matches .dealt ..) ≤ 1 ∧
      (¬ a matches .loc _ (.deal _) → new = []) ∧ ∀ k, Present σ' k → k ∈ new ∨ Present σ k)
include hB hF hp hh hh' hτ hτ' hπ hς held kept
theorem rd_next {K : Store L} {m : Rec L} (hI : I m.σ) (hK : Full K m.σ) (a way ℓ) (hl : short ℓ a) :
    Rd (2 ^ 46 + 2 * ℓ) fun t => next p u H (h t) (h' t) (τ t) (τ' t) (ς t) (π t) K m a way := by
  obtain ⟨hS, f⟩ := hF p u H _ hp (.inl rfl)
  obtain ⟨e, hR, hD⟩ := (f ι X τ τ' π hτ hτ' hπ).2 h h' .init hh hh'
  refine Rd.mono (n := 128 + (2 ^ 45 + 2 ^ 43 + 2 * ℓ) + (1 * (256 * 2 ^ 34 + 2 ^ 11 + 2 ^ 12) + 129 * 2 ^ 12)) ?_ (by omega)
  refine Rd.app (fun t (z : Option (State ℕ (V L))) => z.map fun σ' =>
      (σ', fresh (digs p (h t) (h' t)) (forView p u H (h t) (τ t) (τ' t) (π t)) K σ'))
    (rd_move p u H hB hF hp hh hh' hτ hτ' hπ hς m way (held _ hI) a ℓ hl) fun t₀ => ?_
  cases g : move p (τ t₀) (p.open (ς t₀)) (play p u H (h t₀) (h' t₀) (τ t₀) (τ' t₀) (π t₀) m way) a m.σ with
  | none => exact Rd.const _
  | some σ' =>
    obtain ⟨hI', new, n1, n2, -, n4⟩ := kept _ _ _ _ _ _ _ _ _ _ _ hI g
    exact (rd_fresh hD hR hS (held _ hI') hK n1 n2 n4).comp fun z => some (σ', z)
omit hB hF hp hh hh' hτ hτ' hπ hς held in
theorem next_eq {K : Store L} {m m' : Rec L} (hI : I m.σ) (hK : Full K m.σ) {a} (ha : ¬ a matches .loc _ (.deal _)) (way t t')
    (e : move p (τ t) (p.open (ς t)) (play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way) a m.σ =
      move p (τ t') (p.open (ς t')) (play p u H (h t') (h' t') (τ t') (τ' t') (π t') m' way) a m'.σ) :
    next p u H (h t) (h' t) (τ t) (τ' t) (ς t) (π t) K m a way = next p u H (h t') (h' t') (τ t') (τ' t') (ς t') (π t') K m' a way := by
  unfold next
  rw [← e]
  cases g : move p (τ t) (p.open (ς t)) (play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way) a m.σ with
  | none => rfl
  | some σ' =>
    obtain ⟨-, new, -, -, n3, n4⟩ := kept _ _ _ _ _ _ _ _ _ _ _ hI g
    exact congrArg (fun z => some (σ', z)) (fresh_congr hK fun k hk v => absurd ((n4 k hk).resolve_right v) (by simp [n3 ha]))
end Gyre.Async.Quantum.Lazy.RealD
