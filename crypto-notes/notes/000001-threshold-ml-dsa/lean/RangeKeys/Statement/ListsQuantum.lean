import RangeKeys.Statement.Lists
/-! # Lists chosen during the game, against quantum adversaries

`Solves` says that the game answers a call of a hash by at most that one call, and that each reduction in `Lists.bound` is a
quantum program around a quantum adversary, in the sense of `Common.Hop.Reduction`. The routines for calls of the hashes read
the list that the called name fixes, and the reductions draw seeds, coefficients and masks in their classical steps. The limits
named in `RangeKeys.Statement.Quantum` stay: Lean counts calls and no gates, tables are read in superposition, and private
random functions must be built. The draws of bits for a shown vector and of exact Gaussians are not counted
(`RangeKeys.Statement.Sampler`). -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type}

/-- A routine for the calls of the three hashes. -/
def onCalls (h : Bytes → Prog Q R Out) (g : Label G → Op → Prog Q R (Dig × Cover G))
    (d : Label G → Op → Prog Q R (X.Bits × Op)) : (x : Move Y X) → Prog Q R x.Reply
  | .hash x => h x | .commit e op => g e op | .draw e σ => d e σ
  | .open .. => pure () | .turn .. => pure none | .sign .. => pure none
/-- The two hashes of lots, which the forger of an identity key keeps as private random functions. -/
def IsLot : Full.Point G X → Prop | .g .. | .draw .. => True | _ => False
def eufRoutine (_ : Unit) : (x : Move Y X) → Prog ((Bytes ⊕ Bytes) ⊕ {z : Full.Point G X // IsLot z})
    (Two (Two (fun _ => Out) fun _ => Option G.Γ.Sig) (Solver.On IsLot Full.Point.Ans)) x.Reply :=
  onCalls (fun x => call (Sum.inl (Sum.inl x))) (fun e op => call (Sum.inr (Subtype.mk (Full.Point.g e op) trivial)))
    fun e σ => call (Sum.inr (Subtype.mk (Full.Point.draw e σ) trivial))
/-- `toFull` keeps no random function, and passes each call on at the moved label. -/
abbrev NoCell (G : Setting) (X : Full.Dealing G) := {_z : Full.Point G X // False}
def routine (_ : Unit) : (x : Move Y X) → Prog (Full.Move (bare G) (bareDealing X) ⊕ NoCell G X)
    (Two Full.Move.Reply (Solver.On (fun _ => False) Full.Point.Ans)) x.Reply :=
  onCalls (fun x => call (Sum.inl (Full.Move.base (.hash x))))
    (fun e op => call (Sum.inl (Full.Move.base (G := bare G) (.commit (label (G := G) (Y := Y) (Y.named e.1) e) op))))
    fun e σ => call (Sum.inl (Full.Move.draw (G := bare G) (label (G := G) (Y := Y) (Y.named e.1) e) σ))
/-- The calls of hashes in one step of `toEuf` or `toFull`. -/
def Pool.perStep (Y : Pool G) (w : ℕ) : ℕ := (G.N + 4) * G.Λ + 3 * G.N + 4 + (Y.n + 1) * w
/-- The reduction `F` is the run of a layer that answers a call of a hash by `ans`, as in `Solver.Solves`. -/
def Runs (o' : Q → Bool) (F : Adversary Y X → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : Move Y X) → Prog (Q ⊕ Z) (Two R V) x.Reply) (kinds : List Type) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → T),
    Hop.Reduction ⟨σ, Z, V, ν, first, host, last⟩ Move.isHash o' F data fits ans kinds k n c
/-- The same for a reduction `F` of the first game after `toFirst`. One move sends at most `N + 2` requests below. -/
def RunsAfter (Y : Pool G) (X : Full.Dealing G) (E : Fin G.f ↪ Party G) (w : ℕ) (o' : Q → Bool)
    (F : RangeKeys.Adversary (bare G) → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : RangeKeys.Move (bare G)) → Prog (Q ⊕ Z) (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  Runs o' (fun 𝒜 : Adversary Y X => F (toFirst E 𝒜)) (fun t : Unit × Full.Shown (bare G) (bareDealing X) × T => fits t.2.2)
    (fun t x => (routine t.1 x).via (Hop.readsBoth (Full.after ans) t.2)) ((X.Bits × Op) :: Solver.kinds (bare G)) k
    (Y.perStep w * k + (G.N + 3) * (2 * n)) c
open Solver in
/-- **Each reduction in the bound for lists is a quantum program** around a quantum adversary. The cuts change nothing. -/
def Solves : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ (W : Widths) (m : ℕ),
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (Y := Y) (X := X) a x s).via (below sk)) ∧
  (∀ (𝒜 : Adversary Y X) n, Asks 𝒜 n m → Solver.cut m (toFirst E 𝒜) = toFirst E 𝒜 ∧
    ∀ j, ShortLived.cut m (toRank (G := bare G) E (toFirst E 𝒜) j) = toRank (G := bare G) E (toFirst E 𝒜) j) ∧
  (Nonempty G.Γ.Sig → ∀ j : Fin Y.n, Runs Sum.isLeft (toEuf (X := X) · j) (fun _ => True) eufRoutine
    [Dig × Cover G, X.Bits × Op] 1 (Y.perStep w) 1) ∧
  (Nonempty (RangeKeys.Forgery (bare G)) →
    Runs Full.Move.isHash (toFull (Y := Y) (X := X) E) (fun _ => True) routine [] 1 (Y.perStep w) 1) ∧
  RunsAfter Y X E w (fun _ : Bytes => true) (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True)
    (passing fun x => call (Sum.inl x)) 1 (perMove (bare G) 0 + 7 * m) 1 ∧
  ∀ j, RunsAfter Y X E w (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := bare G) E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove (bare G) 0 + 2 * (G.L + 7 * m + 2)) 3 ∧
    RunsAfter Y X E w (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := bare G) E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove (bare G) 0 + 2 * (G.L + 3 * m + 2)) 3
/-- **The bound with numbers, against quantum adversaries**, with the limits of `Full.AtRowsQuantum`: a loss of `most` in `stockFew` and
of the pool's size in `forged`, ideal channels and fresh coins, sound lists, and identities honest or not from the start.
The reductions read a list off the name of a session, which the specification hides under two digests, at no price here. The
small terms are `2^-119` at `c = 2^128` and depth `2^64`, and pass 1 from `c = 2^167.7` on. By estimate, a search among challenges makes the bound void once `most d k` nears `2^225`. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ row, G.OnRow row →
  Y.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move Y X) Move.Reply (Forgery Y)) (k d h n m c : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + 2 * Y.added w n + (bare G).extra 0 (sent G n) m ≤ c → d ≤ k →
  c ≤ 2 ^ 256 → chance 𝒜.shadow ≤ forged 𝒜.shadow + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜.shadow))) +
    1.007 * stockFew (G := bare G) E (toFirst E 𝒜.shadow) Y.most row.widths + (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 269)
end RangeKeys.Lists
