import MoulinUnaided.Proof.Shared.FullHost
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView.Path
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Whole.DigestLayer
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits Reply)
open MoulinUnaided.Whole.BaseView (Side)
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Covered Ring)
open MoulinUnaided.Whole.CrsLayer (upper entire Block Cell2 Tell)
variable {G : Setup} {F : Face G} {α β : Type} {D : Finset (Fin 256)} {V : Taking F α}
  {ρ : Rules G} (OK : (z : V.Z) → V.V z) (OG : Point G → Val G) (c₀ : Block) {u u' : CrsLayer.Book G (ComKeys G)} {w w' : World G}
  {z z' : V.σ}

theorem of_raise {Z : Type} {W : Z → Type} {O : (y : Empty ⊕ Z) → Two Nothing W y} {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {a}
    (h : Walk (fun z => O (.inr z)) (Hop.raise p) a) : Walk O p a := by
  induction p with
  | ret b => cases h; exact .ret _
  | draw q k ih => cases h with | draw b hb h => exact .draw b hb (ih b h)
  | ask y k ih =>
    rcases y with y | y
    · exact y.elim
    · cases h with | ask h => exact .ask (ih _ h)
def low : (y : V.Z ⊕ Point G ⊕ Option Piece) → Two V.V (Cell2 G) y | .inl y => OK y | .inr (.inl p) => OG p | .inr (.inr _) => c₀
def mid : (y : Empty ⊕ (V.Z ⊕ Point G ⊕ Option Piece)) → Two Nothing (Two V.V (Cell2 G)) y | .inl e => e.elim | .inr y => low OK OG c₀ y
variable (D) in
abbrev ground (w : World G) (z : V.σ) : Ground D V := (w, z, none, fun _ => none, false)
variable (D) in
abbrev st (u : CrsLayer.Book G (ComKeys G)) (w : World G) (z : V.σ) : St D V := ((u, ground D w z), ())
def ring : KeyStore.Ring G (ComKeys G) := ⟨.fixed false, c₀.keys false, c₀.keys false, c₀.keys false⟩
variable (D ρ) in
abbrev Tells := Under (β := β) (low OK OG c₀) (server D V ρ)
variable {OK OG c₀}
theorem stepped {s x y} (hx : Plain x) (h : Walk.Moves V OK ρ s x w z y w' z') :
    Walk (low OK OG c₀) (step D V ρ s x (ground D w z)) (y, ground D w' z') := by
  refine Walk.map (a := (y, w', z')) _ (Walk.via (fun y => Walk.call (O := low OK OG c₀) (.inl y)) ?_)
  rw [engine, answer_plain _ hx]
  exact Walk.map _ h
theorem tell {x y} (hx : Plain x) (h : Walk.Moves V OK ρ Engine.Shared.noStr x w z y w' z') :
    Tells D ρ OK OG c₀ (call (CrsLayer.Tell.move x)) (ground D w z) y (ground D w' z') := Under.call (stepped hx h)
theorem tell_look : Tells D ρ OK OG c₀ CrsLayer.look (ground D w z) (looks w) (ground D w z) := tell (by trivial) (.pure _)
theorem tell_ring : Tells D ρ OK OG c₀ (call (Tell.ring (.fixed false))) (ground D w z) (c₀.keys false, c₀.keys false)
    (ground D w z) := Under.call ((Walk.call (O := low OK OG c₀) (.inr (.inr none))).map _)
def Shows (u : Notes G) (c : ℕ) (j : Party G) (d : Digest G) (e : Option Echo) (l : List ℕ) (u' : Notes G) : Prop :=
  (e = none ∧ l = [] ∧ u' = u) ∨ ∃ n ∈ e, ∃ y, j ∈ n.pieces d.1 ∧ d.under n = d ∧ u.opened.lookup (j, n, d) = none ∧
    u.kept.lookup (c, LatticeCommit.number n) = some y ∧ l = LatticeCommit.opening y ∧
    u' = { u with kept := u.kept.filter (·.1 ≠ (c, LatticeCommit.number n)), sent := ((j, n, d), LatticeCommit.opening y) :: u.sent }
theorem tell_opens {c j d e l n'} (hs : (looks w)[c]? = some (j, d, e)) (h : Shows u.notes c j d e l n') :
    ∃ u', Tells D ρ OK OG c₀ (CrsLayer.opens c u) (ground D w z) (l, u') (ground D w z) ∧ u'.notes = n' ∧ u'.rings = u.rings := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, y, h1, h2, h3, h4, rfl, rfl⟩
  · refine ⟨u, tell_look.bind ?_, rfl, rfl⟩
    simp only [hs]; exact .pure _
  refine ⟨{ u with
    notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, LatticeCommit.number n)), sent := ((j, n, d), LatticeCommit.opening y) :: u.notes.sent }
    moments := if (n ≠ .four ∧ (honest d.1.old).head? = some j) ∧ n = .two ∧ d.1.to.isSome then u.moments ++ [c] else u.moments },
    tell_look.bind ?_, rfl, rfl⟩
  · simp only [hs, h2, h1, h3, h4, not_true, Option.isSome_none, Bool.false_eq_true, or_self, if_false]
    have last {γ : Type} (f : Unit → γ) (P : Prop) [Decidable P] (d l) : Tells D ρ OK OG c₀ (f <$> if P then call (CrsLayer.Tell.last d l) else pure ())
        (ground D w z) (f ()) (ground D w z) := Under.map _ (by split; exacts [Under.call (.pure _), .pure _])
    split
    · split
      · exact Under.bind (a := y) (s' := ground D w z) (Under.call (.pure _)) (last _ _ _ _)
      · exact Under.bind (a := y) (.pure y) (last _ _ _ _)
    · exact Under.bind (a := y) (.pure y) (last _ _ _ _)

variable {It Pad Share Long : Type} {S : BaseView.Side F It Pad Share Long V.σ}
def shown (w : World G) : List (Party G × Digest G × Option Echo) := (looks w).map fun z => (z.1, z.2.1.back, z.2.2)
variable (S OK) in
def Looks : Prop := F.outer S.look ∧ ∀ z, ∃ v, Walk OK (V.answer (S.look, none) z) (v, z)
end MoulinUnaided.Whole.ProtocolView.Path
