import Rime.Estimates.Repair.Proof.MoveClashBad
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

abbrev pt (x : Point G) : Z3 T := .inr (.inl (.h x))
abbrev val (g : Tab3 T) (x : Point G) : x.Ans := g (pt x)
def rootPt : Root G → Point G | .inl p => .description p | .inr b => .other b
def rootVal (g : Tab3 T) : Root G → Dig | .inl p => val g (.description p) | .inr b => val g (.other b)
abbrev St' (T : Signer G) := (Over G × Still.State T) × Seen (V3 T)
structure Inv (g : Tab3 T) (s : St' T) : Prop where
  vals : ∀ e ∈ s.2, e.2 = g e.1
  none : s.1.1.params = none → s.1.1.near = []
  near : ∀ y ∈ s.1.1.near, ∃ p V, s.1.1.params = some p ∧
    y.1 = val g (.group (val g (.description p)) V (val g (.publicValues y.2))) ∧ pt (.description p) ∈ s.2.map (·.1) ∧
    pt (.publicValues y.2) ∈ s.2.map (·.1) ∧ pt (.group (val g (.description p)) V (val g (.publicValues y.2))) ∈ s.2.map (·.1)
  far : ∀ gid ∈ s.1.1.far, ∃ z : Root G, ∃ V pub, gid = val g (.group (rootVal g z) V pub) ∧
    pt (rootPt z) ∈ s.2.map (·.1) ∧ pt (.group (rootVal g z) V pub) ∈ s.2.map (·.1) ∧ ∀ p', z = .inl p' → p' ∈ s.1.1.away
  away : ∀ p' ∈ s.1.1.away, s.1.1.params ≠ some p'
  lost : s.1.1.lost = true → ¬ Hop.Apart mark s.2
def firstL (T : Signer G) (c : Win) : Prog (Z3 T) (V3 T) ((Party G → Option G.W.identity.VK) × St' T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (flatFirst 1 T c).serve (logger watch) []
def hostL (x : Call T) (s : St' T) : Prog (Z3 T) (V3 T) (x.Reply × St' T) :=
  if x.isOra then (fun r => (r.1, r.2, s.2)) <$> Law.nest (moves 1 T).host down x s.1
  else (fun r => (r.1.1, r.1.2, r.2)) <$> (Law.nest (moves 1 T).host down x s.1).serve (logger watch) s.2
theorem bad_le_of (tl : Tools) {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Still.Keygen.Fit T C' ld w) (c : Win)
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) (v : Gains) (N : ℕ)
    (hv : v.Bounds Call.isOra A) (hN : Sends Call.isOra A N) (hf : ∀ g, Ends g (firstL T c) (Inv g ·.2))
    (hs : ∀ (g : Tab3 T) (x : Call T) (s : St' T), Inv g s → Ends g (hostL x s) (Inv g ·.2)) :
    (lostGame T c).chance A ≤ v.collide 1 (Keygen.calls G w N) (1 / 2 ^ 512) := by
  have := countable3 fit.count
  have k := tl.collides _ _ _ _ (lostGame T c) Call.isOra watch A
  have own := (tl.owns _ _ _ _ _ _ _ _ (lostGame T c) Call.isOra (onSide watch) A N hN).1 (fun _ => True) _ (steps fit c)
  have col := ((k.2 v 1 _ (profile c) hv).1 Dig mark (1 / 2 ^ 512) (by positivity) spread).1 own
  rw [← k.1]
  refine le_trans ?_ col
  simp only [Game.logged, lostGame, Game.on, raise_lower]
  have nd (s : St' T) : NoDraw ((pure s.1.1.lost : Prog (Z3 T) (V3 T) Bool).serve (logger watch) s.2) := trivial
  refine last_le₂ law3 (fun g s => Inv g s) hf hs (fun _ s => noDraw_map _ (nd s)) (fun _ s => noDraw_map _ (nd s))
    (fun g a s i e => ?_) A
  simp only [eval_map, decide_eq_true_eq] at e ⊢
  exact @decide_eq_true _ (_) (i.lost e)
end Rime.Estimates.Repair.Moves.Clash
