import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Stamped.InvSpec
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {α : Type} (C' : PieceSet (Gs ρ W)) (g j : Table ρ W)
abbrev BS (ρ : Row) (W : World ρ.n) := Box.State ρ W
def boxed : (z : Box.Cell ρ W) → z.Ans
  | .f y => g (.f y) | .gm h => g (.gm h) | .ct n mu => g (.ct n mu) | .digits n mu k => g (.digits n mu k)
  | .offset n mu k => g (.offset n mu k)
def beside : Table ρ W
  | .f y => j (.f y) | .gm h => j (.gm h) | .ct n mu => j (.ct n mu) | .digits n mu k => j (.digits n mu k)
  | .offset n mu k => j (.offset n mu k) | z => g z
def sem : (y : Box.Call ρ W ⊕ Low ρ W) → BS ρ W → PMF (Two Box.Call.Reply Low.Ans y × BS ρ W)
  | .inl x, t => fixed (boxed g) (Box.answer C' x t)
  | .inr z, t => .pure (beside g j z, t)
def run (p : U ρ W α) (t : BS ρ W) : PMF (α × BS ρ W) := lawWith (sem C' g j) p t
def right (x : Dealt.Call (Sg ρ W)) (s : Above ρ W × BS ρ W) : PMF (x.Reply × Above ρ W × BS ρ W) :=
  (run C' g j (host C' x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def ends (o : Dig × Bytes) (t : BS ρ W) : Box.X ρ W Bool := t.img.elim (pure false) fun img =>
  (fun r => decide (¬ t.lost ∧ ∃ x ∈ r, x ∉ t.book.given)) <$>
    accepted (fun y => Box.cell (.f y)) ⟨t.rho, t.A, high (∑ C, img C)⟩ o.1 o.2
def closing (o : Dealt.Output) (s : Above ρ W × BS ρ W) : ℝ≥0∞ :=
  avg (run C' g j ((toBox C').last o s.1) s.2) fun r => fixed (boxed g) (ends r.1 r.2) true
def nameOf (b : Book ρ W) (e : Content ρ) : Box.Content ρ W := (b.under e.D).elim (.inr e.ct) fun P => .inl (P.n, e.mu)
def spot (A : Mat) (P : Plan ρ W) (mu : Dig) (k : Fin ρ.K) : Bytes :=
  pointAt A ρ.hidden mu (aim A (partsOf P.batch.total) k (g (.offset P.n mu k)) (g (.digits P.n mu k)))
structure Said (s : State ρ W) (a : Above ρ W) (t : BS ρ W) (i : Fin ρ.n) (x : Tok ρ W) (e : Content ρ) (f : Fin ρ.K → Bool) :
    Prop where
  bind : (i, .bind x.S e.ct e.msg) ∈ s.base.log
  sent : ∀ k, (s.kept.sent (e.ct, k) i).isSome ↔ f k
  give : ∀ P ∈ s.kept.book.under e.D, ∀ k, f k →
    ∃ pts, (i, .answer e.ct pts) ∈ s.base.log ∧ (k.val, spot g s.base.A P e.mu k) ∈ pts
  value : (s.kept.book.under e.D).isSome → ∀ k z v, s.kept.sent (e.ct, k) i = some (z, v) →
    (a.sent (e.ct, k) i).1 = z ∧ v = t.bares x.n k + (a.sent (e.ct, k) i).2
def bodiless (x : Tok ρ W) : Tok ρ W := { x with body := ⟨0, 0, 0⟩ }
def strip (l : Link ρ W) : Link ρ W := ⟨l.offer, l.other.map fun o => (bodiless o.1, o.2)⟩
structure Books (s : State ρ W) (a : Above ρ W) (t : BS ρ W) : Prop where
  next : t.book.next = commits s.base.log
  linked : ∀ y x c, (s.links y).other = some (x, c) → t.book.toks x.n = some (y.1, x.S) ∧ t.body x.n = x.body
  opened : ∀ i x c, (i, x, c) ∈ s.kept.opened → t.book.toks x.n = some (i, x.S)
  slots : ∀ P ∈ s.kept.book.plans, ∃ sl ∈ t.book.slots P.n, sl.S = P.S ∧ sl.total = partsOf P.batch.total ∧
    ∀ h ∈ P.S.1, sl.mates h = (P.slot h).getLeft?.filter (t.book.toks · = some (h, P.S))
  only : ∀ n, (t.book.slots n).isSome → n ∈ s.kept.book.plans.map (·.n)
  asked : ∀ n ∈ t.book.asked, n ∈ s.kept.signed.map (·.2.1.n)
  said : ∀ n c f, t.book.said n = some (c, f) →
    ∃ i x b e, (i, x, b, e) ∈ s.kept.signed ∧ x.n = n ∧ c = nameOf s.kept.book e ∧ Said g s a t i x e f
  heard : ∀ i S ct msg, (i, .bind S ct msg) ∈ s.base.log →
    ∃ x b e, (i, x, b, e) ∈ s.kept.signed ∧ e.ct = ct ∧ (t.book.said x.n).isSome
  sent : ∀ ct k i, (s.kept.sent (ct, k) i).isSome →
    ∃ x b e, (i, x, b, e) ∈ s.kept.signed ∧ e.ct = ct ∧ (t.book.said x.n).isSome
  given : ∀ y ∈ t.book.given, ∃ i x b e, (i, x, b, e) ∈ s.kept.signed ∧ y.take 64 = e.mu.bytes ∧ Given s.base.log e.msg y
structure Tie (s : State ρ W) (a : Above ρ W) (t : BS ρ W) : Prop where
  rho : a.rho = s.base.rho ∧ t.rho = s.base.rho
  A : a.A = s.base.A ∧ t.A = s.base.A
  star : t.star = s.base.star
  img : a.img = s.base.img ∧ t.img = s.base.img
  lost : t.lost = s.base.lost
  shares : ∀ i, t.shares i = (s.base.shares i).map (·.1) ∧ a.keys i = (s.base.shares i).map (·.2)
  group : a.group = s.base.group
  log : a.log = s.base.log
  book : a.book = s.kept.book
  links : ∀ y, a.links y = strip (s.links y)
  books : Books g s a t
def Step (x : Dealt.Call (Sg ρ W)) : Prop := ∀ s a t (F : x.Reply × State ρ W → ℝ≥0∞) (F' : x.Reply × Above ρ W × BS ρ W → ℝ≥0∞),
  Live g true true s → Tie g s a t → (∀ r s', ¬ Live g true true s' → F (r, s') = 0) →
  (∀ r s' a' t', (Live g true true s' → Tie g s' a' t') → F (r, s') ≤ F' (r, a', t')) →
  avg (fixed g (answer C' (active true) x s)) F ≤ avg (right C' g j x (a, t)) F'
def Last : Prop := ∀ o s a t, Live g true true s → Tie g s a t →
  fixed g (final (active true) true o s) true ≤ closing C' g j o (a, t)
end Rime.Mldsa87.Share.Over
