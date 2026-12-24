import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.BoundSessions.Proof.Sessions.ShareInvSpec
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {α : Type} (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (j : Bytes → Out)
abbrev BS (ρ : Row) (W : World ρ.n) := Sums.State ρ W
def low : Table ρ W
  | .f y => j y | .s x => g (.s x) | .tok n => g (.tok n) | .pad a b c => g (.pad a b c) | .mk a b c => g (.mk a b c)
def sem : (y : Sums.Call ρ W ⊕ Low ρ W) → BS ρ W → PMF (Two Sums.Call.Reply Low.Ans y × BS ρ W)
  | .inl x, t => fixed g.f (Sums.answer C' x t)
  | .inr z, t => .pure (low g j z, t)
def run (p : U ρ W α) (t : BS ρ W) : PMF (α × BS ρ W) := lawWith (sem C' g j) p t
def right (x : Dealt.Call (Sg ρ W)) (s : Above ρ W × BS ρ W) : PMF (x.Reply × Above ρ W × BS ρ W) :=
  (run C' g j (host C' x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def ends (weak : Bool) (o : Bytes × Bytes) (t : BS ρ W) : P Bool := t.img.elim (pure false) fun img =>
  (fun r => decide (¬ t.lost ∧ ∃ x ∈ r, Sums.Wins weak t x)) <$> pointOf call ⟨t.rho, t.A, high (∑ C, img C)⟩ o.1 o.2
def full (G : Group (Gs ρ W)) (e : Entry ρ W) (c : Session ρ W) (h : Fin ρ.n) : Wraps ρ :=
  if h ∈ c.S.1 then (if h ∈ W.C then g (.pad G.gid h (c.commits h)) else e.pads h) else 0
def bare (t : BS ρ W) (b : Sums.Content ρ W) (k : Fin ρ.K) (ch : Challenge) (i : Fin ρ.n) : Vec 5 Fq :=
  modq ((b.x i).elim 0 (· k)).1 + scale ch ((ρ.L : Fq)⁻¹ • modq (shareOf ((t.shares i).getD 0) i b.S).1)
def Signed (K : Kept ρ W) (i : Fin ρ.n) (ct : Dig) : Prop := ∃ a c o, (i, a, c, o) ∈ K.signed ∧ c.ssid = ct
def Opened (K : Kept ρ W) (i : Fin ρ.n) (ct : Dig) : Prop := ∃ a c, (i, a, c) ∈ K.opened ∧ c.ssid = ct
structure Both (G : Group (Gs ρ W)) (s : State ρ W) (t : BS ρ W) (e : Entry ρ W) (b : Sums.Content ρ W) : Prop where
  opened : ∀ i a c, (i, a, c) ∈ s.kept.opened → c.ssid = e.ct →
    b.S = c.S ∧ b.mu.bytes = c.mu ∧ b.x i = some a.x ∧ e.pads i = a.sw - highs G.A a.x
  bound : ∀ i, (b.x i).isSome → Opened s.kept i e.ct
  made : ∃ i, Opened s.kept i e.ct
  picks : ∀ p ∈ b.picks, (∀ h ∈ b.honest, (b.x h).isSome) ∧
    ∀ i a c, (i, a, c) ∈ s.kept.opened → c.ssid = e.ct → p = picksAt g.f G c (∑ h, full g G e c h)
  waiting : b.picks = none → ∃ h ∈ b.honest, b.x h = none
  spoilt : b.spoilt → ∃ i, Signed s.kept i e.ct
  flags : ∀ i, (b.flags i).isSome → Signed s.kept i e.ct
  sent : ∀ i k, (s.kept.sent (e.ct, k) i).isSome ↔ ∃ f ∈ b.flags i, f k
  value : ∀ i k z v, s.kept.sent (e.ct, k) i = some (z, v) → ∀ p ∈ b.picks, ∀ y ∈ p k,
    (e.sent k i).1 = z ∧ v = bare t b k y.c i + (e.sent k i).2
  give : ∀ i, ∀ f ∈ b.flags i, ∀ k, f k → ∀ p ∈ b.picks, ∀ y ∈ p k,
    ∃ pts, (i, .answer e.ct pts) ∈ s.base.log ∧ (k.val, y.point) ∈ pts
def strip (l : Link ρ W) : Option Dig × Option (Dig × Dig × Wraps ρ × Option (Session ρ W)) :=
  (l.offer, l.other.map fun o => (o.1.1, o.1.2.cm, o.1.2.sw, o.2))
structure Tie (s : State ρ W) (a : Above ρ W) (t : BS ρ W) : Prop where
  rho : a.rho = s.base.rho ∧ t.rho = s.base.rho
  A : a.A = s.base.A ∧ t.A = s.base.A
  star : t.star = s.base.star
  img : a.img = s.base.img ∧ t.img = s.base.img
  lost : t.lost = s.base.lost
  shares : ∀ i, t.shares i = (s.base.shares i).map (·.1) ∧ a.keys i = (s.base.shares i).map (·.2)
  group : a.group = s.base.group
  log : a.log = s.base.log
  cells : a.cells = s.kept.cells
  links : ∀ x, strip (a.links x) = strip (s.links x)
  length : t.contents.length = a.entries.length
  once : (a.entries.map (·.ct)).Nodup
  cover : ∀ i ct, Opened s.kept i ct → ct ∈ a.entries.map (·.ct)
  sent : ∀ ct k i, (s.kept.sent (ct, k) i).isSome → Signed s.kept i ct
  none : s.base.group = none → a.entries = []
  both : ∀ G ∈ s.base.group, ∀ (m : ℕ) e b, a.entries[m]? = some e → t.contents[m]? = some b → Both g G s t e b
def Live (s : State ρ W) : Prop := Inv g s ∧ s.kept.Apart
def Step (x : Dealt.Call (Sg ρ W)) : Prop := ∀ s a t (F : x.Reply × State ρ W → ℝ≥0∞) (F' : x.Reply × Above ρ W × BS ρ W → ℝ≥0∞),
  Live g s → Tie g s a t → (∀ r s', ¬ Live g s' → F (r, s') = 0) →
  (∀ r s' a' t', (Live g s' → Tie g s' a' t') → F (r, s') ≤ F' (r, a', t')) →
  avg (fixed g (answer C' flat x s)) F ≤ avg (right C' g j x (a, t)) F'
def Last : Prop := ∀ weak o s a t, Inv g s → Tie g s a t →
  fixed g (final flat weak true o s) true ≤ fixed g.f (ends weak (format o.1 o.2.1, o.2.2.1) t) true
end Rime.BoundSessions.Share.Box
