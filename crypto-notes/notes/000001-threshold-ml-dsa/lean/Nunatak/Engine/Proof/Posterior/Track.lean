import Nunatak.Engine.Proof.Posterior.Plug
import Nunatak.Engine.Proof.Hosts.Tools
/-! # The book along a program

`Track P p b` says that every result of the program `p`, on any answers and draws, meets `P` with the book that the questions on
its path leave, starting from the book `b`. `Quiet p` says that `p` asks the box nothing. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts
variable {F : Field₂} {M : EtaMac} {Q : Type} {R : Q → Type} {α β σ τ : Type}

/-- The book after a call: a question is noted, and another call leaves it. -/
def noteAny (A : Mat) : (x : Q ⊕ Question F M) → Two R Question.Reply x → Book F M → Book F M
  | .inl _, _, b => b
  | .inr x, y, b => b.note A x y
/-- Every result of the program meets `P` with the book that its path leaves. -/
def Track (A : Mat) (P : α → Book F M → Prop) : Prog (Q ⊕ Question F M) (Two R Question.Reply) α → Book F M → Prop
  | .ret a, b => P a b
  | .draw _ k, b => ∀ y, Track A P (k y) b
  | .ask x k, b => ∀ r, Track A P (k r) (noteAny A x r b)
/-- The program asks the box nothing. -/
def Quiet : Prog (Q ⊕ Question F M) (Two R Question.Reply) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ y, Quiet (k y)
  | .ask x k => x.isLeft ∧ ∀ r, Quiet (k r)

variable {A : Mat} {P P' : α → Book F M → Prop} {p : Prog (Q ⊕ Question F M) (Two R Question.Reply) α} {b : Book F M}
theorem track_pure {a : α} (h : P a b) : Track (R := R) A P (pure a) b := h
theorem track_mono (h : Track A P p b) (hP : ∀ a b, P a b → P' a b) : Track A P' p b := by
  induction p generalizing b with
  | ret a => exact hP a b h
  | draw d k ih => exact fun y => ih y (h y)
  | ask x k ih => exact fun r => ih r (h r)
theorem track_bind {P : β → Book F M → Prop} {G : α → Book F M → Prop} {f : α → Prog (Q ⊕ Question F M) (Two R Question.Reply) β}
    (hp : Track A G p b) (hf : ∀ a b', G a b' → Track A P (f a) b') : Track A P (p >>= f) b := by
  induction p generalizing b with
  | ret a => exact hf a b hp
  | draw d k ih => exact fun y => ih y (hp y)
  | ask x k ih => exact fun r => ih r (hp r)
theorem track_map {P : β → Book F M → Prop} (j : α → β) (h : Track A (fun a b => P (j a) b) p b) : Track A P (j <$> p) b :=
  track_bind h fun _ _ h => h
theorem track_and_leaves {G : α → Prop} (h : Track A P p b) (hl : Leaves G p) : Track A (fun a b => P a b ∧ G a) p b := by
  induction p generalizing b with
  | ret a => exact ⟨h, hl⟩
  | draw d k ih => exact fun y => ih y (h y) (hl y)
  | ask x k ih => exact fun r => ih r (h r) (hl r)
theorem track_quiet {G : α → Prop} (hq : Quiet p) (hl : Leaves G p) : Track A (fun a b' => G a ∧ b' = b) p b := by
  induction p with
  | ret a => exact ⟨hl, rfl⟩
  | draw d k ih => exact fun y => ih y (hq y) (hl y)
  | ask x k ih =>
    rcases x with y | x
    · exact fun r => ih r (hq.2 r) (hl r)
    · exact absurd hq.1 (by simp)
theorem track_bind_quiet {P : β → Book F M → Prop} {G : α → Prop} {f : α → Prog (Q ⊕ Question F M) (Two R Question.Reply) β}
    (hq : Quiet p) (hl : Leaves G p) (hf : ∀ a, G a → Track A P (f a) b) : Track A P (p >>= f) b :=
  track_bind (track_quiet hq hl) fun a _ h => h.2 ▸ hf a h.1
theorem track_bind_all {P : β → Book F M → Prop} {f : α → Prog (Q ⊕ Question F M) (Two R Question.Reply) β}
    (hq : Quiet p) (hf : ∀ a, Track A P (f a) b) : Track A P (p >>= f) b :=
  track_bind_quiet hq (leaves_true (fun _ => trivial) p) fun a _ => hf a
theorem track_of_quiet {G : α → Prop} (hq : Quiet p) (hl : Leaves G p) (h : ∀ a, G a → P a b) : Track A P p b :=
  track_mono (track_quiet hq hl) fun a _ e => e.2 ▸ h a e.1
theorem track_askBox {x : Question F M} {P : x.Reply → Book F M → Prop} (h : ∀ y, P y (b.note A x y)) :
    Track (R := R) A P (askBox x) b := h
/-- A run under a host whose state holds the book meets what the program tracks. -/
theorem mem_lawWith_of_track (g : (x : Q ⊕ Question F M) → τ × Book F M → PMF (Two R Question.Reply x × (τ × Book F M)))
    (hg : ∀ x u, ∀ r ∈ (g x u).support, r.2.2 = noteAny A x r.1 u.2) (u : τ × Book F M) (h : Track A P p u.2) :
    ∀ r ∈ (lawWith g p u).support, P r.1 r.2.2 := by
  induction p generalizing u with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw d k ih =>
    intro r hr
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y u (h y) r hy
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy', hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 y.2 (hg x u y hy' ▸ h y.1) r hy

theorem leaves_via {Q' : Type} {R' : Q' → Type} {G : α → Prop} {p : Prog Q R α} (hp : Leaves G p)
    (k : (x : Q) → Prog Q' R' (R x)) : Leaves G (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw d f ih => exact fun y => ih y (hp y)
  | ask x f ih => exact leaves_bind_all _ fun r => ih r (hp r)

theorem quiet_pure (a : α) : Quiet (F := F) (M := M) (R := R) (pure a) := trivial
theorem quiet_sample (d : PMF α) : Quiet (F := F) (M := M) (R := R) (sample d) := fun _ => trivial
theorem quiet_bind {f : α → Prog (Q ⊕ Question F M) (Two R Question.Reply) β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) :
    Quiet (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun y => ih y (hp y)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem quiet_map (j : α → β) (hp : Quiet p) : Quiet (j <$> p) := quiet_bind hp fun _ => trivial
theorem quiet_via {Q' : Type} {R' : Q' → Type} {k : (x : Q') → Prog (Q ⊕ Question F M) (Two R Question.Reply) (R' x)}
    (hk : ∀ x, Quiet (k x)) (p : Prog Q' R' α) : Quiet (p.via k) := by
  induction p with
  | ret a => trivial
  | draw d f ih => exact ih
  | ask x f ih => exact quiet_bind (hk x) ih
theorem quiet_serve {Q' : Type} {R' : Q' → Type} {k : (x : Q') → σ → Prog (Q ⊕ Question F M) (Two R Question.Reply) (R' x × σ)}
    (hk : ∀ x s, Quiet (k x s)) (p : Prog Q' R' α) (s : σ) : Quiet (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d f ih => exact fun y => ih y s
  | ask x f ih => exact quiet_bind (hk x s) fun r => ih r.1 r.2
theorem quiet_beyond (p : Prog Q R α) : Quiet (p.via (beyond (F := F) (M := M))) :=
  quiet_via (k := beyond) (fun _ => And.intro rfl fun _ => trivial) p
end Nunatak.Engine.Posterior
