import MoulinMajority.Adaptive.Counted.Proof.Stored
import MoulinMajority.Adaptive.Proof.LightDefs
import Common.Tools.Prog
/-! # Notes against the book: two programs of one shape, and what ties their states -/
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {Q α β γ δ : Type} {A : Q → Type}

/-- The two programs make the same draws and calls, and their results meet R. -/
inductive Par (R : α → β → Prop) : Prog Q A α → Prog Q A β → Prop
  | ret {a b} : R a b → Par R (.ret a) (.ret b)
  | draw {ι : Type} (p : PMF ι) {f f'} : (∀ x, Par R (f x) (f' x)) → Par R (.draw p f) (.draw p f')
  | ask (x : Q) {f f'} : (∀ y, Par R (f y) (f' y)) → Par R (.ask x f) (.ask x f')
theorem Par.bind {R : α → β → Prop} {R' : γ → δ → Prop} {p : Prog Q A α} {q : Prog Q A β} {f f'} (h : Par R p q)
    (u : ∀ a b, R a b → Par R' (f a) (f' b)) : Par R' (p >>= f) (q >>= f') := by
  induction h with
  | ret r => exact u _ _ r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.eq {p q : Prog Q A α} (h : Par Eq p q) : p = q := by
  induction h with
  | ret r => rw [r]
  | draw p _ ih => rw [funext ih]
  | ask x _ ih => rw [funext ih]
theorem Par.then {R : β → γ → Prop} (p : Prog Q A α) {f g} (h : ∀ a, Par R (f a) (g a)) : Par R (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact h a
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.maps {R : β → γ → Prop} (p : Prog Q A α) {f : α → β} {g : α → γ} (h : ∀ a, R (f a) (g a)) : Par R (f <$> p) (g <$> p) :=
  .then p fun a => .ret (h a)

/-- From notes and a book that meet P, the program p on the notes and the program q over the book give one value, and states that meet P'. -/
def Mirrors (P : Notes G → Book G → Prop) (p : Sims G α) (q : Over G α) (P' : α → Notes G → Book G → Prop) : Prop :=
  ∀ n b, P n b → Par (fun x y => x.1 = y.1 ∧ P' x.1 x.2 y.2) (p n) (q.serve Book.answer b)
section
variable {P : Notes G → Book G → Prop} {P' : α → Notes G → Book G → Prop} {P'' : β → Notes G → Book G → Prop} {p : Sims G α} {q : Over G α}
theorem Mirrors.bind {f : α → Sims G β} {g : α → Over G β} (h : Mirrors P p q P') (u : ∀ a, Mirrors (P' a) (f a) (g a) P'') :
    Mirrors P (p >>= f) (q >>= g) P'' := fun n b e => by
  rw [serve_seq]
  exact (h n b e).bind fun x y r => r.1 ▸ u x.1 x.2 y.2 r.2
theorem Mirrors.pure {a : α} (h : ∀ n b, P n b → P' a n b) : Mirrors P (pure a) (pure a) P' := fun n b e => .ret ⟨rfl, h n b e⟩
theorem Mirrors.map (f : α → β) (h : Mirrors P p q fun a => P'' (f a)) : Mirrors P (f <$> p) (f <$> q) P'' := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun _ => .pure fun _ _ => id
theorem serve_up (p : OverIdeal α) (b : Book G) : (up p).serve Book.answer b = (·, b) <$> p := by
  rw [up, serve_via]
  simp only [serve_call]
  exact (serve_still call p b).trans (by rw [via_self])
theorem Mirrors.up (p : OverIdeal α) : Mirrors P (fun n => (·, n) <$> p) (up p) fun _ => P := fun n b e => by
  rw [serve_up]
  exact .maps p fun _ => ⟨rfl, e⟩
end

/-- The sessions with streams, oldest first. -/
def names (T : List (SessionId G × Table G)) : List (SessionId G) := T.reverse.map (·.1)
/-- The book holds what the notes hold, where T lists the streams and C the sessions that have passed their commit point. -/
structure Fits (T : List (SessionId G × Table G)) (C : List (SessionId G × (Party G → OutputShares))) (n : Notes G) (b : Book G) : Prop where
  nodup : (names T).Nodup
  count : n.coins.length = T.length
  coins : ∀ (k : ℕ) I, (names T)[k]? = some I → ∃ ω, n.coins[k]? = some ω ∧ b.coins.lookup I = some { ω with T := 0 } ∧ T.lookup I = some ω.T
  marks : ∀ no, b.marks no = n.moved[no]?.map ({ · with k := 0 })
  passed : n.moved.length = C.length
  moved : ∀ (no : ℕ) I y, C[no]? = some I → n.moved[no]? = some y → (names T)[y.k]? = some I.1 ∧ y.crew = I.1.1.parties
/-- The same at the state z, whose runs have tasks that pass the tests. -/
def Good (z : Stand G) (n : Notes G) (b : Book G) : Prop := Fits z.w.tables z.w.committed n b ∧ ∀ y ∈ begun z, y.2.Ok

/-- The patch of one session as it is written equals the patch that moves no cover and reads the runs as they stand. -/
def Mends : Prop := ∀ (G : Setup) (w : World G) D j (d : Transcript G) κ y ω, G.Fit → d.task.Ok →
  Patch.coins D j ((w.frozen D D).sessionView Task.plan d) d κ y ω =
    mended D j (w.sessionView Task.plan d) d { y with k := 0 } { ω with T := 0 } ω.T
/-- The patches at a fall. -/
def Patched : Prop := ∀ (G : Setup) (z : Stand G) n b j, G.Fit → Good z n b →
  let y := (List.range z.w.committed.length).foldl (Stand.patchAt z.fallen j) (z, n)
  ∃ b', ((due z.w.committed (G.committee j)).foldlM (patch j) z).serve Book.answer b = pure (y.1, b') ∧ Good y.1 y.2 b' ∧ begun y.1 = begun z
end MoulinMajority.Adaptive.Stored
