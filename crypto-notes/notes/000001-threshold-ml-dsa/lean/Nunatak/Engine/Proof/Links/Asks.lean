import Nunatak.Engine.Proof.Links.Match
import Nunatak.Engine.Proof.Tools.All
/-! # Programs whose calls lie in a set of points

A program whose calls lie in a set of points reads and writes the table of a random oracle at those points alone, so it runs
alike on the table and on the table cut to that set. A call outside the set at a point that is new is a fresh draw. A value
that a table fixes for a program passes through binds. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common
open scoped ENNReal

section Asks
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path, every call of the program meets `P`. -/
def Asks (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ r, Asks P (k r)
variable {P P' : Q → Prop}
theorem Asks.pure (a : α) : Asks P (pure a : Prog Q R α) := trivial
theorem Asks.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Asks P p) (hf : ∀ a, Asks P (f a)) : Asks P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Asks.map {p : Prog Q R α} (f : α → β) (hp : Asks P p) : Asks P (f <$> p) := hp.bind fun _ => trivial
theorem Asks.call {x : Q} (h : P x) : Asks P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Asks.sample (l : PMF α) : Asks P (sample l : Prog Q R α) := fun _ => trivial
theorem Asks.ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Asks P p) (h' : ¬ c → Asks P p') :
    Asks P (if c then p else p') := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem Asks.mono {p : Prog Q R α} (hp : Asks P p) (h : ∀ x, P x → P' x) : Asks P' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨h x hp.1, fun r => ih r (hp.2 r)⟩
theorem Asks.via {P' : Q' → Prop} {p : Prog Q R α} {g : (x : Q) → Prog Q' R' (R x)} (hp : Asks P p)
    (hg : ∀ x, P x → Asks P' (g x)) : Asks P' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hg x hp.1).bind fun r => ih r (hp.2 r)
theorem Asks.serve {P' : Q' → Prop} {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Asks P p)
    (hg : ∀ x s, P x → Asks P' (g x s)) (s : σ) : Asks P' (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hg x s hp.1).bind fun r => ih r.1 (hp.2 r.1) r.2
theorem Asks.all (p : Prog Q R α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
end Asks

section Cut
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The table with its values kept at the points of `K` alone. -/
def cut (K : Z → Prop) (T : Tab V) : Tab V := fun z => if K z then T z else none
theorem cut_update {K : Z → Prop} {z : Z} (hz : K z) (T : Tab V) (v : V z) :
    cut K (update T z (some v)) = update (cut K T) z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp [cut, hz]
  · simp [cut, update_of_ne e]
theorem cut_update_not {K : Z → Prop} {z : Z} (hz : ¬ K z) (T : Tab V) (v : V z) :
    cut K (update T z (some v)) = cut K T := by
  funext y
  by_cases e : y = z
  · subst e; simp [cut, hz]
  · simp [cut, update_of_ne e]
/-- One call at a kept point. -/
theorem match_ro_cut {K : Z → Prop} {z : Z} (hz : K z) (T : Tab V) :
    Match (fun r r' => r.1 = r'.1 ∧ r'.2 = cut K r.2 ∧ ∀ y, ¬ K y → r.2 y = T y) (ro ν z T) (ro ν z (cut K T)) := by
  cases e : T z with
  | some v =>
    rw [ro_some ν e, ro_some ν (show cut K T z = some v by simp [cut, hz, e])]
    exact Match.pure ⟨rfl, rfl, fun _ _ => rfl⟩
  | none =>
    rw [ro_none ν e, ro_none ν (show cut K T z = none by simp [cut, e])]
    refine Match.same _ fun v _ => ⟨rfl, (cut_update hz T v).symm, fun y hy => ?_⟩
    have : y ≠ z := fun h => hy (h ▸ hz)
    simp [update_of_ne this]
/-- A program whose calls lie in `K` runs alike on a table and on its cut to `K`, and leaves the other points alone. -/
theorem match_cut {K : Z → Prop} {p : Prog Z V α} (hp : Asks K p) (T : Tab V) :
    Match (fun r r' => r.1 = r'.1 ∧ r'.2 = cut K r.2 ∧ ∀ y, ¬ K y → r.2 y = T y)
      (lawWith (ro ν) p T) (lawWith (ro ν) p (cut K T)) := by
  induction p generalizing T with
  | ret a => exact Match.pure ⟨rfl, rfl, fun _ _ => rfl⟩
  | draw l k ih => exact Match.draw l fun b _ => ih b (hp b) T
  | ask x k ih =>
    refine (match_ro_cut ν hp.1 T).bind (f := fun r => lawWith (ro ν) (k r.1) r.2)
      (g := fun r => lawWith (ro ν) (k r.1) r.2) fun r _ r' _ ⟨e1, e2, e3⟩ => ?_
    rw [← e1, e2]
    exact (ih r.1 (hp.2 r.1) r.2).mono fun a _ b _ ⟨f1, f2, f3⟩ => ⟨f1, f2, fun y hy => (f3 y hy).trans (e3 y hy)⟩
/-- A program whose calls lie in `K` leaves the other points alone. -/
theorem asks_keeps {K : Z → Prop} {p : Prog Z V α} (hp : Asks K p) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ y, ¬ K y → r.2 y = T y := by
  intro r hr
  obtain ⟨μ, e1, -, hs⟩ := match_cut ν hp T
  rw [← e1] at hr
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact (hs d hd).2.2
/-- On each path, each call of the program outside `K` is at a point that lies outside `D` and that no earlier call read. -/
def Fresh (K : Z → Prop) : Set Z → Prog Z V α → Prop
  | _, .ret _ => True
  | D, .draw _ k => ∀ b, Fresh K D (k b)
  | D, .ask x k => (K x → ∀ r, Fresh K D (k r)) ∧ (¬ K x → x ∉ D ∧ ∀ r, Fresh K (insert x D) (k r))
/-- A call at a point of `K`, and a fresh draw in place of any other. -/
def drawOff (K : Z → Prop) (z : Z) : Prog Z V (V z) := if K z then call z else sample (ν z)
/-- Calls at new points outside `K` are fresh draws. -/
theorem match_fresh {K : Z → Prop} {p : Prog Z V α} {D : Set Z} (hp : Fresh K D p) (T : Tab V)
    (hT : ∀ y, ¬ K y → T y ≠ none → y ∈ D) :
    Match (fun r r' => r.1 = r'.1 ∧ r'.2 = cut K r.2) (lawWith (ro ν) p T) (lawWith (ro ν) (p.via (drawOff ν K)) (cut K T)) := by
  induction p generalizing T D with
  | ret a => exact Match.pure ⟨rfl, rfl⟩
  | draw l k ih => exact Match.draw l fun b _ => ih b (hp b) T hT
  | ask x k ih =>
    show Match _ ((ro ν x T).bind fun r => lawWith (ro ν) (k r.1) r.2)
      (lawWith (ro ν) (drawOff ν K x >>= fun r => (k r).via (drawOff ν K)) (cut K T))
    by_cases hx : K x
    · rw [drawOff, if_pos hx, lawWith_call_seq]
      refine (match_ro_cut ν hx T).bind fun r _ r' _ ⟨e1, e2, e3⟩ => ?_
      rw [← e1, e2]
      exact ih r.1 (hp.1 hx r.1) r.2 fun y hy hn => hT y hy (e3 y hy ▸ hn)
    · have hn : T x = none := by_contra fun h => (hp.2 hx).1 (hT x hx h)
      rw [drawOff, if_neg hx, lawWith_sample_seq, ro_none ν hn, PMF.bind_map]
      refine Match.draw _ fun v _ => ?_
      have := ih v ((hp.2 hx).2 v) (update T x (some v)) fun y hy h => by
        by_cases e : y = x
        · exact Or.inl e
        · rw [update_of_ne e] at h; exact Or.inr (hT y hy h)
      rwa [cut_update_not hx] at this
end Cut

section Replay
open Tools
variable {Z α β : Type} {V : Z → Type} {T : Tab V}
theorem replay_seq {p : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    replay T (p >>= f) = some b ↔ ∃ a, replay T p = some a ∧ replay T (f a) = some b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', e, h⟩ => by cases e; exact h⟩
  | draw l k _ => exact ⟨fun h => (by cases h), fun ⟨_, e, _⟩ => by cases e⟩
  | ask z k ih =>
    show replay T (.ask z fun v => k v >>= f) = some b ↔ _
    simp only [replay]
    cases T z with
    | none => simp
    | some v => exact ih v
theorem replay_call {z : Z} {v : V z} : replay T (call z) = some v ↔ T z = some v := by
  simp only [call, replay]; cases T z <;> simp [replay]
theorem replay_pure {a b : α} : replay T (pure a : Prog Z V α) = some b ↔ a = b := Option.some_inj
theorem replay_map {p : Prog Z V α} {f : α → β} {a : α} (h : replay T p = some a) : replay T (f <$> p) = some (f a) :=
  replay_seq.2 ⟨a, h, rfl⟩
theorem noDraw_seq {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k _ => exact hp
  | ask z k ih => exact fun v => ih v (hp v)
/-- A part whose value the table fixes drops out of a run. -/
theorem lawWith_replay (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {a : α} (h : replay T p = some a) (f : α → Prog Z V β) :
    lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (f a) T := by
  rw [lawWith_seq, replayHolds ν p T a h, PMF.pure_bind]
end Replay

end Nunatak.Engine.Links
