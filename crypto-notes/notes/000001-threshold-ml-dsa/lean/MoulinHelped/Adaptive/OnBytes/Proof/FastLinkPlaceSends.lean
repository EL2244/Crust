import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
import Common.Hops.Proof.LawVia
/-! # A step of four rounds makes no draw, so a dry run on the same state tells whether the step sends -/
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
open Classical Function Shared.Games Moulin.Proof Common
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {Q : Type} {R : Q → Type} {β γ : Type}

/-- A program with no draw. -/
def NoDraw : Prog Q R β → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, NoDraw (k r)
theorem NoDraw.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : NoDraw p) (h' : ∀ b, NoDraw (f b)) : NoDraw (p >>= f) := by
  induction p with
  | ret b => exact h' b
  | draw q k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem NoDraw.map {p : Prog Q R β} (f : β → γ) (h : NoDraw p) : NoDraw (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem NoDraw.pure' (b : β) : NoDraw (pure b : Prog Q R β) := trivial
theorem noDraw_each : ∀ (M : ℕ) {f : Fin M → Prog Q R β}, (∀ i, NoDraw (f i)) → NoDraw (Common.each M f)
  | 0, _, _ => trivial
  | n + 1, f, h => (h 0).bind fun _ => (noDraw_each n fun i => h i.succ).bind fun _ => trivial
theorem NoDraw.fixed {p : Prog Q R β} (g : (q : Q) → R q) (h : NoDraw p) : ∃ v, fixed g p = PMF.pure v := by
  induction p with
  | ret b => exact ⟨b, rfl⟩
  | draw q k ih => exact h.elim
  | ask x k ih => obtain ⟨v, e⟩ := ih (g x) (h (g x)); exact ⟨v, e⟩

theorem noDraw_elim (o : Option γ) {a : Prog Q R β} {f : γ → Prog Q R β} (h : NoDraw a) (h' : ∀ w, NoDraw (f w)) : NoDraw (o.elim a f) := by
  cases o; exacts [h, h' _]
theorem noDraw_pick {Q : Type} {R : Q → Type} (r : Row) (hash : Bytes → Prog Q R Out) (hh : ∀ y, NoDraw (hash y)) (A : Mat) (mu : Bytes)
    (w : Digits) : NoDraw (pickOffset r hash A mu w) :=
  (noDraw_each _ fun _ => NoDraw.map _ (hh _)).bind fun _ => (noDraw_each _ fun _ => NoDraw.map _ (hh _)).bind fun _ => trivial
theorem noDraw_digest {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (hh : ∀ y, NoDraw (hash y)) (k : PK) (m : Bytes) :
    NoDraw (Common.digest hash k m) := (hh _).bind fun _ => (hh _).bind fun _ => trivial
section
variable [Bad]
theorem noDraw_hash (y : Bytes) : NoDraw (hash y) := fun _ => trivial
theorem noDraw_call (z : Ora) : NoDraw (call z : X z.Ans) := fun _ => trivial
attribute [local irreducible] NoDraw Common.each pickOffset Common.digest in
theorem noDraw_serve (s : State G) (a : OnlineRun G) (z : Ask) : NoDraw (s.serve a z) := by
  cases z with
  | matrix rho => exact NoDraw.map _ (noDraw_call (.a rho))
  | weights sid ω => exact NoDraw.map _ (noDraw_call (.tie sid ω))
  | spend key A msg => exact NoDraw.map _ (noDraw_digest _ noDraw_hash _ _)
  | offsets r A mu wt => exact NoDraw.map _ (noDraw_each 32 fun τ => noDraw_elim (wt τ) (NoDraw.pure' none) (noDraw_pick r _ noDraw_hash A mu))
  | store key share => exact NoDraw.pure' _
  | report key => exact NoDraw.pure' _
/-- Under a table of the oracles, the results for all pads are fixed. Either all of them send, or they are one result that does not send. -/
def Det {σ : Type} (g : (z : Ora) → z.Ans) (p : Vals → X (Response G × σ)) : Prop := ∃ f : Vals → Response G × σ, (∀ x, fixed g (p x) = .pure (f x)) ∧
  ((∀ x, ∃ b, (f x).1 = .sent b) ∨ (∀ b, (f 0).1 ≠ .sent b) ∧ ∀ x, f x = f 0)
variable {g : (z : Ora) → z.Ans} {σ τ : Type}
omit [Bad] in
theorem Det.quiet (s : σ) : Det (G := G) g fun _ => pure (.quiet, s) := ⟨fun _ => (.quiet, s), fun _ => rfl, .inr ⟨nofun, fun _ => rfl⟩⟩
omit [Bad] in
theorem Det.map {p : Vals → X (Response G × σ)} {p' : Vals → X (Response G × τ)} (h : Det g p) (φ : Response G × σ → τ)
    (e : ∀ x, p' x = (fun r => (r.1, φ r)) <$> p x) : Det g p' := by
  obtain ⟨f, a, b⟩ := h
  exact ⟨fun x => ((f x).1, φ (f x)), fun x => by rw [e, fixed_map, a, PMF.pure_map], b.imp id fun ⟨u, v⟩ => ⟨u, fun x => by simp only [v x]⟩⟩
theorem det_settle (c : ℕ) (p : PostCommit G Unit) : ∀ s : State G, Det g fun x => State.fastSettle bared c x p s := by
  induction p with
  | done => exact fun s => .quiet s
  | fail => exact fun s => .quiet s
  | send m k ih =>
    intro s
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => exact .quiet s
    | some a => exact ⟨_, fun x => rfl, .inl fun _ => ⟨_, rfl⟩⟩
  | ask z k ih =>
    intro s
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => exact .quiet s
    | some a =>
      obtain ⟨v, e⟩ := (noDraw_serve s a z).fixed g
      obtain ⟨f, u, w⟩ := ih v.1 v.2
      exact ⟨f, fun x => ((fixed_bind g (s.serve a z) _).trans (by rw [e, PMF.pure_bind])).trans (u x), w⟩
end
theorem det_fast {g : (z : Ora) → z.Ans} (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (z : Stand G) : Det g fun x => fastStep c y x z := by
  letI := Bad.of z.fallen
  rcases y with ⟨ts, msg⟩ | r
  · simp only [fastStep, Sum.elim_inl, State.openFour]
    rcases z.s.runs[c]? with _ | a
    · exact .quiet _
    dsimp only
    rcases a.result with _ | _ | pool
    · exact .quiet _
    · exact .quiet _
    dsimp only
    split_ifs
    · exact (det_settle _ _ _).map _ fun x => Functor.map_map ..
    · exact .quiet _
  · refine Det.map (p := fun x => State.answer bared (.fastNext c r x) z.s) ?_ (fun r => { z with s := r.2 }) fun x => rfl
    simp only [State.answer]
    rcases z.s.runs[c]? with _ | a
    · exact .quiet z.s
    rcases z.s.fast.waits.lookup c with _ | f
    · exact .quiet z.s
    exact det_settle _ _ _
end MoulinHelped.Adaptive.OnBytes.Fast.Link
