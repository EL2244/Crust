import Ogive.Witness.Runs.Statement
import Ogive.Witness.Signed
import Ogive.Proof.Adaptive.Tools
/-! # Runs under a relation of steps, and code that avoids a set of calls -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Ogive.Adaptive (Avoids)
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

abbrev Rel (R : Q → Type) (σ : Type) := (x : Q) → σ → R x × σ → Prop
/-- Some run of the program, with each call answered by a step of the relation, takes the state s to the result y. -/
def Walk (h : Rel R σ) : Prog Q R α → σ → α × σ → Prop
  | .ret a, s, y => (a, s) = y
  | .draw p k, s, y => ∃ b ∈ p.support, Walk h (k b) s y
  | .ask x k, s, y => ∃ r, h x s r ∧ Walk h (k r.1) r.2 y
variable {h : Rel R σ}
theorem Walk.bind {p : Prog Q R α} {k : α → Prog Q R β} {s a t y} (e : Walk h p s (a, t)) (e' : Walk h (k a) t y) : Walk h (p >>= k) s y := by
  show Walk h (p.bind k) s y
  induction p generalizing s with
  | ret b => cases e; exact e'
  | draw q j ih => obtain ⟨b, m, e⟩ := e; exact ⟨b, m, ih b e⟩
  | ask x j ih => obtain ⟨r, m, e⟩ := e; exact ⟨r, m, ih _ e⟩
theorem Walk.call {x : Q} {s y} (e : h x s y) : Walk h (call x) s y := ⟨y, e, rfl⟩
theorem Walk.path {g : (z : Z) → V z} {k : (x : Q) → σ → Prog Z V (R x × σ)} {p : Prog Q R α} {s y}
    (e : Walk (fun x s r => Path g (k x s) r) p s y) : Path g (p.serve k s) y := by
  induction p generalizing s with
  | ret b => exact e
  | draw q j ih => obtain ⟨b, m, e⟩ := e; exact ⟨b, m, ih b e⟩
  | ask x j ih => obtain ⟨r, m, e⟩ := e; exact path_bind m (ih _ e)
theorem Walk.onto {h' : Rel R τ} (φ : σ → τ) (i : ∀ x s r, h x s r → h' x (φ s) (r.1, φ r.2)) {p : Prog Q R α} {s y} (e : Walk h p s y) :
    Walk h' p (φ s) (y.1, φ y.2) := by
  induction p generalizing s with
  | ret b => cases e; rfl
  | draw q j ih => obtain ⟨b, m, e⟩ := e; exact ⟨b, m, ih b e⟩
  | ask x j ih => obtain ⟨r, m, e⟩ := e; exact ⟨_, i _ _ _ m, ih _ e⟩

/-- The same for a program that may give up and does not. -/
def Gets (h : Rel R σ) (p : OptionT (Prog Q R) α) (s : σ) (a : α) (t : σ) : Prop := Walk h p.run s (some a, t)
namespace Gets
variable {s t u : σ} {a : α}
theorem pure : Gets h (pure a) s a s := rfl
theorem pure' {b : α} (e : a = b) : Gets h (Pure.pure a) s b s := e ▸ rfl
theorem bind {p : OptionT (Prog Q R) α} {k : α → OptionT (Prog Q R) β} {b} (e : Gets h p s a t) (e' : Gets h (k a) t b u) : Gets h (p >>= k) s b u :=
  Walk.bind (p := p.run) e e'
theorem map {p : OptionT (Prog Q R) α} (k : α → β) (e : Gets h p s a t) : Gets h (k <$> p) s (k a) t := by
  rw [← bind_pure_comp]; exact e.bind .pure
theorem map' {p : OptionT (Prog Q R) α} {k : α → β} {b} (e : Gets h p s a t) (e' : k a = b) : Gets h (k <$> p) s b t := e' ▸ e.map k
theorem mk {p : Prog Q R (Option α)} (e : Walk h p s (some a, t)) : Gets h (.mk p) s a t := e
theorem lift {p : Prog Q R α} (e : Walk h p s (a, t)) : Gets h (.lift p) s a t := Walk.bind e rfl
theorem need {o : Option α} (e : o = some a) : Gets h (need o) s a s := e ▸ rfl
theorem test {p : Prop} (e : p) : Gets h (test p) s () s := need (if_pos e)
theorem each {n : ℕ} {k : Fin n → OptionT (Prog Q R) α} {v : Fin n → α} (S : ℕ → σ) (e : ∀ i, Gets h (k i) (S i) (v i) (S (i + 1))) :
    Gets h (each n k) (S 0) v (S n) := by
  induction n generalizing S with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact .pure
  | succ n ih => rw [← Fin.cons_self_tail v]; exact (e 0).bind ((ih (fun k => S (k + 1)) fun i => e i.succ).bind .pure)
theorem same {n : ℕ} {k : Fin n → OptionT (Prog Q R) α} {v : Fin n → α} (e : ∀ i, Gets h (k i) s (v i) s) : Gets h (Common.each n k) s v s :=
  each (fun _ => s) e
end Gets
section
variable {f : Form} {Γ : Setting} {h : Rel (Two (Ora.Reply (f := f) (Γ := Γ)) R) σ}
theorem Gets.done {p : Lead f Γ R Forgery} {s a t} (e : Gets h p s a t) : Walk h p.done s (a, t) := Walk.bind (p := p.run) e rfl
theorem Walk.within {k : (x : Q') → τ → Lead f Γ R (R' x × τ)} {p : Prog Q' R' α} {w y}
    (e : Walk (fun x (w : τ × σ) r => Gets h (k x w.1) w.2 (r.1, r.2.1) r.2.2) p w y) : Gets h (within k p w.1) w.2 y.1 y.2.2 := by
  induction p generalizing w with
  | ret b => cases e; exact .pure
  | draw q j ih => obtain ⟨b, m, e⟩ := e; exact .bind (.lift ⟨b, m, rfl⟩) (ih b e)
  | ask x j ih => obtain ⟨r, m, e⟩ := e; exact m.bind (ih _ e)
end

/-! ## Avoided calls -/
variable {K : Set Z}
theorem av_pure (a : α) : Avoids K (pure a : Prog Z V α) := trivial
theorem av_each {n : ℕ} {k : Fin n → Prog Z V α} (e : ∀ i, Avoids K (k i)) : Avoids K (each n k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => trivial
theorem av_ite {c : Prop} [Decidable c] {p q : Prog Z V α} (e : c → Avoids K p) (e' : ¬ c → Avoids K q) : Avoids K (if c then p else q) := by
  split_ifs with i; exacts [e i, e' i]
theorem av_elim {o : Option β} {p : Prog Z V α} {k : β → Prog Z V α} (e : Avoids K p) (e' : ∀ b, o = some b → Avoids K (k b)) : Avoids K (o.elim p k) := by
  cases o; exacts [e, e' _ rfl]
theorem av_mapM {k : β → Prog Z V α} (e : ∀ b, Avoids K (k b)) (l : List β) : Avoids K (l.mapM k) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (e a).bind fun _ => ih.bind fun _ => trivial
theorem av_bind {p : OptionT (Prog Z V) α} {k : α → OptionT (Prog Z V) β} (e : Avoids K p.run) (e' : ∀ a, Avoids K (k a).run) : Avoids K (p >>= k).run :=
  Avoids.bind (p := p.run) e fun a => by cases a; exacts [trivial, e' _]
theorem av_need {o : Option α} {k : α → OptionT (Prog Z V) β} (e : ∀ a, o = some a → Avoids K (k a).run) : Avoids K (need o >>= k).run := by
  cases o; exacts [trivial, e _ rfl]
theorem av_test {c : Prop} {k : Unit → OptionT (Prog Z V) β} (e : ∀ u, Avoids K (k u).run) : Avoids K (test c >>= k).run := av_need fun u _ => e u
theorem av_lift {p : Prog Z V α} (e : Avoids K p) : Avoids K (OptionT.lift p : OptionT (Prog Z V) α).run := e.bind fun _ => trivial
theorem av_oEach {n : ℕ} {k : Fin n → OptionT (Prog Z V) α} (e : ∀ i, Avoids K (k i).run) : Avoids K (each n k).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact av_bind (e 0) fun _ => av_bind (ih fun i => e i.succ) fun _ => trivial
theorem av_orElse {s : σ} {p : OptionT (Prog Z V) (α × σ)} (e : Avoids K p.run) : Avoids K (orElse s p) := e.map _
end Ogive.Witness.Runs
