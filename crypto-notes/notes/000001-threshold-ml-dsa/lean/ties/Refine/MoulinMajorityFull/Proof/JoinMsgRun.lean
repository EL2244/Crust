import Refine.MoulinMajorityFull.Proof.JoinEval
import Refine.MoulinMajorityFull.Proof.LocalFlow
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Msg
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

theorem runC_bind (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (p : Prog Q R α) (g : α → Prog Q R β)
    (s : σ) (f : Feed) : runC ch ans (p >>= g) s f = (let y := runC ch ans p s f; runC ch ans (g y.1) y.2.1 y.2.2) := by
  induction p generalizing s f with
  | ret a => rfl
  | ask q k ih => exact ih _ _ _
  | draw p k ih => exact ih _ _ _

variable (k : Kit G) (X : Tables) (ch : Pick)
def runW (p : W G α) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (Option α × Wires G) × (GameState G × Safe G × KemState G) × Feed :=
  runC ch (vaultAt k X ch) (p.run.run w) b f

theorem runW_pure (a : α) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (pure a) w b f = ((some a, w), b, f) := rfl
theorem runW_bind (p : W G α) (g : α → W G β) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (p >>= g) w b f = match runW k X ch p w b f with
      | ((some a, w'), b', f') => runW k X ch (g a) w' b' f'
      | ((none, w'), b', f') => ((none, w'), b', f') := by
  unfold runW
  rw [show (p >>= g).run.run w = (p.run.run w >>= fun y => match y.1 with
      | some a => (g a).run.run y.2 | none => pure (none, y.2)) from by
    simp only [OptionT.run_bind, Option.elimM, StateT.run_bind]; congr 1; funext y; rcases y with ⟨_ | a, w'⟩ <;> rfl, runC_bind]
  rcases runC ch (vaultAt k X ch) (p.run.run w) b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rfl

theorem exec_bindP (p : Prg α) (g : α → Prg β) (l : Line) :
    exec X (p >>= g).run l = match exec X p.run l with
      | (.ok (.ok a), l') => exec X (g a).run l' | (.ok (.error e), l') => (.ok (.error e), l')
      | (.stop, l') => (.stop, l') | (.spent, l') => (.spent, l') := by
  rw [ExceptT.run_bind, exec_bind]
  rcases exec X p.run l with ⟨(_ | _) | _ | _, l'⟩ <;> rfl

def Alike (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Line) (p : W G α) (q : Prg α) : Prop :=
  ∃ a, runW k X ch p w b f = ((some a, w), b, f) ∧ exec X q.run l = (.ok (.ok a), l)

variable {k X ch} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed} {l : Line}
theorem Alike.pure (a : α) : Alike k X ch w b f l (Pure.pure a) (Pure.pure a) := ⟨a, rfl, rfl⟩
theorem Alike.bind {p : W G α} {q : Prg α} {g : α → W G β} {h : α → Prg β} (hp : Alike k X ch w b f l p q)
    (hg : ∀ a, Alike k X ch w b f l (g a) (h a)) : Alike k X ch w b f l (p >>= g) (q >>= h) := by
  obtain ⟨a, h1, h2⟩ := hp
  obtain ⟨c, h3, h4⟩ := hg a
  refine ⟨c, ?_, ?_⟩
  · rw [runW_bind, h1]; exact h3
  · rw [exec_bindP, h2]; exact h4
theorem Alike.map {p : W G α} {q : Prg α} (hp : Alike k X ch w b f l p q) (g : α → β) :
    Alike k X ch w b f l (g <$> p) (g <$> q) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact hp.bind fun a => Alike.pure (g a)
theorem Alike.mapM {γ : Type} (xs : List γ) {g : γ → W G α} {h : γ → Prg α}
    (hg : ∀ x ∈ xs, Alike k X ch w b f l (g x) (h x)) : Alike k X ch w b f l (xs.mapM g) (xs.mapM h) := by
  induction xs with
  | nil => exact Alike.pure []
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (hg x (by simp)).bind fun a => (ih fun y hy => hg y (by simp [hy])).bind fun zs => Alike.pure (a :: zs)
end Msg
end Refine.MoulinMajorityFull
