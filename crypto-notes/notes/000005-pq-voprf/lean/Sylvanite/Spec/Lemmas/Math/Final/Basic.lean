import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
/-!
Equations for `hon`, `alone`, `serve`, `wrap` and `run`; `drive`, which answers a game's oracles by programs; rules
for `Hashes` and `Calls`.
-/
open ENNReal
namespace Sylvanite.Final.Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' σ α β : Type} {RG : G → Type} {RG' : G' → Type}
/-! ### `hon` and `alone` -/

@[simp] theorem hon_pure (a : α) : (hon (.pure a) : M.Prog α) = .pure a := rfl
@[simp] theorem hon_coin (p : PMF α) : (hon (coin p) : M.Prog α) = coin p := rfl
@[simp] theorem alone_pure (a : α) : (alone (.pure a) : M.Adv G RG α) = .pure a := rfl
@[simp] theorem alone_coin (p : PMF α) : (alone (coin p) : M.Adv G RG α) = coin p := rfl
theorem alone_ask (q : M.E ⊕ Q) : (alone (ask q) : M.Adv G RG _) =
    ask (Q := (M.E ⊕ Q) ⊕ G) (R := SumR (SumR M.RE R) RG) (.inl q) := rfl

/-! ### `drive`: game oracles answered by whole-game programs -/

/-- The handler of `drive`. -/
def driveH (g : ∀ q, σ → M.Prog (RG q × σ)) :
    ∀ q : (M.E ⊕ Q) ⊕ G, σ → M.Prog (SumR (SumR M.RE R) RG q × σ)
  | .inl q, s => (·, s) <$> ask q
  | .inr q, s => g q s

def drive (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG α) (s : σ) : M.Prog (α × σ) :=
  A.sim (driveH g) s

theorem serve_eq_drive (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    serve h A s = drive (fun q s => hon (h q s)) A s := by
  unfold serve drive; congr 1

section drive
variable (g : ∀ q, σ → M.Prog (RG q × σ))
@[simp] theorem drive_pure (a : α) (s : σ) : drive g (.pure a) s = .pure (a, s) := rfl
@[simp] theorem drive_coin (p : PMF α) (s : σ) : drive g (coin p) s = (·, s) <$> coin p := rfl
@[simp] theorem drive_alone (c : M.Prog α) (s : σ) : drive g (alone c) s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
end drive

section serve
variable (h : ∀ q, σ → Comp Q R (RG q × σ))
@[simp] theorem serve_pure (a : α) (s : σ) : serve (M := M) h (.pure a) s = .pure (a, s) := rfl
@[simp] theorem serve_bind (c : M.Adv G RG α) (f : α → M.Adv G RG β) (s : σ) :
    serve h (c >>= f) s = serve h c s >>= fun o => serve h (f o.1) o.2 := sim_bind ..
@[simp] theorem serve_map (f : α → β) (c : M.Adv G RG α) (s : σ) :
    serve h (f <$> c) s = (fun o => (f o.1, o.2)) <$> serve h c s := sim_map ..
@[simp] theorem serve_coin (p : PMF α) (s : σ) :
    serve (M := M) h (coin p) s = (·, s) <$> coin p := rfl
@[simp] theorem serve_call (q : G) (s : σ) : serve (M := M) h (call q) s = hon (h q s) := sim_ask ..
@[simp] theorem serve_alone (c : M.Prog α) (s : σ) : serve h (alone c) s = (·, s) <$> c := by
  rw [serve_eq_drive, drive_alone]
end serve

section wrap
variable (k : ∀ q, σ → M.Adv G' RG' (RG q × σ))
@[simp] theorem wrap_pure (a : α) (s : σ) : wrap k (.pure a) s = .pure (a, s) := rfl
@[simp] theorem wrap_coin (p : PMF α) (s : σ) : wrap k (coin p) s = (·, s) <$> coin p := rfl
end wrap

/-! ### Runs -/

theorem run_def (c : M.Prog α) : M.run c = M.init.bind fun s => (c.run M.step s).map Prod.fst := rfl
@[simp] theorem run_map' (f : α → β) (c : M.Prog α) : M.run (f <$> c) = (M.run c).map f := by
  simp [run_def, PMF.map_bind, PMF.map_comp, Function.comp_def]
/-- The weight of `Calls`. -/
abbrev wCall (M : Model Q R) (w : G → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ := Sum.elim (fun _ => 0) w

section cost
variable {A : M.Adv G RG α} {n : ℕ} {w : G → ℕ}
theorem Hashes.map (h : Hashes A n) (f : α → β) : Hashes (f <$> A) n := Cost.map h f
theorem Calls.map (h : Calls A w n) (f : α → β) : Calls (f <$> A) w n := Cost.map h f
theorem Hashes.call (q : G) : Hashes (call q : M.Adv G RG _) 0 := Cost.ask ..
theorem Calls.call (w) (q : G) : Calls (call q : M.Adv G RG _) w (w q) := Cost.ask ..
theorem Calls.alone (c : M.Prog α) (w) : Calls (alone c : M.Adv G RG α) w 0 :=
  Cost.subst (w := fun _ => 0) (w' := wCall M w)
    (fun q => Cost.ask (R := SumR (SumR M.RE R) RG) (.inl q)) (Cost.zero c)
theorem Hashes.alone {c : M.Prog α} (h : c.Cost (Sum.elim M.cost fun _ => 1) n) :
    Hashes (alone c : M.Adv G RG α) n := Cost.subst (fun _ => Cost.ask ..) h
end cost

end Sylvanite.Final.Model

namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type}
@[simp] theorem every_nil : every ([] : List (Comp Q R Bool)) = .pure true := rfl
end Sylvanite.Final
