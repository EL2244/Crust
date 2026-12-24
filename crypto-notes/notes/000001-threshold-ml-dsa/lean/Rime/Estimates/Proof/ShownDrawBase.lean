import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.Move
import Common.Tools.Prog
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Shown.Late
open Classical Function Shared.GamesRime Common
variable {I Q α β σ Z Z' D : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {U : D → Type}

def Quiet (τ : (z : Z) → V z) (c : Z → Bool) : Prog Z V α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Quiet τ c (k b) | .ask z k => c z = false ∧ Quiet τ c (k (τ z))
variable {τ τ' : (z : Z) → V z} {c : Z → Bool}
theorem fixed_quiet (e : ∀ z, c z = false → τ z = τ' z) {p : Prog Z V α} (h : Quiet τ c p) : fixed τ p = fixed τ' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask z k ih => exact (ih _ h.2).trans (congrArg (fun v => fixed τ' (k v)) (e z h.1))
theorem quiet_pure (a : α) : Quiet τ c (pure a : Prog Z V α) := trivial
theorem quiet_sample (p : PMF α) : Quiet τ c (sample p : Prog Z V α) := fun _ => trivial
theorem quiet_call {z : Z} (h : c z = false) : Quiet τ c (call z : Prog Z V (V z)) := ⟨h, trivial⟩
theorem quiet_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Quiet τ c p) (h' : ∀ a, Quiet τ c (f a)) : Quiet τ c (p >>= f) := by
  show Quiet τ c (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, ih _ h.2⟩
theorem quiet_map {p : Prog Z V α} {f : α → β} (h : Quiet τ c p) : Quiet τ c (f <$> p) := quiet_bind h fun _ => trivial
theorem quiet_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Quiet τ c (f i)) : Quiet τ c (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact quiet_bind (h 0) fun _ => quiet_bind (ih fun i => h i.succ) fun _ => trivial
theorem quiet_ite {p p' : Prog Z V α} {b : Prop} {d : Decidable b} (h : Quiet τ c p) (h' : Quiet τ c p') :
    Quiet τ c (@ite _ b d p p') := by split_ifs <;> assumption
theorem quiet_elim {o : Option β} {p : Prog Z V α} {f : β → Prog Z V α} (h : Quiet τ c p) (h' : ∀ b, Quiet τ c (f b)) :
    Quiet τ c (o.elim p f) := by
  cases o
  exacts [h, h' _]

theorem fixed_via {g : (z : Z) → V z} {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih =>
    refine (fixed_bind g (r z) _).trans ?_
    rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _
theorem via_via (r : (x : Q) → Prog Z' V' (R x)) (r' : (z : Z') → Prog Z V (V' z)) (p : Prog Q R α) :
    (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem fixed_mapM {ι : Type} {f : ι → Prog Z V α} (h : ∀ i, fixed τ (f i) = fixed τ' (f i)) (l : List ι) :
    fixed τ (l.mapM f) = fixed τ' (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, fixed_bind, h, ih, fixed_pure]
def lift (p : Prog Z V α) : Prog (Z ⊕ D) (Two V U) α := p.via fun z => call (Sum.inl z)
theorem fixed_lift (g : (z : Z ⊕ D) → Two V U z) (p : Prog Z V α) : fixed g (lift p) = fixed (fun z => g (.inl z)) p :=
  fixed_via (r := fun z => call (R := Two V U) (Sum.inl z)) (fun _ _ => trivial) p
variable (ν : (z : Z) → PMF (V z)) (μ : (d : D) → PMF (U d))
theorem serve_lift (p : Prog Z V α) (T : Tab U) : (lift p).serve (keeps μ) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem serve_bind {σ : Type} (H : (z : Z') → σ → Prog Z V (V' z × σ)) (p : Prog Z' V' α) (f : α → Prog Z' V' β) (s : σ) :
    (p >>= f).serve H s = p.serve H s >>= fun r => (f r.1).serve H r.2 := Law.serve_bind ..
theorem on_aside (f : Prog (Z ⊕ D) (Two V U) (I × σ)) (h : (x : Q) → σ → Prog (Z ⊕ D) (Two V U) (R x × σ))
    (l : α → σ → Prog (Z ⊕ D) (Two V U) Bool) (A : I → Prog Q R α) : (Game.on (laws ν μ) f h l).chance A =
    (Game.on ν ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (keeps μ) fun _ => none) (Law.nest h (keeps μ))
      fun a s => Prod.fst <$> (l a s.1).serve (keeps μ) s.2).chance A := by
  have e (p : Prog (Z ⊕ D) (Two V U) Bool) : lazy ν (aside μ p) (fun _ => none) = lazy (laws ν μ) p fun _ => none := by
    refine (moved _ _ _ _ _ ν μ p _ _).trans ?_
    congr 1 <;> funext c <;> cases c <;> rfl
  rw [chance_on, chance_on, ← e]
  congr 3
  simp only [aside, play, serve_bind, Law.serve_serve, bind_map_left]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun _ => Law.bind_assoc ..))
end Rime.Estimates.Shown.Late
