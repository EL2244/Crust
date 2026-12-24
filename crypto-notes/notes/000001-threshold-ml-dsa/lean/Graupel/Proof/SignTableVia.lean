import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Graupel.Proof.Games.Base.Mean
import Graupel.Statement.Reductions.IdealSigner
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Table
open Classical Function Graupel.Proof.Games Common
variable {Q Q' Q'' Z α β γ ρ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  (r : (x : Q) → Prog Q' R' (R x))

theorem via_via (r' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem via_call (x : Q) : (call x : Prog Q R _).via r = r x := bind_pure (r x)
theorem via_self (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem via_sample (p : PMF α) : (sample p : Prog Q R α).via r = sample p := rfl
theorem via_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α), (each n f).via r = each n fun i => (f i).via r
  | 0, _ => rfl
  | n + 1, f => by simp only [each, Hop.via_bind, Hop.via_pure, via_each n]
theorem via_digest (hash : Bytes → Prog Q R Out) (k : PK) (m : Bytes) :
    (digest hash k m).via r = digest (fun y => (hash y).via r) k m := by simp only [digest, Hop.via_bind, Hop.via_pure]
theorem via_verify (hash : Bytes → Prog Q R Out) (k : PK) (m : Bytes) (s : Sig) :
    (verify hash k m s).via r = verify (fun y => (hash y).via r) k m s := by
  simp only [verify, recompute, Hop.via_bind, Hop.via_pure, via_digest]
def routed (c : Code R V β γ ρ σ) : Code R' V β γ ρ σ where
  ora s z := (c.ora s z).via r
  hash s y := (c.hash s y).via r
  more x n s := (c.more x n s).via r
  split x b := (c.split x b).via r
  opens x mu b s := (c.opens x mu b s).via r
  closes x h := (c.closes x h).via r
variable (C : Caps) (E : Engine)
theorem via_code (c : Code R V β γ ρ σ) (pk : PK) (x : Call Z γ) (s : Tries β × σ) :
    (c.serve C pk x s).via r = (routed r c).serve C pk x s := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | x
  · exact Hop.via_map ..
  · exact Hop.via_map ..
  · simp only [Code.serve]
    split
    · split_ifs
      · split
        · exact Hop.via_map ..
        · simp only [Hop.via_bind, Hop.via_pure, via_digest]; rfl
      · rfl
    · rfl
  · simp only [Code.serve]
    split
    · exact Hop.via_map ..
    · rfl
theorem via_forges (c : Code R V β γ ρ σ) (pk : PK) (o : Output) (s : Tries β × σ) :
    (c.forges pk o s).via r = (routed r c).forges pk o s := by
  rcases o with _ | f
  · rfl
  · simp only [Code.forges, Option.elim, Hop.via_bind, Hop.via_pure, via_digest, via_verify]; rfl
theorem routed_real (up : (z : Inner) → Prog Q R z.Ans) (ora : σ → (z : Z) → Prog Q R (V z))
    (more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))) (k : Holder) : routed r (real C E up ora more k) =
    real C E (fun z => (up z).via r) (fun s z => (ora s z).via r) (fun x n s => (more x n s).via r) k := by
  simp only [routed, real]
  congr 1
  · funext x mu b s
    simp only [Hop.via_bind, Hop.via_map, via_sample, via_each, arm, balls]
    refine congrArg _ (funext fun y => congrArg _ (funext fun o => congrArg _ (funext fun a => congrArg _ ?_)))
    rcases a with _ | a
    · rfl
    · exact Hop.via_map ..
  · funext x h
    simp only [locked, covered, Hop.via_bind, Hop.via_map, via_sample, via_each]
theorem via_batch (label : (z : Label) → Prog Q R z.Ans) (K : GeneratorSeed) (x : Batch) (n : ℕ) (s : σ) :
    (batch C E label K x n s).via r = batch C E (fun z => (label z).via r) K x n s := by
  unfold batch
  split_ifs
  · simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample, via_each]
  · rfl
theorem run_via {Y : Type} {S : Y → Type} {h : (x : Y) → σ → Prog Q R (S x × σ)} {l : α → σ → Prog Q R β}
    {h' : (x : Y) → τ → Prog Q' R' (S x × τ)} {l' : α → τ → Prog Q' R' β} (f : σ → τ)
    (step : ∀ x s, h' x (f s) = (fun y => (y.1, f y.2)) <$> (h x s).via r) (last : ∀ a s, l' a (f s) = (l a s).via r)
    (p : Prog Y S α) (s : σ) :
    (p.serve h' (f s) >>= fun y => l' y.1 y.2) = (p.serve h s >>= fun y => l y.1 y.2).via r := by
  induction p generalizing s with
  | ret a => exact last a s
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h' x (f s) >>= fun y => (k y.1).serve h' y.2) >>= _ = ((h x s >>= fun y => (k y.1).serve h y.2) >>= _).via r
    rw [step, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, bind_map_left, Hop.via_bind]
    exact congrArg _ (funext fun y => ih y.1 y.2)
def fromTable (T : Tab V) (z : Z) : Prog Z V (V z) := (T z).elim (call z) pure
theorem lazy_fromTable (ν : (z : Z) → PMF (V z)) (T : Tab V) (p : Prog Z V α) (T' : Tab V) :
    lazy ν (p.via (fromTable T)) T' = lazy ν p fun z => (T z).or (T' z) := by
  induction p generalizing T' with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b T')
  | ask z k ih =>
    cases h : T z with
    | some v =>
      rw [lazy_ask_some (v := v) k (by simp [h]), ← ih, Prog.via, fromTable, h]; rfl
    | none =>
      have e : (Prog.ask z k).via (fromTable T) = .ask z fun v => (k v).via (fromTable T) := by
        rw [Prog.via, fromTable, h]; rfl
      rw [e]
      cases h' : T' z with
      | some v => rw [lazy_ask_some _ h', lazy_ask_some (v := v) k (by simp [h, h']), ih]
      | none =>
        rw [lazy_ask_none _ h', lazy_ask_none k (by simp [h, h'])]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun z' => ?_)))
        by_cases e : z' = z
        · subst e; simp [h]
        · simp [update_of_ne e]
end Graupel.Proof.Sign.Table
