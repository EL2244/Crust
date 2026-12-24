import Sylvanite.Witness.Uc
import Sylvanite.Proof.Math.Uc.RefuseBase
/-!
The charge of `settle` binds without verifiability: a client that returns the key's value for a request
that the server never saw is far from the functionality, whatever the simulator.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Witness
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {free : Q → Prop}

/-- A session under the honest key gets a response that the program `resp` computes from the public key and the request,
without the server; does Check accept its output? -/
def unanswered (t x : Bytes) (resp : (pk req : Bytes) → M.Prog Bytes) : Env M free Leak Bool := do
  let some k := (← ask (.key none)).2 | pure false
  let _ ← ask (.cli (.load (.full k.1 (some k.2))))
  let r ← ask (.cli (.start 0 t [x]))
  let a ← alone (resp k.1 (r.2.getD []))
  let some [y] := (← ask (.cli (.finish 0 a))).2 | pure false
  (·.2) <$> ask (.check 0 t x y)

/-- The environment's output with its notes. -/
def noted {α} (v : Bool) (lim : ℕ∞) (Z : Env M free Leak α) : Env M free Leak (α × Notes) :=
  wrap (fun q b => (fun r => (r, note S v lim b q r)) <$> call (RG := Call.Ans R Leak) q) Z {}

theorem fst_noted {α} (v lim) (Z : Env M free Leak α) : Prod.fst <$> noted S v lim Z = Z := by
  rw [noted, wrap_eq]
  generalize ({} : Notes) = b
  induction Z generalizing b with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a b)
  | query q k ih => cases q <;> exact congrArg (Comp.query _) (funext fun a => ih a _)

theorem unanswered_checks (t x resp) :
    Calls (unanswered (M := M) (free := free) (Leak := Leak) t x resp) Call.wCheck 1 := by
  have k : ∀ (q : Call free) {β} {f : _ → Env M free Leak β}, q.wCheck = 0 →
      (∀ r, Calls (f r) Call.wCheck 1) → Calls (ask q >>= f) Call.wCheck 1 := fun q _ _ e h =>
    ((Calls.call Call.wCheck q).bind h).mono (by omega)
  refine k _ rfl fun r => ?_
  split
  swap; · exact .pure ..
  refine k _ rfl fun _ => k _ rfl fun _ => ((Calls.alone _ _).bind fun _ => k _ rfl fun r => ?_).mono (Nat.zero_add 1).le
  split
  exacts [(Calls.call Call.wCheck _).map _, .pure ..]

theorem unanswered_excess (lim t x resp) : Leaves (fun o => o.1 = true → o.2.excess = true)
    (noted S false lim (unanswered (M := M) (free := free) t x resp)) := by
  simp only [noted, unanswered, ask, wrap_bind, wrap_call, bind_map_left]
  refine .bind _ fun ⟨_, k⟩ => ?_
  rcases k with _ | k
  · exact .pure nofun
  simp only [wrap_bind, wrap_call, wrap_alone, bind_map_left]
  refine .bind _ fun ⟨_, h⟩ => .bind _ fun ⟨_, q⟩ => .bind _ fun resp => .bind _ fun ⟨_, o⟩ => ?_
  split
  swap; · exact .pure nofun
  rename_i y e
  cases e
  simp only [wrap_map, wrap_call, Functor.map_map]
  refine .map _ fun ⟨_, b⟩ e => ?_
  cases e
  rcases h with _ | h
  · cases q <;> simp [note, Notes.audit]
  rcases q with _ | q
  · simp [note, Notes.audit]
  by_cases a : lim = 0
  · simp [note, Notes.audit, a]
  by_cases c : k.2 = h <;> simp [note, noteFinish, Notes.audit, Fn.served, Fn.owner, List.idxOf?, a, c]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O] [Nonempty O]
  {bytes : O → Bytes}

theorem unanswered_fails (hb : Function.Injective bytes) (X : Simulator M (World.rom Q R bytes) Leak)
    (lim t x resp) : real S lim (unanswered (M := M) (free := free) t x resp) true ≤ ucAdv S X false lim
      (Notes.excess <$> notes S false lim (unanswered (free := free) t x resp)) + 1 / Fintype.card O := by
  refine le_trans ?_ ((pr_real_le (S := S) (X := X) (v := false) (lim := lim)
    (notes S false lim (unanswered (free := free) t x resp))
    Notes.excess).trans ?_)
  · have a : ∀ {β} (f : Bool × Notes → β), real S lim (f <$> noted S false lim
        (unanswered (M := M) (free := free) t x resp)) = (real S lim (noted S false lim
        (unanswered (M := M) (free := free) t x resp))).map f := fun f => by
      simp only [real, serve_map, ← run_map', Functor.map_map]
    rw [← fst_noted S false lim (unanswered t x resp), a, ← pr_true_eq, fst_noted,
      show notes S false lim (unanswered t x resp) = Prod.snd <$> noted S false lim _ from rfl, a,
      Privacy.Pr_map, Privacy.Pr_map]
    refine Privacy.Pr_mono _ fun o ho => ?_
    simp only [real, run_def, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨s, -, o', ho, rfl⟩ := ho
    exact (((unanswered_excess S lim t x resp).of_sim _ _).map'
      (p := fun o => o.1 = true → o.2.excess = true) fun _ h => h).run _ s o' ho
  · rw [add_comm]; gcongr
    exact_mod_cast ideal_excess _ false lim X hb (unanswered_checks t x resp)

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- For `toy` the left-hand side is one. -/
theorem toy_unanswered (t x resp) :
    real (toy Q R) ⊤ (unanswered (M := M) (free := free) t x fun _ _ => pure resp) true = 1 := by
  have e : M.run (.pure true) true = 1 := by simp
  exact (congrFun (congrArg DFunLike.coe ((run_coin_bind (M := M) (PMF.pure []) fun _ => .pure true).trans
    (PMF.pure_bind ..))) true).trans e

end Sylvanite.Final.Uc.Witness
