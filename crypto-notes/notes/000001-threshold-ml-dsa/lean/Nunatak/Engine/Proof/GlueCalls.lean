import Nunatak.Engine.Statement.Sim
import Common.Tools.Calls
import Common.Tools.Prog
/-! # The engine's calls to its hook

The engine makes no call of a marked kind on any path, except through the hook's step of signing, when each operation of the
hook makes none. This bounds the signing requests of the simulator, whose hook asks the ideal preprocessing for batches,
nonces and attempts, which are no signing requests. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Nunatak.Engine
open Classical Common Function Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

section Zero
variable {Q' : Type} {R' : Q' → Type} {o : Q' → Bool}
theorem calls_bind0 {α β : Type} {p : Prog Q' R' α} {f : α → Prog Q' R' β} {n : ℕ} (hp : p.Calls o 0)
    (hf : ∀ a, (f a).Calls o n) : (p >>= f).Calls o n := Prog.Calls.bind_le hp hf (by omega)
theorem calls_mapM0 {α β : Type} (f : α → Prog Q' R' β) (hf : ∀ a, (f a).Calls o 0) :
    ∀ l : List α, (l.mapM f).Calls o 0 := by
  intro l
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons x l ih =>
    simp only [List.mapM_cons]
    exact calls_bind0 (hf x) fun _ => calls_bind0 ih fun _ => Prog.Calls.pure _ _
theorem calls_foldlM0 {α β : Type} (f : β → α → Prog Q' R' β) (hf : ∀ b a, (f b a).Calls o 0) :
    ∀ (l : List α) (b : β), (l.foldlM f b).Calls o 0 := by
  intro l
  induction l with
  | nil => intro b; exact Prog.Calls.pure _ _
  | cons x l ih => intro b; simp only [List.foldlM_cons]; exact calls_bind0 (hf b x) fun _ => ih _
end Zero

/-- The hook makes no marked call, but in its step of signing, where a signing request makes one at most. -/
structure Quiet (h : Hook F M W Q R σ) (o : Q → Bool) : Prop where
  ora : ∀ y s, (h.ora y s).Calls o 0
  src : ∀ p rq sd s, (h.src p rq sd s).Calls o 0
  sign : ∀ x s, (h.sign x s).Calls o x.isRequest.toNat
  settle : ∀ sP rq sd z s, (h.settle sP rq sd z s).Calls o 0

section
variable {h : Hook F M W Q R σ} {o : Q → Bool}
theorem Quiet.run (S : Quiet h o) {α : Type} (p : Ask F M α) (s : σ) : (h.run p s).Calls o 0 := by
  have := Prog.Calls.serve (o := fun _ => false) (o' := o) (k := 0) (h := fun y s => h.ora (Sum.inr y) s)
    (fun x s => by simpa using S.ora (Sum.inr x) s) (Prog.Calls.none p 0) s
  unfold Hook.run
  simpa using this
theorem Quiet.fetch (S : Quiet h o) (p : Party) (rq : Request) (sd : Sid) (s : σ) : (h.fetch p rq sd s).Calls o 0 := by
  unfold Hook.fetch
  exact calls_bind0 (S.src _ _ _ _) fun _ => calls_bind0
    (calls_foldlM0 _ (fun _ _ => calls_bind0 (S.src _ _ _ _) fun _ => Prog.Calls.pure _ _) _ _) fun _ => Prog.Calls.pure _ _
theorem Quiet.seeds (S : Quiet h o) (rq : Request) (sd : Sid) (s : σ) : (h.seeds rq sd s).Calls o 0 := by
  unfold Hook.seeds
  exact calls_bind0 (S.fetch _ _ _ _) fun _ => calls_bind0 (S.fetch _ _ _ _) fun _ => calls_bind0 (S.fetch _ _ _ _)
    fun _ => Prog.Calls.pure _ _
theorem Quiet.seedsZ (S : Quiet h o) (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    (h.seedsZ c rq sd z s).Calls o 0 := by
  unfold Hook.seedsZ
  exact calls_bind0 (S.seeds _ _ _) fun _ => Prog.Calls.pure _ _

theorem Quiet.takeBody (S : Quiet h o) (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ)
    (r : Run F M) (b : Body F) (s : σ) : (z.takeBody h A c piece i r b s).Calls o 0 := by
  unfold RState.takeBody
  repeat' (first
    | exact Prog.Calls.pure _ _
    | refine calls_bind0 (S.seedsZ _ _ _ _ _) fun _ => ?_
    | refine calls_bind0 (S.run _ _) fun _ => ?_
    | refine calls_bind0 (S.settle _ _ _ _ _) fun _ => ?_
    | refine Prog.Calls.ite ?_ ?_
    | split)

/-- The signing requests among the asks of the real game. -/
def signReq : (W.Q ⊕ Call F M) ⊕ RAsk F M → Bool
  | .inr (.sign y) => y.isRequest
  | _ => false

set_option maxHeartbeats 4000000 in
/-- **The engine is quiet.** Each ask makes at most one marked call, and one only if it is a signing request. -/
theorem Quiet.step (S : Quiet h o) (A : Mat) (c : Corruption) (piece : Party → ModPair)
    (q : (W.Q ⊕ Call F M) ⊕ RAsk F M) (zs : RState F M × σ) :
    (engine h A c piece q zs).Calls o (1 * (signReq q).toNat) := by
  obtain ⟨z, s⟩ := zs
  rcases q with y | q
  · exact calls_bind0 (S.ora _ _) fun _ => Prog.Calls.pure _ _
  cases q
  case sign x =>
    cases x <;> simp only [engine, signReq, one_mul]
    all_goals first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.map (S.sign _ _)
  case part i x mac => cases x <;> simp only [engine, signReq, Bool.toNat_false, mul_zero] <;>
    repeat' (first
      | exact Prog.Calls.pure _ _
      | refine calls_bind0 (Prog.Calls.sample _ _) fun _ => ?_
      | refine calls_bind0 (S.ora _ _) fun _ => ?_
      | refine calls_bind0 (S.seedsZ _ _ _ _ _) fun _ => ?_
      | refine calls_bind0 (S.run _ _) fun _ => ?_
      | refine Prog.Calls.ite ?_ ?_
      | split)
  all_goals
    simp only [engine, signReq, Bool.toNat_false, mul_zero]
    repeat' (first
      | exact Prog.Calls.pure _ _
      | exact S.takeBody _ _ _ _ _ _ _ _
      | refine calls_bind0 (Prog.Calls.sample _ _) fun _ => ?_
      | refine calls_bind0 (S.ora _ _) fun _ => ?_
      | refine calls_bind0 (S.seedsZ _ _ _ _ _) fun _ => ?_
      | refine calls_bind0 (S.run _ _) fun _ => ?_
      | refine Prog.Calls.ite ?_ ?_
      | split)
end
end Nunatak.Engine
