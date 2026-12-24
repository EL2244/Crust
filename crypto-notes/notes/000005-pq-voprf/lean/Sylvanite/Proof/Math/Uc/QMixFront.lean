import Sylvanite.Spec.Math.Uc.QMixFront
import Sylvanite.Proof.Math.Uc.QMixEarlySuites
import Sylvanite.Proof.Math.Uc.QMixTwo
import Sylvanite.Proof.Math.Uc.QMixLazy
import Sylvanite.Proof.Math.Uc.QMixLocal
import Sylvanite.Proof.Math.Uc.QMixAvoid
/-!
The step to the real world with the sessions under other keys moved into the environment: `Std.front_le` bounds the
real world by that world plus `errFront`. The lemmas before it show that the shell does not depend on the lowering and
that the lazy scheme is seen alike to the standard one.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Nizk Bridge Consts
open Sylvanite.Comp hiding pure
section Shell
variable {Q Q' Leak α : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} (S : Scheme Q' R' Leak) (ι ι' : ∀ q, Comp Q R (R' q))

theorem map_ite_eq {X β γ : Type} {RX : X → Type} {p : Prop} [Decidable p] {f : β → γ} {a b : Comp X RX β}
    {a' b'} (h : f <$> a = a') (h' : f <$> b = b') :
    f <$> (if p then a else b) = if p then a' else b' := by split_ifs <;> assumption

def rebook (s : ShBooks (S.lower ι)) : ShBooks (S.lower ι') :=
  ⟨s.live, s.labels, s.held, s.sessions, s.loads, s.starts, s.valid, s.rejected, s.patch, s.table,
    s.early, s.asked⟩

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem rebook_step (made lim) (x) (s : ShBooks (S.lower ι)) :
    Prod.map _root_.id (rebook S ι ι') <$> shStep (M := M) made lim x s =
      shStep (S := S.lower ι') (M := M) made lim x (rebook S ι ι' s) := by
  rcases x with (o | q) | (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩))
  · rfl
  · rfl
  · exact h.elim
  · rfl
  iterate 5 exact map_ite_eq rfl rfl
  · refine (map_bind ..).trans (congrArg _ (funext fun o => ?_))
    rcases o with ⟨l, _ | ck⟩
    · rfl
    · exact map_ite_eq rfl (map_ite_eq rfl rfl)
  · exact map_ite_eq rfl (map_ite_eq rfl rfl)
  · simp only [shStep, shAnswer, rebook]
    rcases s.held[k]?.join with _ | _ | _ <;> rfl
  · simp only [shStep, shAnswer, rebook]
    rcases h : s.sessions[j]?.join with _ | e <;> erw [h]
    · rfl
    · cases e <;> exact map_ite_eq rfl rfl

theorem shell_lower (u lim) (Z : Env (qrom R M) (None Q) Leak α) :
    shell (S.lower ι) u lim Z = shell (S.lower ι') u lim Z := by
  have k : ∀ u, shKeys (S := S.lower ι) (M := M) u = shKeys (S := S.lower ι') u := fun u => by
    induction u with
    | zero => rfl
    | succ u ih => exact congrArg (· >>= _) ih
  have m : ∀ made (Z : Comp ((Op R M ⊕ Q) ⊕ Call (None Q)) (SumR (SumR OpR R) (Call.Ans R Leak)) α) s,
      Prod.map _root_.id (·.early) <$> Comp.sim (shStep (S := S.lower ι) (M := M) made lim) Z s =
      Prod.map _root_.id (·.early) <$> Comp.sim (shStep (S := S.lower ι') (M := M) made lim) Z (rebook S ι ι' s) := by
    intro made Z
    induction Z with
    | pure a => intro s; rfl
    | sample p f ih => intro s; exact congrArg (Comp.sample p) (funext fun b => ih b s)
    | query x f ih =>
      intro s
      rw [sim_query, sim_query, ← rebook_step, map_bind, map_bind]
      erw [bind_map_left]
      exact congrArg _ (funext fun o => ih _ _)
  unfold shell
  rw [k]
  exact congrArg _ (funext fun made => m made Z {})

theorem seen_lower {st : Start (S.lower ι)} {st' : Start (S.lower ι')}
    (h : ∀ g t O, (work (S.lower ι) st g t).eval O = (work (S.lower ι') st' g t).eval O) (u lim)
    (Z : Env (qrom R M) (None Q) Leak α) :
    (real (S.lower ι) ⊤ ((Inside.mk' _ st).env u lim Z)).map (Prod.map _root_.id (·.early)) =
      (real (S.lower ι') ⊤ ((Inside.mk' _ st').env u lim Z)).map (Prod.map _root_.id (·.early)) := by
  rw [env_eq_shell, env_eq_shell, shell_lower S ι ι']
  exact patchedLaw_congr h ..
end Shell

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) (ok : c.Ok)

variable {T} (s : Std T) {M : Reg Bytes} {α : Type}
include s

theorem Std.work_lazy {st : Start (zS T)} {st' : Start (lS T)}
    (h : ∀ ck t xs O, (st ck t xs).eval O = (st' ck t xs).eval O) (g t O) :
    (work (zS T) st g t).eval O = (work (lS T) st' g t).eval O := by
  by_cases e : ∃ ck a xs, g = .start ck a xs
  · obtain ⟨ck, a, xs, rfl⟩ := e
    exact (eval_map ..).trans ((congrArg (PMF.map _) (h ..)).trans (eval_map ..).symm)
  have a := s.alike O
  erw [work_eq (ι := lazyRead _) _ (fun _ => rfl) T.S₀.blind _ g t fun _ _ _ e' => (e ⟨_, _, _, e'⟩).elim,
    work_eq (ι := Bridge.lower _) _ (fun _ => rfl) T.S₀.blind _ g t fun _ _ _ e' => (e ⟨_, _, _, e'⟩).elim,
    eval_map, eval_map]
  exact congrArg _ ((same_workT (a.typed T.Good a.attempts) a.str g t).subst (eval_lazyRead O _)
    (T.eval_lower O))

theorem Std.seen_lazy {st : Start (zS T)} {st' : Start (lS T)}
    (h : ∀ ck t xs O, (st ck t xs).eval O = (st' ck t xs).eval O) (u lim)
    (Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α) :
    seenBy (Inside.mk' (zS T) st) u lim Z = seenBy (Inside.mk' (lS T) st') u lim Z :=
  seen_lower T.S₀ _ _ (s.work_lazy h) u lim Z

theorem Std.one_start (O ck t xs) : ((zOne T ok).start ck t xs).eval O =
    ((onePlain T ok).start ck t xs).eval O := by
  have := one_start_lazy ok T.fits s.fits T.W T.Good s.small s.lazyFits O (fun _ _ => false)
    (fun _ _ => false) ck t xs
  rw [← s.β] at this
  exact this

theorem Std.one_costs : (zOne T ok).Costs (2 ^ 30) (2 ^ 38) 32 := by
  have := Uc.one_costs ok T.fits s.fits s.sizes T.W T.Good (fgn T.β)
  rw [← s.β] at this
  exact this

omit s in
/-- The error of this step. -/
noncomputable def errFront (u₂ qH u qU qE qV qL qS qF : ℕ) : ℝ≥0∞ :=
  errTwo u₂ (nTwo qH u qU qE qV qL qS qF) qS +
    ((8 * u * (qH + (qL * 2 ^ 30 + qS * 2 ^ 38 + qF * 32) + u) : ℕ) / 2 ^ num(digestBits / 2) + (u * qL : ℕ) / 2 ^ num(digestBits / 2 - 13))

theorem Std.front_le {u₂} (h₁ : KeysFirst T) (h₂ : OneClose T ok u₂) {lim}
    {Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α} {qH u qU qE qV qL qS qF}
    (hZ : Bound Z qH u qU qE qV qL qS qF) (E : α → Prop) :
    Pr (real (zS T) lim Z) E ≤
      Pr (real (zS T) ⊤ ((zOne T ok).env u lim Z)) (fun o => E o.1 ∧ o.2.early = false) +
        errFront u₂ qH u qU qE qV qL qS qF := by
  let F : α × Bool → Prop := fun o => E o.1 ∧ o.2 = false
  have a : Pr (real (zS T) ⊤ ((Inside.real (zS T)).env u lim Z)) (fun o => E o.1 ∧ o.2.early = false) =
      Pr (seenBy (Inside.real (lS T)) u lim Z) F := by
    have := s.seen_lazy (st := (Inside.real (zS T)).start) (st' := (Inside.real (lS T)).start)
      (fun ck t xs O => (eval_map ..).trans ((congrArg (PMF.map _)
        ((((s.alike O).typed T.Good (s.alike O).attempts).blind ck t xs).subst (eval_lazyRead O _)
          (T.eval_lower O))).trans (eval_map ..).symm)) u lim Z
    exact ((Privacy.Pr_map ..).symm.trans (congrArg (Pr · F) this) :)
  have b : Pr (seenBy (onePlain T ok) u lim Z) F =
      Pr (real (zS T) ⊤ ((zOne T ok).env u lim Z)) (fun o => E o.1 ∧ o.2.early = false) := by
    have := s.seen_lazy (st := (zOne T ok).start) (st' := (onePlain T ok).start)
      (fun ck t xs O => s.one_start ok O ck t xs) u lim Z
    refine (congrArg (Pr · F) this).symm.trans ((Privacy.Pr_map ..).trans ?_)
    exact (zOne T ok).local_pr T.avoid_lazy u lim Z fun o => E o.1 ∧ o.2.early = false
  refine (h₁ M _ α lim Z _ _ _ _ _ _ _ _ hZ E).trans ?_
  rw [errFront, ← add_assoc _ (errTwo ..), ← b]
  exact add_le_add_left (a.trans_le (h₂ M α Z _ _ _ _ _ _ _ _ hZ u lim F).1) _

end Sylvanite.Final.Uc
