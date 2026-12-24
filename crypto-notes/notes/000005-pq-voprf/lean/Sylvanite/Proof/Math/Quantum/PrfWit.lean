import Sylvanite.Spec.Math.Quantum.PrfWit
import Sylvanite.Proof.Math.Quantum.PrfReal
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.Local
import Sylvanite.Proof.Math.Protocol.Omu.Extract
/-! Servers that answer from witnesses and symbols, and what they compute on a fixed function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)

open Classical in
noncomputable def witSrv : ∀ q : Q S QR ⊕ PQ S u, WSt S u →
    Comp (Q S QR) (R S RR) (SumR (R S RR) (PR S u) q × WSt S u)
  | .inl q, s => (·, s) <$> ask q
  | .inr (.eval i t ct w), s => do
    let some h := S.H.toH (← askH (.ht (K.kid i) t)) | pure (none, s)
    if ¬ w.Short (K.full i) h ct then pure (none, s) else
    match s.1.lookup ((i, t), ct) with
    | some r => pure (some r, s)
    | none => do
      let c := fun j => symOf (fun a => G i (h, a)) (w.mu j) (w.gamma (K.full i) ct j)
      let y := fun j => c (S.P.main j)
      let hc ← if S.P.nChk = 0 then pure none else
        some <$> askH (.hc (K.kid i) t ct y (S.P.fold fun j => c (S.P.chk j)))
      pure (some ⟨y, hc⟩, (((i, t), ct), ⟨y, hc⟩) :: s.1, s.2)
  | .inr (.value i t x), s => do
    let some h := S.H.toH (← askH (.ht (K.kid i) t)) | pure (none, s)
    let a := S.H.toX (← askH (.h1 (K.kid i) t x))
    if a = 0 ∨ G i (h, a) = 0 then pure (none, s.1, some (i, t, x)) else
    (fun o => (some o, s)) <$> askH (.h2 (K.kid i) t x (G i (h, a)))
  | .inr (.corrupt _), s => pure ((), s)

variable {M : Reg (Q S QR)} {α : Type}

/-- The game against these servers, as a program. -/
noncomputable def witProg (B : Adv S u RR M α) : Prog (R S RR) M (Q S QR) (R S RR) (α × WSt S u) :=
  B.sim (onCalls (witSrv K G)) ([], none)

theorem evalAt_onCalls {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}
    (k : ∀ y, σ → Comp Q R (RY y × σ)) (c : Prog R M Y RY α) (s : σ) (H : ∀ q, R q) :
    evalAt (c.sim (onCalls k) s) H =
      (c.run (stepAt (fun _ => H) fun y s => (k y s).eval H) (M.init, s)).map
        fun o => (o.1, o.2.2) := by
  rw [evalAt, run_sim, PMF.map_comp, ← run_map_state' (fun s : σ × Ket M.W × Unit => (s.2.1, s.1))
    (h := compose (onCalls k) _) _ c (s, M.init, ()), PMF.map_comp]
  · rfl
  rintro (o | y) ⟨s, ψ, u⟩ <;>
    simp [compose, onCalls, stepAt, PMF.map_comp, Function.comp_def, run_stepAt_liftR, eval_eq_run]

/-! ### The server of R1' on a fixed function -/

variable (Z : Outs S u) (H : ∀ q, R S RR q)

/-- The answers of the world without veils. -/
noncomputable def plainAt : ∀ q : IQ S u, IR S u q
  | .ht g => H (.inl (.ht (K.kid g.1) g.2))
  | .sym i q => G i q
  | .reveal .. => ()
  | .out p => Z p
  | .hc _ x c => H (hcIn K x c)
  | .hide _ x => H (hcTrue K G x)
  | .unveil .. => ()

theorem run_world {β} (c : IM S u β) : c.run (world K G Z false) (H, []) =
    (c.eval (plainAt K G Z H)).map (·, (H, [])) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [PMF.map_bind, ih]
  | query q k ih => cases q <;> simp [world, plainAt, ih] <;> exact ih _

/-- The recorded symbols are those of `G`. -/
def RevAt (s : St S u) : Prop := ∀ g a v, s.rev.lookup (g, a) = some v →
  ∀ h, S.H.toH (H (.inl (.ht (K.kid g.1) g.2))) = some h → v = G g.1 (h, a)

variable {K G H}

theorem eval_reveals {g : Grp S u} {h} (hh : S.H.toH (H (.inl (.ht (K.kid g.1) g.2))) = some h)
    (μ γ) (l : List (Fin S.P.nMain)) {s : St S u} (hs : RevAt K G H s) :
    ∃ s', (reveals g h μ γ l s).eval (plainAt K G Z H) = PMF.pure s' ∧ RevAt K G H s' ∧
      s'.seen = s.seen ∧ (∀ a, (s.rev.lookup (g, a)).isSome → (s'.rev.lookup (g, a)).isSome) ∧
      ∀ j ∈ l, μ (S.P.main j) ≠ 0 →
        (s'.rev.lookup (g, γ (S.P.main j) / μ (S.P.main j))).isSome := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hs, rfl, fun _ => id, by simp⟩
  | cons j l ih =>
    unfold reveals
    split
    · obtain ⟨s', a, b, c, d, e⟩ := ih hs
      exact ⟨s', a, b, c, d, by simpa [*] using e⟩
    obtain ⟨s', a, b, c, d, e⟩ := ih (s := { s with rev := ((g, γ (S.P.main j) / μ (S.P.main j)),
        G g.1 (h, γ (S.P.main j) / μ (S.P.main j))) :: s.rev }) fun g' a v hl h' e' => by
      by_cases e : (g', a) = (g, γ (S.P.main j) / μ (S.P.main j))
      · cases e
        cases hh.symm.trans e'
        simpa using hl.symm
      · rw [List.lookup_cons, beq_false_of_ne e] at hl; exact hs _ _ _ hl _ e'
    refine ⟨s', ?_, b, c, fun a ha => d a ?_, ?_⟩
    · by_cases hc : g.1 ∈ s.cor <;> simp [hc, call, ask, Comp.eval, plainAt] <;> exact a
    · rw [List.lookup_cons]; split <;> simp [ha]
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun _ => d _ (by simp), e⟩

theorem eval_symM (i h μ γ) : (symM i h μ γ).eval (plainAt K G Z H) =
    PMF.pure (symOf (fun a => G i (h, a)) μ γ) := by
  unfold symM symOf
  split <;> simp [call, ask, Comp.eval, plainAt, PMF.pure_map]

theorem eval_chunks' (s : St S u) (x) : ∃ c, (chunks s x).eval (plainAt K G Z H) = PMF.pure c := by
  unfold chunks
  split
  · rw [eval_map, eval_forFin_pure _ _ _ fun j => eval_symM Z ..]; exact ⟨_, PMF.pure_map ..⟩
  · exact ⟨_, rfl⟩

theorem eval_settle (s : St S u) : ∃ l, (settle s).eval (plainAt K G Z H) =
    PMF.pure { s with hid := l } := by
  have : ∀ l : List (Sess S u), (l.forM fun x => do call (.unveil x (← chunks s x)) :
      IM S u PUnit).eval (plainAt K G Z H) = PMF.pure () := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨c, e⟩ := eval_chunks' (K := K) (G := G) (H := H) Z s x
      change Comp.eval _ ((chunks s x >>= fun c => call (.unveil x c)) >>= fun _ => l.forM _) = _
      simp only [eval_bind, e, PMF.pure_bind, call, ask, Comp.eval]
      exact ih
  exact ⟨_, by simp only [settle, eval_bind, this, PMF.pure_bind]; rfl⟩

theorem eval_chunks {s : St S u} (hs : RevAt K G H s) {x : Sess S u}
    (hh : S.H.toH (H (.inl (.ht (K.kid x.i) x.tag))) = some x.h) (hp : ¬ s.Pending x) :
    (chunks s x).eval (plainAt K G Z H) = PMF.pure (S.P.fold fun j =>
      symOf (fun a => G x.i (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j))) := by
  unfold chunks
  split
  · rw [eval_map, eval_forFin_pure _ _ _ fun j => eval_symM Z ..]; exact PMF.pure_map ..
  rename_i hc
  have kn : ∀ j v, s.known x j = some v →
      v = symOf (fun a => G x.i (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j)) := fun j v e => by
    simp only [St.known, symOf] at e ⊢
    split at e
    · simp_all
    · obtain ⟨v', a, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [if_neg (by assumption), hs _ _ _ a _ hh]
  refine congrArg PMF.pure (funext fun c => ?_)
  simp only [St.Pending, hc, not_false_iff, true_and, not_exists, not_and, not_forall,
    not_not] at hp
  by_cases h0 : ∃ j : Fin S.P.nChk, j.val / S.P.f = c.val ∧ s.known x j = none
  · obtain ⟨j, hj, e⟩ := h0
    obtain ⟨j', hj', e'⟩ := hp j e
    have m : j' ∈ Finset.univ.filter fun j : Fin S.P.nChk => j.val / S.P.f = c.val := by
      simp [hj', hj]
    rw [Params.fold, Params.fold, Finset.prod_eq_zero m (by simp [e']),
      Finset.prod_eq_zero m (by simp [← kn _ _ e'])]
  · refine Finset.prod_congr rfl fun j hj => ?_
    cases e : s.known x j with
    | none => exact absurd ⟨j, by simpa using hj, e⟩ h0
    | some v => simp only [e, ← kn _ _ e]; rfl

/-- A request gets the same response from both servers. -/
theorem eval_step {s : St S u} (hs : RevAt K G H s) (b) (i t ct w) :
    ∃ r s', (server K (.eval i t ct w) s).eval (plainAt K G Z H) = PMF.pure (r, s') ∧
      RevAt K G H s' ∧ (witSrv K G (.inr (.eval i t ct w)) (s.seen, b)).eval (patched K Z
        (fun g => Correct G g.1) H) = PMF.pure (r, s'.seen, b) := by
  simp only [server, witSrv, eval_bind, call, ask, Comp.eval, askH, PMF.pure_bind, plainAt, patched]
  cases hh : S.H.toH (H (.inl (.ht (K.kid i) t))) with
  | none => exact ⟨_, _, rfl, hs, rfl⟩
  | some h =>
    dsimp only
    split
    · exact ⟨_, _, rfl, hs, rfl⟩
    rcases e : s.seen.lookup ((i, t), ct) with _ | r
    swap; · exact ⟨_, _, rfl, hs, rfl⟩
    dsimp only
    obtain ⟨s₁, e₁, h₁, a₁, -, c₁⟩ := eval_reveals Z (g := (i, t)) hh w.mu
      (w.gamma (K.full i) ct) (List.finRange _) hs
    obtain ⟨l, e₂⟩ := eval_settle (K := K) (G := G) (H := H) Z s₁
    have hy : (fun j => symOf (fun a => (s₁.rev.lookup ((i, t), a)).getD 0) (w.mu (S.P.main j))
        (w.gamma (K.full i) ct (S.P.main j))) = fun j => symOf (fun a => G i (h, a))
        (w.mu (S.P.main j)) (w.gamma (K.full i) ct (S.P.main j)) := by
      funext j
      simp only [symOf]
      split
      · rfl
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (c₁ j (List.mem_finRange j) (by assumption))
        rw [e, h₁ _ _ _ e _ hh]; rfl
    simp only [eval_bind, e₁, e₂, PMF.pure_bind, ← a₁]
    rw [hy]
    split
    · exact ⟨_, _, by simp; rfl, by exact h₁, by simp⟩
    split
    · refine ⟨_, _, by
        simp only [eval_bind, eval_map, call, ask, Comp.eval, PMF.pure_map, PMF.pure_bind]; rfl,
        by exact h₁, ?_⟩
      simp only [eval_bind, eval_map, ask, Comp.eval, PMF.pure_map, PMF.pure_bind]; rfl
    · rename_i hp
      have := eval_chunks (K := K) (G := G) (H := H) (s := { s₁ with hid := l }) Z h₁
        (by exact hh) hp
      refine ⟨_, _, by
        simp only [eval_bind, this, eval_map, call, ask, Comp.eval, PMF.pure_map, PMF.pure_bind]
        rfl, by exact h₁, ?_⟩
      simp only [eval_bind, eval_map, ask, Comp.eval, PMF.pure_map, PMF.pure_bind]; rfl

end Sylvanite.Suite.QPrf
