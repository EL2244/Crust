import Sylvanite.Proof.Math.Quantum.PrfVeilDefs
/-! R1' and R2 have a value on a random function. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  (K : Keys S u) (G : Syms S u) (Z : Outs S u) (veil : Bool)

/-- The calls of the adversary and the server on a function. -/
noncomputable def wstep : ∀ x : WX S u RR M, Ket M.W × Tab S u RR →
    PMF (WXR x × (Ket M.W × Tab S u RR))
  | .act I, t => (I.born t.1).map fun o => (o.1, o.2, t.2)
  | .qry s q, t => PMF.pure ((), t.1.perm (q.σ (seenBy K G Z veil (s, t.2))), t.2)
  | .ask s q, t => PMF.pure (seenBy K G Z veil (s, t.2) q, t)
  | .srv y, t => (world K G Z veil y t.2).map fun o => (o.1, t.1, o.2)

theorem gameAt_eq (B : Adv S u RR M α) (H : ∀ q, R S RR q) :
    gameAt K G Z veil B H =
      ((wired K B).run (wstep K G Z veil) (M.init, H, [])).map fun o => o.1.1 := by
  rw [wired, run_sim, PMF.map_comp, gameAt,
    ← run_map_state' (h := compose (wire K) (wstep K G Z veil))
      (fun s : St S u × Ket M.W × Tab S u RR => (s.2.1, s.1, s.2.2)) _ B ({}, M.init, H, []),
    PMF.map_comp]
  · rfl
  rintro ((I | q) | q | q) ⟨s, ψ, T⟩
  · simp [compose, wire, wcall, wstep, stepAt, opAt, PMF.map_comp, Function.comp_def]
  · simp [compose, wire, wcall, wstep, stepAt, opAt, PMF.pure_map]
  · simp [compose, wire, wcall, wstep, stepAt, calls, PMF.pure_map]
  · have := run_map_state' (h := world K G Z veil)
      (h' := fun y t => wstep (M := M) K G Z veil (.srv y) t) (fun T => (ψ, T)) (fun _ _ => rfl)
      (server K q s) T
    simp only [compose, wire, wcall, run_subst, run_ask, stepAt, calls, ← this, PMF.map_comp]
    rfl

/-- The inputs on which `patched` depends at `c`. -/
def near : Q S QR → List (Q S QR)
  | .inl (.h2 kid t x v) => [.inl (.h2 kid t x v), .inl (.ht kid t), .inl (.h1 kid t x)]
  | c => [c]

theorem patched_congr (sh) {H H' : ∀ q, R S RR q} {c} (h : ∀ x ∈ near c, H x = H' x) :
    patched K Z sh H c = patched K Z sh H' c := by
  rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try exact h _ (List.mem_singleton_self _)
  simp only [patched]
  rw [h (.inl (.h2 kid t x v)) (by simp [near]), h (.inl (.ht kid t)) (by simp [near]),
    h (.inl (.h1 kid t x)) (by simp [near])]

theorem update_inst {ι : Type} {β : ι → Type} (d d' : DecidableEq ι) (f : ∀ i, β i) (a : ι) (v : β a) :
    @Function.update ι β d f a v = @Function.update ι β d' f a v := by
  rw [Subsingleton.elim d d']

variable [DecidableEq QR]

abbrev PS (S : Suite) (u : ℕ) (RR : QR → Type) (M : Reg (Q S QR)) :=
  Ket M.W × Log (Q S QR) (R S RR) × Veiled S u

/-- The programmed entries after a call. -/
noncomputable def logged : WX S u RR M → Log (Q S QR) (R S RR) → Veiled S u → Log (Q S QR) (R S RR)
  | .srv (.unveil x c), P, T => (T.lookup x).elim P fun d => ⟨hcIn K x c, d⟩ :: P
  | _, P, _ => P

noncomputable def stepP (H : ∀ q, R S RR q) (x : WX S u RR M) (s : PS S u RR M) :
    PMF (WXR x × PS S u RR M) :=
  (wstep K G Z veil x (s.1, s.2.1.overlay H, s.2.2)).map fun o =>
    (o.1, o.2.1, logged K x s.2.1 s.2.2, o.2.2.2)

noncomputable def need : WX S u RR M → List (Q S QR)
  | .qry .. => M.D.toList.flatMap near
  | .ask _ q => near q
  | .srv (.ht g) => [inT K g]
  | .srv (.hc _ x c) => [hcIn K x c]
  | .srv (.hide _ x) => [hcTrue K G x]
  | _ => []

theorem stepP_map (H) (x : WX S u RR M) (s : PS S u RR M) :
    (stepP K G Z veil H x s).map (fun o => (o.1, o.2.1, o.2.2.1.overlay H, o.2.2.2)) =
      wstep K G Z veil x (s.1, s.2.1.overlay H, s.2.2) := by
  rcases x with I | _ | _ | (_ | _ | _ | _ | _ | _ | ⟨x, c⟩) <;>
    try (simp [stepP, wstep, world, logged, PMF.map_comp, Function.comp_def, PMF.pure_map]; done)
  · cases veil <;>
      simp [stepP, wstep, world, logged, PMF.map_comp, Function.comp_def, PMF.pure_map]
  · simp only [stepP, wstep, world, logged, PMF.pure_map]
    cases s.2.2.lookup x with
    | none => rfl
    | some d =>
      simp only [Option.elim]
      congr 4
      exact (overlay_cons' (hcIn K x c) d s.2.1 H).trans (update_inst ..)

theorem stepP_congr {H H'} (x : WX S u RR M) (s : PS S u RR M)
    (h : ∀ c ∈ need K G x, H c = H' c) : stepP K G Z veil H x s = stepP K G Z veil H' x s := by
  have h' : ∀ c ∈ need K G x, s.2.1.overlay H c = s.2.1.overlay H' c := fun c hc => by
    simp only [Log.overlay, h c hc]
  rcases x with I | ⟨t, q⟩ | ⟨t, q⟩ | (g | _ | _ | _ | ⟨_, x, c⟩ | ⟨_, x⟩ | ⟨x, c⟩) <;>
    try (simp [stepP, wstep, world, PMF.map_comp, Function.comp_def, PMF.pure_map]; done)
  · simp only [stepP, wstep, PMF.pure_map, seenBy]
    rw [q.σ_congr fun c hc => patched_congr K Z _ fun y hy =>
      h' y (List.mem_flatMap.2 ⟨c, Finset.mem_toList.2 hc, hy⟩)]
  · simp only [stepP, wstep, PMF.pure_map, seenBy]
    rw [patched_congr K Z _ h']
  · simp only [stepP, wstep, world, PMF.pure_map]
    rw [h' (.inl (.ht (K.kid g.1) g.2)) (List.mem_singleton_self _)]
  · simp only [stepP, wstep, world, PMF.pure_map, h' _ (List.mem_singleton_self _)]
  · cases veil
    · simp only [stepP, wstep, world, PMF.pure_map, Bool.false_eq_true, if_false,
        h' _ (List.mem_singleton_self _)]
    · simp [stepP, wstep, world, PMF.map_comp, Function.comp_def]
  · simp only [stepP, wstep, world, PMF.pure_map]
    cases s.2.2.lookup x <;> rfl

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

/-- The game as a classical program that reads the function where it matters. -/
noncomputable def gameC (B : Adv S u RR M α) : Comp (Q S QR) (R S RR) α :=
  (fun o => o.1.1) <$> (wired K B).sim
    (fun x s => readAll ask (need K G x) >>= fun H => coin (stepP K G Z veil H x s)) (M.init, [], [])

theorem eval_gameC (B : Adv S u RR M α) (H) :
    (gameC K G Z veil B).eval H = gameAt K G Z veil B H := by
  have : ∀ (x : WX S u RR M) s, (readAll ask (need K G x) >>= fun H =>
      coin (stepP K G Z veil H x s)).eval H = stepP K G Z veil H x s := fun x s => by
    obtain ⟨H', e, h⟩ := run_readAll (R := R S RR) (hash := ask)
      (h := fun q u => PMF.pure (H q, u)) (s := ()) (H := H) (by simp) (need K G x)
    have e' := congrArg (PMF.map Prod.fst) ((eval_eq_run (H := H) _ ()).symm.trans e)
    rw [PMF.map_comp, PMF.pure_map] at e'
    rw [eval_bind, (PMF.map_id _).symm.trans e', PMF.pure_bind, eval_coin]
    exact stepP_congr K G Z veil x s h
  rw [gameC, eval_map, eval_sim, gameAt_eq]
  simp only [this]
  have e := run_map_state' (fun s : PS S u RR M => (s.1, s.2.1.overlay H, s.2.2))
    (stepP_map K G Z veil H) (wired K B) (M.init, [], [])
  rw [Log.overlay_nil] at e
  rw [← e, PMF.map_comp]; rfl

theorem mean_val (B : Adv S u RR M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (L : Log (Q S QR) (R S RR)) :
    Mean (fun H => Ex (gameAt K G Z veil B (L.overlay H)) g) (val K G Z veil B g L) := by
  have := mean_out (gameC K G Z veil B) hg L
  simp only [eval_gameC] at this
  rwa [val_eq K G Z this]

end Sylvanite.Suite.QPrf
