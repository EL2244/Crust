import Ml87.Nilas.Proof.Steps.Plan
import Ml87.Nilas.Proof.EarlyTools
-- A copy of `Nilas.Proof.Steps.EarlyBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The early world of the box of many openings at a fixed table, and the runs without the values that it holds -/
noncomputable section
namespace Nilas.Steps.Early
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Plan.Early
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {α β : Type}

variable (P U) in
abbrev Box := Veiled.Early (Handle P U) Seed Pair
variable (P I U) in
abbrev under' := under (V := fun p : Label × Seed => Dig × p.1.Pd P.b) (Point.Ans (IK := I.PK) (b := P.b))
  (Veiled.earlyHost (H := Handle P U) (Sd := Seed) (D := Dig) (W := Pair) (Pd := Label.Pd P.b))
def upd (m : Handle P U → Option (Seed × Pair)) (h : Handle P U) (v : Option (Seed × Pair)) : Handle P U → Option (Seed × Pair) :=
  @update _ _ (fun a b => propDecidable (a = b)) m h v
theorem upd_self (m) (h : Handle P U) (v) : upd m h v h = v := @update_self _ _ (fun a b => propDecidable (a = b)) ..
theorem upd_ne (m) {h x : Handle P U} (c : x ≠ h) (v) : upd m h v x = m x :=
  @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c ..
/-- What the box holds under the handle of run `ℓ` and number `k`, and the box once it has shown it. -/
def madeAt (e : Box P U) (ℓ k : ℕ) : Option (Seed × Pair) := (handle P U ℓ k).bind e.made
def clear (e : Box P U) (ℓ k : ℕ) : Box P U := match handle P U ℓ k with
  | some h => ⟨e.used, upd e.made h none⟩
  | none => e
theorem handle_some {ℓ k : ℕ} {h : Handle P U} (e : handle P U ℓ k = some h) : h.1.val = ℓ ∧ h.2.val = k := by
  unfold handle at e
  split_ifs at e
  obtain rfl := Option.some.inj e
  exact ⟨rfl, rfl⟩
theorem madeAt_congr {e e' : Box P U} {ℓ k : ℕ} (h : ∀ x : Handle P U, x.1.val = ℓ → x.2.val = k → e'.made x = e.made x) :
    madeAt e' ℓ k = madeAt e ℓ k := by
  unfold madeAt
  rcases hh : handle P U ℓ k with _ | x
  · rfl
  · exact h x (handle_some hh).1 (handle_some hh).2
theorem clear_used (e : Box P U) (ℓ k : ℕ) : (clear e ℓ k).used = e.used := by unfold clear; split <;> rfl
theorem clear_made (e : Box P U) (ℓ k : ℕ) {x : Handle P U} (h : x.1.val ≠ ℓ ∨ x.2.val ≠ k) :
    (clear e ℓ k).made x = e.made x := by
  unfold clear; split
  next y hy => exact upd_ne _ (fun c => by subst c; have := handle_some hy; omega) _
  · rfl

variable (g : (z : Point I.PK P.b ⊕ Label × Seed) → Both P I z)
/-- Code of the layer over the early box. -/
def boxed (p : Boxed P I U α) (e : Box P U) : PMF (α × Box P U) := fixed g (p.serve (under' P I U) e)
theorem boxed_pure (a : α) (e : Box P U) : boxed g (pure a) e = .pure (a, e) := rfl
theorem boxed_bind (p : Boxed P I U α) (f : α → Boxed P I U β) (e) :
    boxed g (p >>= f) e = (boxed g p e).bind fun r => boxed g (f r.1) r.2 :=
  (congrArg (fixed g) (Prog.serve_bind _ p f e)).trans (fixed_bind g _ _)
theorem boxed_map (p : Boxed P I U α) (f : α → β) (e) :
    boxed g (f <$> p) e = (boxed g p e).bind fun r => .pure (f r.1, r.2) := boxed_bind g p _ e
theorem boxed_code (p : Code I.PK P.b α) (e : Box P U) :
    boxed g (p.via (routeOwn P I U)) e = (fixed (seen g) p).map (·, e) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, e) a).symm
  | draw q k ih =>
    refine (fixed_bind g (sample q) _).trans ?_
    rw [show fixed (seen g) (.draw q k) = _ from fixed_bind (seen g) (sample q) k, PMF.map_bind, fixed_sample, fixed_sample]
    exact congrArg _ (funext ih)
  | ask x k ih => cases x <;> exact ih _
theorem boxed_route (x : Point I.PK P.b) (e : Box P U) : boxed g (route P I U x) e = .pure (seen g x, e) := by
  cases x <;> rfl
theorem boxed_list (L : Committee I.PK) (e : Box P U) : boxed g (routeOwn P I U (.list L)) e = .pure (seen g (.list L), e) := rfl
theorem boxed_notes (label S ds) (e : Box P U) : boxed g (notes P I U label S ds) e = .pure ((), e) := by
  unfold notes
  induction S.zip ds with
  | nil => rfl
  | cons x l ih => exact ih
theorem boxed_showAt (ℓ k : ℕ) (e : Box P U) : boxed g (showAt P I U ℓ k) e = .pure (madeAt e ℓ k, clear e ℓ k) := by
  unfold showAt madeAt clear
  cases handle P U ℓ k <;> rfl
theorem boxed_commitAt {ℓ k : ℕ} (hℓ : ℓ < U) (hk : k < P.cap + 1) (x p f) (e : Box P U)
    (free : (⟨ℓ, hℓ⟩, ⟨k, hk⟩) ∉ e.used) : boxed g (commitAt P I U ℓ k x p f) e =
    p.bind fun w => (unif Seed).bind fun n => .pure (some ((g (.inr (x, n))).1, f w + (g (.inr (x, n))).2),
      ⟨(⟨ℓ, hℓ⟩, ⟨k, hk⟩) :: e.used, upd e.made (⟨ℓ, hℓ⟩, ⟨k, hk⟩) (some (n, w))⟩) := by
  unfold commitAt handle
  rw [dif_pos ⟨hℓ, hk⟩]
  show fixed g (second (Veiled.earlyHost (.commit _ x p f) e) >>= _) = _
  rw [Veiled.earlyHost, if_pos free]
  rfl

/-! ## Runs without the values that the box holds -/
variable {IK : Type} {b : ℕ} {C : Set ℕ}
/-- The runs in `C` are whole, and the others lack what they have not shown. -/
def veilRuns (C : Set ℕ) (runs : ℕ → Option (Run IK b)) (ℓ : ℕ) : Option (Run IK b) :=
  if ℓ ∈ C then runs ℓ else (runs ℓ).map blankRun
def veil (C : Set ℕ) (g : State P I) : State P I := { g with runs := veilRuns C g.runs }
theorem veil_in (runs : ℕ → Option (Run IK b)) {ℓ : ℕ} (h : ℓ ∈ C) : veilRuns C runs ℓ = runs ℓ := if_pos h
theorem veil_out (runs : ℕ → Option (Run IK b)) {ℓ : ℕ} (h : ℓ ∉ C) : veilRuns C runs ℓ = (runs ℓ).map blankRun := if_neg h
theorem update_in (runs : ℕ → Option (Run IK b)) {ℓ : ℕ} (h : ℓ ∈ C) (r : Run IK b) :
    update (veilRuns C runs) ℓ (some r) = veilRuns C (update runs ℓ (some r)) := by
  funext k
  by_cases c : k = ℓ
  · subst c; rw [update_self, veil_in _ h, update_self]
  · rw [update_of_ne c]; unfold veilRuns; rw [update_of_ne c]
theorem update_out (runs : ℕ → Option (Run IK b)) {ℓ : ℕ} (h : ℓ ∉ C) (r : Run IK b) :
    update (veilRuns C runs) ℓ (some (blankRun r)) = veilRuns C (update runs ℓ (some r)) := by
  funext k
  by_cases c : k = ℓ
  · subst c; rw [update_self, veil_out _ h, update_self]; rfl
  · rw [update_of_ne c]; unfold veilRuns; rw [update_of_ne c]
theorem update_whole {runs : ℕ → Option (Run IK b)} {ℓ : ℕ} {r : Run IK b} (h : runs ℓ = some r) :
    update (veilRuns C runs) ℓ (some r) = veilRuns (insert ℓ C) runs := by
  funext k
  by_cases c : k = ℓ
  · subst c; rw [update_self, veil_in _ (Set.mem_insert ..), h]
  · rw [update_of_ne c]; simp [veilRuns, c]
theorem party_veil (runs : ℕ → Option (Run IK b)) (ℓ : ℕ) : (veilRuns C runs ℓ).elim 0 (·.p) = (runs ℓ).elim 0 (·.p) := by
  unfold veilRuns; split_ifs <;> cases runs ℓ <;> rfl
theorem veil_none {runs : ℕ → Option (Run IK b)} {ℓ : ℕ} (h : runs ℓ = none) : veilRuns C runs ℓ = none := by
  unfold veilRuns; rw [h]; split_ifs <;> rfl
theorem veil_some {runs : ℕ → Option (Run IK b)} {ℓ : ℕ} {r} (h : runs ℓ = some r) :
    ∃ r', veilRuns C runs ℓ = some r' ∧ r'.p = r.p := by
  unfold veilRuns; rw [h]; split_ifs <;> exact ⟨_, rfl, rfl⟩
theorem onRun_veil (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (hf : ∀ r, f (blankRun r) = (fun x => (x.1, blankRun x.2)) <$> f r) :
    onRun P I ℓ (veil C g) f = (fun x => (x.1, veil C x.2)) <$> onRun P I ℓ g f := by
  by_cases c : ℓ ∈ C
  · rcases hr : g.runs ℓ with _ | r
    · simp only [onRun, veil, veil_in _ c, hr]; rfl
    · simp only [onRun, veil, veil_in _ c, hr]
      exact ite_map (fun _ => rfl) fun _ => bind_map fun x =>
        congrArg (fun rs => pure (x.1, State.mk g.keys g.corrupt rs g.next g.log)) (update_in g.runs c x.2)
  · rcases hr : g.runs ℓ with _ | r
    · simp only [onRun, veil, veil_out _ c, hr]; rfl
    · simp only [onRun, veil, veil_out _ c, hr, Option.map_some]
      refine ite_map (fun _ => rfl) fun _ => ?_
      rw [hf r, lift, Hop.via_map]
      refine (Law.map_bind ..).trans (Eq.trans (congrArg _ (funext fun x => ?_)) (Law.bind_assoc ..).symm)
      exact congrArg (fun rs => pure (x.1, State.mk g.keys g.corrupt rs g.next g.log)) (update_out g.runs c x.2)
/-- The moves that the layer answers by the game's own code. -/
def Plain : Move P I → Prop | .finish .. | .answer .. | .other .. => True | _ => False
theorem host_veil (a : Rho × Mat) (g : State P I) {x : Move P I} (q : Plain x) :
    host P I a x (veil C g) = (fun r => (r.1, veil C r.2)) <$> host P I a x g := by
  cases x with
  | finish ℓ ops =>
    simp only [host]
    rw [onRun_veil ℓ g fun r => finish_blank a ops r]
    refine (Law.map_bind ..).trans (Eq.trans (congrArg _ (funext fun x => ?_)) (Law.bind_assoc ..).symm)
    rcases x with ⟨_ | m, g'⟩
    · rfl
    · show signBy P I ((veilRuns C g.runs ℓ).elim 0 (·.p)) m >>= _ = _
      rw [party_veil]; rfl
  | answer ℓ n ops => exact onRun_veil ℓ g fun r => answer_blank a n ops r
  | other p ctx M =>
    rcases hk : g.keys[p]? with _ | k
    · simp only [host, veil, hk]; rfl
    · simp only [host, veil, hk]
      exact ite_map (fun _ => rfl) fun _ => rfl
  | _ => exact q.elim
theorem step_veil {s : Held P I} {x : Move P I} (q : Plain x) :
    step P I x (s.1, veil C s.2) = (fun r => (r.1, r.2.1, veil C r.2.2)) <$> step P I x s := by
  unfold Plan.step
  rw [host_veil s.1.1 s.2 q, Hop.via_map, Functor.map_map, Functor.map_map]
/-- The verdict reads none of these values. -/
theorem verdict_veil (runs : Finset ℕ) (out : Output I) (s : Held P I) :
    verdict P I U runs out (s.1, veil C s.2) = verdict P I U runs out s := by
  have e (v ℓ) : WinningRun s.1.1 out (veil C s.2) v ℓ = WinningRun s.1.1 out s.2 v ℓ := by
    refine propext (exists_congr fun p => and_congr Iff.rfl ?_)
    show (∃ r, veilRuns C s.2.runs ℓ = some r ∧ _) ↔ _
    unfold veilRuns FinishedOn
    split_ifs
    · rfl
    · cases s.2.runs ℓ <;> simp [blankRun, Run.vouch]
  unfold verdict passesIf among
  simp only [e]; rfl
end Nilas.Steps.Early
