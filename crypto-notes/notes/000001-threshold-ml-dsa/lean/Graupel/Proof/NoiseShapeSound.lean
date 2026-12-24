import Graupel.Proof.NoiseMoveRuns
import Graupel.Proof.NoiseShapeCheck
noncomputable section
namespace Graupel.Proof.Noise.Shapes
open Function Graupel.Proof.Rows Graupel.Proof.Noise.Moves

def Owed (ws : ℕ → Wire) : Step → Prop
  | .absorb x a => (ws x).claim.seeds = fun w σ => σ (Claim.orbit a w)
  | _ => True
def Loose (G : Ground) (ws : ℕ → Wire) (o : Wire) : Step → Prop
  | .absorb x a => o = { ws x with claim := (ws x).claim.absorb a G.far }
  | t => t.Runs G ws o
variable {G : Ground} {ws ws' : ℕ → Wire} {o : Wire} {t : Step} {T : ℕ → Form} {f : Form}
theorem Loose.runs (h : Loose G ws o t) (k : Owed ws t) : t.Runs G ws o := by
  cases t <;> first | exact h | exact ⟨k, h⟩
theorem Loose.congr (h : Loose G ws o t) (same : ∀ j ∈ t.inputs, ws' j = ws j) : Loose G ws' o t := by
  cases t with
  | seed | sbar => exact h
  | sum t k0 =>
    have e (j) (hj : j ∈ t) : ws' j.1 = ws j.1 := same _ (List.mem_map_of_mem hj)
    obtain ⟨a, b, c, ⟨y, d, d'⟩, k, k'⟩ := h
    refine ⟨a, b, fun j hj => e j hj ▸ c j hj, ⟨y, d, ?_⟩, k.trans (List.foldr_ext _ _ _ fun j hj _ => by rw [e j hj]),
      k'.trans (funext fun σ => congrArg List.sum (List.map_congr_left fun j hj => by rw [e j hj]))⟩
    rwa [List.map_congr_left fun j hj => congrArg (j.2 • ·.c) (e j hj)]
  | product t n =>
    have e (j) (hj : j ∈ t) : ws' j.1 = ws j.1 ∧ ws' j.2 = ws j.2 :=
      ⟨same _ (List.mem_append_left _ (List.mem_map_of_mem hj)), same _ (List.mem_append_right _ (List.mem_map_of_mem hj))⟩
    obtain ⟨a, b, c, k, d, D, cuts, cong, key⟩ := h
    refine ⟨a, b, fun j hj => same j hj ▸ c j hj, k.trans (List.foldr_ext _ _ _ fun j hj _ => by rw [(e j hj).1, (e j hj).2]),
      d, D, ?_, ?_, key⟩
    · rwa [List.map_congr_left fun j hj => congrArg₂ (·.c.2 * ·.c.2) (e j hj).1 (e j hj).2]
    · rwa [List.map_congr_left fun j hj => congrArg₂ (fun x y : Wire => (x.c.1 * y.c.1, x.c.1 * y.c.2 + x.c.2 * y.c.1))
        (e j hj).1 (e j hj).2]
  | _ => simpa only [Loose, Step.Runs, same _ (List.mem_singleton_self _)] using h

theorem strict_eq {β : Type} (n : ℕ) (f : ℕ → β) : strict n f = f n := by cases n <;> rfl
theorem same_iff {x y : Form} : x.same y ↔ x = y := by
  cases x; cases y; simp [Form.same, and_assoc]
theorem Has.settled {x : Wire} (h : Has x f) (s : f.settled) : x.Settled := by
  simp only [Form.settled, Bool.and_eq_true, Nat.beq_eq] at s
  exact ⟨h.2.1.trans s.1, h.2.2.2.2.1 s.2⟩
theorem step_of_fits (G : Ground) (has : ∀ j ∈ t.inputs, Has (ws j) (T j)) (fit : fits T f t) : ∃ o, Loose G ws o t ∧ Has o f := by
  obtain ⟨image, product, sum, widen, extend, down⟩ := runnable G ws
  cases t <;> simp only [fits, fitsBy, fitsSum, fitsImage, fitsKey, fitsProduct, fitsExtend, fitsDown, fitsRaise, fitsFold,
    fitsAbsorb, strict_eq, same_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    Nat.beq_eq, Nat.ble_eq, bne_eq_false_iff_eq] at fit
  case seed => exact ⟨_, rfl, by simp [fit, Has, Claim.seed]⟩
  case sbar => exact ⟨_, rfl, by simp [fit, Has, Claim.known]⟩
  case sum t k0 =>
    obtain ⟨⟨⟨l, s⟩, near⟩, each⟩ := fit
    have has (j) (hj : j ∈ t) := has _ (List.mem_map_of_mem hj)
    obtain ⟨o, e, r⟩ := sum t k0 _ _ f.e f.sub l s fun j hj => by
      obtain ⟨a, b, c, d, -⟩ := has j hj
      obtain ⟨⟨⟨⟨⟨a', b'⟩, c'⟩, d'⟩, -⟩, -⟩ := each j hj
      exact ⟨a ▸ a', b.trans b', c.trans c', d.trans d'⟩
    simp only [Prod.mk.injEq] at e
    refine ⟨o, r, e.1, e.2.1, e.2.2.1, e.2.2.2, fun idle => r.2.2.2.2.2.trans (funext fun σ => List.sum_eq_zero ?_),
      by simp [near], fun free => ?_⟩
    · simp only [List.forall_mem_map]
      intro j hj
      simp [(has j hj).2.2.2.2.1 ((each j hj).1.2.resolve_left (by simp [idle]))]
    · rw [r.2.2.2.2.1]
      refine List.foldrRecOn (motive := fun k : Claim => k.seeds = 0) _ _ rfl fun k hk j hj => funext fun w => ?_
      simp [Claim.add, Claim.scale, hk, (has j hj).2.2.2.2.2.2 ((each j hj).2.resolve_left (by simp [free]))]
  case product t n =>
    obtain ⟨⟨⟨⟨⟨⟨kind, l⟩, s⟩, main⟩, idle⟩, near⟩, each⟩ := fit
    obtain ⟨o, e, r⟩ := product t n _ _ f.e kind l s fun j hj => by
      obtain ⟨⟨⟨⟨⟨a', b'⟩, c'⟩, d'⟩, near⟩, free⟩ := each j hj
      have h := has j hj
      exact ⟨h.settled a', h.2.2.2.1.trans b', h.1 ▸ c', h.2.2.1.trans d', h.2.2.2.2.2.1 near, h.2.2.2.2.2.2 free⟩
    simp only [Prod.mk.injEq] at e
    refine ⟨o, r, e.1, e.2.1, e.2.2, r.2.1.trans main.symm, by simp [idle], by simp [near], fun _ => ?_⟩
    rw [r.2.2.2.1]
    exact List.foldrRecOn (motive := fun k : Claim => k.seeds = 0) _ _ rfl fun k hk j hj => by simp [Claim.add, Claim.mul, hk]
  all_goals have h := has _ (List.mem_singleton_self _)
  case image x n =>
    obtain ⟨⟨⟨⟨⟨st, main⟩, kind⟩, l⟩, s⟩, same⟩ := fit
    obtain ⟨o, e, r⟩ := image x n _ (h.settled st) (h.2.2.2.1.trans main) kind (h.1 ▸ l) s
    refine ⟨o, r, same ▸ ⟨r.2.2.2.1.trans h.1, e, r.2.2.2.2.1.trans h.2.2.1, r.2.2.2.2.2.1, by simp, by simp, fun free => ?_⟩⟩
    rw [r.2.2.2.2.2.2.1]
    split_ifs
    · exact h.2.2.2.2.2.2 free
    · simp [Claim.image, h.2.2.2.2.2.2 free, funext_iff]
  case extend x =>
    obtain ⟨o, e, r⟩ := extend x _ (h.settled fit.1.1) fit.1.2
    refine ⟨o, r, ?_⟩
    rw [fit.2, r.2.2.1]
    exact ⟨h.1, e, h.2.2⟩
  case down x e l d =>
    obtain ⟨⟨⟨rfl, rfl⟩, hd⟩, rfl⟩ := fit
    obtain ⟨o, r⟩ := down x d (h.1 ▸ hd)
    rw [h.1, h.2.2.1] at r
    refine ⟨o, r, ?_⟩
    obtain ⟨-, -, -, r, c, -, -, rfl⟩ := r
    exact ⟨rfl, rfl, rfl, h.2.2.2.1, fun _ => rfl, h.2.2.2.2.2.1, fun free => by
      simp [Claim.down, Claim.scale, h.2.2.2.2.2.2 free, funext_iff]⟩
  case raise x k =>
    exact ⟨_, ⟨h.settled fit.1, rfl⟩, fit.2 ▸ ⟨h.1, h.2.1, congrArg (· + k) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun free => by simp [Claim.scale, h.2.2.2.2.2.2 free, funext_iff]⟩⟩
  case widen x k =>
    obtain ⟨o, r⟩ := widen x k (h.settled fit.1)
    refine ⟨o, r, ?_⟩
    rw [fit.2, r.2.1]
    exact ⟨h.1, h.2.1, congrArg (· + k) h.2.2.1, h.2.2.2⟩
  case fold x => exact ⟨_, rfl, fit ▸ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ => rfl, h.2.2.2.2.2.2⟩⟩
  case absorb x a => exact ⟨_, rfl, fit ▸ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun _ => rfl⟩⟩
  case cover x => exact ⟨ws x, ⟨rfl, ⟨.refl _, rfl, by simp⟩, le_rfl⟩, fit ▸ h⟩

theorem test_eq (S : ℕ) : test S = fun j g => g (read S j) := by
  funext j g; simp only [test, strict_eq, Bool.and_true, read]
theorem allFit_get {S : ℕ} : ∀ (P : Program) n, allFit S P n → ∀ i : Fin P.length,
    (∀ j ∈ P[i].inputs, j < n + i) ∧ fits (read S) (read S (n + i)) P[i]
  | [], _, _ => fun i => i.elim0
  | t :: P, n, h => by
    have h : (t.inputs.all (·.blt n) && test S n (fitsBy (test S) · t) && strict (n + 1) (allFit S P)) = true := h
    simp only [test_eq, strict_eq, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    exact Fin.cases h.1 fun i => by simpa [add_assoc, add_comm 1] using allFit_get P _ h.2 i
def Fit (T : ℕ → Form) (P : Program) : Prop := ∀ i : Fin P.length, (∀ j ∈ P[i].inputs, j < i) ∧ fits T (T i) P[i]
theorem fit_of {S : ℕ} {P : Program} (h : allFit S P 0) : Fit (read S) P := by simpa only [Fit, zero_add] using allFit_get P 0 h
theorem loose_run (G : Ground) {P : Program} (fit : Fit T P) :
    ∃ ws, ∀ i : Fin P.length, Loose G ws (ws i) P[i] ∧ Has (ws i) (T i) := by
  suffices ∀ n ≤ P.length, ∃ ws, ∀ i : Fin P.length, i.val < n → Loose G ws (ws i) P[i] ∧ Has (ws i) (T i) from
    (this _ le_rfl).imp fun _ h i => h i i.2
  intro n hn
  induction n with
  | zero => exact ⟨fun _ => ⟨0, 0, 0, false, 0, .known 0 0, 0⟩, by simp⟩
  | succ n ih =>
    obtain ⟨ws, h⟩ := ih (by omega)
    obtain ⟨o, r, has⟩ := step_of_fits (ws := ws) G
      (fun j hj => have := (fit ⟨n, hn⟩).1 j hj; (h ⟨j, by omega⟩ this).2) (fit ⟨n, hn⟩).2
    refine ⟨update ws n o, fun i hi => ?_⟩
    have same (j) (hj : j ∈ P[i].inputs) : update ws n o j = ws j := update_of_ne (by have := (fit i).1 j hj; omega) ..
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt | rfl
    · rw [update_of_ne lt.ne]; exact ⟨(h i lt).1.congr same, (h i lt).2⟩
    · rw [update_self]; exact ⟨r.congr same, has⟩
end Graupel.Proof.Noise.Shapes
