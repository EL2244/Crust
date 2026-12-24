import Ml87.Nilas.Proof.SplitForge
import Ml87.Nilas.Proof.Steps.Plan
-- A copy of `Nilas.Proof.Steps.SplitEnds` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The last tests of the stronger win, at fixed oracles -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}

/-- What `tests` finds at fixed oracles. -/
def TestsOK (a : Rho × Mat) (out : Output I) : Prop :=
  (out.L.Ok ∧ out.L.t = P.T ∧ out.c.S.length = P.T ∧ out.c.S.Pairwise (· < ·) ∧
    (∀ j ∈ out.c.S, 1 ≤ j ∧ j ≤ out.L.n) ∧ out.c.vouches.length = P.T) ∧
  (out.c.terms.notBefore ≤ out.now ∧ out.now ≤ out.c.terms.notAfter ∧ out.c.terms.notAfter ≤ out.L.last ∧
    out.c.terms.free.length ≤ 255) ∧ out.ctx.length ≤ 255 ∧
  ∀ x ∈ out.sigs.map (Valid γ (out.c.pk a) (formatted out.ctx out.M)), x
theorem fixed_tests (a : Rho × Mat) (out : Output I) : fixed γ (Nilas.tests P I a out) = .pure (TestsOK γ a out) := by
  simp only [Nilas.tests, fixed_seq, fixed_mapM_pure γ (fixed_accepts γ _ _), PMF.pure_bind, fixed_pure]; rfl
theorem formed_of_tests (h : TestsOK γ a out) : Formed γ a out :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, fun j hj => (h.1.2.2.2.2.1 j hj).2, h.1.2.2.2.2.2,
    ⟨h.2.1.1.trans h.2.1.2.1, h.2.1.2.2.1⟩, fun _ hs => h.2.2.2 _ (List.mem_map_of_mem hs)⟩

/-- The first result of a list of tests at the first item that meets a condition holds no more often than that test. -/
theorem mean_find {f : ℕ × I.Sig → Code I.PK P.b Prop} (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ (l : List (ℕ × I.Sig)) (x : ℕ × I.Sig), l.find? (fun y => Q y.1) = some x →
    mean (fixed γ (l.mapM fun y => (y.1, ·) <$> f y)) (fun r => ind (∃ z ∈ r.find? (fun z => Q z.1), z.2)) =
      fixed γ (f x) True
  | [], x, h => by cases h
  | y :: l, x, h => by
    simp only [List.mapM_cons, fixed_seq, fixed_map, fixed_pure, mean_bind, mean_pure]
    by_cases hy : Q y.1
    · rw [List.find?_cons_of_pos (by simpa using hy)] at h
      cases h
      rw [← mean_ind_true]
      simp only [mean_map]
      refine congrArg _ (funext fun b => ?_)
      have e : ∀ r : List (ℕ × Prop), ind (∃ z ∈ ((y.1, b) :: r).find? (fun z => decide (Q z.1)), z.2) = ind b := fun r => by
        simp [hy]
      simp only [e, mean_const]
    · rw [List.find?_cons_of_neg (by simpa using hy)] at h
      simp only [mean_map]
      have : ∀ b : Prop, mean (fixed γ (l.mapM fun y => (y.1, ·) <$> f y))
          (fun r => ind (∃ z ∈ ((y.1, b) :: r).find? (fun z => Q z.1), z.2)) = fixed γ (f x) True := fun b => by
        have e : ∀ r : List (ℕ × Prop), ((y.1, b) :: r).find? (fun z => decide (Q z.1)) = r.find? (fun z => decide (Q z.1)) :=
          fun r => by simp [hy]
        simp only [e]
        exact mean_find Q l x h
      simp only [this, mean_const]

/-- The tests of the vouches in the stronger win. -/
def vouchTest (g : State P I) (v : Vouch) (out : Output I) (x : ℕ × I.Sig) : Code I.PK P.b Prop := match out.L.key x.1 with
  | some k => if k ∈ g.keys.map (·.1) then onH P I (I.verify k (formatted vouchContext v.bytes) x.2) else pure False
  | none => pure False
def vouchTests (g : State P I) (a : Rho × Mat) (out : Output I) : PMF (List (ℕ × Prop)) :=
  fixed γ (((out.c.S.zip out.c.vouches).take P.T).mapM fun x => (x.1, ·) <$> vouchTest g (vouchOf γ a out) out x)
/-- The vouch at the first place that holds the key passed. -/
def Passed (out : Output I) (k : I.PK) (vs : List (ℕ × Prop)) : Prop := ∃ x ∈ vs.find? fun x => out.L.key x.1 = some k, x.2
theorem fixed_jwins (g : State P I) : fixed γ (Nilas.wins P I a out g) True = mean (vouchTests γ g a out) fun vs =>
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ Passed out k.1 vs ∧
      g.approvals p (vouchOf γ a out) (formatted out.ctx out.M) < out.sigs.length) := by
  rw [← mean_ind_true]
  simp only [Nilas.wins, G, fixed_seq, fixed_tests, fixed_call, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  rfl
theorem take_zip (T : TestsOK γ a out) : (out.c.S.zip out.c.vouches).take P.T = out.c.S.zip out.c.vouches :=
  List.take_of_length_le (by rw [List.length_zip, T.1.2.2.1]; exact min_le_left _ _)
/-- The results keep the places of the list. -/
theorem leaves_places {f : ℕ × I.Sig → Code I.PK P.b Prop} : ∀ l : List (ℕ × I.Sig),
    Leaves (fun r => r.map (·.1) = l.map (·.1)) (l.mapM fun y => (y.1, ·) <$> f y)
  | [] => rfl
  | y :: l => by
    rw [List.mapM_cons]
    exact Leaves.bind (P := fun z => z.1 = y.1) (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)) fun z hz =>
      Leaves.bind (leaves_places l) fun r hr => by
        show (z :: r).map (·.1) = _
        rw [List.map_cons, List.map_cons, hz, hr]
theorem Passed.place {g : State P I} {k vs} (hv : vs ∈ (vouchTests γ g a out).support) (h : Passed out k vs) :
    ∃ j ∈ out.c.S, out.L.key j = some k := by
  obtain ⟨x, hx, -⟩ := h
  have e := fixed_leaves γ (leaves_places _) vs hv
  have m : x.1 ∈ vs.map (·.1) := List.mem_map_of_mem (List.mem_of_find?_eq_some hx)
  rw [e] at m
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 m
  exact ⟨x.1, ey ▸ (List.of_mem_zip (List.mem_of_mem_take hy)).1, by simpa using List.find?_some hx⟩
/-- The first place that holds a key of the signer set. -/
theorem first_place (T : TestsOK γ a out) {k : I.PK} {j} (hj : j ∈ out.c.S) (hL : out.L.key j = some k) :
    ∃ x, (out.c.S.zip out.c.vouches).find? (fun x => out.L.key x.1 = some k) = some x := by
  cases hf : (out.c.S.zip out.c.vouches).find? fun x => out.L.key x.1 = some k with
  | some x => exact ⟨x, rfl⟩
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    have hi' : i < (out.c.S.zip out.c.vouches).length := by
      rw [List.length_zip, T.1.2.2.2.2.2, ← T.1.2.2.1]; omega
    have := List.find?_eq_none.1 hf _ (List.getElem_mem hi')
    simp [hL] at this
/-- The chance that the vouch at the first place of an honest key passes. -/
theorem mean_passed {g : State P I} (T : TestsOK γ a out) {p : ℕ} {k} (hk : g.keys[p]? = some k) {x}
    (hx : (out.c.S.zip out.c.vouches).find? (fun x => out.L.key x.1 = some k.1) = some x) :
    mean (vouchTests γ g a out) (fun vs => ind (Passed out k.1 vs)) =
      fixed γ (onH P I (I.verify k.1 (formatted vouchContext (vouchOf γ a out).bytes) x.2)) True := by
  have e : out.L.key x.1 = some k.1 := by simpa using List.find?_some hx
  rw [vouchTests, take_zip γ T]
  refine (mean_find γ (fun j => out.L.key j = some k.1) _ x hx).trans ?_
  simp only [vouchTest, e, if_pos (List.mem_map_of_mem (List.mem_of_getElem? hk))]
theorem fixed_passes_honest (g : State P I) : fixed γ (Steps.passesIf P I (honest P I) (a, out, g)) True =
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ (pointsOf γ a out).Nodup ∧ ∃ ℓ, WinningRun a out g (vouchOf γ a out) ℓ) := by
  rw [← mean_ind_true]
  have e (s) : fixed γ ((·.2.1) <$> recompute hashH (out.c.pk a) (formatted out.ctx out.M) s) =
    .pure (pointOf γ (out.c.pk a) s) := rfl
  simp only [Steps.passesIf, certVouch, honest, G, fixed_seq, fixed_tests, fixed_call, PMF.pure_bind, fixed_pure, mean_pure,
    fixed_mapM_pure γ e]
  rfl
/-- Two distinct valid signatures with one point, under a key on the game's matrix, solve MSIS. -/
theorem twice_solves (g : State P I) (F : Formed γ a out) (nd : out.sigs.Nodup) (np : ¬ (pointsOf γ a out).Nodup)
    (hA : (out.c.pk a).A = a.2) : fixed γ (msisEnd P I (a, out, g)) True = 1 := by
  have e (s) : fixed γ ((fun y => (y.2.1, s)) <$> recompute hashH (out.c.pk a) (formatted out.ctx out.M) s) =
    .pure (pointOf γ (out.c.pk a) s, s) := rfl
  rw [← mean_ind_true]
  simp only [msisEnd, fixed_seq, fixed_mapM_pure γ e, PMF.pure_bind, fixed_pure, mean_pure]
  refine ind_pos ?_
  unfold difference
  generalize hl : out.sigs.map (fun s => (pointOf γ (out.c.pk a) s, s)) = l
  cases hf : (l.product l).find? fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2 with
  | none =>
    refine (np ((List.nodup_map_iff_inj_on nd).2 fun s hs s' hs' es => ?_)).elim
    have := List.find?_eq_none.1 hf ((_, s), (_, s')) (List.mem_product.2
      ⟨hl ▸ List.mem_map_of_mem hs, hl ▸ List.mem_map_of_mem hs'⟩)
    simpa [es] using this
  | some x =>
    have hx := List.find?_some hf
    obtain ⟨m1, m2⟩ := List.mem_product.1 (List.mem_of_find?_eq_some hf)
    obtain ⟨s, hs, e1⟩ := List.mem_map.1 (hl ▸ m1)
    obtain ⟨s', hs', e2⟩ := List.mem_map.1 (hl ▸ m2)
    simp only [← e1, ← e2, decide_eq_true_eq] at hx
    have v := (F.sigs s hs).1
    have v' := (F.sigs s' hs').1
    have ec : s.ct = s'.ct := by rw [v.2, v'.2, hx.1]
    have ew : w1At (out.c.pk a) s (γ (.h s.ct)) = w1At (out.c.pk a) s' (γ (.h s.ct)) := by
      have := hx.1; unfold pointOf at this; rwa [← ec] at this
    have := two_signatures ew v.1 v'.1 fun ez => hx.2 (by
      have := hints_eq ez ew
      cases s; cases s'; simp_all)
    rw [hA] at this
    simp only [Option.elim, ← e1, ← e2]
    exact this
end Nilas.Split
