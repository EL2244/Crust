import LargeTables.Proof.Honest.Passes
import Common.Tools.StatDist

/-! # Controls for the engine: the claim under other premises, and the first two messages in both worlds -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting
open scoped ENNReal

/-- Realizes, where each program meets the premise Ok in the place of the rules, the property of the supply and the bound on its rings. -/
def RealizesUnder (Ok : (G : Setting) → G.Program → Finset G.H → ℝ → Prop) : Prop := ∀ (G : Setting) (C C' : Finset G.H) (X : G.Profile) (η : ℝ),
  G.Ok → C ⊆ C' → #C' = G.f → (∀ x y, X x = some y → Ok G y.prog C' η) → 0 ≤ η →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Setting.Counts), N.Bound A →
    statDist ((real C C' X).law A) ((func C C' X).law (simulated C C' X A)) ≤ G.bound N η
/-- With the premises of the statement this is Realizes. -/
theorem realizesUnder_iff : RealizesUnder (fun _ P C' η => P.Good ∧ P.Shifts C' ∧ P.load ≤ η) ↔ Realizes := Iff.rfl

theorem le_statDist {α : Type} (p p' : PMF α) (E : Set α) : (p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal ≤ statDist p p' := by
  refine (le_abs_self _).trans (le_ciSup (f := fun E : Set α => |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal|) ⟨1, ?_⟩ E)
  rintro _ ⟨E, rfl⟩
  have h (p : PMF α) : 0 ≤ (p.toOuterMeasure E).toReal ∧ (p.toOuterMeasure E).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact (mean_ind p (· ∈ E)).symm.trans_le (mean_ind_le_one ..))⟩
  have := h p; have := h p'
  rw [abs_le]; constructor <;> linarith
theorem one_le_statDist {α : Type} {p p' : PMF α} {E : Set α} (h : p.support ⊆ E) (h' : Disjoint p'.support E) : 1 ≤ statDist p p' := by
  have := le_statDist p p' E
  rwa [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 h, (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 h', ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at this

variable {G : Setting} (C' : Finset G.H) (X : G.Profile)
/-- The functionality as a host, and the simulator over it. -/
abbrev low : (c : G.Both) → G.Func × Tab (Hash.Ans G) → PMF (Both.Ans G c × G.Func × Tab (Hash.Ans G)) :=
  under (ro (Hash.law G)) fun | .inl c => user ∅ X c | .inr c => adversary ∅ C' c
abbrev high : (c : G.Call) → G.Sim × G.Func × Tab (Hash.Ans G) → PMF (Call.Ans G c × G.Sim × G.Func × Tab (Hash.Ans G)) := under (low C' X) (front ∅ C' X)
variable {C' X}
theorem mem_real {α : Type} {A : Prog G.Call (Call.Ans G) α} {a : α} (h : a ∈ ((real ∅ C' X).law A).support) :
    ∃ t, ∃ r ∈ (lawWith (host C' X) A ({ parties := { hid := t } }, fun _ => none)).support, r.1 = a := by
  simp only [Env.law, real, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨s, ⟨t, -, T, hT, rfl⟩, r, hr, rfl⟩ := h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
  exact ⟨t, r, hr, rfl⟩
theorem mem_ideal {α : Type} {A : Prog G.Call (Call.Ans G) α} {a : α} (h : a ∈ ((func ∅ C' X).law (simulated ∅ C' X A)).support) :
    ∃ t, ∃ r ∈ (lawWith (high C' X) A ({ parties := { hid := t } }, {}, fun _ => none)).support, r.1 = a := by
  simp only [Env.law, func, Env.served, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨s, ⟨T, hT, rfl⟩, r, hr, rfl⟩ := h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, e⟩ := mem_lawWith_sample.1 hx
  obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
  rw [e, lawWith_serve, PMF.mem_support_map_iff] at hr'
  obtain ⟨u, hu, rfl⟩ := hr'
  exact ⟨x.1, u, hu, rfl⟩

/-- The environment names streams, stores one wire, starts holder j on a request, answers round 1 with zero slices, and gives both messages. -/
def peek (t₀ : G.Table) (ρ : G.Rg) (l : G.Stored ρ) (y : G.H → G.P ρ) (j : G.H) (ask : G.Dg → G.Name) (priv : G.Priv) :
    Prog G.Call (Call.Ans G) (G.Sent × G.Sent) := do
  call (Call.fix fun _ => t₀); call (Call.store ρ l y)
  let a : Option G.Dg ← call (Call.draw j)
  let b : Option (G.Dg × G.Sent) ← call (Call.start j (ask (a.getD (Classical.arbitrary _))) priv)
  let m : G.Sent ← call (Call.reply j 1 (.slices 0 0))
  pure ((b.map (·.2)).getD .stop, m)
/-- Both messages of a run on the table t. -/
def both (P : G.Program) (j : G.H) (t : G.Table) (rid : G.Dg) (priv : G.Priv) (given : (ρ : G.Rg) → G.Wire ρ → G.P ρ) : G.Sent × G.Sent :=
  let L : G.Live := { prog := P, rid, priv, given }
  (L.message t j, ({ L with taken := 1 } : G.Live).message t j)
theorem peek_bound (t₀ ρ l y j ask priv) : (⟨0, 2, 1, 1⟩ : Setting.Counts).Bound (peek (G := G) t₀ ρ l y j ask priv) := by
  refine ⟨by simp [peek, call, Prog.Calls, bind, Prog.bind, pure], by simp [peek, call, Prog.Calls, bind, Prog.bind, pure],
    by simp [peek, call, Prog.Calls, bind, Prog.bind, pure], ?_⟩
  simp only [peek, call, bind, Prog.bind, pure, SeedEngine.Setting.Few, Call.taken]
  intro _ _ _ b _
  rcases b with _ | b <;> simp
theorem step_first [Unique G.H] {P : G.Program} (d : 2 ≤ P.depth) (j : G.H) (t : G.Table) (rid priv given) :
    ({ prog := P, rid, priv, given } : G.Live).step t j (.slices 0 0) =
      pure (({ prog := P, rid, priv, given, taken := 1 } : G.Live).message t j, .live { prog := P, rid, priv, given, taken := 1 }) := by
  have e : (univ : Finset G.H).erase j = ∅ := by ext l; simp [Subsingleton.elim l j]
  have z : (fun ρ x => if P.slice x = 1 then (0 : G.Pts) ρ x else (0 : G.Pts) ρ x) = 0 := by funext ρ x; simp
  simp only [Live.step, Live.take, e, sum_empty, implies_true, and_true, zero_add, show 1 ≤ P.depth by omega, if_true, show 1 ≠ P.depth by omega, if_false, z,
    pure_bind, map_pure, Live.levels, show 1 ≠ P.depth + 1 + P.height + 4 by omega]

section Peek
variable [Unique G.H] {P : G.Program} {t₀ : G.Table} {ρ : G.Rg} {l : G.Stored ρ} {y : G.H → G.P ρ} {j : G.H} {ask : G.Dg → G.Name} {priv : G.Priv}
theorem peek_real (d : 2 ≤ P.depth) (hX : ∀ a, X (ask a) = some ⟨P, fun _ => a⟩)
    (hg : ∀ ρ' x, (P.given j (Store.put (fun _ _ => none) ρ l y) (fun _ _ _ => none) ρ' x).isSome) {m} (h : m ∈ ((real ∅ C' X).law (peek t₀ ρ l y j ask priv)).support) :
    ∃ t rid, m = both P j t rid priv fun ρ' x => (P.given j (Store.put (fun _ _ => none) ρ l y) (fun _ _ _ => none) ρ' x).getD 0 := by
  obtain ⟨t, r, hr, rfl⟩ := mem_real h
  simp only [peek, lawWith_call_seq, host, under, engine, lawWith_pure, PMF.pure_map, PMF.pure_bind, Parties.fix, Option.isSome_some, notMem_empty,
    not_false_eq_true, and_self, if_true, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply, Option.getD_some, hX,
    Salts.draw, update_self, hg, implies_true, lawWith_call, Parties.begin, Parties.reply, Pi.zero_apply, zero_add, put_self, step_first d,
    PMF.mem_support_pure_iff, Option.map_some] at hr
  obtain ⟨a, -, b, -, rfl⟩ := hr
  exact ⟨_, _, rfl⟩
theorem peek_ideal (d : 2 ≤ P.depth) (hX : ∀ a, X (ask a) = some ⟨P, fun _ => a⟩)
    (hg : ∀ ρ' x, (P.given j (Store.put (fun _ _ => none) ρ l y) (fun _ _ _ => none) ρ' x).isSome) {m}
    (h : m ∈ ((func ∅ ∅ X).law (simulated ∅ ∅ X (peek t₀ ρ l y j ask priv))).support) : ∃ t rid, m = both P j t rid 0 0 := by
  obtain ⟨t, r, hr, rfl⟩ := mem_ideal h
  have held (F : G.Func) (hF : F.passed = fun _ _ => none) : F.held j = fun _ _ _ => none := by funext g; simp [Func.held, hF]
  have zero (s : G.Sim) (u : G.Store) : s.given ∅ P u j = 0 := by funext ρ x; simp [Sim.given, Ring.fill, lagrange, sum_disjSum]
  simp only [peek, lawWith_call_seq, high, low, under, front, user, adversary, lawWith_pure, PMF.pure_map, PMF.pure_bind, Parties.fix, notMem_empty,
    not_false_eq_true, and_self, if_true, if_false, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply,
    Option.getD_some, Option.getD_none, hX, Salts.draw, update_self, held, hg, implies_true, lawWith_call, lawWith_seq, Parties.begin, Parties.reply,
    Pi.zero_apply, zero_add, put_self, step_first d, PMF.mem_support_pure_iff, Option.map_some, zero, hashed, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, b, ⟨c, -, rfl⟩, e, hr, rfl⟩ := hr
  simp only [put_self, step_first d, map_pure, Prog.via, pure, Prog.bind, lawWith, PMF.pure_bind, PMF.mem_support_pure_iff, Functor.map, comp_apply,
    exists_eq_left] at hr
  obtain rfl := hr
  exact ⟨_, _, rfl⟩
end Peek

end LargeTables.Witness.Controls
