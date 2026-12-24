import SeedEngine.Setup.Witness.Passes
/-! # After the admissions the engine and all reads take one table of streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
open Finset Classical Function
open Common hiding shown
open SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Feed SeedEngine.Setup.Proof.Stored
  SeedEngine.Setup.Proof.Net SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Witness.Gating SeedEngine.Setup.Witness.Passing
open SeedEngine.Setting (Has asks give engine Real.first)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed.Proof
open scoped ENNReal BigOperators

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} {α : Type}
variable (K) in
/-- Calls of the engine, and reads. -/
abbrev Up := E.Call ⊕ E.H × E.KeyName × K.Other
abbrev Up.Ans : Up K → Type := Two (SeedEngine.Setting.Call.Ans E) fun y => Option (K.Out y.2.2)
variable (P) in
def lift {B : Type} {RB : B → Type} : (c : Up K) → Joint K P B RB c.Ans
  | .inl c => .ask (.inr (.run c)) .ret
  | .inr y => .ask (.inr (.stream y.1 y.2.1 y.2.2)) .ret
variable (X : E.Profile)
/-- The engine in query form on the streams `g`. -/
def low (g : K.Streams) : (c : E.Call) → E.Real × Hashes E → PMF (c.Ans × E.Real × Hashes E) :=
  Common.under (ro (hashLaw E)) fun c s => (asks X c s).via (give fun p u => K.read p u (g (.inl u)))
/-- Reads from `g`. -/
def reads (g : K.Streams) : (c : Up K) → Prog E.Call (SeedEngine.Setting.Call.Ans E) c.Ans
  | .inl c => call c
  | .inr y => pure (if Has y.1 y.2.1 then some (g (.inr y.2)) else none)

variable {X} (T : Serves E K P) (F : P.Dg → K.Fn) {B σ : Type} {RB : B → Type} (run : E.H → P.Id)
  {h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)} {u : σ} {val : (c : P.Look) → c.Ans}
  (e : ∀ c, h (.inr c) u = .pure (val c, u))
include e
theorem base_stream (i m a y s H) : base T X F h (.inr (.stream i m a y)) (s, H, u) = .pure (value T F val i m (.inr (a, y)), s, H, u) := by
  have look (c : P.Look) : Still (Common.under h (keeps (V := Two RB Look.Ans) (hashLaw E))) (H, u) (.ask (.inl (.inr c)) .ret) (val c) :=
    Still.ask ((under_keeps_inl _ h _ H u).trans (by rw [e, PMF.pure_map])) id
  exact (congrArg (PMF.map _) (still_map (fromRun_still T F look i m _) _)).trans (PMF.pure_map _ _)
theorem after_admit {n : P.Dg} (res : ∀ j, ∃ a, val (.result (run j)) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n)
    (g : K.Streams) (agree : ∀ l j, Has j (K.keyOf l) → value T F val j (run j) l = g l)
    (i : E.H) (s₀ : E.Table) (D : Prog (Up K) Up.Ans α) (φ : α → ℝ≥0∞) :
    mean (lawWith (host T X F h) (do admitEach run univ.toList; D.via (lift P))
      (⟨none, fun _ => none, fun _ => False⟩, Real.first s₀, fun _ => none, u)) (fun r => φ r.1) =
    mean (lawWith (low X g) (D.via (reads g)) ({ Real.first s₀ with known := some fun _ => s₀ }, fun _ => none)) fun r => φ r.1 := by
  let t₀ : Gate E P := ⟨none, fun _ => none, fun _ => False⟩
  let x₁ : E.Real := { Real.first s₀ with known := some fun _ => s₀ }
  have admit (t : Gate E P) (x : E.Real) (j) (c : t.name = some n ∨ t.name = none ∧ ¬ t.shown n) :
      host T X F h (.inr (.admit j (run j))) (t, x, fun _ => none, u) =
        .pure ((), admitted t j (run j) n, { x with known := some fun _ => x.hid }, fun _ => none, u) := by
    refine (gate_admit T t (val := val) (fun c => by rw [base_low, e, PMF.pure_map]) _ _).trans ?_
    obtain ⟨a, k, a₁, a₂, rfl⟩ := res j
    rw [k, Option.elim, if_pos ⟨a₁, a₂, c⟩]
    exact (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  have more (q : List E.H) (t : Gate E P) (ht : t.name = some n) {β : Type} (f : Joint K P B RB β) :
      ∃ t' : Gate E P, (∀ j, t.runs j = some (run j) ∨ j ∈ q → t'.runs j = some (run j)) ∧
        lawWith (host T X F h) (do admitEach run q; f) (t, x₁, fun _ => none, u) =
          lawWith (host T X F h) f (t', x₁, fun _ => none, u) := by
    induction q generalizing t with
    | nil => exact ⟨t, fun j h => h.elim id nofun, rfl⟩
    | cons j q ih =>
      obtain ⟨t', a, b⟩ := ih (admitted t j (run j) n) rfl
      refine ⟨t', fun i h => a i ?_, (ask_pure (admit t _ j (.inl ht)) _).trans b⟩
      by_cases c : i = j
      · exact .inl (by simp [admitted, c])
      · exact h.imp (by simp [admitted, c]) fun h => (List.mem_cons.1 h).resolve_left c
  obtain ⟨j₀, hs, el⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_toList.2 (mem_univ i)))
  obtain ⟨t, a, b⟩ := more hs (admitted t₀ j₀ (run j₀) n) rfl (D.via (lift P))
  have all (j) : t.runs j = some (run j) :=
    a j ((List.mem_cons.1 (el ▸ mem_toList.2 (mem_univ j))).imp_left fun c => by simp [admitted, c])
  rw [el]
  refine (congrArg (mean · _) ((ask_pure (admit t₀ _ j₀ (.inr ⟨rfl, id⟩)) _).trans b)).trans ?_
  rw [lawWith_via, lawWith_via]
  refine (run_along (h := fun c y => lawWith (low X g) (reads g c) y) (I := fun y => Inv X y.1 ∧ y.1.known.isSome)
    (fun y => (t, y.1, y.2, u)) (fun c y k => ?_)
    (fun c y k r hr => ?_) D φ (s := (x₁, fun _ => none)) ⟨(Inv.first s₀).dressed s₀ fun _ => rfl, rfl⟩).symm
  · obtain ⟨s, H⟩ := y
    rcases c with c | ⟨j, a, x⟩
    swap
    · refine (lawWith_one ..).trans ((gate_stream T t j a x).trans ?_)
      simp only [all, Option.elim, reads, lawWith_pure, PMF.pure_map]
      split_ifs with c
      · rw [base_stream T F e, PMF.pure_map, agree (.inr (a, x)) j c]
      · rfl
    refine (lawWith_one ..).trans ((gate_run T t c fun i _ => by rw [all]; rfl).trans ?_)
    simp only [reads, lawWith_call]
    by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc
      obtain ⟨k₀, hk⟩ := Option.isSome_iff_exists.1 k.2
      refine (congrArg _ (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans ?_)
      simp only [low, Common.under, asks, hashOnly_give, engine, lawWith_pure, PMF.pure_map, show s.known = _ from hk,
        Option.getD_some]
      rw [← show s.known = _ from hk]
    · let w (y : E.H × E.Program × E.Use) := K.read y.2.1 y.2.2 (g (.inl y.2.2))
      have v := via_beside (h := ro (hashLaw E)) (ν := hashLaw E) (a := w) id (k := give fun p u => K.read p u (g (.inl u)))
        (fun z H => (lawWith_call ..).trans (PMF.map_id _).symm) (fun y H => Still.pure _) (asks X c s) H
      rw [base_run T F e hc, beside_congr (a' := w) (fun y hy => ?_) (asks_own k.1 c)]
      · dsimp only [id] at v
        simp only [low, Common.under, v, PMF.map_comp]; rfl
      · simp only [decide_eq_false_iff_not, not_or, not_not] at hy
        simp only [readL, all, Option.elim, w]
        exact congrArg _ (agree (.inl y.2.2) _ hy.2.1)
  · rcases c with c | c
    · simp only [reads, lawWith_call] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact mem_leaves (Ends.via (Ends.and (inv_asks k.1 c) (Ends.mono (stepped_asks c y.1) fun _ ⟨_, e⟩ => e.known k.2)) _) z hz
    · cases mem_lawWith_pure.1 hr
      exact k
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
