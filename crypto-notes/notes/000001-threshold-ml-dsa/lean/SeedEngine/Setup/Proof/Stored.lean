import SeedEngine.Setup.Proof.StoredStep
/-! Set-ups on stored pair keys are set-ups on ideal pair keys. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Stored
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open SeedEngine.Keyed (answering)
open scoped ENNReal

theorem fixed_serve {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (by simp only [lawWith, ih])

section Tables
variable {Q Z Y σ α : Type} {R : Q → Type} (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
/-- A uniform table. -/
def tables : PMF ((z : Z) → V z) := unif _
variable {V}
theorem ro_tables (p : Prog Z V α) (φ : α → ℝ≥0∞) : mean (lawWith (ro fun z => unif (V z)) p fun _ => none) (fun r => φ r.1) =
    mean (tables V) fun u => mean (fixed u p) φ := ro_eager p _ φ
theorem aside_tables (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (φ : α → ℝ≥0∞) :
    mean (lawWith h (aside (fun z => unif (V z)) p) s) (fun r => φ r.1) =
      mean (tables V) fun u => mean (lawWith h (p.via (answering u)) s) fun r => φ r.1 := by
  rw [aside, mean_lawWith_map]; exact keeps_eager h p _ s fun r => φ r.1
theorem join_tables {V' : Y → Type} [Fintype Y] [∀ y, Fintype (V' y)] [∀ y, Nonempty (V' y)] {ι : Y → Z} (e : ∀ y, V' y ≃ V (ι y))
    (hι : Injective ι) (φ : ((z : Z) → V z) → ℝ≥0∞) :
    mean (tables V) φ = mean (tables V') fun w => mean (tables V) fun u => φ (join ι e u w) := mean_join ι e hι φ
end Tables

variable {P G : Setting} (T : Stack P G) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)

instance : Fintype P.Draw := inferInstance
instance : Fintype G.Label := inferInstance
instance : Fintype (G.Keyed P.Dg) := inferInstance

variable (P) in
/-- The first state of the ideal step. -/
abbrev empty : P.Func := ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩

theorem mean_ideal (p : Prog (B ⊕ P.Look) (Two RB Look.Ans) α) (φ : α → ℝ≥0∞) : mean ((idealWith opens S).law p) φ =
    mean S.first fun s => mean (tables (Draw.Ans P)) fun u => mean (lawWith (low opens S u) p (s, empty P)) fun r => φ r.1 := by
  have a : mean ((idealWith opens S).law p) φ = mean S.first fun s => mean (lawWith (under (under (ro (Draw.law P)) Setting.step)
      (front opens S)) p (s, empty P, fun _ => none)) fun r => φ r.1 := by
    rw [Env.mean_law]
    exact (mean_bind ..).trans (mean_congr _ fun s _ => (mean_map ..).trans ((mean_map ..).trans (mean_pure ..)))
  rw [a]
  refine mean_congr _ fun s _ => ?_
  rw [← mean_lawWith_serve _ _ p s _ fun r => φ r.1.1, ← mean_lawWith_serve _ _ _ _ _ fun r : ((α × S.σ) × P.Func) × _ => φ r.1.1.1, law_eq,
    ro_tables _ fun r : (α × S.σ) × P.Func => φ r.1.1]
  refine mean_congr _ fun u _ => ?_
  have : low opens S u = under (fun c F => fixed u (Setting.step c F)) (front opens S) := by
    funext c s; simp only [low, under, fixed_serve]
  rw [fixed_serve, mean_lawWith_serve, this]

theorem mean_real (p : Player G P.Dg α) (φ : α → ℝ≥0∞) : mean ((G.real P.Dg).law p) φ =
    mean (tables (Keyed.Ans (G := G) (O := P.Dg))) fun w => mean (lawWith (onTab w) p (blank G _)) fun r => φ r.1 := by
  rw [real, onKeys, ← Env.law_serve, Env.mean_law]
  refine (mean_pure ..).trans ((ro_tables _ φ).trans (mean_congr _ fun w _ => ?_))
  rw [fixed_map, mean_map, fixed_serve]; rfl

theorem upper_eq (ok : G.Ok) (A : Double P G B RB α) :
    (idealWith opens S).law (upper T A) = (G.real P.Dg).law (lower T opens S A) := ext_mean fun φ => by
  rw [mean_ideal, mean_real]
  simp only [Setting.lower, mean_lawWith_sample_seq]
  refine (mean_congr _ fun s _ => ?_).trans (mean_comm ..)
  rw [join_tables (ι := place T) (fun y => (T.answer y.2).symm) (place_inj T)]
  refine mean_congr _ fun w _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, upper, mean_lawWith_map,
    mean_lawWith_serve, mean_lawWith_serve]
  exact run_joint (step T opens S ok u w) A φ
    ⟨rfl, rfl, blank G _, rfl, rfl, fine_blank, fun _ _ e => (nomatch e), fun _ _ e => nomatch e⟩

theorem upper_calls {W : P.Wiring} (A : Double P G (Wire W) Wire.Ans α) {q : ℕ}
    (h : A.Calls (Sum.elim Wire.isHash fun _ => false) q) : (upper T A).Calls Wire.isHash q := by
  have none' {Q β : Type} {R : Q → Type} {o : Q → Bool} {x : Q} (f : R x → β) (e : o x = false) :
      (Prog.ask x fun a => .ret (f a) : Prog Q R β).Calls o 0 := ⟨by simp [e], fun _ => trivial⟩
  have all {Q β ι : Type} {R : Q → Type} {o : Q → Bool} [Fintype ι] {f : ι → Prog Q R β} (e : ∀ i, (f i).Calls o 0) :
      (GyreHelped.Links.eachOf f).Calls o 0 := (Prog.Calls.each (a := 0) fun _ => e _).map
  refine Prog.Calls.map ?_
  rw [← Nat.one_mul q]
  refine Prog.Calls.serve (o := Sum.elim Wire.isHash fun _ => false) (fun c s => ?_) ?_ _
  · rcases c with c | c
    · exact ⟨by simp, fun _ => trivial⟩
    · refine Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) ?_ (Prog.Calls.none ..)
      rintro ⟨_ | x, z⟩
      exacts [trivial, none' _ rfl]
  · rw [← Nat.one_mul q]
    refine Prog.Calls.serve (fun c t => ?_) h _
    rcases c with (c | m | ⟨m, l, y⟩) | (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, runs⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
    · exact ⟨by simp, fun _ => trivial⟩
    · exact none' _ rfl
    · simp only [floor]; split_ifs; exacts [trivial, none' _ rfl]
    · exact none' _ rfl
    · exact none' _ rfl
    · simp only [floor]
      split
      · trivial
      refine Prog.Calls.bind (a := 0) (b := 0) (all fun l => Prog.Calls.ite (none' _ rfl) trivial) fun kept => Prog.Calls.ite ?_ trivial
      exact Prog.Calls.bind (a := 0) (b := 0) (all fun l => by cases kept l <;> trivial) fun _ => none' _ rfl
    all_goals exact none' _ rfl

end Stored
open Common Setting

theorem onStored (h : Realizes) : OnStored := fun _ G ok T _ _ opens S α A => by
  rw [Stored.upper_eq T opens S ok]; exact h G ok _ α _

theorem twoLevels (h : FromKem) (h' : OnStored) : TwoLevels := fun P G okP ok T W A q hq => by
  have a := h P okP W _ q (Stored.upper_calls T A hq)
  have b := (abs_le.1 ((abs_apply_sub_le _ _ True).trans (h' P G ok T _ _ Wire.opens (wiredSimulator W) _ A))).2
  simp only [Env.Pr, wiredIdeal] at a ⊢
  linarith

end SeedEngine.Setup.Proof
