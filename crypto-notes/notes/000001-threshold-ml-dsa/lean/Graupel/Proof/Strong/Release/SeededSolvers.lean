import Graupel.KeySeed.Solvers
import Graupel.Proof.Strong.Release.Seeded
open Common.Hop Graupel.Proof Graupel.Reductions
/-! # Graupel: quantum programs for the strong forms at a true release, with a dealer on seeds -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.KeySeed (Expand unseeded privately Coded Small privately_run below run_alike pr_alike paysP profileP rate further
  small_box small_oracle small_prf small_fixed small_label small_inner small_nothing)
open Graupel.OneMore (packing toMsis)
open Graupel.Proof.Solver (oracles)
open Graupel.Proof.Two
open Graupel.Proof.Whole (Pays)
open Graupel.Solver (Counted)
theorem advantage_alike {Q : Type} {R : Q → Type} (Γ : Bool → Game Unit R Bool) {D D' : Prog Q R Bool} (h : Alike D D') :
    advantage Γ D = advantage Γ D' := by
  have e (b) : (Γ b).chance (fun _ => D) = (Γ b).chance fun _ => D' :=
    congrArg (fun p : PMF Bool => (p true).toReal) ((run_alike (Γ b) (fun _ => h) ()).fixed_eq _)
  rw [advantage, advantage, e, e]
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
section
variable {A A' : Adversary F T N} (h : ∀ i, Alike (A i) (A' i))
include h
theorem alike_central (i) : Alike (central F T N C A i) (central F T N C A' i) :=
  run_alike _ (run_alike _ (run_alike _ (run_alike _ (run_alike _ h)))) i
theorem alike_tableless (i) : Alike (tableless F T N C A i) (tableless F T N C A' i) := run_alike _ (alike_central F T N C h) i
theorem alike_fresh (i) : Alike (freshBlocks F T N C A i) (freshBlocks F T N C A' i) := run_alike _ (alike_tableless F T N C h) i
end
namespace Solver
variable {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)}
  {P' : Layer (Given E) (Two (Moves F T N) Expand.Ans) α (Given E) (Moves F T N) (Forgery types)}
set_option exponentiation.threshold 400 in
theorem names_alike {A : Seeker F T N α} {A' : Adversary F T N} (h : ∀ i, Alike (A' i) (P'.run A i)) : Names F T N C P' A A' :=
  let ⟨a, b, c, d, e, f, g⟩ := names F T N C P' A
  ⟨(advantage_alike _ (run_alike _ h ())).trans a,
    (congrArg (fun p : PMF Bool => (p true).toReal) (((run_alike _ h ()).fmap _).fixed_eq _)).trans b,
    (advantage_alike _ (run_alike _ (alike_central F T N C h) ())).trans c,
    (advantage_alike _ (run_alike _ (alike_central F T N C h) ())).trans d,
    (advantage_alike _ (run_alike _ (alike_tableless F T N C h) ())).trans e,
    (sum_congr rfl fun _ _ => advantage_alike _ (run_alike _ (run_alike _ (alike_fresh F T N C h)) ())).trans f,
    (pr_alike _ (Alike.bind_right _ fun _ => Alike.bind_left (run_alike _ (alike_fresh F T N C h) _) _)).trans g⟩
theorem small_central (s : Small P'.V) : Small (central F T N C P').V := by
  have : Finite (setup E T N C).Share := inferInstanceAs (Finite RQ)
  exact ((((s.comp (small_oracle.two small_prf)).comp small_nothing).comp
    (.among [Dig, Dig × Rounded] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance)
      (by rintro (_ | _); exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]))).comp (.const _)).comp small_nothing
theorem front_privately {n : ℕ} (f : Front F T N P Move.isOracle n) :
    Front F T N ((privately (Given E) α (Moves F T N)).comp P) (oracles Move.isOracle) n :=
  ⟨fun d k e => let ⟨w, slow, top⟩ := f.pays d k e
    ⟨_, rate F T N fun x hx => slow x (by simp [hx]), Nat.zero_add (d * n) ▸ (paysP F T N w e).comp top⟩,
  profile_mono (Pass.profile_comp (profileP F T N) f.profile) fun k => by omega⟩
attribute [local irreducible] Law.Calls in
theorem twins {S : Layer (Given E) (Moves F T N) α (Rho × Mat) Standard.Hash (Vec 5 Fq × Vec 6 Fq)} {A : QuantumSeeker F T N α}
    {q d h M n k : ℕ} (c : A.Counts q d h M) (f : Front F T N P Move.isOracle n) (sP : Small P.V) (sS : Small S.V)
    (pays : Pays S (fun _ => 0) 1 (fun x => if x.isOracle then 1 else 8960 * 1 + 14504 * 0) (1 * 3) k) (room : k ≤ 2 * n)
    (pro : S.Profile Move.isOracle (fun _ => false) fun _ => 1) (quiet : ∀ i, Asks (S.run (unseeded A.shadow) i) 0) {A' s}
    (e : P.run (unseeded A.shadow) = A') (e' : s = World.rom.msis65 (S.run (unseeded A.shadow))) :
    Twins C P S A A' s q d h M (2 ^ 23 * (M + 2) + 2 * n) := by
  subst e e'
  let P' := (privately (Given E) α (Moves F T N)).comp P
  let S' := (privately (Given E) α (Moves F T N)).comp S
  have sends : Sends (oracles Move.isOracle) A.shadow M := fun i => by convert c.2 i using 2; rename_i x; cases x <;> rfl
  have run := below (privately_run A.shadow) P
  have find := below (privately_run A.shadow) S
  have s₀ : Small P'.V := small_box.comp sP
  have s₁ := small_central F T N C s₀
  have s₂ : Small (tableless F T N C P').V := s₁.comp small_fixed
  have s₃ : Small (freshBlocks F T N C P').V := s₂.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  have sg : Small (generator F T N C P').V := s₂.comp (small_inner.two small_label)
  have sf : Small (forger F T N C P').V := s₃.comp small_inner
  have u : Counted S' (oracles Move.isOracle) (fun _ => false) A.shadow 1 (2 ^ 14 * (M + 2) + k) :=
    ⟨⟨_, Pass.profile_comp (profileP F T N) pro, rfl⟩, ((paysP F T N _ 1).comp pays).own (k := 2 ^ 14) sends
      (rate F T N fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  have rf (i) : Alike ((forger F T N C P').run A.shadow i) ((forger F T N C P).run (unseeded A.shadow) i) := by
    rw [run_forger, run_forger]; exact run_alike _ (alike_fresh F T N C run) i
  have rg : Alike ((generator F T N C P').run A.shadow ()) ((generator F T N C P).run (unseeded A.shadow) ()) := by
    rw [run_generator, run_generator]; exact run_alike _ (alike_tableless F T N C run) ()
  exact ⟨⟨names_alike F T N C fun i => (run i).symm, (pr_alike _ (Alike.bind_right _ fun a => Alike.bind_left (find a) _)).symm,
      further rf rg sf sg⟩,
    ⟨rows F T N C (front_privately F T N f) c.1 sends, fun a => by
      simpa only [one_mul] using u.row (own := 2 ^ 23 * (M + 2) + 2 * n) c.1 (by omega) (fun i => ((find i).calls_iff _).2 (quiet i)) a⟩,
    Coded.none.two (s₀.comp small_oracle), Coded.none.two (s₀.comp (small_oracle.two small_prf)), Coded.none.two (s₁.comp top),
    Coded.none.two (s₁.comp top), Coded.none.two sg, fun _ => Coded.none.two ((s₃.comp small_nothing).comp small_inner),
    Coded.two (Small.const Out) sf, Coded.none.two (small_box.comp sS)⟩
end Solver
attribute [local irreducible] Law.Calls Twins in
theorem seededLifted : SeededLifted := fun _ F T N C q d h M => by
  refine ⟨fun n A c => ⟨?_, ?_⟩, fun A c => ?_⟩
  · rw [(Solver.twice n).2]
    exact Solver.twins F T N C c (Solver.front_sorted F T N n) (small_nothing.comp small_nothing)
      (S := Solver.msis F T N C n) (small_nothing.comp small_oracle)
      ((Up.pays_sifting F T N n).comp (OneMore.Solver.pays_toMsis F T N C n)) (by omega)
      (Pass.profile_comp (Up.profile_sifting F T N n) (OneMore.Solver.profile_toMsis F T N C n))
      (Solver.run_msis F T N C n _ ▸ OneMore.Solver.asks_msis F T N C n (Up.sends_sifted F T N n (passes c.2)))
      (Solver.run_sorted F T N n _) (congrArg World.rom.msis65 (Solver.run_msis F T N C n _).symm)
  · rw [(Solver.twice n).1]
    exact Solver.twins F T N C c (Solver.front_packing F T N n) small_nothing (S := toMsis F T N C n) small_oracle
      (OneMore.Solver.pays_toMsis F T N C n) (by omega) (OneMore.Solver.profile_toMsis F T N C n)
      (OneMore.Solver.asks_msis F T N C n (passes c.2)) rfl rfl
  · exact Solver.twins F T N C c (Solver.front_alone F T N) (Small.comp small_nothing small_nothing)
      (S := Marked.Solver.msis F T N C) (Small.comp small_nothing small_oracle)
      ((Marked.Solver.pays_mapping F T N _).comp (OneMore.Solver.pays_toMsis F T N C 2)) (by omega)
      (Pass.profile_comp (Marked.Solver.profile_mapping F T N _) (OneMore.Solver.profile_toMsis F T N C 2))
      (Marked.Solver.run_msis F T N C _ ▸ OneMore.Solver.asks_msis F T N C 2 (Marked.Solver.sends_both F T N (passes c.2)))
      (Solver.run_alone F T N _) (congrArg World.rom.msis65 (Marked.Solver.run_msis F T N C _).symm)
end Graupel.Release.Marks
