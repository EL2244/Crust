import Graupel.Proof.Resharing.Release.Clear
import Graupel.Reshare.Strong.Proof.Picks
import Graupel.Reshare.Strong.Statement.Dealt
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing from a dealt key, the strong form by points: the counts in the clear and by answered attempts -/
noncomputable section
namespace Graupel.Reshare.Strong.Dealt
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Release (serve_eq)
open Graupel.Reshare.Release (Entry stays kept_start same_entries)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Lister F (Moves F))
attribute [local irreducible] rings

/-! ## In the clear -/
theorem near {e e' : Rule F} {ε : ℝ} (h0 : 0 ≤ ε) (h : E.Correct ε) (same : ∀ κ a core, E.Right κ → Reshare.Release.Kept κ a core → e κ core = e' κ core) :
    forge F C e A ≤ forge F C e' A + ε := by
  let H := (Env.random Oracles.dist).answer
  let s₀ : (Env.random Oracles.dist).σ := fun _ => none
  let first : Prog Oracles Oracles.Ans _ := (rings L kem).via (·.elim) >>= fun k => (k, ·) <$> keyGen.via fun z => call (Sum.inl z)
  let μ := lawWith H first s₀
  let rest (e : Rule F) (k : AfterKeygen.Rings L kem) (κ : Keys) : Prog Oracles Oracles.Ans Prop :=
    sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a =>
      let s := (course F C e).start k κ fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k
      (A s.1).serve (course F C e).answer s.2 >>= fun r => pointGoal F r.2.2.2 r.1 r.2.2.1.log
  have form (e : Rule F) : forge F C e A = (∑' r, μ r * ((lawWith H (rest e r.1.1 r.1.2) r.2).map Prod.fst) True).toReal := by
    have u : (Env.random Oracles.dist).law (first >>= fun y => rest e y.1 y.2) =
      (lawWith H (first.bind fun y => rest e y.1 y.2) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [lawWith_bind, PMF.map_bind] at u
    rw [← PMF.bind_apply, ← u]
    refine congrArg (Env.random Oracles.dist).Pr ?_
    simp only [first, rest, AfterKeygen.dealing, Hop.via_bind, via_sample, Hop.via_pure, Text.then_assoc, Text.map_then, Text.pure_then]
    rfl
  have bad : ∑' r, μ r * (if ¬ E.Right r.1.2 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have closed {α β : Type} (c : Closed α) (p : Prog Oracles Oracles.Ans β) :
        lazy Oracles.dist (c.via (·.elim) >>= fun _ => p) (fun _ => none) = lazy Oracles.dist p fun _ => none := by
      induction c with
      | ret => rfl
      | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_const ..)
      | ask e => exact e.elim
    have : keyGenDist = μ.map (·.1.2) := by
      have a : (μ.map Prod.fst).map Prod.snd = lazy Oracles.dist (Prod.snd <$> first) fun _ => none := by
        rw [lazy_map]; exact congrArg _ (Common.Channels.Quantum.lazy_eq_lawAns _ _ _).symm
      rw [PMF.map_comp] at a
      refine Eq.symm (a.trans ?_)
      simp only [first, Text.then_map, Text.map_twice, id_map', closed]
      exact Moment.tables.1 _ _ _ _ Oracles.Ans Oracle.dist Oracles.dist Sum.inl (fun _ => id) keyGen Sum.inl_injective fun _ => PMF.map_id _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1.2 <;> simp [Set.indicator, u]
  have fin (e : Rule F) : ∑' r, μ r * ((lawWith H (rest e r.1.1 r.1.2) r.2).map Prod.fst) True ≠ ⊤ :=
    (PMF.bind_apply ..).symm.trans_ne (PMF.apply_ne_top _ _)
  rw [form, form, ← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl bad))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases u : E.Right r.1.2
  swap; · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  refine le_add_right (le_of_eq (congrArg (fun p => ((lawWith H p r.2).map Prod.fst) True) (congrArg _ (funext fun a => congrArg (· >>= _) ?_))))
  refine serve_eq (I := fun g : Keys × Config (scheme F) × List (Entry L) => g.1 = r.1.2 ∧ Reshare.Release.Kept r.1.2 a fun s => (g.2.1.state s).1)
    (fun x g k => ?_) (fun x g k => Leaves.map _ ((stays F x g.2.1 k.2).mono fun _ v => ⟨k.1, v⟩)) _ _ ⟨rfl, kept_start F ..⟩
  simp only [course, k.1, same _ _ _ u k.2]
theorem inClear_le : InClear := fun _ _ _ F C A ε fits p r => by
  have e (κ a core) (u : Evaluator.Right _ κ) (k : Reshare.Release.Kept κ a core) : inClear F κ core = onCiphertexts F κ core :=
    funext fun x => funext (same_entries F C u fits k.standing x)
  have := near F C A p r e; have := near F C A p r fun κ a c u k => (e κ a c u k).symm
  rw [abs_le]; constructor <;> linarith

/-! ## By answered attempts -/
/-- A rule that notes more gives the adversary less. -/
theorem wider {e e' : Rule F} (sub : ∀ κ core x r, e κ core x r ⊆ e' κ core x r) : forge F C e' A ≤ forge F C e A := by
  have form (p : Prog Oracles Oracles.Ans Prop) : (Env.random Oracles.dist).Pr p =
      (lazy Oracles.dist ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide, ← Graupel.Out.law_random]; rfl
  have run (G) (e : Rule F) := fixed_run G (course F C e).answer fun a g => (fun b : Prop => decide b) <$> pointGoal F g.2.2 a g.2.1.log
  unfold forge Course.success
  rw [form, form]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun G => ?_)
  simp only [Text.then_map]
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun k _ => ?_
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun y _ => (run G e' _ _).trans_le (le_of_le_of_eq ?_ (run G e _ _).symm)
  refine val_le_rel (fun g g' => g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ g'.2.2 ⊆ g.2.2) (fun a g g' u => ?_) (fun x g g' Φ Φ' u le => ?_) _ _ _
    ⟨rfl, rfl, List.Subset.refl _⟩
  · rw [fixed_map, fixed_map, fixed_pointGoal, fixed_pointGoal, PMF.pure_map, PMF.pure_map, u.2.1]
    exact Out.pure_true (Off.anti u.2.2)
  · refine ((congrArg (avg · Φ) (fixed_map ..)).trans (Hyb.avg_map ..)).trans_le
      (le_of_le_of_eq ?_ ((congrArg (avg · Φ') (fixed_map ..)).trans (Hyb.avg_map ..)).symm)
    rw [u.1, u.2.1]
    exact avg_le_avg fun r _ => le _ _ _ ⟨rfl, rfl, List.append_subset.2
      ⟨fun _ m => List.mem_append_left _ (sub _ _ _ _ m), fun _ m => List.mem_append_right _ (u.2.2 m)⟩⟩
theorem entries_sub : ∀ e ∈ [onCiphertexts F, inClear F], ∀ κ core x r, e κ core x r ⊆ answered F κ core x r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) κ core x r
  all_goals
    rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
    any_goals exact List.Subset.refl _
    rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
    any_goals exact List.Subset.refl _
    simp only [onCiphertexts, inClear, answered, Release.entries, Release.clearEntries, AfterKeygen.entries]
    rcases (core i).held with _ | s
    · exact List.Subset.refl _
    dsimp only [Option.elim]
    cases s.run run
    case told t rid view live =>
      intro e h
      obtain ⟨a, m, u⟩ := List.mem_filterMap.1 h
      obtain ⟨k, hk, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨l, hl, u⟩ := Option.bind_eq_some_iff.1 u
      refine List.mem_filterMap.2 ⟨a, m, Option.bind_eq_some_iff.2 ⟨k, hk, Option.bind_eq_some_iff.2 ⟨l, hl, ?_⟩⟩⟩
      split_ifs at u
      exact (if_pos trivial).trans u
    all_goals exact fun _ h => h
theorem answered_le : Answered := fun _ _ _ F C A e m => wider F C A (entries_sub F e m)
end Graupel.Reshare.Strong.Dealt
