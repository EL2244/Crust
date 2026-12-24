import Refine.MoulinMajorityFull.Proof.ClaimFedComp
import Refine.MoulinMajorityFull.Proof.LevelSpec
import Moulin.Proof.Chain.GateInst
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

theorem onBytes_fn {δ : Type} (k : Kit G) (last : δ → State G → Box.X Bool) (X : Tables) (f : Fun) (st : (onBytes k last).σ) :
    fixed (tabAns (tabOn k last X)) ((onBytes k last).host (.fn f) st) = PMF.pure (X.call f, st) := by
  cases f with
  | hash y => rfl
  | prf a b c => rfl
  | g l y =>
    by_cases hh : l = label "tie" ∧ ∃ x : Dig × Omega × Fin 21,
        y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (Moulin.Engine.nth x.2.1)), le 2 x.2.2]
    · simp only [Tables.call, dif_pos hh]
      dsimp only [onBytes, Layer.comp, above, wire, Wires.answer, callFun, Law.nest,
        Prog.serve, fixed, Functor.map, Prog.bind, Prog.via]
      simp only [dif_pos hh]
      rfl
    · simp only [Tables.call, dif_neg hh]
      dsimp only [onBytes, Layer.comp, above, wire, Wires.answer, callFun, Law.nest,
        Prog.serve, fixed, Functor.map, Prog.bind, Prog.via]
      simp only [dif_neg hh]
      rfl

theorem tabAns_ans1 {Z : Type} {V : Z → Type} (t : (z : Z) → V z) : tabAns t = ans1 t := by
  funext z; rcases z with e | z
  · exact e.elim
  · rfl
theorem onBytes_ora {δ : Type} (k : Kit G) (last : δ → State G → Box.X Bool) (X : Tables) (z : Ora) (st : (onBytes k last).σ) :
    fixed (tabAns (tabOn k last X)) ((onBytes k last).host (.ora z) st) = PMF.pure (X.ora z, st) := rfl

section
variable {δ : Type} (k : Kit G) (out : δ → D G (Bool × Win)) (last : LayerOutput G δ → State G → Box.X Bool)
theorem gate_ora (z : Ora) (s : Hosts G) (st : (onBytes k last).σ) :
    ((approvalLayer k out).comp (onBytes k last)).host (.inr (.ora z)) (s, st) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((right ((onBytes k last).host (.ora z) st)).bind fun r => .ret ((r.1, s), r.2)) := rfl
theorem gate_fn (f : Fun) (s : Hosts G) (st : (onBytes k last).σ) :
    ((approvalLayer k out).comp (onBytes k last)).host (.inr (.fn f)) (s, st) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((right ((onBytes k last).host (.fn f) st)).bind fun r => .ret ((r.1, s), r.2)) := rfl
theorem gated {x : ByteMove G} (X : Tables) (g₀ : (z : (approvalLayer k out).Z) → (approvalLayer k out).V z) (s : Hosts G)
    (st : (onBytes k last).σ) (v : ByteMove.Reply x)
    (hA : ((approvalLayer k out).comp (onBytes k last)).host (.inr x) (s, st) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((right ((onBytes k last).host x st)).bind fun r => .ret ((r.1, s), r.2)))
    (hB : fixed (tabAns (tabOn k last X)) ((onBytes k last).host x st) = PMF.pure (v, st)) :
    fixed (ans1 (both g₀ (tabOn k last X))) (((approvalLayer k out).comp (onBytes k last)).host (.inr x) (s, st)) =
      PMF.pure (v, s, st) := by
  have h1 : fixed (ans1 (both g₀ (tabOn k last X))) (right ((onBytes k last).host x st)) = PMF.pure (v, st) := by
    rw [fixed_right, ← tabAns_ans1]; exact hB
  rw [hA]
  erw [fixed_fmap, fixed_bind', h1, PMF.pure_bind]
  exact PMF.pure_map _ _
end

theorem tabW_both (k : Kit G) (level : ℕ) (X : Tables) :
    tabW k level X = both (fun e : (approvalLayerOn k).Z => e.elim) (tabOn k (lostOn level) X) := by
  funext z; rcases z with e | z
  · exact e.elim
  · rfl
theorem whole_ora (k : Kit G) (level : ℕ) (X : Tables) (z : Ora) (t : (whole k level).σ) :
    fixed (ans1 (tabW k level X)) ((whole k level).host (.inr (.ora z)) t) = PMF.pure (X.ora z, t) := by
  rw [tabW_both]
  exact gated k _ (lostOn level) X _ t.1 t.2 _ (gate_ora k _ _ z t.1 t.2) (onBytes_ora k _ X z t.2)
theorem whole_fn (k : Kit G) (level : ℕ) (X : Tables) (f : Fun) (t : (whole k level).σ) :
    fixed (ans1 (tabW k level X)) ((whole k level).host (.inr (.fn f)) t) = PMF.pure (X.call f, t) := by
  rw [tabW_both]
  exact gated k _ (lostOn level) X _ t.1 t.2 _ (gate_fn k _ _ f t.1 t.2) (onBytes_fn k _ X f t.2)
end Refine.MoulinMajorityFull.Level
