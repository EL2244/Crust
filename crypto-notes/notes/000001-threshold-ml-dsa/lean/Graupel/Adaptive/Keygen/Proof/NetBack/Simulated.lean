import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Transport
import Graupel.Adaptive.Keygen.Proof.Net.Static
/-! # Part (b) on the lattice engine: the answers of the engine's simulator -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common
open Moulin.Engine (Setup Face Rules FirstDraws Crs Trapdoor PartyProg Echo Tag scene lawD Quiet inIdeal hybrid)
open Net (Next settled)
open Net.Exact (ahead ahead_quiet)
variable {G : Setup} {X : Face G} {τ α β : Type} (g : (z : X.Q ⊕ Empty) → τ → PMF (Two X.R Nothing z × τ)) (ρ : Rules G) (s : Crs G)
  (π : Trapdoor G) (W : Moulin.Engine.World G) (t : τ)

theorem ideal_advance (p : PartyProg G α) (f : Next G α → Moulin.Engine.Mid X β) :
    lawWith g (inIdeal (Moulin.Engine.advance (F := X) true p >>= f)) t = (ahead p).bind fun a => lawWith g (inIdeal (f a)) t := by
  induction p with
  | ret a => exact (PMF.pure_bind (Sum.inl a) fun a => lawWith g (inIdeal (f a)) t).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
    | send m => exact (PMF.pure_bind (Sum.inr (m, k)) fun a => lawWith g (inIdeal (f a)) t).symm
/-- The simulator stops a run that ends on an unsound reading. -/
def cut (a : Moulin.Engine.Run G) : Next G (Option (Moulin.Engine.Kept G)) → Next G (Option (Moulin.Engine.Kept G))
  | .inl (some k) => if (scene ρ s a.dg.1).Sound a.sums a.first a.rest k then .inl (some k) else .inl none
  | y => y
abbrev mode := hybrid (F := X) ρ s π ρ.nb
theorem law_settle {i a} (p) (lead : a.Leads) (lt : i < ρ.nb) : lawWith g (inIdeal (W.settle (mode ρ s π) i a p)) t =
    (ahead p.run).map fun y => (settled W i a (cut ρ s a y), t) := by
  unfold Moulin.Engine.World.settle
  have e : (decide a.Leads && (mode (X := X) ρ s π).exact i) = true := by simp [hybrid, lead, lt]
  rw [e]
  refine (ideal_advance g t p.run _).trans (congrArg (PMF.bind _) (funext ?_))
  rintro ((_ | k) | ⟨m, k⟩)
  · rfl
  · refine congrArg (fun r => PMF.pure (r, t)) ?_
    by_cases q : (scene ρ s a.dg.1).Sound a.sums a.first a.rest k
    · exact (if_neg fun u => u.2 q).trans (by rw [cut, if_pos q]; rfl)
    · exact (if_pos ⟨lead, q⟩).trans (by rw [cut, if_neg q]; rfl)
  · rfl
theorem law_start {j} {a : Moulin.Engine.Task G} (ok : a.Ok) (mem : j ∈ (a.old ∪ a.new) \ G.C) (l : W.runs.length < ρ.nb)
    (none : a.to = none) (head : (Moulin.Engine.honest a.old).head? = some j) :
    lawWith g (inIdeal (Moulin.Engine.answer ρ s (mode ρ s π) (.start j a) W)) t =
      (lawD true (Moulin.Engine.drawn j)).bind fun x => (ahead ((scene ρ s a).party j x).run).map fun y =>
        (settled { W with runs := W.runs ++ [Net.opened j a x] } W.runs.length (Net.opened j a x) (cut ρ s (Net.opened j a x) y), t) := by
  simp only [Moulin.Engine.answer]
  rw [if_pos ⟨ok, mem, l, fun e => by simp [none] at e⟩]
  have e : (decide ((Moulin.Engine.honest a.old).head? = some j) && (mode (X := X) ρ s π).exact W.runs.length) = true := by
    simp [hybrid, head, l]
  rw [e, ideal_advance, ahead_quiet (Quiet.drawn j), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  simp only [comp_apply]
  rw [if_pos head]
  exact law_settle g ρ s π _ t (a := Net.opened j a x) _ head l
theorem law_reply {i a e k} (r held) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k)) (given : a.given = 0)
    (four : e ≠ some .four) (dealt : ∀ τ ∈ W.tags, τ.dealing = 0) (lead : a.Leads) (lt : i < ρ.nb)
    (tests : (a.dg.2 = [] → r.nonces a.party = .inl i ∧ ∀ j m, r.nonces j = .inl m → m < W.runs.length) ∧
      ∀ n ∈ e, W.Tests a.party n a.dg) :
    lawWith g (inIdeal (Moulin.Engine.answer ρ s (mode ρ s π) (.reply i r held 0) W)) t =
      let rest := if a.dg.2 = [] then W.read π a r else a.rest
      let b := { a with dg := (a.dg.1, r :: a.dg.2), rest := rest, given := 0 }
      (ahead (k ⟨r.body, held, 0, W.coin (e.getD .final) a.dg, 0, rest⟩).run).map fun y => (settled W i b (cut ρ s b y), t) := by
  have zero : (if e = some .one then 0 + ∑ j ∈ a.dg.1.old \ G.C, (W.nearTag .one a.dg j).elim 0 (·.dealing a.party)
      else a.given) = 0 := by
    split_ifs
    · refine (zero_add _).trans (sum_eq_zero fun j _ => ?_)
      rcases e' : W.nearTag .one a.dg j with _ | τ
      · rfl
      · exact congrFun (dealt τ (List.mem_of_find?_eq_some e')) _
    · exact given
  simp only [Moulin.Engine.answer, run, wait]
  rw [if_pos tests, if_neg four]
  simp only [pure_bind, zero]
  exact law_settle g ρ s π W t _ lead lt
theorem law_pass {i a k out} (v) (run : W.runs[i]? = some a) (kept : a.kept = some k) (ended : k.out = some out) (lt : i < ρ.nb)
    (tests : a.Leads ∧ a.kept.isSome ∧ i ∉ W.passed ∧ W.Tagged .final a.dg) :
    Moulin.Engine.answer ρ s (mode (X := X) ρ s π) (.pass i v) W = (fun r => (r, if r.isSome then { W with passed := i :: W.passed } else W)) <$>
      Moulin.Engine.inTop X (X.box (some v) (.final (W.past ρ s a k) (a.hid ρ s k) out)) := by
  simp only [Moulin.Engine.answer, run]
  rw [if_pos tests]
  simp only [hybrid, lt, true_or, if_true, Moulin.Engine.World.finalCall, kept, ended]
end Graupel.Adaptive.Keygen.NetBack
