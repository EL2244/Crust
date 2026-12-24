import Sylvanite.Proof.Math.Quantum.PrfGuessLazy
import Sylvanite.Proof.Math.Quantum.Indexed
/-! Collisions of tag hashes in the experiments. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q Y G V α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

theorem LocalIn.of_dep [Nonempty V] (o : Option G) {c : (G → V) → Prog R M Y RY α}
    (h : ∀ η η', (∀ g, o = some g → η g = η' g) → c η = c η')
    (hc : ∀ η, (c η).Cost (weight 1 fun _ => 0) 0) : LocalIn c 1 := by
  cases o with
  | none =>
    rw [funext fun η => h η (Classical.arbitrary _) nofun]
    exact (const (hc _)).mono (Nat.zero_le _)
  | some g =>
    rw [funext fun η => h η (fun _ => η g) (by rintro _ ⟨⟩; rfl)]
    exact .read g (fun v _ => c fun _ => v) 0 fun v => const (hc _)

theorem sim_congr_cost {X X' σ : Type} {RX : X → Type} {RX' : X' → Type} {w : X → ℕ}
    {h h' : ∀ x, σ → Comp X' RX' (RX x × σ)} (e : ∀ x s, w x = 0 → h x s = h' x s)
    {c : Comp X RX α} {n} (hc : c.Cost w n) (hn : n = 0) (s) : c.sim h s = c.sim h' s := by
  induction hc generalizing s with
  | pure => rfl
  | sample p k n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b hn s)
  | query x k n _ ih =>
    rw [Comp.sim_query, Comp.sim_query, e x s (by omega)]
    exact congrArg _ (funext fun o => ih o.1 (by omega) o.2)

end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type}
  [DecidableEq QR] [∀ q, Nonempty (RR q)] (K : Keys S u) (H : ∀ q, R S RR q) (g : S.SymQ → S.P.F)

abbrev GC := Game (RC S u) (reg K M).left
def gcallC (x : Op (RC S u) (reg K M).left ⊕ AP (RC S u)) : GC K (M := M) (SumR OpR APR x) :=
  ask (R := SumR OpR APR) x

/-- The experiment as a game on the check hash; measurements of the database are dropped. -/
noncomputable def toG : ∀ x : EQ K RR M, GC K (M := M) (ER K x)
  | .inl (.inl (.inl (.act I))) => gcallC K (.inl (.act I))
  | .inl (.inl (.inl (.query q))) => gcallC K (.inl (.query (q.left H)))
  | .inl (.inl (.inr x)) => gcallC K (.inr x)
  | .inl (.inr _) => pure ∅
  | .inr (.inl q) => pure (H q)
  | .inr (.inr q) => pure (g q)

def wMeas : EQ K RR M → ℕ
  | .inl (.inr _) => 1
  | _ => 0

def wQry : EQ K RR M → ℕ
  | .inl (.inl (.inl (.query _))) => 1
  | _ => 0

theorem sim_toG {c : EProg K RR M α} (h : c.Cost (wMeas K) 0) (L) :
    c.sim (eK K H g) L = (c.subst (toG K H g)).sim co L := by
  rw [sim_subst]
  refine sim_congr_cost ?_ h rfl L
  rintro ((((I | q) | x) | f) | q | q) L e
  all_goals first | rfl | (simp [wMeas] at e; done) | simp [toG, gcallC, eK]

theorem cost_toG {c : EProg K RR M α} {n} (h : c.Cost (wQry K) n) :
    (c.subst (toG K H g)).Cost (weight 1 fun _ => 0) n := by
  refine Cost.subst ?_ h
  rintro ((((I | q) | x) | f) | q | q)
  all_goals first | exact Cost.ask _ | exact .pure _ _

/-- The tag hash that the answer to a query depends on. -/
def srcT : Q S QR → Option (Grp S u)
  | .inl (.ht kid t) => (K.idx kid).map (·, t)
  | .inl (.h2 kid t ..) => (K.idx kid).map (·, t)
  | _ => none

variable (Z : Outs S u) (η₁ : Tri S u → S.H.R1) (G : Syms S u) (i : Fin u)

theorem fixd_congr (sh) {η η' : Grp S u → S.H.RT} (q : Q S QR)
    (h : ∀ a, srcT K q = some a → η a = η' a) :
    fixd (RR := RR) K Z (η, η₁) sh q = fixd K Z (η', η₁) sh q := by
  rcases q with (_ | _ | _ | ⟨kid, t⟩ | _ | ⟨kid, t, _⟩) | _
  all_goals try rfl
  all_goals
    simp only [fixd, srcT] at h ⊢
    cases e : K.idx kid
    · rfl
    · have := h _ (by rw [e]; rfl)
      simp only [Option.map_some, Option.bind_some]
      first | exact congrArg some this | (congr 1; rw [this])

theorem eask_congr {fx fx' : Part (R S RR)} (q : Q S QR) (h : fx q = fx' q) :
    eask (M := M) K fx q = eask K fx' q := by
  rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp only [eask, h]

theorem local_exec (x : WX S u RR M) (T) :
    LocalIn (fun η => (exec K Z (η, η₁) G i x T).subst (toG K H g)) (wη x) := by
  have cst : ∀ x : WX S u RR M, (∀ η η', exec K Z (η, η₁) G i x T = exec K Z (η', η₁) G i x T) →
      (∀ η, (exec K Z η G i x T).Cost (wQry K) 0) →
      LocalIn (fun η => (exec K Z (η, η₁) G i x T).subst (toG K H g)) 0 := fun x e hc => by
    rw [funext fun η => congrArg (subst (toG K H g)) (e η (Classical.arbitrary _))]
    exact .const (cost_toG K H g (hc _))
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (a | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩)
  · exact cst _ (fun _ _ => rfl) fun _ => (Cost.ask _).map _
  · refine .query (fun η => (laid K (fixd K Z (η, η₁) (Shown G s)) q).left H)
      (fun w => (q.at' w).bind (srcT K)) (fun _ => pure ((), T)) 0 (fun η η' C w h => ?_)
      (fun η C w => congrArg (·.bind (srcT K)) (q.keeps _ w)) (.pure _ _)
    exact q.reads _ _ w fun c e => by rw [fixd_congr K Z η₁ _ c fun a ha => h a (by simp [e, ha])]
  · refine .of_dep (srcT K q) (fun η η' h => ?_) fun η => cost_toG K H g
      ((cost_eask K (fun _ => rfl) (fun _ => le_rfl) _ _).map _)
    simp only [exec, eask_congr K q (fixd_congr K Z η₁ _ q h)]
  · exact (LocalIn.get a).map (·, T)
  · refine cst _ (fun _ _ => rfl) fun _ => ?_
    simp only [exec]
    split_ifs
    · exact (Cost.ask _).map _
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact cst _ (fun _ _ => rfl) fun _ => (Cost.ask _).map _
  · exact .const (.sample _ _ _ fun _ => .pure _ _)
  · refine cst _ (fun _ _ => rfl) fun _ => ?_
    simp only [exec]
    split
    · exact (Cost.ask _).map _
    · exact .pure _ _

theorem meas_exec (η) (x : WX S u RR M) (T) : (exec K Z η G i x T).Cost (wMeas K) 0 := by
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (a | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩)
  iterate 2 exact (Cost.ask _).map _
  · exact (cost_eask K (fun _ => rfl) (fun _ => le_rfl) _ _).map _
  all_goals simp only [exec]
  all_goals first | exact .pure _ _ | exact (Cost.ask _).map _ | exact .sample _ _ _ fun _ => .pure _ _ |
    (split <;> first | exact .pure _ _ | exact (Cost.ask _).map _)

variable {B : Adv S u RR M α} {T qE qV : ℕ}

theorem meas_upTo (η w k) : (upTo K Z η G i w B k).Cost (wMeas K) 0 :=
  (Cost.sim (w := fun _ => 0) (meas_exec K Z _ i η) (Cost.zero _) _).map _

theorem local_upTo (hB : Bounded B T qE qV) (w k) :
    LocalIn (fun η => (upTo K Z (η, η₁) G i w B k).subst (toG K H g)) (T + qE + qV) := by
  simp only [upTo, subst_map, subst_sim]
  exact (LocalIn.sim (local_exec K H g Z η₁ _ i) (cost_stopAt' w (cost_η K hB) k) _).map _

/-- The suite has tags (`e ≠ 0`), and two distinct entries among the first `m` of the list have the same valid tag
hash. -/
def Clash (η : Grp S u → S.H.RT) (m : ℕ) (l : List (Grp S u)) : Prop :=
  S.P.e ≠ 0 ∧ ∃ a ∈ l.take m, ∃ b ∈ l.take m, a ≠ b ∧ S.H.toH (η a) ≠ none ∧
    S.H.toH (η a) = S.H.toH (η b)

open Classical in
theorem clash_le {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) {c : (Grp S u → S.H.RT) → EProg K RR M β}
    {n : ℕ} (hm : ∀ η, (c η).Cost (wMeas K) 0) (hc : LocalIn (fun η => (c η).subst (toG K H g)) n)
    (l : β → List (Grp S u)) (m : ℕ) :
    Ex (PMF.uniformOfFintype _) (fun η => wp ((c η).sim (eK K H g) [])
      (Quantum.out fun o => if Clash η m (l o.1) then 1 else 0) (start _ _)) ≤
      8 * ((n + m : ℕ) : ℝ≥0∞) ^ 3 * εT := by
  by_cases he : S.P.e = 0
  · refine ex_le_of_le _ fun η _ => (wp_mono _ (g := fun _ φ => 0 * nsq φ) (fun o φ => ?_) _).trans ?_
    · simp [Quantum.out, Clash, he]
    · rw [wp_const_mul]; simp
  have hκ : ∀ (_ : Grp S u) h, Pr (PMF.uniformOfFintype S.H.RT) (S.H.toH · = some h) ≤ εT := by
    intro _ h
    let j : Fin S.P.e := ⟨0, Nat.pos_of_ne_zero he⟩
    exact le_trans (Privacy.Pr_mono _ fun r _ e => ⟨h, e, by simp⟩)
      (hS.h (Pi.single j 1) (h j) (by simp))
  have m1 : ∀ η, Mean _ _ := fun η => mean_law ((c η).subst (toG K H g))
    (g := fun b => if Clash η m (l b) then 1 else 0) (fun _ => by split_ifs <;> simp) []
  have m2 := tendsto_ex (PMF.uniformOfFintype (Grp S u → S.H.RT)) (fun D η => ex_le_of_le _
    fun C _ => ex_le_of_le _ fun _ _ => by split_ifs <;> simp) m1
  refine le_trans (le_of_eq (ex_congr _ fun η _ => ?_)) (le_of_tendsto' m2 fun D => ?_)
  · rw [law_eq_cval, sim_toG K H g (hm η)]; rfl
  · rw [Hidden.ex_comm]
    refine ex_le_of_le _ fun C _ => le_trans (ex_mono _ fun η _ => ?_)
      (hc.coll (f := fun _ => S.H.toH) hκ id tabP C l m)
    rw [← pr_eq_ex, lawAt, Privacy.Pr_map]
    exact Privacy.Pr_mono _ fun o _ h => h.2

end Sylvanite.Suite.QPrf
