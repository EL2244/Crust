import Sylvanite.Proof.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Proof.Math.Quantum.LocalInst
/-! Quantum programs when the hash function is fixed, and the tables of a suite as one table. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q Y Y' σ σ' α : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}

/-- One call when the hash function is `H` and `g` answers the classical calls. -/
noncomputable def fixAt (H : ∀ q, R q) (g : ∀ y, σ → PMF (RY y × σ)) :
    ∀ x : Op R M ⊕ Y, Ket M.W × σ → PMF (SumR OpR RY x × (Ket M.W × σ))
  | .inl (.act I), s => (I.born s.1).map fun o => (o.1, o.2, s.2)
  | .inl (.query q), s => PMF.pure ((), s.1.perm (q.σ H), s.2)
  | .inr y, s => (g y s.2).map fun o => (o.1, s.1, o.2)

/-- A program with no classical call and at most one superposition query leaves the state of `g` alone. -/
theorem run_fixAt_silent (H : ∀ q, R q) (g : ∀ y, σ → PMF (RY y × σ))
    (g' : ∀ y, σ' → PMF (RY y × σ')) {c : Prog R M Y RY α} {n : ℕ}
    (hc : c.Cost (weight 1 fun _ => 2) n) (hn : n ≤ 1) (ψ s) (s' : σ') :
    c.run (fixAt H g) (ψ, s) = (c.run (fixAt H g') (ψ, s')).map fun o => (o.1, o.2.1, s) := by
  induction hc generalizing ψ with
  | pure a n => simp [PMF.pure_map]
  | sample p k n _ ih => simp only [run_sample, PMF.map_bind, ih _ hn]
  | query x k n _ ih =>
    rcases x with (I | q) | y
    · simp only [run_query, fixAt, PMF.bind_map, PMF.map_bind, Function.comp_def,
        ih _ (by omega)]
    · simp only [run_query, fixAt, PMF.pure_bind, ih _ (by omega)]
    · simp only [weight] at hn; omega

variable [DecidableEq Q] [∀ q, Nonempty (R q)] {hash : ∀ q, Comp Y RY (R q)} {H : ∀ q, R q}
  {g : ∀ y, σ → PMF (RY y × σ)}

theorem run_readAll_at (hg : ∀ q s, (hash q).run g s = PMF.pure (H q, s)) (l : List Q) (s : σ) :
    ∃ H', (readAll hash l).run g s = PMF.pure (H', s) ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' q (H q), by simp [readAll, hg, e], fun x hx => ?_⟩
    by_cases hq : x = q
    · subst hq; simp
    · rw [Function.update_of_ne hq]; exact h x ((List.mem_cons.1 hx).resolve_left hq)

theorem run_den_at (hg : ∀ q s, (hash q).run g s = PMF.pure (H q, s)) (c : Prog R M Y RY α)
    (s : σ) :
    (den hash c).run g s = (c.run (fixAt H g) (M.init, s)).map fun o => (o.1, o.2.2) := by
  rw [den, run_map, run_sim, PMF.map_comp]
  congr 2
  funext x ⟨ψ, s⟩
  rcases x with (I | q) | y
  · simp [compose, step, fixAt, PMF.map_comp, Function.comp_def]
  · obtain ⟨H', e, h⟩ := run_readAll_at hg M.D.toList s
    simp only [compose, step, fixAt, run_map, e, PMF.pure_map]
    rw [q.σ_congr fun x hx => h x (Finset.mem_toList.2 hx)]
  · simp [compose, step, fixAt, PMF.map_comp, Function.comp_def]

/-- Weights that do not count hash reads survive. -/
theorem cost_den {w : Y → ℕ} (hw : ∀ q, (hash q).Cost w 0) {c : Prog R M Y RY α} {n : ℕ}
    (hc : c.Cost (weight 0 w) n) : (den hash c).Cost w n := by
  have hr : ∀ l, (readAll hash l).Cost w 0 := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons q l ih => exact (hw q).bind (m := 0) fun _ => ih.bind (m := 0) fun _ => .pure _ _
  refine (Cost.sim (fun x s => ?_) hc _).map _
  rcases x with (I | q) | y
  exacts [Cost.coin _ _, (hr _).map _, (Cost.ask y).map _]

/-- A stateless challenger for the classical calls. -/
def underS (f : ∀ y, Comp Y' RY' (RY y)) : ∀ x : Op R M ⊕ Y, Prog R M Y' RY' (SumR OpR RY x)
  | .inl o => ask (Q := Op R M ⊕ Y') (R := SumR OpR RY') (.inl o)
  | .inr y => liftR (f y)

theorem readAll_subst (f : ∀ y, Comp Y' RY' (RY y)) (l : List Q) :
    (readAll hash l).subst f = readAll (fun q => (hash q).subst f) l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [readAll, ih]

theorem den_subst (f : ∀ y, Comp Y' RY' (RY y)) (c : Prog R M Y RY α) :
    (den hash c).subst f = den (fun q => (hash q).subst f) (c.subst (underS f)) := by
  simp only [den, subst_map, subst_sim, sim_subst]
  congr 2
  funext x ψ
  rcases x with (I | q) | y
  · rfl
  · simp [step, underS, readAll_subst]
  · simp [step, underS, sim_step_liftR]

theorem den_liftR_bind {β : Type} (c : Comp Y RY β) (k : β → Prog R M Y RY α) :
    den hash (liftR c >>= k) = c >>= fun b => den hash (k b) := by
  simp [den, sim_step_liftR]

omit [DecidableEq Q] [∀ q, Nonempty (R q)] in
theorem cost_underS {w : Y → ℕ} {w' : Y' → ℕ} {a : ℕ} {f : ∀ y, Comp Y' RY' (RY y)}
    (hf : ∀ y, (f y).Cost w' (w y)) {c : Prog R M Y RY α} {n : ℕ} (hc : c.Cost (weight a w) n) :
    (c.subst (underS f)).Cost (weight a w') n := by
  refine Cost.subst (fun x => ?_) hc
  rcases x with o | y
  · cases o <;> exact Cost.ask (w := weight a w') (R := SumR OpR RY') _
  · exact (hf y).liftR

end Quantum

/-- Two tables as one. -/
def Log.join {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Log Q R) (L' : Log Q' R') :
    Log (Q ⊕ Q') (SumR R R') :=
  L.map (fun e => ⟨.inl e.1, e.2⟩) ++ L'.map fun e => ⟨.inr e.1, e.2⟩

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Log Q R) (L' : Log Q' R')
@[simp] theorem Log.left_join : (L.join L').left = L := by
  induction L with
  | nil => induction L' with
    | nil => rfl
    | cons e L' ih => exact ih
  | cons e L ih => exact congrArg (e :: ·) ih
@[simp] theorem Log.right_join : (L.join L').right = L' := by
  induction L with
  | nil => induction L' with
    | nil => rfl
    | cons e L' ih => exact congrArg (e :: ·) ih
  | cons e L ih => exact ih
end

theorem out_join {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [DecidableEq Q']
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
    [∀ q, Fintype (SumR R R' q)] [∀ q, Nonempty (SumR R R' q)]
    (c : Comp (Q ⊕ Q') (SumR R R') α) (L : Log Q R) (L' : Log Q' R') :
    Sylvanite.out (unif (SumR R R')) c (L.join L') =
      (c.run (prodH (ro (unif R)) (ro (unif R'))) (L, L')).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR R R')) c (L.join L'))
  have e : (fun q => unif (SumR R R') (.inl q)) = unif R := by funext q; unfold unif; congr!
  have e' : (fun q => unif (SumR R R') (.inr q)) = unif R' := by funext q; unfold unif; congr!
  simp only [Log.left_join, Log.right_join, PMF.map_comp, e, e'] at h
  exact h

namespace Suite
variable {S : Suite} {α : Type}

def Logs.one (L : S.Logs) : Log S.Q S.R := L.1.join (L.2.1.join L.2.2)

theorem rom_eq_prodH : S.rom = prodH (ro (unif S.HR)) (prodH S.cl.ro S.pk.ro) := by
  funext q L; rcases q with q | q | q <;> rfl

theorem rom_out (c : S.M α) (L : S.Logs) :
    (c.run S.rom L).map Prod.fst = Sylvanite.out (unif S.R) c L.one := by
  have h := congrArg (PMF.map Prod.fst) (run_ro_split₃ (unif S.R) c L.one)
  simp only [Logs.one, Log.left_join, Log.right_join, PMF.map_comp] at h
  rw [rom_eq_prodH]
  exact h.symm

end Suite
end Sylvanite
