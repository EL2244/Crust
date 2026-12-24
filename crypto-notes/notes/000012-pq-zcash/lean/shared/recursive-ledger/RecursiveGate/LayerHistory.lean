import RecursiveGate.RunPoints
import RecursiveGate.WholeMessageLayer
import RecursiveGate.VerifierCut
/-! The history of the layer is the run that the interface reads. -/
set_option linter.deprecated false
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
open TowerProofs.ChildLayoutSteps (Cell)
variable {P : Hp} {ρ : Env} {B : ℕ → NodeText.Cu → Prop} {Ms : TowerProofs.Log Wi Cell} {O : P.Ok ρ B Ms} {N : WholeMessageStep.Lay} {x : N.X} {t u v e : Tw P}
theorem LayerHistory.imp {α ι} {p : M α} {h : ι → Prop} {Φ : ι → α → Prop} (k : ∀ i, h i → Wp ρ B p (Φ i)) : Wp ρ B p fun a => ∀ i, h i → Φ i a := fun s z i c => k i c s z
attribute [local irreducible] Wp
theorem wp_tie (a b) : Wp ρ B (tie a b) fun _ => vs ρ a = vs ρ b := (wp_need _).bind fun _ l => (wp_eqs (by simp [E.l, length_flatMap, of_decide_eq_true l])).mono fun _ h => by
  replace l := of_decide_eq_true l
  induction a generalizing b with
  | nil => cases b; rfl; cases l
  | cons y a i => cases b with
    | nil => cases l
    | cons z b => simp only [vk, flatMap_cons, E.l, cons_append, map_cons, cons.injEq] at h; exact congrArg₂ cons (by simp only [NodeText.ev, h]) (i b h.2.2.2 (Nat.succ.inj l))
theorem wp_cs (i : O.Inv N x t) (a n) : Wp ρ B (t.cs a n) fun l => vs ρ l = cns (O.hist t) a n := (wp_need _).bind fun _ l => .pure <| (map_R ..).trans <| R_cg fun j c => by
  have l : a + j < t.hs.length := by have := of_decide_eq_true l; omega
  have := (i.2 _ (getElem_mem l)).2
  simp only [cn, Hp.Ok.hist, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem l, Option.map_some, Option.getD_some]
  exact congrArg iF (T.ext (congrArg (·.a) this) (congrArg (·.b) this) (congrArg (·.c) this)).symm
theorem ms_eq (O : P.Ok ρ B Ms) (i n) : vs ρ (els (t.ms i) n) = Rn n (dE ((O.hist t).getD i default).1) := (map_R ..).trans <| R_cg fun j _ => (ev_el ..).trans <| congrArg (dE · j) <| by
  simp only [Tw.ms, Hp.Ok.hist, getD_eq_getElem?_getD, getElem?_map]; cases t.hs[i]? <;> rfl
theorem wp_rp (i : O.Inv N x t) (S dm) : ∀ (l : List Ln) a, Wp ρ B (t.rp (NodeText.sp S dm) (l.map (·.R)) a) fun r => vs ρ r = rp (O.hist t) S l a
  | [], _ => (wp_cs i ..).bind fun _ p => (wp_cs i ..).bind fun _ q => .pure ((vs_app ..).trans (congrArg₂ _ p q))
  | _ :: l, _ => (wp_cs i ..).bind fun _ p => (wp_rp i S dm l _).bind fun _ q => .pure ((vs_app ..).trans (congrArg₂ _ p q))
/-- steps keep the key and the history so far; the state is that of the last segment -/
theorem reach {m f} (a : O.St N x t m f u) (r : Relation.ReflTransGen (fun a b => ∃ m f, O.St N x a m f b) u e) (k) : e.k0 = t.k0 ∧ O.hist t ++ [(m, O.cl u.h)] <+: O.hist e ∧ ((O.hist e).map fun y => (y.2 0).lo).getLastD k = D4 ρ e.st := by
  have : ∀ {t m f u}, O.St N x t m f u → ((O.hist u).map fun y => (y.2 0).lo).getLastD k = D4 ρ u.st := fun s => by rw [s.2.2.2.1, map_append, map_singleton, getLastD_concat]; exact s.2.1.2
  induction r with
  | refl => exact ⟨a.2.2.1, a.2.2.2.1 ▸ prefix_rfl, this a⟩
  | tail _ s i => obtain ⟨_, _, s⟩ := s; exact ⟨s.2.2.1.trans i.1, s.2.2.2.1 ▸ i.2.1.trans (prefix_append ..), this s⟩
/-- the statement names the format -/
theorem z5 {R : RecursiveGate.Rg} {n : Nm} {xs} (h : vk ρ xs = n.x) (m z) (a : ∀ t ∈ [FrameRows.xr (gk m 5) (gk xs 5)], t.v ρ = 0) (b : (ms z).drop 4 = (vk ρ m).take 124) : R.lay.hd z = n.id := by
  have a := BitVec.xor_eq_zero_iff.1 ((v_xr ..).symm.trans (a _ (.head _))); rw [v_gk, v_gk, h] at a
  exact congrArg BitVec.toNat (.trans (by simpa [getElem?_take] using congrArg (·.getD 5 0) b) a)
end RecursiveGate
