import Sylvanite.Proof.Math.Quantum.PrfMean
import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
/-! The game with veiled points has the laws of R1' and R2. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  {K : Keys S u} (G : Syms S u) (Z : Outs S u) (η : Eta S u) (H : ∀ q, R S RR q)

variable (K) in
/-- The whole function, from its parts. -/
def whole (C : HC S u → S.H.Dig) : ∀ q, R S RR q := joinC K C (joinT K η.1 (join1 K η.2 H))

theorem fixd_getD (sh) (C) (c : Q S QR) :
    (fixd K Z η sh c).getD (joinC K C H c) = patched K Z sh (whole K η H C) c := by
  rcases c with (_ | _ | ⟨kid, t, x⟩ | ⟨kid, t⟩ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _ <;>
    try rfl
  · simp only [fixd, patched, whole, joinC, joinT, join1]; cases K.idx kid <;> rfl
  · simp only [fixd, patched, whole, joinC, joinT, join1]; cases K.idx kid <;> rfl
  · obtain e | ⟨i, e⟩ := (K.idx kid).eq_none_or_eq_some
    · simp only [fixd, patched, e]; rfl
    · have e₁ : whole K η H C (.inl (.ht kid t)) = η.1 (i, t) := by
        simp only [whole, joinC, joinT, e]; rfl
      have e₂ : whole K η H C (.inl (.h1 kid t x)) = η.2 (i, t, x) := by
        simp only [whole, joinC, joinT, join1, e]; rfl
      simp only [fixd, patched, e, Option.bind]
      rw [e₁, e₂]
      split_ifs <;> rfl

theorem whole_hc (hK : K.kid.Injective) (C) (x : Sess S u) (c) :
    whole K η H C (hcIn K x c) = C (x.pt c) := by
  simp only [whole, hcIn, joinC, K.idx_kid hK]; rfl

theorem whole_ht (hK : K.kid.Injective) (C) (g : Grp S u) :
    whole K η H C (.inl (.ht (K.kid g.1) g.2)) = η.1 g := by
  simp only [whole, joinC, joinT, K.idx_kid hK]; rfl

variable [DecidableEq QR]

theorem whole_update (hK : K.kid.Injective) (C) (x : Sess S u) (c) (d : S.H.Dig) :
    whole K η H (Function.update C (x.pt c) d) = Function.update (whole K η H C) (hcIn K x c) d := by
  funext q
  by_cases e : q = hcIn K x c
  · subst e
    exact (whole_hc η H hK _ x c).trans ((Function.update_self ..).trans
      (Function.update_self (β := R S RR) (hcIn K x c) d _).symm)
  refine Eq.trans ?_ (Function.update_of_ne (β := R S RR) e d _).symm
  rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c'⟩ | _) | _ <;> try rfl
  simp only [whole, joinC]
  cases h : K.idx kid with
  | none => rfl
  | some i =>
    refine Function.update_of_ne (fun h' => e ?_) _ _
    simp only [Sess.pt, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h'
    rw [hcIn, K.kid_idx h]

theorem laid_σ (sh) (q : Query (R S RR) M) (C) :
    ((laid K (fixd K Z η sh) q).left H).σ C = q.σ (patched K Z sh (whole K η H C)) :=
  congrArg q.σ (funext (fixd_getD Z η H sh C))

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

theorem step_real (hK : K.kid.Injective) (x : WX S u RR M) (t : Ket M.W × (HC S u → S.H.Dig)) :
    (((toVeil K G Z η H x).subst (meaning K G Z η H).real).run (stepAt id tabP) t).map
      (fun o => (o.1, o.2.1, whole K η H o.2.2, [])) =
      wstep K G Z false x (t.1, whole K η H t.2, []) := by
  obtain ⟨ψ, C⟩ := t
  have key := fixd_getD (K := K) Z η H (fun g => Correct G g.1) C
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | _ | _ | _ | ⟨_, x, c⟩ | ⟨_, x⟩ | ⟨x, c⟩)
  · simp [toVeil, vcall, Veil.real, Veil.gop, stepAt, opAt, wstep, PMF.map_comp, Function.comp_def]
  · simp [toVeil, vcall, Veil.real, Veil.gop, stepAt, opAt, wstep, PMF.pure_map, meaning, laid_σ,
      seenBy]
  · simp only [wstep, seenBy, Bool.false_eq_true, if_false, ← key, toVeil]
    rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _
    iterate 4 exact PMF.pure_map ..
    rotate_right
    · exact PMF.pure_map ..
    · simp only [vask, joinC]
      cases K.idx kid <;>
        simp [vcall, Veil.real, Veil.gop, stepAt, tabP, PMF.pure_map, fixd]
    · simp [vask, vcall, Veil.real, Veil.gop, stepAt, tabP, PMF.pure_map, meaning, joinC]
  · simp [toVeil, wstep, world, PMF.pure_map, whole_ht η H hK]
  · simp [toVeil, wstep, world, PMF.pure_map]
  · simp [toVeil, wstep, world, PMF.pure_map]
  · simp [toVeil, wstep, world, PMF.pure_map]
  · simp [toVeil, vcall, Veil.real, Veil.gop, stepAt, tabP, wstep, world, PMF.pure_map,
      whole_hc η H hK]
  · simp [toVeil, vcall, Veil.real, Veil.gop, stepAt, tabP, wstep, world, PMF.pure_map, hcTrue,
      whole_hc η H hK, meaning]
    rfl
  · simp [toVeil, vcall, Veil.real, wstep, world, PMF.pure_map]

theorem lawAt_real (hK : K.kid.Injective) (B : Adv S u RR M α) (C) :
    lawAt ((vgame K G Z η H B).subst (meaning K G Z η H).real) C =
      gameAt K G Z false B (whole K η H C) := by
  rw [gameAt_eq, lawAt, vgame, subst_map, run_map, subst_subst, run_subst,
    ← run_map_state' (fun t : Ket M.W × (HC S u → S.H.Dig) => (t.1, whole K η H t.2, []))
      (step_real G Z η H hK) (wired K B) (M.init, C), PMF.map_comp, PMF.map_comp]
  rfl

theorem step_ideal (hK : K.kid.Injective) (x : WX S u RR M)
    (t : Veiled S u × Ket M.W × (HC S u → S.H.Dig)) :
    (compose (fun x T => (toVeil K G Z η H x).sim Veil.ideal T) (stepAt id tabP) x t).map
      (fun o => (o.1, o.2.2.1, whole K η H o.2.2.2, o.2.1)) =
      wstep K G Z true x (t.2.1, whole K η H t.2.2, t.1) := by
  obtain ⟨T, ψ, C⟩ := t
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | _ | _ | _ | ⟨_, x, c⟩ | ⟨_, x⟩ | ⟨x, c⟩)
  · simp [compose, toVeil, vcall, Veil.ideal, Veil.gop, stepAt, opAt, wstep, PMF.map_comp,
      Function.comp_def]
  · simp [compose, toVeil, vcall, Veil.ideal, Veil.gop, stepAt, opAt, wstep, PMF.pure_map, laid_σ,
      seenBy]
  · simp only [compose, wstep, seenBy, if_true, ← fixd_getD (K := K) Z η H (Shown G s) C, toVeil]
    rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _
    iterate 4 exact (PMF.map_comp ..).trans (PMF.pure_map ..)
    rotate_right
    · exact (PMF.map_comp ..).trans (PMF.pure_map ..)
    · simp only [vask, joinC]
      cases K.idx kid <;>
        simp [vcall, Veil.ideal, Veil.gop, stepAt, tabP, PMF.pure_map, fixd]
    · simp [vask, vcall, Veil.ideal, Veil.gop, stepAt, tabP, PMF.pure_map, joinC]
  · simp [compose, toVeil, wstep, world, PMF.pure_map, whole_ht η H hK]
  · simp [compose, toVeil, wstep, world, PMF.pure_map]
  · simp [compose, toVeil, wstep, world, PMF.pure_map]
  · simp [compose, toVeil, wstep, world, PMF.pure_map]
  · simp [compose, toVeil, vcall, Veil.ideal, Veil.gop, stepAt, tabP, wstep, world, PMF.pure_map,
      whole_hc η H hK]
  · simp [compose, toVeil, vcall, Veil.ideal, wstep, world, PMF.map_comp, Function.comp_def]
  · simp only [compose, toVeil, vcall, sim_ask, Veil.ideal, wstep, world, PMF.pure_map]
    cases T.lookup x with
    | none => simp [PMF.pure_map]
    | some d =>
      simp [Veil.gop, stepAt, tabP, PMF.pure_map, whole_update η H hK]
      exact congrArg (fun F => PMF.pure ((), ψ, F, _)) (update_inst ..)

theorem lawAt_ideal (hK : K.kid.Injective) (B : Adv S u RR M α) (C) :
    (lawAt ((vgame K G Z η H B).sim Veil.ideal []) C).map Prod.fst =
      gameAt K G Z true B (whole K η H C) := by
  rw [gameAt_eq, lawAt, vgame, sim_map, run_map, sim_subst, run_sim,
    ← run_map_state' (fun t : Veiled S u × Ket M.W × (HC S u → S.H.Dig) =>
      (t.2.1, whole K η H t.2.2, t.1)) (step_ideal G Z η H hK) (wired K B) ([], M.init, C)]
  simp only [PMF.map_comp]
  rfl

/-- On a finite domain the mean is the expectation. -/
theorem _root_.Sylvanite.mean_fin {Q : Type} {R : Q → Type} [DecidableEq Q] [Fintype Q]
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {f : (∀ q, R q) → ℝ≥0∞} (hf : ∀ H, f H ≤ 1) :
    Mean f (Ex (PMF.uniformOfFintype _) f) :=
  Patch.mean (e := id) (J := fun η _ => η) ⟨fun _ _ _ => rfl, fun _ _ q h => absurd rfl (h q)⟩ hf
    fun η => by simp only [Mean, ex_const]; exact tendsto_const_nhds

theorem vval_eq (hK : K.kid.Injective) (veil : Bool) (B : Adv S u RR M α) {g : α → ℝ≥0∞}
    (hg : ∀ a, g a ≤ 1) : vval K G Z η H veil B g =
      Ex (PMF.uniformOfFintype (HC S u → S.H.Dig)) fun C =>
        Ex (gameAt K G Z veil B (whole K η H C)) g := by
  have le : ∀ C, Ex (gameAt K G Z veil B (whole K η H C)) g ≤ 1 := fun C =>
    ex_le_of_le _ fun a _ => hg a
  cases veil
  · rw [vval, if_neg (by simp), ← law_eq_cval]
    refine (mean_law _ hg []).unique ((mean_fin le).congr fun C => ?_)
    rw [Log.overlay_nil, lawAt_real G Z η H hK]
  · rw [vval, if_pos rfl, ← law_eq_cval]
    refine (mean_law _ (fun o : α × _ => hg o.1) []).unique ((mean_fin le).congr fun C => ?_)
    rw [Log.overlay_nil, ← lawAt_ideal G Z η H hK, ex_map]

variable (S u) in
abbrev HC' := (Grp S u × S.P.Ct) × (Fin S.P.nMain → S.P.F) × (Fin S.P.nGrp → S.P.F)

variable (K) in
def inC (p : HC' S u) : Q S QR := .inl (.hc (K.kid p.1.1.1) p.1.1.2 p.1.2 p.2.1 p.2.2)

omit [DecidableEq QR] in
theorem patchC (hK : K.kid.Injective) (d : S.H.Dig) :
    Patch (R := R S RR) (inC K) fun c => joinC K fun o => o.elim d c where
  on c H p := by simp only [inC, joinC, K.idx_kid hK]; rfl
  off c H q h := by
    rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | _) | _ <;> try rfl
    obtain e | ⟨i, e⟩ := (K.idx kid).eq_none_or_eq_some
    · simp only [joinC, e]; rfl
    · exact absurd (by rw [inC, K.kid_idx e]) (h (((i, t), ct), y, c))

theorem Clear.get {L : Log (Q S QR) (R S RR)} (h : Clear K L) :
    (∀ g, L.get (inT K g) = none) ∧ (∀ p, L.get (in1 K p) = none) ∧ ∀ p, L.get (inC K p) = none := by
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩ <;>
    refine List.dlookup_eq_none.2 fun hm => ?_ <;>
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hm
  · exact h _ hr g.1 rfl
  · exact h _ hr g.1 rfl
  · exact h _ hr g.1.1.1 rfl

theorem mean_vval (hK : K.kid.Injective) {L : Log (Q S QR) (R S RR)} (hL : Clear K L) (veil : Bool)
    (B : Adv S u RR M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun H => Ex (PMF.uniformOfFintype (Eta S u)) fun η =>
      vval K G Z η (L.overlay H) veil B g) (val K G Z veil B g L) := by
  classical
  have d : S.H.Dig := Classical.arbitrary _
  have m := (patch1 K hK).mean_iff.2 ((patchT K hK).mean_iff.2
    ((patchC hK d).mean_iff.2 (mean_val K G Z veil B hg L)))
  refine m.congr fun H => ?_
  simp only [← (patchC hK d).overlay hL.get.2.2, ← (patchT K hK).overlay hL.get.1,
    ← (patch1 K hK).overlay hL.get.2.1, vval_eq G Z _ _ hK veil B hg]
  rw [ex_unif_prod, Hidden.ex_comm]
  refine ex_congr _ fun a _ => ex_congr _ fun b _ => ?_
  rw [ex_unif_equiv (Equiv.piOptionEquivProd (β := fun _ : HC S u => S.H.Dig)).symm, ex_unif_prod]
  refine ((ex_const _ _).symm.trans (ex_congr _ fun d' _ => ex_congr _ fun c _ => ?_))
  congr 2

end Sylvanite.Suite.QPrf
