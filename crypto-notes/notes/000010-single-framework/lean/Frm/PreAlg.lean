import Frm.PreAlgFill
import Frm.PreGen
namespace Frm.Pre
open Skel Skel.Dist Comp Classical
variable {Pt Pb In X Out K HX HY : Type}

/-- The plain scheme: draw a presignature, then finish it. -/
def Two.alg (F : Two X Pb Unit In Out HX HY) : Alg X Pb In Out HX HY :=
  ⟨F.gen, F.pub, fun k m => .coin (F.pre k) fun z => F.fin k z.1 z.2 m⟩
/-- It answers pre itself, and calls the algorithm at fin. -/
noncomputable def algStep (_ : Unit) : QA Pt In HX → Prog (FA Pt In HX) (FC Pt Pb In Out HY) (QC Pt Pb Unit In Out HY × Unit)
  | .hash x => .ask (.hash x) fun a => match a with | .y y => .ret (.y y, ()) | _ => Prog.fail
  | .appr => .ask .appr fun a => match a with | .appr l => .ret (.appr l, ()) | _ => Prog.fail
  | .pub => .ask .pub fun a => match a with | .pub p => .ret (.pub p, ()) | _ => Prog.fail
  | .give i => .ask (.give i) fun _ => .ret (.unit, ())
  | .pre _ => .ret (.part (), ())
  | .fin _ m => .ask (.eval m) fun a => match a with | .out o => .ret (.out o, ()) | _ => Prog.fail
noncomputable def simAlg (Pt Pb In Out HX HY : Type) :
    Simu (QA Pt In HX) (QC Pt Pb Unit In Out HY) (FA Pt In HX) (FC Pt Pb In Out HY) := ⟨Unit, (), algStep⟩

section
variable (A : Alg K Pb In Out HX HY) (P : Pol Pt) (o : Bool) (uY : List HY)
noncomputable def aS : Step (Ev.FS K Pt In HX HY) (FA Pt In HX) (FC Pt Pb In Out HY) := (A.res P o uY).adv
noncomputable def iS : Step (Unit × Ev.FS K Pt In HX HY) (TQ Pt In HX) (TA Pt Pb Unit In Out HY) :=
  ((simAlg Pt Pb In Out HX HY).on (A.res P o uY)).sys.step
variable (k : K) (τ : Table HX HY) (l : List (Appr Pt In)) (g : List Pt)
theorem a_of (q) (G : FC Pt Pb In Out HY × Ev.FS K Pt In HX HY → Rat) : (aS A P o uY (k, τ, l, g) q).E G =
    (Ev.sS A P o uY (k, τ, l, g) (.inr q)).E fun r => match r.1 with | .inr c => G (c, r.2) | .inl _ => 0 :=
  (sys_inr (A.res P o uY) (k, τ, l, g) q fun r => match r.1 with | .inr c => G (c, r.2) | .inl _ => 0).symm
variable (G : TA Pt Pb Unit In Out HY × (Unit × Ev.FS K Pt In HX HY) → Rat)
theorem i_hon (q) : (iS A P o uY ((), (k, τ, l, g)) (.inl q)).E G =
    (Ev.sS A P o uY (k, τ, l, g) (.inl q)).E fun r => match r.1 with | .inl b => G (.inl b, ((), r.2)) | .inr _ => 0 :=
  (sys_inl ((simAlg Pt Pb In Out HX HY).on (A.res P o uY)) ((), (k, τ, l, g)) q G).trans
    ((E_map (fun r => (r.1, (((), r.2) : Unit × Ev.FS K Pt In HX HY))) ((A.res P o uY).hon (k, τ, l, g) q) _).trans
      (sys_inl (A.res P o uY) (k, τ, l, g) q fun r => match r.1 with | .inl b => G (.inl b, ((), r.2)) | .inr _ => 0).symm)
theorem i_adv (q) : (iS A P o uY ((), (k, τ, l, g)) (.inr q)).E G =
    ((algStep () q).run (aS A P o uY) (k, τ, l, g)).E fun r => G (.inr r.1.1, (r.1.2, r.2)) :=
  (sys_inr ((simAlg Pt Pb In Out HX HY).on (A.res P o uY)) ((), (k, τ, l, g)) q G).trans
    (E_wrap algStep (aS A P o uY) () (k, τ, l, g) q fun r => G (.inr r.1, r.2))
end

variable (F : Two X Pb Unit In Out HX HY) (P : Pol Pt) (uY : List HY)
abbrev Lazy (Pt In X HX HY : Type) := GSt Pt Unit In X HX HY × List Nat
noncomputable def fill (m : Lazy Pt In X HX HY) : Dist (GSt Pt Unit In X HX HY) :=
  (fillS (F.pre m.1.k) m.1.slot m.2).map fun sl => { m.1 with slot := sl }
def ARel (m : Lazy Pt In X HX HY) (s : Unit × Ev.FS X Pt In HX HY) (c : Rat) : Prop :=
  c = 0 ∧ s = ((), (m.1.k, m.1.τ, m.1.appr, m.1.given)) ∧ m.2.Nodup ∧ ∀ j, m.1.slot j ≠ none → j ∈ m.1.used

theorem alg_step (hl : ∀ j k, F.leaf j k = k) (m s c q) (h : ARel m s c) (f : TA Pt Pb Unit In Out HY × GSt Pt Unit In X HX HY → Rat) (f') (hT : Test f')
    (hf : ∀ a m t c, ARel m t c → (fill F m).E (fun u => f (a, u)) ≤ f' (a, t) + c) :
    (fill F m).E (fun u => (sS F P uY u q).E f) ≤ (iS F.alg P true uY s q).E f' + c := by
  obtain ⟨⟨k, τ, l, g, b, us⟩, u⟩ := m
  obtain ⟨rfl, rfl, hn, hb⟩ := h
  have H : ∀ a τ' l' g' b' us' u', u'.Nodup → (∀ j, b' j ≠ none → j ∈ us') →
      (fillS (F.pre k) b' u').E (fun sl => f (a, ⟨k, τ', l', g', sl, us'⟩)) ≤ f' (a, ((), (k, τ', l', g'))) := fun a τ' l' g' b' us' u' n w => by
    have := hf a (⟨k, τ', l', g', b', us'⟩, u') _ 0 ⟨rfl, rfl, n, w⟩
    rw [Rat.add_zero] at this
    exact Rat.le_trans (le_of_eq' (E_map _ _ fun u => f (a, u)).symm) this
  have nn : ∀ q, 0 ≤ (iS F.alg P true uY ((), (k, τ, l, g)) q).E f' := fun q => E_nonneg _ fun r => (hT r).1
  rw [Rat.add_zero]
  refine Rat.le_trans (le_of_eq' (E_map _ _ fun u => (sS F P uY u q).E f)) ?_
  dsimp only at hn hb ⊢
  rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
  · simp only [s_hashL]; rw [E_comm, i_hon, Ev.s_hashL]; exact E_mono _ fun r => H _ _ _ _ _ _ _ hn hb
  · simp only [s_approve]; rw [i_hon, Ev.s_approve]; exact H _ _ _ _ _ _ _ hn hb
  · simp only [s_key]; rw [i_hon, Ev.s_key]; exact H _ _ _ _ _ _ _ hn hb
  · simp only [s_hashR]; rw [E_comm, i_adv]; simp only [algStep, E_ask]; rw [a_of, Ev.s_hashR]; simp only [E_ret]
    exact E_mono _ fun r => H _ _ _ _ _ _ _ hn hb
  · simp only [s_appr]; rw [i_adv]; simp only [algStep, E_ask]; rw [a_of, Ev.s_appr]; simp only [E_ret]; exact H _ _ _ _ _ _ _ hn hb
  · simp only [s_pub]; rw [i_adv]; simp only [algStep, E_ask]; rw [a_of, Ev.s_pub]; simp only [E_ret]; exact H _ _ _ _ _ _ _ hn hb
  · simp only [s_give]; rw [i_adv]; simp only [algStep, E_ask]; rw [a_of, Ev.s_give]; simp only [E_ret]; exact H _ _ _ _ _ _ _ hn hb
  · simp only [s_pre, hl]
    by_cases c : j ∈ u
    · rw [fill_pull _ _ c]
      refine Rat.le_trans (E_le_const _ Rat.le_refl fun sl _ => E_le_const _ Rat.le_refl fun z _ => ?_) (nn _)
      rw [if_neg (by simp [put])]; exact Rat.le_refl
    · by_cases w : b j = none
      · rw [i_adv]; simp only [algStep, E_ret]
        refine Rat.le_trans (E_mono_supp fun sl hs => ?_) (Rat.le_trans (le_of_eq' (E_fill_cons _ b j u
          fun sl => f (.inr (.part ()), ⟨k, τ, l, g, sl, us⟩)).symm) (H (.inr (.part ())) τ l g b us (j :: u) (List.nodup_cons.2 ⟨c, hn⟩) hb))
        rw [if_pos ((fill_off _ c hs).trans w)]; exact Rat.le_refl
      · refine Rat.le_trans (E_le_const _ Rat.le_refl fun sl hs => ?_) (nn _)
        rw [if_neg fun e => w ((fill_off _ c hs).symm.trans e)]; exact Rat.le_refl
  · by_cases c : j ∈ u
    · rw [fill_pull _ _ c]
      have e : ∀ sl z, (sS F P uY ⟨k, τ, l, g, put sl j (some z), us⟩ (.inr (.fin j m))).E f = if j ∉ us ∧ P.Signed true l m then
          ((F.fin k z.1 z.2 m).run (lazy uY) τ).E fun r => f (.inr (.out r.1), ⟨k, r.2, l, g, put sl j (some z), j :: us⟩) else 0 :=
        fun sl z => s_fin F P uY _ f j m (by simp [put])
      simp only [e]
      by_cases w : j ∉ us ∧ P.Signed true l m
      · simp only [if_pos w]
        rw [E_comm, i_adv]; simp only [algStep, E_ask]; rw [a_of, Ev.s_eval, if_pos w.2]; simp only [E_ret, Two.alg, E_coin]
        refine E_mono _ fun z => ?_
        rw [E_comm]
        refine E_mono _ fun r => Rat.le_trans (le_of_eq' (fill_put (F.pre k) b (some z) (hn.not_mem_erase (a := j))
          fun sl => f (.inr (.out r.1), ⟨k, r.2, l, g, sl, j :: us⟩)).symm) (H _ _ _ _ _ (j :: us) _ (hn.erase j) fun i hi => ?_)
        by_cases y : i = j
        · exact y ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hb i (by simpa [put, y] using hi))
      · simp only [if_neg w]
        exact Rat.le_trans (E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => Rat.le_refl) (nn _)
    · refine Rat.le_trans (E_le_const _ Rat.le_refl fun sl hs => ?_) (nn _)
      cases y : sl j with
      | none => exact le_of_eq' (s_fin0 F P uY _ f j m y)
      | some z =>
        rw [s_fin F P uY _ f j m y, if_neg fun w => w.1 (hb j (by rw [← fill_off _ c hs, y]; simp))]; exact Rat.le_refl

/-- **With no public part and one distribution for all numbers, the scheme with presignatures realizes the plain scheme** that draws a presignature and finishes it. -/
theorem pre_alg (hl : ∀ j k, F.leaf j k = k) : Realizes 0 (preRes F P uY) (simAlg Pt Pb In Out HX HY) (F.alg.res P true uY) := by
  refine le_ghost (R := preRes F P uY) (R' := (simAlg Pt Pb In Out HX HY).on (F.alg.res P true uY)) (fill F) ARel 0 (fun _ => True)
    (fun _ _ _ h => by rw [h.1]; exact Rat.le_refl) (fun _ _ _ => trivial) (fun f f' _ h => ?_)
    fun m s c q h f f' _ hT hf => alg_step F P uY hl m s c q h f f' hT hf
  rw [Rat.add_zero]
  refine Rat.le_trans (le_of_eq' (E_map (fun k => ({ k := k } : GSt Pt Unit In X HX HY)) F.gen f)) (Rat.le_trans (E_mono _ fun k => ?_)
    (le_of_eq' ((E_map (fun s => (((), s) : Unit × Ev.FS X Pt In HX HY)) (F.alg.res P true uY).init f').trans
      (E_map (fun k => ((k, [], [], []) : Ev.FS X Pt In HX HY)) F.gen _)).symm))
  have := h ({ k := k }, []) ((), (k, [], [], [])) 0 ⟨rfl, rfl, List.nodup_nil, fun _ e => absurd rfl e⟩
  rw [Rat.add_zero] at this
  exact Rat.le_trans (le_of_eq' ((E_map _ _ f).trans (E_pure _ _)).symm) this

end Frm.Pre
