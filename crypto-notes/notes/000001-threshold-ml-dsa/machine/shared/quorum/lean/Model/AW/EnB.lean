import Model.AW.EnA
import Model.PB.Alg
/-! The steps outside phases. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab batchDraw form FKey.kr wsOf
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {u : Us N} {lt : Lt N}

theorem step_hash (x) : StepAt E k n u lt (.hash x) := fun τ s r ρ h f g c => by
  simp only [funS, funG, eta, E_run_map]
  split
  · next l =>
    rw [rv_map]; simp only [askH, run, E_bind, E_pure]
    exact own_le h l _ _ (fun _ => c.one _) fun y τ' tb q => c.le _ _ _ _ _ q
  · next l =>
    rw [rv_down]; simp only [funL, funG, E_run_map, rv_ret]
    exact off_le (T := askH x) ⟨l, fun _ => trivial⟩ (fun _ => c.one _) h.off fun a τ' ρ' e _ p q => c.le _ _ _ _ _ (h.ext e p q)
theorem Rel.bnd {τ s r ρ} (h : Rel E k u lt τ s r ρ) {b c} (e : cx k u r b = some c) : c.m < r.shs.length ∧ b < r.h.bats.length :=
  ⟨(h.ok b _ (cx_some.1 e).2.1).1, (List.getElem?_eq_some_iff.1 (cx_some.1 e).1).1⟩
theorem step_kg (q) : StepAt E k n u lt (.kg q) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]; simp only [funS, funL, funG, run, E_bind, E_pure, rv_ret]
  refine E_mono_supp fun x hx => c.le _ _ _ _ _ ?_
  have a := kr_supp hx
  exact h.next rfl rfl rfl rfl (fun b y e => cx_keep e rfl rfl rfl (a.2.1 (h.w (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt (h.bnd e).1))))) a.2.2
    h.bats (fun b => by rw [h.rd, cx_bat, cx_bat]) h.ok (fun _ => a.1) h.C h.f1
theorem step_share (f' C a) : StepAt E k n u lt (.share f' C a) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]; simp only [funS, funL, funG]
  split
  · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _
  · next q =>
    have q : r.h.kr.w.isSome ∧ r.shs.length < N ∧ f' ≤ 63 ∧ C.length ≤ f' ∧ ∀ c ∈ C, c.val < 128 := Classical.not_not.1 q
    rw [if_neg (not_not_intro q)]
    simp only [run, E_pure, rv_ret]
    refine c.le _ _ _ _ _ (h.next rfl rfl rfl rfl (fun b y e => cx_keep e rfl rfl (List.getElem?_append_left (h.bnd e).1) rfl) (fun _ => id)
      h.bats (fun b => by rw [h.rd, cx_bat, cx_bat]) (fun b x e => ⟨?_, (h.ok b x e).2⟩) (fun _ => q.1) ⟨by simp only [h.C.1, h.C.2], by simp [h.C.2]⟩ h.f1)
    have := (h.ok b x e).1
    simp only [List.length_append]; omega
theorem lift_K (r : StS) : (lift lt r).h.bats.map (·.K) = r.h.bats.map (·.K) ∧ (lift lt r).h.bats.length = r.h.bats.length :=
  ⟨List.ext_getElem? fun i => by simp only [List.getElem?_map, lift_get, Option.map_map]; rfl, List.length_mapIdx⟩
theorem ws_onT (B : HBat) (t) : wsOf E k (onT B t) = wsOf E k B := by unfold wsOf; rfl
theorem step_sample (f' H xk) : StepAt E k n u lt (.sample f' H xk) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]; simp only [funS, funL, funG, (lift_K r).1, (lift_K r).2]
  split
  · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _
  · next q =>
    have q : SampleOk n f' 32 r.h.kr H (r.h.bats.map (·.K)) ∧ r.h.bats.length < N := Classical.not_not.1 q
    rw [if_neg (not_not_intro q)]
    simp only [run, E_bind, E_pure, rv_ret]
    refine E_mono _ fun d => Rat.le_trans (le_of_eq' ?_) (c.le _ τ _ _ _ (h.next rfl rfl rfl rfl
      (fun b y e => cx_keep e (List.getElem?_append_left (h.bnd e).2) rfl rfl rfl) (fun _ => id) (by simp [h.bats]) (fun b => ?_)
      (fun b x e => ?_) h.w h.C fun B m => ?_))
    · rw [← ws_onT ⟨f', 32, H, xk, d, ltAt (fun _ _ => 0) _⟩ (ltAt lt r.h.bats.length)]
      simp only [lift, List.mapIdx_concat, onT]
    · show s.rd b = _
      rw [h.rd, cx_bat, cx_bat]
      cases e : r.rd b with
      | none => simp only [Option.map_none, Option.bind_fun_none]
      | some x => obtain ⟨-, B, a, -⟩ := h.ok b x e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]
    · obtain ⟨p, B, a, o⟩ := h.ok b x e
      exact ⟨p, B, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, o⟩
    · exact (List.mem_append.1 m).elim (h.f1 B) fun m => by rw [List.mem_singleton.1 m]; exact q.1.1
theorem ok_onT {V : Views} {B : HBat} {t} (h : V.Ok (onT B t)) : V.Ok B := ⟨h.sets, h.vt, h.ins, h.fit, h.zero⟩
theorem step_ready (b m d V) : StepAt E k n u lt (.ready b m d V) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]; simp only [funS, funL, funG, lift_get, show (lift lt r).shs = r.shs from rfl]
  cases hB : r.h.bats[b]? with
  | none => simp only [Option.map_none, E_run_fail]; exact Rat.le_refl
  | some B =>
  cases hF : r.shs[m]? with
  | none => simp only [Option.map_some, E_run_fail]; exact Rat.le_refl
  | some F =>
  simp only [Option.map_some]
  split
  · next q =>
    have q0 : r.rd b = none := q.1
    rw [if_pos ⟨q0, ok_onT q.2.1, q.2.2⟩]
    simp only [run, E_pure, rv_ret]
    refine c.le _ _ _ _ _ (h.next rfl rfl rfl rfl (fun b' y e => cx_keep e rfl (if_neg fun w => ?_) rfl rfl) (fun _ => id) h.bats (fun b' => ?_)
      (fun b' x e => ?_) h.w h.C h.f1)
    · have := (cx_some.1 e).2.1; rw [w, q0] at this; cases this
    · rw [cx_bat]; simp only [E2E.upd]; split
      · next w => rw [w, h.bats, List.getElem?_map, hB]; rfl
      · rw [h.rd, cx_bat]
    · simp only [E2E.upd] at e; split at e
      · next w => cases e; exact ⟨(List.getElem?_eq_some_iff.1 hF).1, B, w ▸ hB, ok_onT q.2.1⟩
      · exact h.ok b' x e
  · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _
theorem form_onT (V : Views) (B : HBat) (t i key) {w : What} (a : w.flat) (b : w.low) :
    form E (V.out k (onT B t) i) key w = form E (V.out k B i) key w := PB.form_low E key (out_lo V B t i).1 (out_lo V B t i).2 w a b
theorem step_lin (b i w) : StepAt E k n u lt (.lin b i w) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]
  cases b with
  | none =>
    simp only [funS, funL, funG]
    split
    · next q =>
      rw [if_pos (show LinOk k r none w ∧ r.shs ≠ [] from ⟨by cases w <;> exact q.1, q.2⟩)]
      simp only [run, E_pure, rv_ret]; exact c.le _ _ _ _ _ h
    · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _
  | some b =>
    simp only [funS, funL, funG, lift_get, show (lift lt r).rd = r.rd from rfl]
    cases r.h.bats[b]? with
    | none => simp only [Option.map_none, E_run_fail]; exact Rat.le_refl
    | some B =>
    cases r.rd b with
    | none => simp only [Option.map_some, E_run_fail]; exact Rat.le_refl
    | some x =>
    simp only [Option.map_some]
    split
    · next q =>
      rw [if_pos (show LinOk k r (some b) w by cases w <;> exact q), form_onT _ B _ _ _ (by cases w <;> first | rfl | exact q.elim)
        (by cases w <;> first | trivial | exact q.elim)]
      simp only [run, E_pure, rv_ret]; exact c.le _ _ _ _ _ h
    · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _

end E2E.AW.En
