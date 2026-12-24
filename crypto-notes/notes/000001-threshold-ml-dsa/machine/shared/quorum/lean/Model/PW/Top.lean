import Model.PW.TopB
/-! funR does no better than the first dealer. -/
namespace E2E.PW.Tp
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local irreducible] work serve batchDraw baseLaw keyTab cellLaw prodF wsOf finish
variable (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat)

theorem step_hash (x : Bytes) : StepAt O E k n (.hash x) := fun s z h f f' hf _ => by
  simp only [funR, funH, askH, under_map, under_ask, under_ret, stT, wrap, deal, src0, run, E_map, E_bind, E_run_map, E_pure]
  exact hf _ _ _ h
theorem kr_keeps {s : KSt} {q r sh} (h : (k.kr E s q).Supp r) (e : s.e = some sh) : r.2.e = some sh := by
  have z : ∀ {x : KA × KSt}, ¬ (Dist.zero : Dist (KA × KSt)).Supp x := fun ⟨_, m, _⟩ => nomatch m
  cases q <;> simp only [FKey.kr] at h
  · split at h
    · exact absurd h z
    · obtain ⟨w, -, rfl⟩ := supp_map h; exact e
  · rw [if_neg fun c => by rw [e] at c; exact nomatch c.2] at h; exact absurd h z
  · split at h
    · split at h
      · exact absurd h z
      · rw [supp_pure h]; exact e
    · exact absurd h z
theorem step_kg (q : KQ) : StepAt O E k n (.kg q) := fun s z ⟨gx, gc, h⟩ f f' hf _ => by
  simp only [funR, funH, under_coin, under_ret, stT, wrap, deal, run, E_map, E_bind, E_run_map, E_pure, h.kr]
  refine E_mono_supp fun r hr => hf _ _ _ ⟨gx, gc, rfl, h.ret, h.msgs, h.phs, h.vw, h.bats, h.ok, h.rdy, fun φ m => ?_, h.cell, h.apart⟩
  obtain ⟨B, V, κ, a, e, p⟩ := h.ph φ m
  exact ⟨B, V, κ, a, e, p.sh, p.er, fun y hy => let ⟨c, sh, d, e'⟩ := p.y y hy; ⟨c, sh, kr_keeps E k hr d, e'⟩⟩
theorem get_left {α : Type} {l : List α} {b : Nat} {x : α} (h : l[b]? = some x) (l' : List α) : (l ++ l')[b]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem step_sample (f₀ K H xk) : StepAt O E k n (.sample f₀ K H xk) := fun s z ⟨gx, gc, h⟩ f f' hf h0 => by
  obtain ⟨t, cl⟩ := z
  dsimp only at h
  have eK : s.bats.map (·.K) = t.bats.map (·.K) := List.ext_getElem? fun b => by
    rw [List.getElem?_map, List.getElem?_map, h.bats]
    cases t.bats[b]? with
    | none => rfl
    | some B => simp only [Option.map_some]; split <;> rfl
  have len : s.bats.length = t.bats.length := by have := congrArg List.length eK; simpa using this
  have free : ∀ b, t.bats.length ≤ b → t.rd b = none := fun b hb => by
    cases e : t.rd b with
    | none => rfl
    | some x => obtain ⟨B, a, -⟩ := h.rdy b x.1 x.2 e; have := (List.getElem?_eq_some_iff.1 a).1; omega
  simp only [funR, eK, h.kr]
  split
  · rw [under_fail]; exact E_nonneg _ h0
  · next c =>
    simp only [under_coin, under_ret, stT, wrap, deal, if_neg c, run, E_map, E_bind, E_run_map, E_pure]
    have c := Classical.not_not.1 c
    refine E_mono _ fun d => hf _ _ _ ⟨gx, gc, rfl, h.ret, h.msgs, h.phs, h.vw, fun b => ?_, fun B m => ?_, fun b V κ e => ?_,
      fun φ m => ?_, h.cell, h.apart⟩
    · show (s.bats ++ [_])[b]? = ((t.bats ++ [_])[b]?).map fun B => if t.rd b = none then B else glue B (gx b)
      by_cases l : b < t.bats.length
      · rw [List.getElem?_append_left l, List.getElem?_append_left (len ▸ l)]; exact h.bats b
      · have l := Nat.le_of_not_lt l
        rw [List.getElem?_append_right l, List.getElem?_append_right (len ▸ l), len]
        simp only [free b l, if_true, Option.map_id']
    · rcases List.mem_append.1 m with m | m
      · exact h.ok B m
      · rw [List.mem_singleton.1 m]
        exact ⟨c.1, c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩
    · obtain ⟨B, a, r⟩ := h.rdy b V κ e
      exact ⟨B, get_left a _, r⟩
    · obtain ⟨B, V, κ, a, r⟩ := h.ph φ m
      exact ⟨B, V, κ, get_left a _, r⟩
theorem mem_cell {p j : Nat} (hp : p < 32) (hj : j < 2) : (p, j) ∈ cellIx :=
  List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
theorem rel_ready {gx gc s t cl} (h : RelG O E k gx gc s t cl) {b B V κ x c} (hB : t.bats[b]? = some B) (hr : t.rd b = none)
    (vo : V.Ok B) (fit : Fits k (glue B x) V κ c) {r} (hc : ∀ j ∈ cellIx, r j = some (c j)) :
    RelG O E k (setAt gx b x) (setAt gc b c) { s with bats := s.bats.set b (glue B x), vw := upd s.vw b (some V) }
      { t with rd := upd t.rd b (some (V, κ)) } (setAt cl b r) := by
  have lt : b < s.bats.length := by
    have := h.bats b; rw [hB] at this; exact (List.getElem?_eq_some_iff.1 this).1
  refine ⟨h.kr, h.ret, h.msgs, h.phs, fun a => ?_, fun a => ?_, h.ok, fun a V' κ' e => ?_, fun φ m => ?_, fun a ha p j hp hj H => ?_, h.apart⟩
  · simp only [upd]; split
    · rfl
    · exact h.vw a
  · by_cases e : a = b
    · subst e; simp only [upd, if_true, List.getElem?_set_self lt, hB, Option.map_some, setAt_self, reduceCtorEq, if_false]
    · simp only [upd, if_neg e, List.getElem?_set_ne (Ne.symm e), setAt_ne _ _ e]; exact h.bats a
  · by_cases q : a = b
    · subst q
      simp only [upd, if_true] at e; cases e
      simp only [setAt_self]; exact ⟨B, hB, vo, fit⟩
    · simp only [upd, if_neg q, setAt_ne _ _ q] at e ⊢; exact h.rdy a V' κ' e
  · obtain ⟨B', V', κ', a, e, p⟩ := h.ph φ m
    have q : φ.b ≠ b := fun q => by rw [q, hr] at e; cases e
    simp only [upd, if_neg q, setAt_ne _ _ q]; exact ⟨B', V', κ', a, e, p⟩
  · by_cases q : a = b
    · subst q; simp only [setAt_self, hc _ (mem_cell hp hj)]
    · simp only [upd, if_neg q, setAt_ne _ _ q] at ha ⊢; exact h.cell a ha p j hp hj H
theorem step_ready (hD : StDeal) (b V) : StepAt O E k n (.ready b V) := fun s z ⟨gx, gc, h⟩ f f' hf h0 => by
  obtain ⟨t, cl⟩ := z
  dsimp only at h
  simp only [funR, h.bats, h.vw]
  cases hB : t.bats[b]? with
  | none => simp only [Option.map_none, under_fail]; exact E_nonneg _ h0
  | some B =>
    simp only [Option.map_some, Option.map_eq_none_iff]
    by_cases c : t.rd b = none ∧ V.Ok B
    · simp only [if_pos c.1, if_neg (not_not_intro c), under_coin, under_ret, stT, wrap, deal, hB, run, E_map, E_bind,
        E_run_map, E_pure, src0, onc, once]
      exact hD k B V (h.ok B (List.mem_of_getElem? hB)) c.2 _ _ fun x κ cc fit => hf _ _ _ ⟨_, _, rel_ready O E k h hB c.1 c.2 fit fun _ m => if_pos m⟩
    · rw [if_pos fun q => c ⟨q.1, by have := q.2; rwa [if_pos q.1] at this⟩, under_fail]; exact E_nonneg _ h0
theorem step_job (hF : StForms) (hT : StText) (b i w) : StepAt O E k n (.job b i w) := fun s z ⟨gx, gc, h⟩ f f' hf h0 => by
  obtain ⟨t, cl⟩ := z
  dsimp only at h
  simp only [funR, funH, h.bats, h.vw, h.kr]
  cases hV : t.rd b with
  | none => cases t.bats[b]? <;> simp only [Option.map_none, Option.map_some, under_fail] <;> exact E_nonneg _ h0
  | some x =>
    obtain ⟨V, κ⟩ := x
    obtain ⟨B, hB, vo, fit⟩ := h.rdy b V κ hV
    simp only [hB, Option.map_some, reduceCtorEq, if_false]
    cases hs : t.kr.e with
    | none => simp only [under_fail]; exact E_nonneg _ h0
    | some sh =>
    simp only []
    split
    · next hi =>
      have hi : i ∈ B.H := hi
      have F := frm hF hT O E (h.ok B (List.mem_of_getElem? hB)) vo fit hi
      have hf' : ∀ a s' t' cl', RelG O E k gx gc s' t' cl' → f (a, s') ≤ (fun r : (AH × SD) × Cl => f' (r.1.1, r.1.2, r.2)) ((a, t'), cl') :=
        fun a s' t' cl' r => hf _ _ _ ⟨gx, gc, r⟩
      have h1 : ∀ r, 0 ≤ (fun r : (AH × SD) × Cl => f' (r.1.1, r.1.2, r.2)) r := fun _ => h0 _
      have key : Le O E k sh (glue B (gx b)) s t cl b B V κ i f (fun r => f' (r.1.1, r.1.2, r.2)) w := by
        cases w with
        | psi I M => exact job_psi h hB hV F hf' h1 I M
        | test I cs => exact job_test h hB hV F hf' h1 hs I cs
        | row I => exact job_row h hB hV F hf' h1 I
        | part I j => exact job_part h hB hV F hf' h1 I j
        | encResp I j => exact job_encResp h hB hV F hf' h1 I j
        | key I j x => exact job_key h hB hV F hf' h1 I j x
        | chk I j ys => exact job_chk h hB hV F hf' h1 I j ys
      simp only [stT, wrap, deal, hB, hV, hs, if_pos hi, E_map]
      exact key
    · rw [under_fail]; exact E_nonneg _ h0
theorem rel_init : RelG O E k (fun _ => base0) (fun _ _ => cell0) {} {} fun _ _ => none :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => absurd rfl h, fun _ _ _ _ h => (nomatch h)⟩
theorem run_end (P : Prog Bytes Y Bool) (cl : Cl) : (((src0 O).up P).run onc cl).E (fun r => ind r.1) = (under O P).E ind := by
  simp only [src0, run, E_bind, E_pure]
end E2E.PW.Tp

namespace E2E.PW
open Skel Skel.U Skel.Dist Skel.Prog PF2 Tp
theorem toTop : StTop := fun hD hF hT E k n A O => by
  have a := E_run_via (deal (src0 O) E k n) onc A {} (fun _ _ => none) fun r => (under O (finish E k r.2.1.kr r.1 r.2.1.msgs)).E ind
  have b : valO (play (src0 O) E k n A) = ((A.via (deal (src0 O) E k n) {}).run onc fun _ _ => none).E
      fun r => (under O (finish E k r.1.2.kr r.1.1 r.1.2.msgs)).E ind := by
    unfold valO play
    rw [E_run_bind]
    exact E_congr _ fun r => run_end O _ _
  unfold gameR
  rw [under_bind, under_via, b]
  refine Rat.le_trans ?_ (le_of_eq' a.symm)
  refine run_sim (st' := stT O E k n) (Rel O E k) (fun s z q h => ?_) A _ _ ⟨_, _, rel_init O E k⟩ _ _
    (fun o t t' ⟨_, _, h⟩ => by simp only [h.msgs, h.kr]; exact Rat.le_refl) fun _ => E_nonneg _ ind_nonneg
  cases q with
  | hash x => exact step_hash O E k n x s z h
  | kg q => exact step_kg O E k n q s z h
  | sample f K H xk => exact step_sample O E k n f K H xk s z h
  | ready b V => exact step_ready O E k n hD b V s z h
  | job b i w => exact step_job O E k n hF hT b i w s z h

end E2E.PW
