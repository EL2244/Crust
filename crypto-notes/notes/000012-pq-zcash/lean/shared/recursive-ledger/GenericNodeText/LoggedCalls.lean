import GenericNodeText.TextStateCheck
import RecursiveVerifier.TextRunVanishing
import LedgerRules.OpcodeSound
/-! From the rows, the logged calls are calls of blocks: they lie in the relation Lg that the blocks meet. -/
set_option linter.deprecated false
namespace GenericNodeText
open CompiledCircuits TowerField RowChecker Leaf RecursiveVerifier.NodeText
/-- the call has an answer in Lg -/
def On (Lg : Calls) (u : Cu) : Prop := ∃ lo hi, Lg u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 lo hi
/-- every call inside the term is in Lg -/
def Cov (Lg : Calls) (ρ : Env) : Tm → Prop
  | .nil => True
  | .cons h t => Cov Lg ρ h ∧ Cov Lg ρ t
  | .app o a => Cov Lg ρ a ∧ (isC o → On Lg (cuo o (a.ev ρ)))
  | .out _ t => Cov Lg ρ t
variable {Lg : Calls} {ρ : Env}
theorem ev_tup : ∀ l : List Tm, (tup l).ev ρ = l.map (·.v ρ)
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (ev_tup l)
theorem cl_tup : ∀ l : List Tm, Cov Lg ρ (tup l) ↔ ∀ t ∈ l, Cov Lg ρ t
  | [] => ⟨fun _ => nofun, fun _ => trivial⟩
  | _ :: l => (and_congr_right' (cl_tup l)).trans List.forall_mem_cons.symm
variable {w : ℕ → K} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (X : ℕ → List K → List K) {L : Lay} {cap : ℕ} (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b))
include hL one bk
/-- else the answer could be changed at that call, and the rows would still give it -/
theorem symb_on (r o) {y x} (h : Val w y x) (ok : (symb L cap r o y).ok = true) (rows : ∀ q ∈ (symb L cap r o y).rows, Holds w q) (i : isC o) : On Lg (cuo o x) := by
  classical
  refine by_contra fun n => ?_
  let d : Cf := fun t lf k p q => let z := c t lf k p q; if (t, lf, k, p, q) = cuo o x then ({ z.1 with a := ~~~z.1.a }, z.2) else z
  have a := (symb_sound hL (fun _ _ => []) one bk r o h ok rows).1
  have b := (symb_sound (c := d) (fun t lf k p q lo hi m => (if_neg fun e => n ⟨lo, hi, by rw [← e]; exact m⟩).trans (hL _ _ _ _ _ _ _ m)) (fun _ _ => []) one bk r o h ok rows).1
  have e := congrArg (·.getD 0 0) (a.symm.trans b)
  have ne : ∀ a : K, a ≠ ~~~a := fun a e => by have := congrArg (·.getLsbD 0) e; simp at this
  cases o <;> first | cases i | skip
  all_goals exact ne _ (e.trans (by simp only [sem, Lay.env, d, cuo, lfK, if_true]; rfl))
variable {σ : Type} {emit : σ → Rq → σ} {P : σ → Prop} (hE : ∀ s q, P (emit s q) → P s ∧ Holds w q)
include hE
theorem steps_on : ∀ (l : List CompiledCircuits.Op) (z : Sy σ), (l.foldl (step L cap emit) z).ok = true → P (l.foldl (step L cap emit) z).s → Inv w (L.env w c X) z.regs → (∀ x ∈ z.regs, Cov Lg (L.env w c X) x.t) →
    ∀ x ∈ (l.foldl (step L cap emit) z).regs, Cov Lg (L.env w c X) x.t
  | [], _, _, _, _, k => k
  | p :: l, z, a, b, i, k => by
    have u := steps_sound hL X one bk hE l _ a b
    refine steps_on l _ a b ((step_sound hL X one bk hE z p u.1 u.2.1).2.2 i) ?_
    obtain ⟨R, o, s⟩ := z
    have g : ∀ r : ℕ, Cov Lg (L.env w c X) R[r]!.t := fun r => by
      by_cases l : r < R.size
      · rw [getElem!_pos R r l]; exact k _ (Array.getElem_mem l)
      · rw [getElem!_neg R r l]; trivial
    have ⟨ok, e, _⟩ := u
    cases p <;> intro x m <;> rcases Array.mem_push.1 m with m | rfl
    exacts [k x m, ⟨(cl_tup _).2 (by simp only [List.forall_mem_map]; exact fun r _ => g r), fun j => by
      rw [ev_tup]; exact symb_on hL one bk _ _ (i.args _) (Bool.and_eq_true_iff.1 ok).2 (fold_emit hE _ _ e).2 j⟩, k x m, g _]
omit hE
theorem check_on {R s find p} (h : CompiledCircuits.check R cap s find p L = true) (rows : ∀ r ∈ R, r.Holds w) : ∀ z ∈ s.zs, Cov Lg (L.env w c X) z := by
  simp only [CompiledCircuits.check, Bool.and_eq_true, same_eq] at h
  rw [Stm.tm_inj h.2]
  have hE : ∀ s q, (s && decide (R[find (toRow q)]? = some (toRow q))) = true → s = true ∧ Holds w q := fun s q e => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e; exact ⟨e.1, (holds_toRow q).1 (rows _ (Array.mem_of_getElem? e.2))⟩
  obtain ⟨⟨a, b⟩, -⟩ := h
  simp only [Prog.run, ← Array.foldl_toList] at a b ⊢
  have k := steps_on hL X one bk (P := (· = true)) hE _ _ a (fold_emit (P := (· = true)) hE _ _ b).1 (by intro x m; simp at m) (by intro x m; simp at m)
  refine List.forall_mem_map.2 fun r _ => ?_
  generalize (List.foldl _ _ _ : Sy Bool).regs = Q at k
  by_cases l : r < Q.size
  · rw [getElem!_pos Q r l]; exact k _ (Array.getElem_mem l)
  · rw [getElem!_neg Q r l]; trivial
/-- the state holds on calls of Lg, with the public words and the ports -/
theorem chkS_sat {T find s pub port pc p} (h : chkS T find cap s pub port pc p L = true) (rows : ∀ r ∈ T, r.Holds w) : let ρ := L.env w c X
    Sat ρ (fun _ => On Lg) s ∧ (∀ i t, pub[i]? = some t → w (169 + i) = t.v ρ) ∧ vk ρ port = pc.map w := by
  simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨z, u, q⟩ := check_sat hL X one bk h.2 rows
  refine ⟨⟨fun t m => z t (List.mem_append_left _ m), fun a m => ?_⟩, u, h.1.2 ▸ q⟩
  have := (check_on hL X one bk h.2 rows _ (List.mem_append_right _ (List.mem_map_of_mem m))).1.1.2 (h.1.1 a m)
  rwa [ev_tup] at this
#print axioms chkS_sat
end GenericNodeText
