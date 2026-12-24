import Adaptive.JRel
import Moulin.JUnbox
/-! The store over the oracle on Pt is the store with adaptive corruption; collisions are rare. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Classical
attribute [local irreducible] unifT

theorem key_smA {nk : Nat} {s : BK} {τ : Table Pt Big} (h : Tab s τ) (p : Party) {α β : Type} {F : BK → Bytes × Bytes → PP α}
    {f : α × Table Pt Big → Rat} {D : RO.KSt K.toKem → Bytes × Bytes → Dist β} {g : β → Rat}
    (hF : ∀ (k : RO.KSt K.toKem) x τ', Tab (s.1, k) τ' → ((F (s.1, k) x).run (lazy (univ Big)) τ').E f = (D k x).E g) :
    ((keyP nk s p F).run (lazy (univ Big)) τ).E f = (withKey K.toKem nk s.2 p D).E g := by
  unfold keyP withKey
  cases e : s.2.keys p with
  | some x => exact hF s.2 x τ h
  | none =>
    dsimp only
    split
    · rw [E_run_fail, E_zero_dist]
    · have n : look τ (.key p) = none := by have := h.key p; rw [e] at this; exact Option.map_eq_none_iff.1 this.symm
      simp only [run, E_bind, E_map]
      rw [E_lazy_none n]
      refine Eq.trans (E_congr _ fun b => hF _ (keysOf b) _ ⟨fun x => by simpa [look] using h.h x, fun x => by simpa [look] using h.ro x,
        fun x => by simpa [look] using h.hedge x, fun x => ?_, h.made⟩) ?_
      · by_cases c : x = p
        · subst c; simp [look, E2E.upd]
        · have c' : ¬ p = x := fun z => c z.symm
          simpa [look, E2E.upd, c, c'] using h.key x
      · refine (E_bigY fun y => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen (bytesOf y))), nk := s.2.nk + 1 }
          (Kem.keyGen (bytesOf y))).E g).trans ?_
        rw [← y_unif]
        exact Orc.unifT_bytes 64 fun z => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen z)), nk := s.2.nk + 1 }
          (Kem.keyGen z)).E g
theorem boxA_sm (cd : Codec) (nk cm : Nat) {s : BK} {τ : Table Pt Big} (h : Tab s τ) (q : BQA K) (f : (BAA K × BK) × Table Pt Big → Rat)
    (f' : BAA K × BK → Rat) (hf : ∀ a s τ, Tab s τ → f ((a, s), τ) = f' (a, s)) :
    ((boxPA cd nk cm s q).run (lazy (univ Big)) τ).E f = ((boxRA K cd nk cm).step s q).E f' := by
  cases q with
  | q x =>
    refine (E_run_map ..).trans (Eq.trans ?_ (E_map ..).symm)
    refine Eq.trans ?_ (E_map (fun r : (BA K × BSt K) × RO.KSt K.toKem => (r.1.1, r.1.2, r.2)) ((box cd cm s.1 x).run (kstep nk) s.2) _).symm
    exact box_sm (f := fun r => f ((.a r.1.1, r.1.2), r.2)) (f' := fun r => f' (.a r.1.1, r.1.2, r.2)) (fun a s τ h => hf _ s τ h) cd cm h x
  | adv c =>
    unfold boxPA boxRA roP
    simp only [run, E_bind, E_pure, E_map]
    refine lazy_pair (φ := id) (fun _ => rfl) ((h.ro c).trans (Option.map_id_apply ..).symm) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact hf _ _ τ ⟨h.h, h.ro, h.hedge, h.key, h.made⟩
    · dsimp only; rw [keep_none e]
      exact hf _ _ _ ⟨fun x => by simpa [look] using h.h x, fun x => by simp only [look, Pt.ro.injEq, h.ro, id],
        fun x => by simpa [look] using h.hedge x, fun x => by simpa [look] using h.key x, h.made⟩
  | corruption p =>
    unfold boxPA boxRA
    refine key_smA h p fun k x τ h => ?_
    simp only [run, E_bind, E_pure, E_map]
    refine lazy_pair E_bigY (h.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only at e ⊢; rw [keep_some e]; exact hf _ _ τ h
    · dsimp only at e ⊢; rw [keep_none e]
      refine hf _ _ _ ⟨fun z => by simpa [look] using h.h z, fun z => by simpa [look] using h.ro z, fun z => ?_,
        fun z => by simpa [look] using h.key z, h.made⟩
      by_cases c : p = z
      · subst c; simp [look]
      · simpa [look, c] using h.hedge z
noncomputable def boxStepA (cd : Codec) (nk cm : Nat) : Step BK (BQA K) (BAA K) := (boxRA K cd nk cm).step
theorem via_smA (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (s : BK) (τ : Table Pt Big) (h : Tab s τ)
    (f : (α × BK) × Table Pt Big → Rat) (f' : α × BK → Rat) (hf : ∀ a s τ, Tab s τ → f ((a, s), τ) = f' (a, s)) :
    ((T.via (boxPA cd nk cm) s).run (lazy (univ Big)) τ).E f = (T.run (boxStepA cd nk cm) s).E f' := by
  induction T generalizing s τ with
  | ret a => simp only [via, run, E_pure]; exact hf a s τ h
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s τ h
  | ask q k ih =>
    rw [via, E_run_bind, run, E_bind]
    exact boxA_sm cd nk cm h q _ _ fun a s τ h => ih a s τ h
theorem unboxA (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (g : α → Rat) :
    runP (T.via (boxPA cd nk cm) ({}, {})) (fun r => g r.1) = (T.out (boxRA K cd nk cm)).E g := by
  refine (via_smA cd nk cm T _ _ tab_nil (fun r => g r.1.1) (fun r => g r.1) fun _ _ _ _ => rfl).trans (Eq.symm ?_)
  rw [out, E_map, E_bind]
  exact E_pure ..
theorem budget_boxA (cd : Codec) (nk cm : Nat) (s : BK) (q : BQA K) : (boxPA cd nk cm s q).Budget isRo (BQA.cost BQ.isCall 1 q) := by
  cases q with
  | q x => exact Orc.budget_map (budget_box cd nk cm s x) _
  | adv c => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | corruption p => unfold boxPA; exact budget_key fun _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩
theorem coll_leA (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (n : Nat) (hT : T.Budget (BQA.cost BQ.isCall 1) n) :
    runP (T.via (boxPA cd nk cm) ({}, {})) (fun r => ind (decide (Coll r.2.1.ro))) ≤ (n : Rat) ^ 2 / 2 ^ 512 := by
  have a := via_smA cd nk cm T _ _ tab_nil (fun r => ind (decide (Coll r.1.2.1.ro))) (fun r => SB.I (Coll r.2.1.ro))
    fun _ _ _ _ => (SB.I_eq _).symm
  have b := via_smA cd nk cm T _ _ tab_nil (fun r => SB.I (CollT r.2)) (fun r => SB.I (Coll r.2.1.ro)) fun _ s τ h => by
    simp only [Coll, CollT, h.ro]
  have c := coll_run (SB.w_nonneg 512) (big_unif ▸ SB.big_mass) (fun l => Rat.le_trans (le_of_eq'
    ((E_bigY fun y => SB.I (y ∈ l)).trans (by rw [← y_unif]; rfl))) (SB.P_mem_y l)) _ n
    (Budget.via (budget_boxA cd nk cm) hT ({}, {})) []
  rw [SB.I_neg (p := CollT []) fun ⟨_, _, _, _, h, _⟩ => nomatch h] at c
  refine Rat.le_trans (le_of_eq' (a.trans b.symm)) (Rat.le_trans c (le_of_eq' ?_))
  exact num_end _ _
theorem up_via (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (b : BK) : (AX.up T).via (boxPA cd nk cm) b = T.via (boxP cd nk cm) b := by
  induction T generalizing b with
  | ret a => rfl
  | coin d k ih => simp only [AX.up, via, ih]
  | ask q k ih => simp only [AX.up, via, boxPA, Orc.map_bind', ih]
end Threshold.Moulin
