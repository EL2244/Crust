import Adaptive.SeedUnboxA
/-! The store over Pt that reveals coins is the store over mlkemS. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AN Fields MM Classical
attribute [local irreducible] unifT seedsK Orc.octets Kem.keyGen Kem.decaps

namespace Sd
theorem keyP_bind {α β : Type} (nk s p) (F : BK → Bytes × Bytes → PP α) (g : α → PP β) :
    (keyP nk s p F).bind g = keyP nk s p fun s x => (F s x).bind g := by
  unfold keyP
  split
  · rfl
  · split
    · unfold Prog.fail Prog.bind; exact congrArg _ (funext fun b => nomatch b)
    · rfl
theorem ps_corruption (cd nk cm s p) : boxPS cd nk cm s (.corruption p) = keyP nk s p fun s x => .ask (.hedge p) fun b => (askCoins p).map fun c =>
    (.opened x.1 x.2 (c ++ bytesOf b.y), { s.1 with hedges := keep s.1.hedges p b.y }, s.2) := by
  rw [boxPS, boxPA, keyP_bind]; rfl
theorem seed_dk (b : Big) : seedsK.dk (bytesOf b.y) = (keysOf b).2 := by rw [keysOf, dk_eq]
theorem boxS_sm (cd : Codec) (nk cm : Nat) {s : BK} {τ : Table Pt Big} {k : KS} (h : TabS s τ k) (q : BQA K)
    (f : (BAA K × BK) × Table Pt Big → Rat) (f' : BAA K × BSt K × KS → Rat) (hf : ∀ a s τ k, TabS s τ k → f ((a, s), τ) = f' (a, s.1, k)) :
    ((boxPS cd nk cm s q).run (lazy (univ Big)) τ).E f = (boxRS seedsK cd nk cm (s.1, k) q).E f' := by
  cases q with
  | q x =>
    rw [rs_q, E_map]; unfold boxPS boxPA; dsimp only; rw [E_run_map]
    exact box_sm (f := fun r => f ((.a r.1.1, r.1.2), r.2)) (f' := fun r => f' (.a r.1.1, r.1.2, r.2)) (fun a s τ k h => hf (.a a) s τ k h) cd cm h x
  | adv c =>
    rw [rs_adv]; unfold boxPS boxPA roP
    simp only [run, E_bind, E_pure, E_map]
    refine lazy_pair (φ := id) (fun _ => rfl) ((h.tab.ro c).trans (Option.map_id_apply ..).symm) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact hf _ _ τ k (h.set _ s.1.cnt)
    · dsimp only; rw [keep_none e]; exact hf _ _ _ k ((h.ro c a).set _ s.1.cnt)
  | corruption p =>
    rw [rs_corruptionD, ps_corruption]
    refine key_sm h p fun u k b τ h n => ?_
    refine Eq.trans ?_ (corruptionD_E k p s.1 (keysOf b).1 (bytesOf b.y) f').symm
    rw [seed_dk]
    simp only [askCoins, Prog.map, Prog.bind, run, E_bind, E_pure]
    refine lazy_pair E_bigY (h.tab.hedge p) (fun a m e => ?_) fun e a => ?_
    · dsimp only at e ⊢
      rw [keep_some e, E_lazy_some n, E_lazy_some m]
      exact hf _ _ τ k h
    · dsimp only at e ⊢
      rw [keep_none e, E_lazy_some (show look ((Pt.hedge p, a) :: τ) (.key p) = some b by simpa only [look, reduceCtorEq, if_false] using n), E_lazy_some (look_self ..)]
      exact hf _ _ _ k (h.hedge p a)
theorem via_sm (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (s : BK) (τ : Table Pt Big) (k : KS) (h : TabS s τ k)
    (f : (α × BK) × Table Pt Big → Rat) (f' : α × BSt K × KS → Rat) (hf : ∀ a s τ k, TabS s τ k → f ((a, s), τ) = f' (a, s.1, k)) :
    ((T.via (boxPS cd nk cm) s).run (lazy (univ Big)) τ).E f = (T.run (boxRS seedsK cd nk cm) (s.1, k)).E f' := by
  induction T generalizing s τ k with
  | ret a => simp only [via, run, E_pure]; exact hf a s τ k h
  | coin d g ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s τ k h
  | ask q g ih =>
    rw [via, E_run_bind, run, E_bind]
    exact boxS_sm cd nk cm h q _ _ fun a s τ k h => ih _ s τ k h
theorem budget_boxS (cd : Codec) (nk cm : Nat) (s : BK) (q : BQA K) : (boxPS cd nk cm s q).Budget isRo (BQA.cost BQ.isCall 1 q) := by
  cases q with
  | corruption p => exact budget_bind (k := 0) (budget_boxA cd nk cm s (.corruption p)) fun _ => Orc.budget_map (show (askCoins p).Budget isRo 0 from
      ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩) _
  | q x => exact budget_boxA cd nk cm s (.q x)
  | adv c => exact budget_boxA cd nk cm s (.adv c)
end Sd
open Sd

theorem unboxS (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (g : α → Rat) :
    runP (T.via (boxPS cd nk cm) ({}, {})) (fun r => g r.1) = ((tA seedsK T).out (boxRA mlkemS cd nk cm)).E g :=
  (Sd.via_sm cd nk cm T _ _ _ tabS_nil (fun r => g r.1.1) (fun r => g r.1) fun _ _ _ _ _ => rfl).trans (out_nat cd nk cm T g)
theorem coll_leS (cd : Codec) (nk cm : Nat) {α : Type} (T : AP K α) (n : Nat) (hT : T.Budget (BQA.cost BQ.isCall 1) n) :
    runP (T.via (boxPS cd nk cm) ({}, {})) (fun r => ind (decide (Coll r.2.1.ro))) ≤ (n : Rat) ^ 2 / 2 ^ 512 := by
  have a := Sd.via_sm cd nk cm T _ _ _ tabS_nil (fun r => ind (decide (Coll r.1.2.1.ro))) (fun r => SB.I (Coll r.2.1.ro))
    fun _ ⟨t, _⟩ _ _ _ => (SB.I_eq (Coll t.ro)).symm
  have b := Sd.via_sm cd nk cm T _ _ _ tabS_nil (fun r => SB.I (CollT r.2)) (fun r => SB.I (Coll r.2.1.ro)) fun _ ⟨t, _⟩ τ _ h => by
    have e : ∀ c, look t.ro c = look τ (.ro c) := h.tab.ro
    show SB.I (CollT τ) = SB.I (Coll t.ro)
    simp only [Coll, CollT, e]
  have c := coll_run (SB.w_nonneg 512) (big_unif ▸ SB.big_mass) (fun l => Rat.le_trans (le_of_eq'
    ((E_bigY fun y => SB.I (y ∈ l)).trans (by rw [← y_unif]; rfl))) (SB.P_mem_y l)) _ n
    (Budget.via (budget_boxS cd nk cm) hT ({}, {})) []
  rw [SB.I_neg (p := CollT []) fun ⟨_, _, _, _, h, _⟩ => nomatch h] at c
  refine Rat.le_trans (le_of_eq' (a.trans b.symm)) (Rat.le_trans c (le_of_eq' ?_))
  exact num_end _ _
end Threshold.Moulin
