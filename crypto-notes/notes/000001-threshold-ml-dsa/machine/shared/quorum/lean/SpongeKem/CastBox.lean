import SpongeKem.CastBoxA
/-! The store over Pt is the store over the other KEM; collisions are rare. -/
namespace Threshold.Moulin.Ora.Cast
open Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AO Fields MM Classical
attribute [local irreducible] unifT Orc.octets keyGen encI decK
variable [Kit] {Z : Alt K} {s : BK} {τ : Table Pt Big} {k : KT Z}
section
variable (nk : Nat) (f : (BA K × BK) × Table Pt Big → Rat) (f' : (BA Z.kem × BSt Z.kem) × KT Z → Rat)
def Sm (x : PP (BA K × BK)) (τ : Table Pt Big) (y : KP Z.kem (BA Z.kem × BSt Z.kem)) (k : KT Z) : Prop :=
  (x.run (lazy (univ Big)) τ).E f = (y.run (ks Z nk) k).E f'
variable {nk f f'}
theorem ro_look (h : Tab s τ k) (c : RCall) : look (tB Z s.1).ro (tC Z c) = (look τ (.ro c)).map id :=
  ((look_tB ..).trans (h.ro c)).trans (Option.map_id_apply ..).symm
theorem ro_sm (h : Tab s τ k) (c : RCall) {F G} (hF : ∀ (t : BSt K) b τ', Tab (t, s.2) τ' k → Sm nk f f' (F (t, s.2) b) τ' (G (tB Z t) b) k) :
    Sm nk f f' (roP s c F) τ (roAt (tB Z s.1) (tC Z c) G) k := by
  unfold Sm roP roAt
  simp only [run, E_bind]
  refine lazy_pair (φ := id) (fun _ => rfl) (ro_look h c) (fun a _ e => ?_) fun e a => ?_ <;> rw [look_tB] at e
  · dsimp only; rw [keep_some e]; exact hF s.1 a τ h
  · dsimp only; rw [keep_none e]; exact hF _ a _ (h.call c a)
theorem tags_sm (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) {u} {t : BSt K} (h : Tab (t, u) τ k) {F G}
    (hF : ∀ (t : BSt K) b τ', Tab (t, u) τ' k → Sm nk f f' (F (t, u) b) τ' (G (tB Z t) b) k) :
    Sm nk f f' (tagsP th i w l (t, u) F) τ (tagsAt th i w l (tB Z t) G) k := by
  induction l generalizing t τ F G with
  | nil => exact hF t [] τ h
  | cons x l ih =>
    unfold tagsP tagsAt
    refine ro_sm (s := (t, u)) h (.key (t.val x.2) (.vtag x.1 i th w)) fun t a τ h => ?_
    exact ih h fun t r τ h => hF t _ τ h
variable (hf : ∀ a s τ k, Tab s τ k → f ((bA Z a, s), τ) = f' ((a, tB Z s.1), k))
include hf
theorem ret_sm (h : Tab s τ k) (a : BA Z.kem) : Sm nk f f' (.ret (bA Z a, s)) τ (.ret (a, tB Z s.1)) k := by
  unfold Sm; simp only [run, E_pure]; exact hf a s τ k h
theorem give_sm (h : Tab s τ k) (v : Bytes) : Sm nk f f' (giveP s v) τ ((tB Z s.1).give v) k :=
  ret_sm hf (h.set (s.1.vals ++ [v]) s.1.cnt) (.h s.1.vals.length)
theorem enc_sm (hZ : Suits Z) (h : Tab s τ k) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) :
    Sm nk f f' (encP' s sv tk i j e) τ (encOn (tB Z s.1) sv tk i j e) k := by
  unfold encP' encOn
  refine ro_sm h (.key (s.1.val sv) (.coins tk i j e)) fun t b _ h => ?_
  rw [← hZ.2.1]
  exact ret_sm hf (h.set (t.vals ++ [bytesOf (Z.enc e (coinsOf b)).2]) t.cnt) (.ct (Z.enc e (coinsOf b)).1 t.vals.length)
theorem box_sm (hZ : Suits Z) (cd : Codec) (cm : Nat) (h : Tab s τ k) (q : BQ K) :
    Sm nk f f' (boxP cd nk cm s q) τ (box cd cm (tB Z s.1) (tQ Z q)) k := by
  cases q <;> unfold tQ boxP box
  case hash x =>
    unfold Sm
    simp only [run, E_bind, E_pure]
    refine lazy_pair E_bigY (h.h x) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact hf (.y a.y) s τ k h
    · dsimp only; rw [keep_none e]; exact hf (.y a.y) _ _ k (h.hash x a)
  case hedge p =>
    unfold Sm
    simp only [run, E_bind]
    refine lazy_pair E_bigY (h.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact give_sm (nk := nk) hf h _
    · dsimp only; rw [keep_none e]; exact give_sm (nk := nk) hf (h.draw p a) _
  case ek p =>
    unfold Sm
    simp only [run, E_bind, ks_ek]
    exact key_sm hZ h p fun u k x τ h => by rw [E_pure]; exact ret_sm (nk := nk) hf h (.ek x.1)
  case dec p ct =>
    unfold Sm
    simp only [run, E_bind]
    rw [ks_dec nk h.made, ← hZ.2.2]
    exact key_sm hZ h p fun u k x τ h => by rw [E_pure]; exact give_sm (nk := nk) hf h _
  case enc sv tk i j p =>
    unfold Sm
    simp only [run, E_bind, ks_ek]
    refine key_sm hZ h p fun u k x τ h => ?_
    rw [E_pure]
    have e : look (tB Z s.1).ro (.key ((tB Z s.1).val sv) (.coins tk i j x.1)) = _ := look_tB s.1 (.key (s.1.val sv) (.coins tk i j x.1))
    dsimp only
    rw [e, show (tB Z s.1).cnt p = s.1.cnt p from rfl]
    split
    · exact enc_sm (nk := nk) hf hZ h ..
    · split
      · rw [E_run_fail, E_run_fail]
      · exact enc_sm (nk := nk) hf hZ (h.set s.1.vals (E2E.upd s.1.cnt p (s.1.cnt p + 1))) ..
  case ro c => refine ro_sm h c fun t b _ h => ?_; exact ret_sm hf h (.big b)
  case derive x c => simp only [len_tK]; refine ro_sm h (.key (s.1.val x) c) fun t _ _ h => ?_; exact give_sm hf h _
  case encTo => exact enc_sm hf hZ h ..
  case pair a b i j cx lo hi =>
    refine ro_sm h (.key (s.1.val a) (.pair i j cx lo hi)) fun t _ _ h => ?_
    refine ro_sm (s := (t, s.2)) h (.key (t.val b) (.pair j i cx lo hi)) fun t _ _ h => ?_
    exact give_sm hf h _
  case eval x c => refine ro_sm h (.key (s.1.val x) c) fun t b _ h => ?_; exact ret_sm hf h (.big b)
  case check x c n tag => refine ro_sm h (.key (s.1.val x) c) fun t b _ h => ?_; exact ret_sm hf h (.bit _)
  case vkey th i w l => refine tags_sm th i w l (u := s.2) (t := s.1) h fun t _ _ h => ?_; exact give_sm hf h _
  case «seal» sk th i w m hs => refine ro_sm h (.key (s.1.val sk) (.stream th i w)) fun t b _ h => ?_; exact ret_sm hf h (.bytes _)
  case sum => exact ret_sm hf h (.bit _)
  case mention => exact ret_sm hf h (.bit _)
  case tell => exact ret_sm hf h (.bytes _)
end

variable (hZ : Suits Z) (cd : Codec) (nk cm : Nat)
include hZ
theorem boxA_sm (h : Tab s τ k) (q : BQA K) (f : (BAA K × BK) × Table Pt Big → Rat) (f' : BAA Z.kem × BSt Z.kem × KT Z → Rat)
    (hf : ∀ a s τ k, Tab s τ k → f ((bAA Z a, s), τ) = f' (a, tB Z s.1, k)) :
    ((boxPA cd nk cm s q).run (lazy (univ Big)) τ).E f = ((boxRA Z.kem cd nk cm).step (tB Z s.1, k) (tQA Z q)).E f' := by
  cases q with
  | q x =>
    refine (E_run_map ..).trans (Eq.trans ?_ (E_map ..).symm)
    refine Eq.trans ?_ (E_map (fun r : (BA Z.kem × BSt Z.kem) × KT Z => (r.1.1, r.1.2, r.2)) ((box cd cm (tB Z s.1) (tQ Z x)).run (ks Z nk) k) _).symm
    exact box_sm (f := fun r => f ((.a r.1.1, r.1.2), r.2)) (f' := fun r => f' (.a r.1.1, r.1.2, r.2)) (fun a s τ k h => hf (.a a) s τ k h) hZ cd cm h x
  | adv c =>
    unfold tQA boxPA boxRA roP
    simp only [run, E_bind, E_pure, E_map]
    refine lazy_pair (φ := id) (fun _ => rfl) (ro_look h c) (fun a _ e => ?_) fun e a => ?_ <;> rw [look_tB] at e
    · dsimp only; rw [keep_some e]; exact hf (.adv ..) _ τ k (h.set _ s.1.cnt)
    · dsimp only; rw [keep_none e]; exact hf (.adv ..) _ _ k ((h.call c a).set _ s.1.cnt)
  | corruption p =>
    unfold tQA boxPA boxRA
    refine key_sm hZ h p fun u k x τ h => ?_
    simp only [run, E_bind, E_pure, E_map]
    refine lazy_pair E_bigY (h.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only at e ⊢; rw [keep_some e]; exact hf (.opened ..) _ τ k h
    · dsimp only at e ⊢; rw [keep_none e]; exact hf (.opened ..) _ _ k (h.draw p a)
variable {α : Type} (T : AP K α)
theorem via_sm (f : (α × BK) × Table Pt Big → Rat) (f' : α × BSt Z.kem × KT Z → Rat) (hf : ∀ a s τ k, Tab s τ k → f ((a, s), τ) = f' (a, tB Z s.1, k))
    (h : Tab s τ k) : ((T.via (boxPA cd nk cm) s).run (lazy (univ Big)) τ).E f = ((tA Z T).run (stepS Z cd nk cm) (tB Z s.1, k)).E f' := by
  induction T generalizing s τ k with
  | ret a => simp only [tA, via, run, E_pure]; exact hf a s τ k h
  | coin d g ih => simp only [tA, via, run, E_bind]; exact E_congr _ fun b => ih b h
  | ask q g ih =>
    rw [via, tA, E_run_bind, run, E_bind]
    exact boxA_sm hZ cd nk cm h q _ _ fun a s τ k h => ih _ h
theorem unbox (g : α → Rat) : runP (T.via (boxPA cd nk cm) ({}, {})) (fun r => g r.1) = ((tA Z T).out (boxRA Z.kem cd nk cm)).E g := by
  refine (via_sm hZ cd nk cm T (fun r => g r.1.1) (fun r => g r.1) (fun _ _ _ _ _ => rfl) tab_nil).trans (Eq.symm ?_)
  rw [out, E_map, E_bind]
  exact E_pure ..
theorem coll_le (n : Nat) (hT : T.Budget (BQA.cost BQ.isCall 1) n) :
    runP (T.via (boxPA cd nk cm) ({}, {})) (fun r => ind (decide (Coll r.2.1.ro))) ≤ (n : Rat) ^ 2 / 2 ^ 512 := by
  have v := fun f hf => via_sm hZ cd nk cm T f
    (fun r => SB.I (∃ c c' b b', look r.2.1.ro (tC Z c) = some b ∧ look r.2.1.ro (tC Z c') = some b' ∧ c ≠ c' ∧ b.y = b'.y)) hf tab_nil
  have a := v (fun r => ind (decide (Coll r.1.2.1.ro))) fun _ s _ _ _ => by simp only [look_tB]; exact (SB.I_eq (Coll s.1.ro)).symm
  have b := v (fun r => SB.I (CollT r.2)) fun _ s τ _ h => by simp only [look_tB, CollT, h.ro]
  have c := coll_run (SB.w_nonneg 512) (big_unif ▸ SB.big_mass) (fun l => Rat.le_trans (le_of_eq'
    ((E_bigY fun y => SB.I (y ∈ l)).trans (by rw [← y_unif]; rfl))) (SB.P_mem_y l)) _ n
    (Budget.via (budget_boxA cd nk cm) hT ({}, {})) []
  rw [SB.I_neg (p := CollT []) fun ⟨_, _, _, _, h, _⟩ => nomatch h] at c
  refine Rat.le_trans (le_of_eq' (a.trans b.symm)) (Rat.le_trans c (le_of_eq' ?_))
  exact num_end _ _
end Threshold.Moulin.Ora.Cast
