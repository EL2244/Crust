import Faest.Proof.SepPrpTrap
/-! Single-key PRP security relative to `Brk`. -/
namespace Faest.Sep.Perm
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat} {S : Sig} {α : Type}

theorem hit_avg (ha : a ≤ C.P.lam) (E : C.Ciph) (c : S.Fn) (B : Prog (Full C a S) α) (s : Trap C a) :
    avg (fun k => hit (fun q => atKey k q ∨ C.weak a k = true ∧ atTrap s q) (world E (brkE a E s) c) B) ≤
      cost E c B s / 2 ^ C.P.lam := by
  refine Rat.le_trans (avg_mono fun k => hit_or ..) ?_
  have e : (2 : Rat) ^ C.P.lam = 2 ^ (C.P.lam - a) * 2 ^ a := by rw [← Swap.pow_add']; congr 1; omega
  have p : (2 : Rat) ^ a ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have p' : (2 : Rat) ^ (C.P.lam - a) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  rw [avg_add, avg_mul_right, avg_weak ha, cost, e]
  generalize (2 : Rat) ^ a = x at *
  generalize (2 : Rat) ^ (C.P.lam - a) = y at *
  exact Prp.le_of_eq' (by grind)

theorem close (ha : a ≤ C.P.lam) (ch : (Block → Block) → (Block → Block) → S.Fn) (B : Prog (Full C a S) α) {f : α → Rat}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) {y : Rat} (h : ∀ E c, avg (cost E c B) ≤ y) :
    let real := icm fun E : C.Ciph => avg fun s => avg fun k => ev (world E (brkE a E s) (ch (E.enc k) (E.dec k))) B f
    let ideal := icm fun E : C.Ciph => avg fun s => icm fun F : Cipher 0 128 =>
      ev (world E (brkE a E s) (ch (F.enc 0) (F.dec 0))) B f
    real - ideal ≤ y / 2 ^ C.P.lam ∧ ideal - real ≤ y / 2 ^ C.P.lam := by
  intro real ideal
  let R (E : C.Ciph) (F : Cipher 0 128) := avg fun s => avg fun k =>
    ev (world (put E k F) (brkE a (put E k F) s) (ch (F.enc 0) (F.dec 0))) B f
  let I (E : C.Ciph) (F : Cipher 0 128) := avg fun s => ev (world E (brkE a E s) (ch (F.enc 0) (F.dec 0))) B f
  have e1 : real = icm fun E => icm (R E) := by
    have : real = avg fun k => icm fun E : C.Ciph => avg fun s =>
        ev (world E (brkE a E s) (ch (E.enc k) (E.dec k))) B f := by
      simp only [real, icm, ← expect_avg_comm]
      exact congrArg _ (funext fun E => avg_comm _)
    rw [this]
    simp only [fun k => (icm_put k fun E : C.Ciph => avg fun s =>
      ev (world E (brkE a E s) (ch (E.enc k) (E.dec k))) B f).symm]
    simp only [icm, ← expect_avg_comm]
    refine congrArg _ (funext fun E => congrArg _ (funext fun F => (avg_comm _).trans ?_))
    simp only [R, put, ite_true]
  have e2 : ideal = icm fun E => icm (I E) := by
    simp only [ideal, I, icm, ← expect_avg_comm]
  have step (E F) : R E F ≤ I E F + y / 2 ^ C.P.lam ∧ I E F ≤ R E F + y / 2 ^ C.P.lam := by
    have u (s k) := until_bad (bad := fun q => atKey k q ∨ C.weak a k = true ∧ atTrap s q)
      (w := world E (brkE a E s) (ch (F.enc 0) (F.dec 0)))
      (w' := world (put E k F) (brkE a (put E k F) s) (ch (F.enc 0) (F.dec 0))) (fun q hq => by
        rcases q with (q | q) | q
        · rfl
        · show brkE a _ s q = brkE a E s q
          by_cases hw : C.weak a k = true
          · have : q.s ≠ s := fun e => hq (.inr ⟨hw, e⟩)
            rw [brkE_ne this, brkE_ne this]
          · exact brkE_put hw ..
        · have : q.key ≠ k := fun e => hq (.inl e)
          simp only [world, Cipher.answer, put, ite_eq_right this]) hf B
    have b := Rat.le_trans (avg_mono (hit_avg ha E (ch (F.enc 0) (F.dec 0)) B))
      (show _ ≤ y / 2 ^ C.P.lam by rw [avg_div]; exact div_le_div_right' (Rat.pow_nonneg (by decide)) (h E _))
    have u1 := avg_mono fun s => avg_mono fun k => (u s k).1
    have u2 := avg_mono fun s => avg_mono fun k => (u s k).2
    simp only [avg_add, avg_const] at u1 u2
    exact ⟨Rat.le_trans u1 (Rat.add_le_add_left.2 b), Rat.le_trans u2 (Rat.add_le_add_left.2 b)⟩
  have lift {P Q : C.Ciph → Cipher 0 128 → Rat} (h : ∀ E F, P E F ≤ Q E F + y / 2 ^ C.P.lam) :
      (icm fun E => icm (P E)) - (icm fun E => icm (Q E)) ≤ y / 2 ^ C.P.lam := by
    have := expect_mono (idealCipher C.P.lam 128) fun E => expect_mono (idealCipher 0 128) (h E)
    simp only [expect_add, expect_const] at this
    unfold icm; grind
  rw [e1, e2]
  exact ⟨lift fun E F => (step E F).1, lift fun E F => (step E F).2⟩

theorem mean_brk (g : C.Ciph → (C.BrkSig a).Fn → Rat) :
    (C.brkLaw a).mean g = icm fun E => avg fun s => g E (brkE a E s) := by
  simp only [Law.mean, brkLaw, expect_bind, expect_bits, expect_pure]; rfl

theorem lazy_perm (p : Prog PrpSig α) {T : Tab 0 128} (hT : WF T) (f : α → Rat) :
    (p.simulate (S := PrpSig) lazyPerm (Prp.own 0 T)).expect (fun r => f r.1) =
      cexp T fun F => (p.lift (S := PrpSig) fun x => .pure (F.enc 0 x)).expect f := by
  induction p generalizing T with
  | pure x => exact (cexp_const hT _).symm
  | unif m k ih =>
    show _ = cexp T fun F => (Prog.unif m fun i => (k i).lift _).expect f
    simp only [simulate_unif, expect_unif]
    rw [cexp_avg]; exact avg_congr fun i => ih i hT
  | query x k ih =>
    refine Eq.trans ?_ (cexp_step hT ⟨true, 0, x⟩ fun y F =>
      ((k y).lift (S := PrpSig) fun x => .pure (F.enc 0 x)).expect f).symm
    rw [simulate_query, expect_bind, Prp.lazy_own]
    exact expect_congr_on (all_lazyE hT _) fun r hr => ih _ hr.1

theorem prpIdeal_eq (p : Prog PrpSig Bool) : prpIdeal p =
    icm fun F : Cipher 0 128 => (p.lift (S := PrpSig) fun x => .pure (F.enc 0 x)).expect fun b => ind (b = true) := by
  rw [← cexp_nil, ← lazy_perm p WF.nil, prpIdeal, prob_eq, expect_bind]; rfl

theorem prpReal_eq (B : C.RAdv (C.BrkSig a) PrpSig Bool) : (C.brkLaw a).prpReal B = icm fun E : C.Ciph => avg fun s =>
    avg fun k => ev (world (S := PrpSig) E (brkE a E s) (E.enc k)) B fun b => ind (b = true) := by
  simp only [Law.prpReal, mean_brk, Ctx.prpReal, prob_eq, expect_bind, expect_bits, ev]
  exact congrArg icm (funext fun E => avg_congr fun s => avg_congr fun k =>
    congrArg (Prog.expect · _) (lift_world (S := PrpSig) B E _ (E.enc k)))

theorem prpIdeal_eq' (B : C.RAdv (C.BrkSig a) PrpSig Bool) : (C.brkLaw a).prpIdeal B = icm fun E : C.Ciph => avg fun s =>
    icm fun F : Cipher 0 128 => ev (world (S := PrpSig) E (brkE a E s) (F.enc 0)) B fun b => ind (b = true) := by
  simp only [Law.prpIdeal, mean_brk, prpIdeal_eq, ev]
  exact congrArg icm (funext fun E => avg_congr fun s => congrArg icm (funext fun F =>
    congrArg (Prog.expect · _) (lift_world (S := PrpSig) B E _ (F.enc 0))))

theorem _root_.Faest.Sep.forward (C : Ctx) (a : Nat) (ha : a < C.P.lam) : Forward C a := fun B => by
  have r (b : Bool) : 0 ≤ ind (b = true) ∧ ind (b = true) ≤ 1 := ⟨ind_nonneg _, ind_le_one _⟩
  rw [prpReal_eq, prpIdeal_eq']
  exact ⟨fun T h => (close (S := PrpSig) (Nat.le_of_lt ha) (fun e _ => e) B r fun E c => cost_joint E c h).1,
    fun _ _ h1 h2 => (close (S := PrpSig) (Nat.le_of_lt ha) (fun e _ => e) B r fun E c => cost_split E c h1 h2).1⟩

theorem _root_.Faest.Sep.brkPRP : BrkPRP := forBrk_of fun _ C a _ _ ha B tE tB h1 h2 => by
  have := close (S := PermSig) (Nat.le_of_lt ha) (fun e d q => if q.1 then e q.2 else d q.2) B
    (f := fun b => ind (b = true)) (fun _ => ⟨ind_nonneg _, ind_le_one _⟩) fun E c => cost_split E c h1 h2
  have e {κ} (E x) (F : Cipher κ 128) (k) : ((B.inWorld E x).lift (S := PermSig) fun q => .pure (F.answer ⟨q.1, k, q.2⟩)).prob =
      ev (world (S := PermSig) E x fun q => if q.1 then F.enc k q.2 else F.dec k q.2) B fun b => ind (b = true) := by
    rw [prob_eq]; exact congrArg (Prog.expect · _) (lift_world (S := PermSig) B E x fun q => F.answer ⟨q.1, k, q.2⟩)
  simp only [mean_brk, e, expect_bits]
  exact this

end Faest.Sep.Perm
