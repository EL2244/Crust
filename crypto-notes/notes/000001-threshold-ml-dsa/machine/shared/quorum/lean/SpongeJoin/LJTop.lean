import Adaptive.JTop
import SpongeJoin.LJSim
import SpongeJoin.LJBud
import SpongeJoin.LJCoins
/-! What depends on ML-KEM or on the pad in Adaptive/JTop, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable [Kit]
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size}

/-- The end in the model, after the last program T. -/
noncomputable def endA (Z : Size) (E : Env) {β : Type} (pr : Setup → RWorld K → Prop) (fin : EndA K β) (T : RCA β) (z : ZA K) (b : BK) : PP (Bool × BK) :=
  (playA Z E T z b).bind fun r =>
    (if pr r.1.2.U r.1.2.s then AX.up (fin E r.1.1 r.1.2.U r.1.2.s) else .ret false).via (boxPA codec Z.k Z.r) r.2
theorem endA_eq (U : Setup) (E : Env) {β : Type} (pr) (fin : EndA K β) (B : RAdvA K β) :
    (rprogA U Z.cap Z.n false pr B fin E).via (boxPA codec Z.k Z.r) ({}, {}) = endA Z E pr fin (B E) { U := U } ({}, {}) := by
  unfold rprogA endA playA; rw [via_bind]
theorem endA_bind (E : Env) {α β : Type} (pr) (fin : EndA K β) (T : RCA α) (f : α → RCA β) (z b) :
    endA Z E pr fin (T.bind f) z b = (playA Z E T z b).bind fun r => endA Z E pr fin (f r.1.1) r.1.2 r.2 := by
  unfold endA; rw [playA_bind, bind_bind]

/-- The end of a forgery, where c gives the premise pr unless two answers meet. -/
theorem forged_le {E pad Ω w x h0 z b gs fs u v} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (o : Forgery) {c pr : Prop} [Decidable pr] (hc : c → ¬ Coll b.1.ro → pr) :
    (under Ω (onto (askE E pad) (judge (·.flag) (fun o w => c ∧ w.Born (codeMachine code) o.1.nat ∧ ¬ w.Signed x.W o.1.nat o.2.1.nat) Orc.strict o w))).E ind ≤
      (under Ω ((if pr then AX.up (rforgedA E (forgery o x.s) z.U z.s) else .ret false).via (boxPA codec Z.k Z.r) b)).E
        hit := by
  have n : ∀ r : Bool × BK, 0 ≤ hit r := fun r => ind_nonneg _
  simp only [judge, h.rel.flag, Bool.false_eq_true, if_false]
  split
  · next c =>
    obtain ⟨y, hv⟩ := (show NoCoin (Orc.strict o.1.nat o.2.1.nat o.2.2.nat) from
      (verify_noCoin ..).bind fun _ => trivial).gives (oracleOf Ω E pad)
    rw [gives_under (gives_onto (gives_askE Ω E pad) (hv.map _))]
    by_cases e : y = some false
    · subst e; exact Rat.le_trans (le_of_eq' rfl) (E_nonneg _ n)
    obtain ⟨k1, k2⟩ := born h.rel c.2.1
    have one : ∀ x, ind x ≤ (1 : Rat) := fun x => (test_ind id x).2
    split
    · unfold rforgedA rforged
      rw [up_via, if_pos ⟨k1, fun hs => c.2.2 (k2 ▸ h.signed hs)⟩]
      rw [← k2] at hv
      obtain ⟨b', g⟩ := liftB_gives codec Z.k Z.r (strict_gives Ω hE hp _ _ _ hv e) b
      rw [show (forgery o x.s).2.1 = o.2.1.nat from rfl, show (forgery o x.s).2.2 = o.2.2.nat from rfl, gives_under g]
      exact one _
    · next hb =>
      rw [via, under_ret, hit, decide_eq_true (Classical.byContradiction fun a => hb (hc c.1 a))]
      exact one _
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ n)
end Threshold.Moulin.Ora
