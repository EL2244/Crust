import Signer.RedDef
import Quant.Up
/-! A table with the points of an environment and pad written over it, and games that compare under it. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical
open Problems (Y Env envLaw)
variable {G : Reg XQ Y} {Q A α τ σ : Type}

/-- The table h with the points of E and pad written over it. -/
noncomputable def landed (E : Env) (pad : Orc.Pad) (h : XQ → Y) (p : XQ) : Y := (Orc.answer id E pad p).elim id h
theorem landed_eq (E : Env) (pad : Orc.Pad) (h : XQ → Y) (p : XQ) : landed E pad h p = (Orc.known E pad p).getD (h p) := by
  unfold landed Orc.answer
  cases Orc.known E pad p <;> rfl

namespace Hd
theorem pcov_of_cov {X β : Type} [DecidableEq X] {R : Reg X Y} {zs : List X} (P : Prog X Y β) (c : Cov zs (QP.ofProg P : QP R X Y β)) :
    Br.PCov zs P := by
  induction P with
  | ret x => trivial
  | ask x k ih => exact ⟨c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
theorem pv_tr {X X' β : Type} [DecidableEq X] [DecidableEq X'] (h : X' → Y) (f : X → Y ⊕ X') (g : β → Rat) (P : Prog X Y β) :
    pv h g (Orc.tr f P) = pv (fun p => (f p).elim id h) g P := by
  induction P with
  | ret x => rfl
  | ask x k ih =>
    show pv h g ((Orc.pass f x).bind fun a => Orc.tr f (k a)) = pv _ g (k ((f x).elim id h))
    unfold Orc.pass
    cases f x with
    | inl y => exact ih y
    | inr z => exact ih (h z)
  | coin d k ih => exact E_congr _ ih
theorem pv_den {X β : Type} [DecidableEq X] {R : Reg X Y} (h : X → Y) (g : β → Rat) (T : QP R X Y β) :
    pv h g (T.den id) = ev h g T R.v0 := by
  show pv _ g ((readAll R.y0 R.pts).bind _) = _
  rw [Br.pv_bind', Br.pv_read, Br.born_congr (fun x hx => Br.rd_mem R.y0 h hx), ev_born, Reg.nrm_v0, Rat.one_mul]
end Hd
open Sd.Hd

theorem land_val {G' : Reg XQ Y} (T : QP G XQ Y Bool) (T' : Env → Orc.Pad → QP G' XQ Y Bool)
    (H : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → ∀ h, ev (landed E pad h) ind T G.v0 ≤ ev h ind (T' E pad) G'.v0) :
    val (FinSum.univ Y) [] T ≤ envLaw.E (fun E => Orc.padLaw.E fun pad => val (FinSum.univ Y) [] (T' E pad)) + 1 / 2 ^ 279 := by
  have hY : Full (FinSum.univ Y) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
  have a := Orc.env_le (X := XQ) id (fun _ _ e => e) (T.den id) ind (test_ind id)
  have e : ∀ i j : DecidableEq XQ, @lazy XQ Y i = @lazy XQ Y j := fun i j => by rw [Subsingleton.elim i j]
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans a (Rat.add_le_add_right.2 (E_mono_supp fun E hE => ?_)))
  · exact congrArg (fun i => ((T.den id).run (@lazy XQ Y i (FinSum.univ Y)) []).E fun r => ind r.1) (Subsingleton.elim _ _)
  have b := Dom.restrict Orc.padLaw (fun pad => @decide pad.Good (Classical.propDecidable _))
    (fun pad => val (FinSum.univ Y) [] (T' E pad)) fun _ => val_nonneg _ _
  rw [Rat.one_mul] at b
  refine Rat.le_trans (E_mono_supp fun pad hp => ?_) b
  obtain ⟨z, -, -, -, c'⟩ := exists_cov hY (QP.ofProg (Orc.tr (Orc.answer id E pad) (T.den id)) : QP G' XQ Y Bool) []
  obtain ⟨zs, hn, hq, hm, c⟩ := exists_cov hY (T' E pad) z
  rw [val_eq hY hn hq _ c, e _ inferInstance, Br.run_pv hY G'.y0 hn ind _ (pcov_of_cov _ (c'.mono hm)) []]
  refine E_mono _ fun h => ?_
  rw [pv_tr, pv_den]
  exact H E pad hE hp h

namespace Hd
theorem orc_land (E : Env) (pad : Orc.Pad) (h : XQ → Y) (v : G.V) :
    (reg G).orc h (fun b => v (Quant.Up.turn (R := G) E pad b)) = G.orc (landed E pad h) v :=
  funext fun (b : G.B) => by
    show v (Quant.Up.turn (R := G) E pad (if Quant.held (G.pt b) then b else G.act (h (G.pt b)) b)) = v (G.act (landed E pad h (G.pt b)) b)
    have hh := Quant.Up.held_eq E pad (G.pt b)
    rw [landed_eq]
    cases k : Orc.known E pad (G.pt b) with
    | none =>
      rw [if_neg (by rw [hh, k]; exact Bool.false_ne_true)]
      unfold Quant.Up.turn
      rw [G.pt_act, k]; rfl
    | some y =>
      rw [if_pos (by rw [hh, k]; rfl)]
      unfold Quant.Up.turn
      rw [k]; rfl
theorem ins_perm {X : Type} {R : Reg X Y} {π : R.B → R.B} (hπ : ∀ b, π (π b) = b) :
    (Quant.insOf (R := R) [()] fun _ b b' => if b' = π b then (1 : Rat) else 0).l = [()] := by
  unfold Quant.insOf
  rw [dif_pos fun w => by
    rw [lsum_cons, lsum_nil, Rat.add_zero, Quant.Up.app_perm, Quant.Up.nrm_perm hπ]]
end Hd

/-- Related states and steps that compare give games that compare. -/
theorem ev_land_via (E : Env) (pad : Orc.Pad) (h : XQ → Y) {f : τ → Q → Orc (A × τ)} {f' : σ → Q → Orc (A × σ)} (Rel : τ → σ → Prop)
    (hs : ∀ t s q g g', Rel t s → (∀ r, 0 ≤ g' r) → (∀ a t' s', Rel t' s' → g (a, t') ≤ g' (a, s')) →
      pv (landed E pad h) g (f t q) ≤ pv h g' (f' s q))
    {g : α × τ → Rat} {g' : α × σ → Rat} (h0 : ∀ r, 0 ≤ g' r) (hg : ∀ a t s, Rel t s → g (a, t) ≤ g' (a, s))
    (T : QP G Q A α) (hP : Quant.Plain T) {t : τ} {s : σ} (hr : Rel t s) (v : G.V) :
    ev (landed E pad h) g (T.via f (fun _ => []) t) v ≤ ev (R := reg G) h g' ((land E pad T).via f' (fun _ => []) s) v := by
  induction T generalizing t s v with
  | ret x => exact Rat.mul_le_mul_of_nonneg_left (hg x t s hr) (G.nrm_nonneg v)
  | ask q k ih =>
    have e1 := ev_ofProg_bind (landed E pad h) g (f t q) (fun r => (k r.1).via f (fun _ => []) r.2) v
    have e2 := ev_ofProg_bind (R := reg G) h g' (f' s q) (fun r => (land E pad (k r.1)).via f' (fun _ => []) r.2) v
    have a := hs t s q (fun r => ev (landed E pad h) g ((k r.1).via f (fun _ => []) r.2) v)
      (fun r => ev (R := reg G) h g' ((land E pad (k r.1)).via f' (fun _ => []) r.2) v) hr
      (fun r => ev_nonneg (R := reg G) h h0 _ v) fun a t' s' r => ih a (hP a) r v
    rw [← e1, ← e2] at a
    exact a
  | coin d k ih => exact E_mono _ fun b => ih b (hP b) hr v
  | meas I k ih => exact lsum_le fun o _ => ih o (hP o) hr _
  | qry u k ih =>
    obtain ⟨rfl, h2⟩ := hP
    have l := ins_perm (R := reg G) (π := Quant.Up.turn (R := G) E pad) (Quant.Up.turn_turn (R := G) E pad)
    have e : (reg G).orc h ((reg G).app ((Quant.insOf (R := reg G) [()] fun _ b b' =>
        if b' = Quant.Up.turn (R := G) E pad b then (1 : Rat) else 0).M ()) v) = G.orc (landed E pad h) v := by
      rw [Quant.Up.insOf_M]
      exact (congrArg _ (Quant.Up.app_perm (G := reg G) (Quant.Up.turn (R := G) E pad) v)).trans (orc_land E pad h v)
    show ev (landed E pad h) g (k.via f (fun _ => []) t) (G.orc (landed E pad h) v) ≤
      lsum (Quant.insOf (R := reg G) [()] fun _ b b' => if b' = Quant.Up.turn (R := G) E pad b then (1 : Rat) else 0).l fun o =>
        ev (R := reg G) h g' ((land E pad k).via f' (fun _ => []) s) ((reg G).orc h ((reg G).app
          ((Quant.insOf (R := reg G) [()] fun _ b b' => if b' = Quant.Up.turn (R := G) E pad b then (1 : Rat) else 0).M o) v))
    rw [l, lsum_cons, lsum_nil, Rat.add_zero, e]
    exact ih h2 hr _
theorem land_budget (E : Env) (pad : Orc.Pad) {c : Q → Nat} {cq n : Nat} {T : QP G Q A α} (h : T.Budget c cq n) :
    (land E pad T).Budget c cq n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact fun _ => ⟨h.1, ih h.2⟩
end MlDsa.Signer.Sd
