import Model.QL.ReDef
import Model.QM.Hop1a
import Model.QM.Hop1b
import Model.QM.Flat
/-! The values of the three games for a fixed table. -/
namespace Skel.Q.Re
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y Q A : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y} (S : Re X Q A) (uY : List Y)

abbrev RA (R : Reg X Y) (Q A : Type) := QP R (X ⊕ Q) (Y ⊕ A) Bool
noncomputable def fresh (l : List X) : Dist (Option Y × Table X Y) := (pickProg (fun _ => false) l).run (lazy uY) []
/-- The points get fresh values, also where they were written before. -/
noncomputable def ovw (ov : Table X Y) : X ⊕ Q → Prog X Y ((Y ⊕ A) × Table X Y)
  | .inl x => Pubs.askH ov x fun y => .ret (.inl y, ov)
  | .inr q => .coin (S.D q) fun a => .coin (fresh uY (S.pts q a)) fun r => .ret (.inr a, r.2 ++ ov)
variable (g : X → Y)
def Rv (T : RA R Q A) (v : R.V) : Rat := ev g ind (S.realG T) v
noncomputable def Po (T : RA R Q A) (ov : Table X Y) (v : R.V) : Rat := ev g ind ((T.via (S.ovw uY) id ov).map Prod.fst) v
noncomputable def So (T : RA R Q A) (ov : Table X Y) (v : R.V) : Rat := ev g ind ((T.via (S.stop uY) id ov).map Prod.fst) v

theorem Rv_zero (T : RA R Q A) : S.Rv g T (fun _ => 0) = 0 := ev_zero ..
theorem Po_zero (T : RA R Q A) (ov) : S.Po uY g T ov (fun _ => 0) = 0 := ev_zero ..
theorem Po_nonneg (T : RA R Q A) (ov) (v : R.V) : 0 ≤ S.Po uY g T ov v := ev_nonneg _ (fun _ => ind_nonneg _) ..
theorem Po_le (T : RA R Q A) (ov) (v : R.V) : S.Po uY g T ov v ≤ R.nrm v := ev_le _ (test_ind id) ..
omit g in
theorem Po_quad {η : Rat} (hη : 0 < η) (T : RA R Q A) : Quad η fun g (_ : Option Y) v => S.Po uY g T [] v :=
  ⟨fun _ _ _ _ => ev_near _ hη (test_ind id) .., fun _ _ _ => Po_le .., fun _ _ _ => Po_nonneg .., fun _ _ => Po_zero ..⟩

section steps
variable (k : Y ⊕ A → RA R Q A) (ov : Table X Y) (v : R.V)
theorem Rv_ask (q : X ⊕ Q) : S.Rv g (.ask q k) v = pv g (fun r => S.Rv g (k r.1) v) (S.real () q) := by
  unfold Rv realG QP.map
  rw [QP.via, QP.bind_assoc, ev_ofProg_bind]
theorem Po_ask (q : X ⊕ Q) : S.Po uY g (.ask q k) ov v = pv g (fun r => S.Po uY g (k r.1) r.2 v) (S.ovw uY ov q) := by
  unfold Po QP.map
  rw [QP.via, QP.bind_assoc, ev_ofProg_bind]
theorem So_ask (q : X ⊕ Q) : S.So uY g (.ask q k) ov v = pv g (fun r => S.So uY g (k r.1) r.2 v) (S.stop uY ov q) := by
  unfold So QP.map
  rw [QP.via, QP.bind_assoc, ev_ofProg_bind]
theorem Rv_hash (x : X) : S.Rv g (.ask (.inl x) k) v = S.Rv g (k (.inl (g x))) v := by rw [Rv_ask]; rfl
theorem Rv_draw (q : Q) : S.Rv g (.ask (.inr q) k) v = (S.D q).E fun a => S.Rv g (k (.inr a)) v := by rw [Rv_ask]; rfl
theorem Po_hash (x : X) : S.Po uY g (.ask (.inl x) k) ov v = S.Po uY g (k (.inl (over ov g x))) ov v := by
  rw [Po_ask]
  simp only [ovw]
  rw [pv_askH]; rfl
theorem Po_draw (q : Q) : S.Po uY g (.ask (.inr q) k) ov v =
    (S.D q).E fun a => (fresh uY (S.pts q a)).E fun r => S.Po uY g (k (.inr a)) (r.2 ++ ov) v := by rw [Po_ask]; rfl
theorem So_hash (x : X) : S.So uY g (.ask (.inl x) k) ov v = S.So uY g (k (.inl (over ov g x))) ov v := by
  rw [So_ask]
  simp only [stop]
  rw [pv_askH]; rfl
theorem So_draw (q : Q) : S.So uY g (.ask (.inr q) k) ov v = (S.D q).E fun a =>
    if (S.pts q a).any fun x => (look ov x).isSome then 0 else (fresh uY (S.pts q a)).E fun r => S.So uY g (k (.inr a)) (r.2 ++ ov) v := by
  rw [So_ask]
  simp only [stop, pv]
  refine E_congr _ fun a => ?_
  split
  · exact pv_fail ..
  · rfl
end steps
theorem Rv_coin {β : Type} (d : Dist β) (k : β → RA R Q A) (v) : S.Rv g (.coin d k) v = d.E fun b => S.Rv g (k b) v := rfl
theorem Po_coin {β : Type} (d : Dist β) (k : β → RA R Q A) (ov v) : S.Po uY g (.coin d k) ov v = d.E fun b => S.Po uY g (k b) ov v := rfl
theorem So_coin {β : Type} (d : Dist β) (k : β → RA R Q A) (ov v) : S.So uY g (.coin d k) ov v = d.E fun b => S.So uY g (k b) ov v := rfl
theorem Rv_meas {β : Type} (M : Ins R β) (k : β → RA R Q A) (v) :
    S.Rv g (.meas M k) v = lsum M.l fun o => S.Rv g (k o) (R.app (M.M o) v) := rfl
theorem Po_meas {β : Type} (M : Ins R β) (k : β → RA R Q A) (ov v) :
    S.Po uY g (.meas M k) ov v = lsum M.l fun o => S.Po uY g (k o) ov (R.app (M.M o) v) := rfl
theorem So_meas {β : Type} (M : Ins R β) (k : β → RA R Q A) (ov v) :
    S.So uY g (.meas M k) ov v = lsum M.l fun o => S.So uY g (k o) ov (R.app (M.M o) v) := rfl
theorem Rv_qry (u) (k : RA R Q A) (v) : S.Rv g (.qry u k) v = S.Rv g k (R.orc (over (u ++ []) g) v) := rfl
theorem Po_qry (u) (k : RA R Q A) (ov v) : S.Po uY g (.qry u k) ov v = S.Po uY g k ov (R.orc (over (u ++ ov) g) v) := rfl
theorem So_qry (u) (k : RA R Q A) (ov v) : S.So uY g (.qry u k) ov v = S.So uY g k ov (R.orc (over (u ++ ov) g) v) := rfl
theorem ret_RP (b : Bool) (ov) (v : R.V) : S.Rv g (.ret b) v = S.Po uY g (.ret b : RA R Q A) ov v := rfl
theorem ret_PS (b : Bool) (ov) (v : R.V) : S.Po uY g (.ret b : RA R Q A) ov v = S.So uY g (.ret b) ov v := rfl

theorem Po_eff (T : RA R Q A) (u ov : Table X Y) (v : R.V) : S.Po uY g T (u ++ ov) v = S.Po uY (over ov g) T u v := by
  induction T generalizing u v with
  | ret f => rfl
  | coin d k ih => exact E_congr _ fun b => ih b u v
  | meas M k ih => exact lsum_congr fun o _ => ih o u _
  | qry w k ih => rw [Po_qry, Po_qry, ih, ← List.append_assoc, over_append (w ++ u)]
  | ask q k ih =>
    cases q with
    | inl x => rw [Po_hash, Po_hash, ih, over_append]
    | inr q =>
      rw [Po_draw, Po_draw]
      exact E_congr _ fun a => E_congr _ fun r => by rw [← List.append_assoc, ih]
theorem Po_draw' (k : Y ⊕ A → RA R Q A) (v : R.V) (q : Q) : S.Po uY g (.ask (.inr q) k) [] v =
    (S.D q).E fun a => (fresh uY (S.pts q a)).E fun r => S.Po uY (over r.2 g) (k (.inr a)) [] v := by
  rw [Po_draw]
  refine E_congr _ fun a => E_congr _ fun r => ?_
  rw [List.append_nil, ← Po_eff, List.nil_append]

omit g in
theorem pick_len (l : List X) (τ : Table X Y) {r} (h : ((pickProg (fun _ => false) l).run (lazy uY) τ).Supp r) :
    r.2.length ≤ τ.length + l.length := by
  induction l generalizing τ with
  | nil => rw [supp_pure h]; exact Nat.le_refl _
  | cons x l ih =>
    obtain ⟨u, hu, hr⟩ := supp_bind h
    have a := ih _ hr
    have b : u.2.length ≤ τ.length + 1 := by
      unfold lazy at hu
      split at hu
      · rw [supp_pure hu]; exact Nat.le_succ _
      · obtain ⟨y, _, rfl⟩ := supp_map hu; exact Nat.le_refl _
    simp only [List.length_cons]
    omega

/-- The points that can be drawn lie in zs. -/
def CC (zs : List X) : RA R Q A → Prop
  | .ret _ => True
  | .coin d k => ∀ b, d.Supp b → CC zs (k b)
  | .meas M k => ∀ o ∈ M.l, CC zs (k o)
  | .qry _ k => CC zs k
  | .ask (.inl _) k => ∀ y, CC zs (k (.inl y))
  | .ask (.inr q) k => ∀ a, (S.D q).Supp a → (∀ x ∈ S.pts q a, x ∈ zs) ∧ CC zs (k (.inr a))
omit g in
theorem CC.mono {zs zs' : List X} (h : ∀ x ∈ zs, x ∈ zs') {T : RA R Q A} (c : CC S zs T) : CC S zs' T := by
  induction T with
  | ret f => trivial
  | coin d k ih => exact fun b hb => ih b (c b hb)
  | meas M k ih => exact fun o ho => ih o (c o ho)
  | qry u k ih => exact ih c
  | ask q k ih =>
    cases q with
    | inl x => exact fun y => ih _ (c y)
    | inr q => exact fun a ha => ⟨fun x hx => h x ((c a ha).1 x hx), ih _ (c a ha).2⟩
omit g in
theorem exists_CC (hY : Full uY) (T : RA R Q A) : ∃ zs, CC S zs T := by
  induction T with
  | ret f => exact ⟨[], trivial⟩
  | coin d k ih => exact cover_supp (fun b zs => CC S zs (k b)) (fun _ _ _ h c => CC.mono S h c) ih d
  | meas M k ih => exact cover_list (fun o zs => CC S zs (k o)) (fun _ _ _ h c => CC.mono S h c) ih M.l
  | qry u k ih => exact ih
  | ask q k ih =>
    cases q with
    | inl x =>
      obtain ⟨zs, hz⟩ := cover_list (fun y zs => CC S zs (k (.inl y))) (fun _ _ _ h c => CC.mono S h c) (fun y => ih _) uY
      exact ⟨zs, fun y => hz y (hY.all y)⟩
    | inr q =>
      exact cover_supp (fun a zs => (∀ x ∈ S.pts q a, x ∈ zs) ∧ CC S zs (k (.inr a)))
        (fun _ _ _ h c => ⟨fun x hx => h x (c.1 x hx), CC.mono S h c.2⟩) (fun a => by
          obtain ⟨u, hu⟩ := ih (.inr a)
          exact ⟨S.pts q a ++ u, fun x hx => List.mem_append_left _ hx, CC.mono S (fun x hx => List.mem_append_right _ hx) hu⟩) (S.D q)

end Skel.Q.Re
