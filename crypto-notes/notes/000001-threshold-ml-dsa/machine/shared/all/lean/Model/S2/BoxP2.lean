import Model.S2.BoxP1
namespace E2E.S2.Bx.Pl
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} {R : OReg K} {cd : Codec} {nk cm : Nat}

theorem pvia_bind {Q A Q' A' α β τ : Type} (i : τ → Q → Prog Q' A' (A × τ)) (P : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (P.bind f).via i t = (P.via i t).bind fun r => (f r.1).via i r.2 := by
  have as : ∀ {a b c : Type} (P : Prog Q' A' a) (f : a → Prog Q' A' b) (g : b → Prog Q' A' c),
      (P.bind f).bind g = P.bind fun x => (f x).bind g := fun P f g => by
    induction P with
    | ret x => rfl
    | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  induction P generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, Prog.via, as, ih]
  | coin d k ih => simp only [Prog.bind, Prog.via, ih]
theorem pv_via_map {Q A α β τ : Type} (g : Call K → Big) (i : τ → Q → OP K (A × τ)) (P : Prog Q A α) (φ : α → β) (t : τ) (F : β × τ → Rat) :
    Skel.Q.pv g F ((P.map φ).via i t) = Skel.Q.pv g (fun r => F (φ r.1, r.2)) (P.via i t) := by
  unfold Prog.map; rw [pvia_bind, pv_bind]; rfl

variable (ok : Call K → Prop)
noncomputable def PV (cd : Codec) (nk cm : Nat) (g : Call K → Big) (T : TT R) (h : BH K) (r : RS K) (v : R.V) : Rat :=
  ev g ind (plainT cd nk cm T false ok h r) v
variable {q : BQ K} {f : BA K → TT R} {h : BH K} {r r' : RS K} {v : R.V} {g g' : Call K → Big}
theorem PV_ask : PV ok cd nk cm g (.ask q f) h r v = if Fair cd h q then
    pr ok (kst K nk cm) g (fun (a : BA K × ISt K) t k => PV ok cd nk cm g (f a.1) ((q, a.1) :: h) (setRo (a.2, k) t) v) (boxJP cd r.1 q) r.1.ro r.2 else 0 := by
  have e : PV ok cd nk cm g (.ask q f) h r v = Skel.Q.pv g (fun y => PV ok cd nk cm g (f y.1.1) y.1.2.1 (y.1.2.2, y.2) v)
      ((guard cd (plainE ok cd) (h, r.1) q).via (kemIn (kst K nk cm)) r.2) := by
    unfold PV plainT shut plainK QP.map
    rw [QP.via, QP.bind_assoc, QP.via_bind, QP.via_ofProg, QP.bind_assoc, ev_ofProg_bind]; rfl
  rw [e]; unfold guard
  split
  · unfold plainE
    rw [pv_via_map, pv_via_map]
    exact pr_eq ok (kst K nk cm) g (fun (a : BA K × ISt K) t k => PV ok cd nk cm g (f a.1) ((q, a.1) :: h) (setRo (a.2, k) t) v) _ _ _
  · exact E_zero_dist _
theorem PV_qry (u : Tab K) (T : TT R) : PV ok cd nk cm g (.qry u T) h r v =
    PV ok cd nk cm g T h r (R.orc (Q.over u (Q.over r.1.ro g)) v) := by
  show PV ok cd nk cm g T h r (R.orc (Q.over ((u ++ r.1.ro) ++ []) g) v) = _
  rw [List.append_nil, over_append]
theorem PV_le (T : TT R) : PV ok cd nk cm g T h r v ≤ R.nrm v := ev_le _ (test_ind id) _ _
theorem PV_nn (T : TT R) : 0 ≤ PV ok cd nk cm g T h r v := ev_nonneg _ ind_nonneg _ _

theorem step_resp {A : Rat} {F : BA K → RS K → Rat} (h1 : ∀ a r r', Same r r' → F a r = F a r') (h2 : ∀ a r, 0 ≤ F a r)
    (h3 : ∀ a r, F a r ≤ A) (hs : Same r r') :
    (rstep cd nk cm r q).E (fun y => F y.1 y.2) = (rstep cd nk cm r' q).E fun y => F y.1 y.2 := by
  by_cases z : A = 0
  · have : ∀ a r, F a r = 0 := fun a r => Rat.le_antisymm (z ▸ h3 a r) (h2 a r)
    simp only [this, E_zero]
  · have A0 : 0 ≤ A := Rat.le_trans (h2 (.bit true) r) (h3 _ _)
    have i0 := inv_nonneg' A0
    have := (Fn.step (cd := cd) (nk := nk) (cm := cm) (F := fun a r => A⁻¹ * F a r) (fun a =>
      ⟨fun r r' s => by rw [h1 a r r' s], fun r => Rat.mul_nonneg i0 (h2 a r), fun r => by
        have := Rat.mul_le_mul_of_nonneg_left (h3 a r) i0
        rwa [Rat.inv_mul_cancel A z] at this⟩) q).resp r r' hs
    simp only [E_mul_left] at this
    have m := congrArg (A * ·) this
    simp only [← Rat.mul_assoc, Rat.mul_inv_cancel A z, Rat.one_mul] at m
    exact m
theorem same_refl (r : RS K) : Same r r := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem same_strip (hs : Same r r') : Same (setRo r []) (setRo r' []) := ⟨hs.τ, fun _ => rfl, hs.names, hs.priv, hs.encs, hs.made, hs.decd, hs.kem⟩
theorem over_eff_nil (g : Call K → Big) : Q.over ([] : Tab K) g = g := over_nil g
theorem PV_congr (T : TT R) : ∀ (h : BH K) (r r' : RS K) (g g' : Call K → Big) (v : R.V), Same (setRo r []) (setRo r' []) →
    Q.over r.1.ro g = Q.over r'.1.ro g' → PV ok cd nk cm g T h r v = PV ok cd nk cm g' T h r' v := by
  induction T with
  | ret x => intro h r r' g g' v _ _; rfl
  | coin d k ih => intro h r r' g g' v s e; exact E_congr _ fun b => ih b h r r' g g' v s e
  | meas I k ih => intro h r r' g g' v s e; exact lsum_congr fun o _ => ih o h r r' g g' _ s e
  | qry u T ih => intro h r r' g g' v s e; rw [PV_qry, PV_qry, e]; exact ih h r r' g g' _ s e
  | ask q f ih =>
    intro h r r' g g' v s e
    rw [PV_ask, PV_ask]
    split
    · have one : ∀ (r : RS K) (g : Call K → Big), Q.over r.1.ro g = Q.over r'.1.ro g' →
          pr ok (kst K nk cm) g (fun a t k => PV ok cd nk cm g (f a.1) ((q, a.1) :: h) (setRo (a.2, k) t) v) (boxJP cd r.1 q) r.1.ro r.2 =
          evalD ok (Q.over r'.1.ro g') (fun x => (fin cd nk cm (setRo r []) q x).E fun y =>
            PV ok cd nk cm (Q.over r'.1.ro g') (f y.1) ((q, y.1) :: h) (setRo y.2 []) v) (reads cd r.1.names q) := fun r g e => by
        rw [← pd_step ok _ (fun a z => PV ok cd nk cm (Q.over r'.1.ro g') (f a) ((q, a) :: h) z v) r q]
        exact pr_pd ok _ g _ (fun a t k et => ih a.1 _ (setRo (a.2, k) t) (setRo (a.2, k) []) g _ v (same_refl (setRo (a.2, k) [])) (et.trans (over_eff_nil _).symm)) _ _ _ e
      rw [one r g e, one r' g' rfl, show r.1.names = r'.1.names from s.names]
      refine congrArg (fun G => evalD ok _ G _) (funext fun x => ?_)
      have rs : ∀ a (z z' : RS K), Same z z' → PV ok cd nk cm (Q.over r'.1.ro g') (f a) ((q, a) :: h) (setRo z []) v =
          PV ok cd nk cm (Q.over r'.1.ro g') (f a) ((q, a) :: h) (setRo z' []) v := fun a z z' w => ih a _ (setRo z []) (setRo z' []) _ _ v (same_strip (r := z) (r' := z') w) rfl
      rcases x with _ | ⟨a, _ | n⟩
      · exact step_resp rs (fun _ _ => PV_nn ok _) (fun _ _ => PV_le ok _) s
      · simp only [fin, E_pure]; exact rs a _ _ s
      · simp only [fin, E_pure]; exact rs a _ _ (s.pushN n)
    · rfl
theorem PV_step (hf : Fair cd h q) : PV ok cd nk cm g (.ask q f) h (setRo r []) v =
    evalD ok g (fun x => (fin cd nk cm (setRo r []) q x).E fun y => PV ok cd nk cm g (f y.1) ((q, y.1) :: h) (setRo y.2 []) v)
      (reads cd r.1.names q) := by
  rw [PV_ask, if_pos hf]
  refine Eq.trans ?_ (pd_step ok g (fun a z => PV ok cd nk cm g (f a) ((q, a) :: h) z v) (setRo r []) q)
  exact pr_pd ok _ g g (fun a t k et => PV_congr ok _ _ (setRo (a.2, k) t) (setRo (a.2, k) []) g g v (same_refl (setRo (a.2, k) [])) (et.trans (over_eff_nil _).symm)) _ _ _ (over_eff_nil _)

end E2E.S2.Bx.Pl
