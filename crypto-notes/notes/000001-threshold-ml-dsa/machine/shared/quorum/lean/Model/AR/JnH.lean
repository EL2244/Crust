import Model.AR.JnB
import Model.AR.FiC
/-! Keys that the adversary can know serve no honest pair and no honest rounder. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {rid : Y}
  {u : Msg} {ρ : Rec K}

theorem Base.sv_cold (B : Base c s x) (st : Static c s x P) : ¬ Hot x (x.1.name P.sv) := fun q => by
  obtain ⟨_, _, _, _, _, _, a, _⟩ := st.draw
  rw [a] at q; exact st.stands (B.felt _ q)
theorem Base.planB_cold (B : Base c s x) (co : Core c s x P u ρ) {e} (he : e ∈ planB x.1 ρ) : ¬ Hot x e.1.1 := by
  have sy := B.says co
  have sv := B.sv_cold sy.static
  unfold planB at he; rw [sy.entry] at he; split at he
  · rename_i d g
    have : x.1.name d = .der (x.1.name P.sv) (.seed P.th P.i 0) := by
      cases co with
      | run _ tk _ _ q | pass _ tk _ _ _ _ q =>
        subst q; dsimp only at g; subst g
        have dr := tk.drawn; unfold Drawn at dr; split at dr
        · obtain ⟨d', _, e, _, a, _⟩ := dr; cases e; exact a
        · cases dr.1
      | _ => cases g
    rw [List.mem_singleton.1 he]; dsimp only; rw [this]; exact sv
  · split at he
    · obtain ⟨⟨d, a⟩, g, rfl⟩ := List.mem_map.1 he
      obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
      dsimp only; rw [(sd.2 a d (List.mem_zipIdx_iff_getElem?.1 g)).2]; exact sv
    · cases he
theorem Inv0.planS_cold (I : Inv0 c cur s x σ z) (h : Two σ Q rid) {al r e} (he : e ∈ planS c.U al x.1 Q r) : ¬ Hot x e.1.1 := by
  obtain ⟨d, hd, hc, m, rfl⟩ := plan_mem.1 he
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h
  obtain ⟨u, ρ, co, _⟩ := b.core
  have sy := I.says co
  rw [b.eq] at hd hc
  obtain ⟨a1, _, _, a4⟩ := call_name (P := P) sy.rk hd
  have cd := sy.cold _ a1 hc
  show ¬ Hot x (x.1.name d.1)
  rw [a4 cd.sec.1]; unfold keyN; split <;> exact fun q => Hot.not_cold (by exact q) cd
/-- What the ideal game has used under a hot key is taught. -/
theorem Inv0.hot_known (I : Inv0 c cur s x σ z) {k : GK K} (hu : k ∈ z.used) (ht : Hot x k.1) : k ∈ z.known := by
  rcases I.used k hu with g | ⟨Q, r, q, hk⟩ | ⟨e, l, g, hk⟩ | ⟨_, _, _, o, _, hk⟩
  · exact g.1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact absurd ht (I.planS_cold q he)
  · obtain ⟨⟨_, _, _, o, _, _, _, rfl⟩, _⟩ := I.blk e.1 e.2 l g
    obtain ⟨_, a, _⟩ := o.sent; obtain ⟨_, co⟩ := a.core'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact absurd ht (I.base.planB_cold co he)
  · obtain ⟨_, a, _⟩ := o.sent; obtain ⟨_, co⟩ := a.core'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact absurd ht (I.base.planB_cold co he)

end E2E.AR
