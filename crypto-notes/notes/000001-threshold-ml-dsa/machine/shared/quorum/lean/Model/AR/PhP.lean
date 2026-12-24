import Model.AR.PhJ
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {φ : RPhase} {γ δ : Type} {F : γ → SB K → Prop}
  {S : γ → SB K → δ → RW K → Prop}

theorem pp_hon {R : Par} (ok : R.Ok) {X : List Id} (nd : X.Nodup) (hX : ∀ j ∈ X, j ∈ R.S) : X.length ≤ (R.hon X).length + R.f := by
  have a : X.length = (R.hon X).length + (R.cor X).length := by
    unfold Par.hon Par.cor
    clear nd hX
    induction X with
    | nil => rfl
    | cons a l ih => cases e : R.C a <;> simp only [List.filter_cons, e, List.length_cons] <;> simp <;> omega
  have b := List.Nodup.length_le_of_subset (nd.filter R.C) (l₂ := R.cOld) fun j hj =>
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, by simpa using ok.S_old j (hX j (List.mem_filter.1 hj).1)⟩, (List.mem_filter.1 hj).2⟩
  have := ok.S_cor
  unfold Par.cor at a; omega
/-- The counted opening holds more than f entries of honest holders. -/
theorem Here.seen (He : Here c s x σ z P rid cs k Q m ρ P' cm) (I : Inv c none s x σ z) {ok : What → Prop} {u : Vec} {n : Nat} {a : Common}
    {tg : Id → Bool} (ct : Counted (c.U.par P.hd) P.i u n a tg) (ni : tg P.i = false) (own : ∃ w, ok w ∧ (rid, P.i, w, u) ∈ σ.said)
    (oth : ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, tg j = true → ∃ w, ok w ∧ (rid, j, w, a.ents j) ∈ σ.said) :
    Seen z.w.1 (c.U.par P.hd) (σ.num rid) ok a.ents n := by
  obtain ⟨-, -, -, -, -, hr, ro, me⟩ := He.up I
  obtain ⟨-, -, -, c1, c2, c3, c4⟩ := ct
  have nd := (nodup_of_ltL ro.S_sorted).filter tg
  have l := pp_hon ro nd fun j q => (List.mem_filter.1 q).1
  have mem : ∀ j ∈ (c.U.par P.hd).hon ((c.U.par P.hd).S.filter tg), j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S ∧ tg j = true := fun j q =>
    let ⟨a, b⟩ := tw_mem_hon.1 q; ⟨tw_mem_hon.2 ⟨(List.mem_filter.1 a).1, b⟩, (List.mem_filter.1 a).2⟩
  refine ⟨c1, c4, P.i :: (c.U.par P.hd).hon ((c.U.par P.hd).S.filter tg), List.nodup_cons.2 ⟨fun q => ?_, nd.filter _⟩, fun j q => ?_,
    by rw [List.length_cons]; omega, fun j q => ?_⟩
  · have := (mem _ q).2; rw [ni] at this; cases this
  · exact (List.mem_cons.1 q).elim (· ▸ me) fun q => (mem j q).1
  · rcases List.mem_cons.1 q with rfl | q
    · obtain ⟨w, d, e⟩ := own; exact ⟨w, d, (said_iff I hr).2 (c2 ▸ e)⟩
    · obtain ⟨w, d, e⟩ := oth j (mem j q).1 (mem j q).2; exact ⟨w, d, (said_iff I hr).2 e⟩
/-- The tests of echo tags, with what a valid tag of an honest holder shows. -/
theorem checks_tri {nm : Tn} {e tags} {kk : (Id → Bool) → BP K γ} {k' : (Id → Bool) → M K δ} (A : InPh c s h t P rid cs k φ)
    (H : RInv c s x σ z) (hn : nm = .wListed ∨ ∃ L, nm = .gv L)
    (hk : ∀ tg y z', RInv c s y σ z' → Grow x y → tg P.i = false → (∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, tg j = true →
      ∃ n, Aside c s y σ n nm j P.i th (e j)) → Tri c F (kk tg) (k' tg) y z' S) :
    Tri c F ((checks P.pk P.i th nm (c.U.par P.hd).S e tags).bind kk)
      ((loc c.cd c.nk c.cm σ (checks P.pk P.i th nm (c.U.par P.hd).S e tags)).bind k') x z S := by
  obtain ⟨Q, m, ρ, P', cm, He, -⟩ := A.here H
  refine Tri.bind (Tri.checks H.inv.same H.inv.sound) fun tg y tg' z' ⟨q, B, _, ep, _, o1, o2⟩ => ?_
  subst q
  have H' := H.both B (NewP.of_eq ep _)
  refine hk _ y z' H' B.grow (Bool.eq_false_iff.2 fun q => (o1 _ q).2 rfl) fun j hj q => ?_
  obtain ⟨j1, j2⟩ := tw_mem_hon.1 hj
  obtain ⟨u, g⟩ := Option.isSome_iff_exists.1 (o2 j q (Bool.eq_false_iff.2 fun v => by
    rw [(He.pk j j1 (o1 j q).2).2.1 v] at j2; cases j2))
  refine ⟨_, ((H'.inv.echo _ _ _ _ _ _ _ (ep ▸ g)).resolve_left fun o => o.not_cold (((He.pk j j1 (o1 j q).2).2.2 j2).grow B.grow)).resolve_left
    fun ⟨_, _, _, _, kn, _, _, tl, _⟩ => ?_⟩
  obtain ⟨_, co⟩ := kn.sent.1.core'
  have := co.tl_run tl
  rcases hn with rfl | ⟨_, rfl⟩ <;> cases this

end E2E.AR
