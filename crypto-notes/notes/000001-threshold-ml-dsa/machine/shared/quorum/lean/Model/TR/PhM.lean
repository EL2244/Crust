import Model.TR.PsB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner}
  {ρ : Rec K} {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {φ : RPhase}

theorem post_vchecks (pk : Id → Nat) (i : Id) (tags : Id → Bytes) : ∀ (l : List Id) (x : SB K),
    Post c (each (fun j => getBit (.check (pk j) (.vtag j i th none) 64 (tags j))) l) x fun bs y => y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧
      ∀ e ∈ l.zip bs, e.2 = true → isVal (x.1.name (pk e.1)) = true ∨ (look x.1.priv (x.1.name (pk e.1), .vtag e.1 i th none)).isSome
  | [], _ => Post.ret ⟨rfl, rfl, nofun⟩
  | j :: l, x => (post_check (by rfl)).bind fun b y ⟨p1, p2, p3⟩ => (post_vchecks pk i tags l y).map fun bs u ⟨q1, q2, q3⟩ =>
    ⟨q1.trans p1, q2.trans p2, fun e he r => by
      rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨w, -, a⟩ := p3 r
        revert a; dsimp only
        cases x.1.name (pk j) <;> intro a <;> first | exact .inl rfl | exact .inr (by rw [← p1]; exact Option.isSome_iff_exists.2 ⟨w, a⟩)
      · have := q3 e he r
        unfold ISt.name at this ⊢; rwa [p1, p2] at this⟩
theorem keeps_unseal (c : Cx) (h t : Nat) (tags : Id → Bytes) : Keeps (K := K) c (.unseal h t tags) :=
  fun s x σ z H => phase_tri H fun P rid cs k φ A => by
    unfold runseal sUnseal
    refine tri_ite (fun _ => Tri.ret ⟨rfl, H⟩) fun _ => ?_
    refine Tri.bind (((Tri.dry (D := No) (AllQ.each fun _ _ => .getBit (by rfl)) (AllQ.each fun _ _ => .getBit (by rfl))
      H.inv.same H.inv.sound).post (post_vchecks P.pk P.i tags _ x)).mono (fun _ _ _ _ q => q) nofun)
      fun bs y bs' z₁ ⟨⟨e1, B, _, ep⟩, _, en, ok⟩ => ?_
    subst e1
    have H₁ := H.both B (NewP.of_eq ep _)
    refine tri_ite (fun _ => Tri.ret ⟨rfl, H₁⟩) fun w => ?_
    obtain ⟨Q, m, ρ, P', cm, He, ph⟩ := A.here H₁
    obtain ⟨R, th', u, ps, e1, e2, e3, -⟩ := He.psent H₁.inv ph
    have et : (φ.ms ++ φ.M).take 32 = φ.ms := List.take_left' ph.len
    have b := ps.bound H₁.inv (by dsimp only; rw [et, e2, e3]; exact Classical.not_not.1 w) fun j _ hL => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hL
      have := ok e (List.mem_filter.1 he).1 (List.mem_filter.1 he).2
      rw [← ep, ← show y.1.name (P.pk e.1) = x.1.name (P.pk e.1) by unfold ISt.name; rw [en]] at this
      rw [e1]
      exact this.imp_right fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q; H₁.inv.ps.tag _ _ _ _ _ q
    have ev : vtags P = vtags R := by funext a b d; unfold vtags; rw [e1, e2]
    rw [ev]
    exact Tri.bind ((ps_loop (Pe := eraseP P) e1.symm e2.symm false _ y σ z₁ (fun j hj => pG_eq e3 e2 ▸ bound_pG hj) H₁ ps fun _ => b).mono
      (fun _ _ _ _ q => q) fun _ _ d => Post.ret d) fun vt y' r v ⟨q, H₂, _⟩ => Tri.ret ⟨by rw [q]; rfl, H₂⟩

end E2E.TR
