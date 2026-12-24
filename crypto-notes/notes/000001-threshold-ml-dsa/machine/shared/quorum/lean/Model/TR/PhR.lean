import Model.TR.PhQ
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner}
  {ρ : Rec K} {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {φ : RPhase}

theorem InPh.ended (A : InPh s h t P rid cs k φ) (H : RInv c s x σ z) (u : List Nat) (hu : ∀ a ∈ u, a ∈ P.unused ∨ Back σ rid a) :
    RInv c (s.put h { P with phases := P.phases.set t { φ with over := true }, unused := u }) x
      { σ with w := σ.w.put h { eraseP P with phases := P.phases.set t { φ with over := true }, unused := u } } z := by
  obtain ⟨_, _, _, _, _, He, p⟩ := A.here H
  refine H.setPh A.hP A.hc He.len A.hφ _ (by exact ⟨rfl, rfl⟩) u (fun a q => (hu a q).imp_right fun b r e => ?_) fun r k' a1 a2 => ?_
  · cases A.hr.symm.trans e; exact b
  · cases A.hr.symm.trans a1; cases A.hk.symm.trans a2
    exact ⟨p.beg, p.len, p.sign, p.mu, p.one, p.two⟩
theorem free_tri (H : RInv c s x σ z) (A : InPh s h t P rid cs k φ) (g : Nat) (bit : Bool) (a : List FP) :
    Tri c (Lost c.U) (rfree s h P t φ g bit a) (sFree σ h (eraseP P) rid t φ g bit a) x z (Rel c) := by
  unfold rfree sFree
  dsimp only
  refine tri_ite (fun _ => Tri.ret ⟨rfl, A.ended H P.unused fun _ q => .inl q⟩) fun e1 => tri_ite (fun _ => Tri.ret ⟨rfl, H⟩) fun r3 => ?_
  obtain ⟨Q, m, ρ, P', cm, He, p⟩ := A.here H
  obtain ⟨-, pl, sd⟩ := p.two (by omega)
  obtain ⟨up, kb, hR, hl, ei, hr, -⟩ := He.up H.inv
  have sp := speaks_key (u := z.w.2) (g := g) (a := a) up kb hR hl ⟨Nat.lt_of_not_le e1, _, _, _, _, (said_iff H.inv hr).2 sd⟩
  rw [ei] at sp
  refine He.speak H sp nofun fun σ₁ W e H₁ M => ?_
  by_cases e2 : a = E2E.keyOf P.out (phNo φ.I) g
  case neg =>
    have f : form c.E P.out P.share.sec (.key φ.I g a) = .nil := by simp only [form, if_neg e2]
    rw [if_neg e2, f]; dsimp only; rw [if_pos (show Vec.nil.p = [] from rfl)]
    exact Tri.ret ⟨rfl, H₁.drop A.hP⟩
  have f : form c.E P.out P.share.sec (.key φ.I g a) = ⟨[1], []⟩ := by simp only [form, if_pos e2]
  rw [f] at e
  rw [if_pos e2, f]; dsimp only; rw [if_neg (List.cons_ne_nil _ _)]
  have hu : ∀ b ∈ returns (P.phases.flatMap (·.I)) P.unused φ.I g, b ∈ P.unused ∨ Back σ₁ rid b := fun b q =>
    (List.mem_append.1 q).imp_right fun q => ⟨P.i, φ.I, g, a, by rw [e]; exact List.mem_cons_self, (List.mem_filter.1 q).1⟩
  cases bit with
  | false => exact Tri.ret ⟨rfl, A.ended H₁ _ hu⟩
  | true =>
    have lt : g < φ.picks.length := by omega
    have ok : ShutOk (fun j w v => (rid, j, w, v) ∈ σ₁.said) P.i φ.I (.encResp g (φ.picks.getD g 0)) :=
      ⟨_, _, _, _, _, M.said _ sd, by
        unfold withKits
        rw [List.getElem?_map, List.getElem?_zipIdx, List.getD_eq_getElem?_getD (l := φ.picks), List.getElem?_eq_getElem lt]; rfl⟩
    refine Tri.bind (Q := fun l y l' z' => l' = l ∧ RInv c s y σ₁ z') ?_ fun l y l' z' ⟨q, H₂⟩ => Tri.ret ⟨by rw [q], A.ended H₂ _ hu⟩
    refine Tri.bind ((shut_tri A H₁ ok).mono (fun _ _ _ _ q => q) nofun) fun b y b' z' q => ?_
    exact Tri.ret (Q := fun l y l' z' => l' = l ∧ RInv c s y σ₁ z') (a := [b]) (b := [b']) ⟨by rw [q.1], q.2.1⟩
theorem keeps_free (c : Cx) (h t g : Nat) (bit : Bool) (a : List FP) : Keeps (K := K) c (.free h t g bit a) :=
  fun _ _ _ _ H => phase_tri H fun _ _ _ _ _ A => free_tri H A g bit a

end E2E.TR
