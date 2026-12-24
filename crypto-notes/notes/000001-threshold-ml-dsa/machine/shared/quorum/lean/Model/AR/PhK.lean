import Model.AR.PhH
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {P Q : RProc K} {m : Inner} {ρ : Rec K} {P' : Proc}
  {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {κ : Kap} {γ δ : Type} {F : γ → SB K → Prop}
  {S : γ → SB K → δ → RW K → Prop} {T : BP K γ}

theorem speak_tri {k' : Vec × Sh K → M K δ} (H : RInv c s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) {q : Say} {w : What}
    (sp : Speaks c z.w.2 z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) Q.i q w)
    (hp : ∀ I M, w = .psi I M → ∃ κ, Bound c s x σ κ ∧ κ.1 = ρ.rid ∧ κ.2.2.1 = I ∧ κ.2.2.2.drop 32 = M)
    (hk : ∀ σ' W, σ' = { σ with said := (ρ.rid, Q.i, w, form c.E Q.out Q.share.sec w) :: σ.said } → RInv c s x σ' (z.pw W) →
      Mono s x σ z s x σ' (z.pw W) → Tri c F T (k' (form c.E Q.out Q.share.sec w, σ')) x (z.pw W) S) :
    Tri c F T ((speak σ ρ.rid Q.i q w).bind k') x z S := by
  have I := H.inv
  unfold Speaks at sp; rw [St.out.1, St.out.2] at sp
  generalize form c.E Q.out Q.share.sec w = v at sp hk
  have A : PStep s s σ { σ with said := (ρ.rid, Q.i, w, v) :: σ.said } z.w.1 { z.w.1 with said := (σ.num ρ.rid, Q.i, w, v) :: z.w.1.said } :=
    ⟨rfl, fun Q a => ⟨Q, a, rfl⟩, fun Q a => ⟨Q, a, rfl⟩, rfl, fun _ a => a, fun _ a => .inl a, rfl, rfl, fun _ a => List.mem_cons_of_mem _ a, rfl⟩
  have N := A.mono (x := x)
  unfold speak; rw [Ph.bind_assoc]
  refine ph_doesM sp (hk _ _ rfl (H.ideal A rfl (I.pstep A ⟨congrArg (_ :: ·) I.said.same, fun e a => ?_, fun r j J u y a => ?_⟩)) N)
  · rcases List.mem_cons.1 a with rfl | a
    · exact St.mem I
    · exact I.said.rids e a
  · obtain ⟨κ, b, d⟩ : ∃ κ, Bound c s x σ κ ∧ κ.1 = r ∧ κ.2.2.1 = J ∧ κ.2.2.2.drop 32 = u := by
      rcases List.mem_cons.1 a with a | a
      · cases a; exact hp _ _ rfl
      · exact I.said.psi r j J u y a
    exact ⟨κ, N.bound I.toInv0.ground b, d⟩
/-- The same at a real process, for forms other than psi. -/
theorem Here.speak {k' : Vec × Sh K → M K δ} (He : Here c s x σ z P rid cs k Q m ρ P' cm) (H : RInv c s x σ z) {q : Say} {w : What}
    (sp : Speaks c z.w.2 z.w.1 (σ.proc rid P.i) (σ.num rid) P.i q w) (hp : ∀ I M, w ≠ .psi I M)
    (hk : ∀ σ' W, σ' = { σ with said := (rid, P.i, w, form c.E P.out P.share.sec w) :: σ.said } → RInv c s x σ' (z.pw W) →
      Mono s x σ z s x σ' (z.pw W) → Tri c F T (k' (form c.E P.out P.share.sec w, σ')) x (z.pw W) S) :
    Tri c F T ((AR.speak σ rid P.i q w).bind k') x z S := by
  obtain ⟨q1, -, -, -, q7, q8⟩ := He.eqs
  have er := He.hrid
  rw [← q1, ← er] at sp ⊢; rw [← q1, ← er, ← q7, ← q8] at hk
  exact speak_tri H He.partySlot sp (fun I M e => absurd e (hp I M)) hk
/-- What the lemmas speaks_* ask for. -/
theorem Here.up (He : Here c s x σ z P rid cs k Q m ρ P' cm) (I : Inv c none s x σ z) :
    PUp c z.w.1 (σ.proc rid P.i) (σ.num rid) P' cs k ∧ P'.hd.kind = .batch ∧ (wide c.U c.cap).par P'.hd = c.U.par P.hd ∧
      cs.length = (c.U.par P.hd).k + 9 ∧ P'.i = P.i ∧ rid ∈ s.rids ∧ (c.U.par P.hd).Ok ∧ P.i ∈ (c.U.par P.hd).hon (c.U.par P.hd).S := by
  have St := He.partySlot
  rw [← He.eqs.1, ← He.eqs.2.1, ← He.hrid, He.hcs]
  exact ⟨St.up, St.kind, St.par, St.len, St.pi, St.mem I, St.ok, St.place I⟩

end E2E.AR
