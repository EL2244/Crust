import Model.AR.PhG
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem Here.batch (He : Here c s x σ z P rid cs k Q m ρ P' cm) : P.hd.kind = .batch := He.eqs.2.1 ▸ He.partySlot.batch
theorem Here.len (He : Here c s x σ z P rid cs k Q m ρ P' cm) : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9 :=
  ⟨He.batch, by rw [← He.eqs.2.1]; simp [He.hcs, He.partySlot.hcs.2]⟩
theorem RInv.setPh (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hc : P.cs = some cs)
    (ry : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9) {t : Nat} {φ : RPhase} (hφ : P.phases[t]? = some φ) (ψ : RPhase)
    (e : ψ.th1 = φ.th1 ∧ ψ.ms = φ.ms) (u : List Nat) (hu : ∀ a ∈ u, a ∈ P.unused ∨ ∀ rid, P.rid = some rid → Back σ rid a)
    (hψ : ∀ rid k, P.rid = some rid → P.hd.kh = some k → PhReal c s x σ P rid k cs ψ) :
    RInv c (s.put h { P with phases := P.phases.set t ψ, unused := u }) x
      { σ with w := σ.w.put h { eraseP P with phases := P.phases.set t ψ, unused := u } } z :=
  H.real (P₂ := { P with phases := P.phases.set t ψ, unused := u }) hP rfl id
    (fun e => by rw [hc] at e; exact e.elim (fun e => absurd ry.2 e) fun e => absurd ry.1 e) s.log (fun _ a => a)
    (fun _ a => .inl a) (by rw [H.shadow]; rfl) fun _ => ⟨⟨hu, fun p => ⟨p.1.trans List.length_set.symm,
      fun t' φ' q => by
        have q : (P.phases.set t ψ)[t']? = some φ' := q
        by_cases et : t = t'
        · subst et
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ).1] at q; cases q
          have b := p.2 t φ hφ
          rw [e.1, e.2]; exact ⟨b.lt, b.name, b.sent⟩
        · rw [List.getElem?_set_ne et] at q
          have b := p.2 t' φ' q
          exact ⟨b.lt, b.name, b.sent⟩⟩⟩, fun φ e =>
      (List.mem_or_eq_of_mem_set e).imp id fun e a b e1 e2 => by
        rw [e, show csOf P = cs by simp only [csOf, hc]; rfl]
        exact hψ a b e1 e2⟩
/-- A live process with the open phase φ. -/
structure InPh (c : Cx) (s : RWorld K) (h t : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (φ : RPhase) : Prop where
  hP : s.procs[h]? = some P
  hd : P.dead = false
  hr : P.rid = some rid
  hc : P.cs = some cs
  hk : P.hd.kh = some k
  hφ : P.phases[t]? = some φ
  nf : ¬ Corrupted c.U P.p
theorem InPh.here {t φ} (A : InPh c s h t P rid cs k φ) (H : RInv c s x σ z) :
    ∃ Q m ρ P' cm, Here c s x σ z P rid cs k Q m ρ P' cm ∧ PhReal c s x σ P rid k cs φ :=
  have mem := List.mem_of_getElem? A.hφ
  let ⟨Q, m, ρ, P', cm, He⟩ := here_of H A.hP A.nf A.hd A.hr A.hc A.hk (.inr (List.ne_nil_of_mem mem)); ⟨Q, m, ρ, P', cm, He, He.phases φ mem⟩
theorem phase_tri (H : RInv c s x σ z) (nf : ∀ p, (s.procs[h]?).map (·.p) = some p → ¬ Corrupted c.U p) {t : Nat} {f : RProc K → Y → List Common → Key → RPhase → RP K}
    {g : RProc K → Y → List Common → Key → RPhase → SP K} (hk : ∀ P rid cs k φ, InPh c s h t P rid cs k φ →
      Tri c (Lost c.U) (f P rid cs k φ) (g (eraseP P) rid cs k φ) x z (Rel c)) :
    Tri c (Lost c.U) (inPhase s h t f) (sPhase σ h t g) x z (Rel c) := by
  unfold inPhase sPhase
  have e : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; exact List.getElem?_map
  rw [e]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    show Tri c _ (match P.dead, P.rid, P.cs, P.hd.kh, P.phases[t]? with
      | false, some rid, some cs, some k, some φ => _ | _, _, _, _, _ => _) (match P.dead, P.rid, P.cs, P.hd.kh, P.phases[t]? with
      | false, some rid, some cs, some k, some φ => _ | _, _, _, _, _ => _) x z _
    cases hd : P.dead with
    | true => exact Tri.ret ⟨rfl, H⟩
    | false =>
    cases hr : P.rid with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some rid =>
    cases hc : P.cs with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some cs =>
    cases hy : P.hd.kh with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some k =>
    cases hφ : P.phases[t]? with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some φ =>
      show Tri c _ (if φ.over then _ else _) (if φ.over then _ else _) x z _
      split
      · exact Tri.ret ⟨rfl, H⟩
      · exact hk P rid cs k φ ⟨hP, hd, hr, hc, hy, hφ, nf _ (by rw [hP]; rfl)⟩
theorem tri_ite {p : Prop} {i j : Decidable p} {A B : BP K γ} {A' B' : AR.M K δ} (h1 : p → Tri c F A A' x z S) (h2 : ¬ p → Tri c F B B' x z S) :
    Tri c F (@ite _ p i A B) (@ite _ p j A' B') x z S := by
  by_cases e : p
  · rw [if_pos e, if_pos e]; exact h1 e
  · rw [if_neg e, if_neg e]; exact h2 e

end E2E.AR
