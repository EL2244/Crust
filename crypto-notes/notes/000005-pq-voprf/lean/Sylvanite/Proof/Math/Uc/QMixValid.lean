import Sylvanite.Proof.Math.Uc.QMixLeftDefs
import Sylvanite.Proof.Math.Uc.QMixPass
/-! Programs on passed and foreign strings, run against the outside world. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Left
open Quantum Model Inside Swap Mix Wrap Bridge
open Sylvanite.Comp hiding pure
variable {Q A O Leak Q' α : Type} {R' : Q' → Type} [DecidableEq Q] [Fintype A] [Nonempty A]
  {S : Scheme Q (RB Q A) Leak} {M : Reg Q} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  [Fintype O] [Nonempty O] (K : Kit S O) (X : Final.QSim (RB Q A) R' M Leak) (v : Bool) (H : ∀ q, R' q)
  (ω : ∀ x, Uc.XR (RB Q A) O x)

theorem outside_hash {b t} {P : A × X.σ → Prop} (h : (X.call (.inl b) t.1.2.1.1.1).EndsOn (under H) P) :
    ∀ o ∈ (outside K v (simAt K X H) ω (.inl (.inr b)) t).support, P (o.1, o.2.1.2.1.1.1) := by
  intro o ho'
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
  refine EndsOn.run (ok := fun _ _ => True) (P := fun o => P (o.1, o.2.1.2.1.1.1)) ?_ (fun _ _ _ _ => trivial) _ o ho
  have up : ∀ {Y Y' σ γ} {RY : Y → Type} {RY' : Y' → Type} {c : Comp Y RY γ} {P} (k : ∀ y, σ → Comp Y' RY' (RY y × σ)) s,
      c.EndsOn (fun _ _ => True) P → (c.sim k s).EndsOn (fun _ _ => True) fun o => P o.1 := fun k s e =>
    (e.sim (I := fun _ => True) (fun _ _ _ => (EndsOn.triv ..).mono fun _ _ => ⟨trivial, trivial⟩) trivial).mono
      fun _ e => e.1
  refine .map (up (P := fun o : A × (simAt K X H).σ => P (o.1, o.2.2.1.1.1)) _ _ (.map (.map
    (up (P := fun o : A × X.σ × Ket X.reg.W => P (o.1, o.2.1)) _ _ ?_))))
  let ok₁ : ∀ q : Q' ⊕ Triple, SimR R' q → Prop := fun | .inl q, r => r = H q | _, _ => True
  let ok₂ : ∀ q : ((rom Q' R').E ⊕ Q') ⊕ Triple,
      SumR (SumR (rom Q' R').RE R') (fun _ => Option Bytes) q → Prop :=
    fun | .inl (.inr q), r => r = H q | _, _ => True
  refine EndsOn.subst (ok := ok₂) (.map (EndsOn.subst (ok := ok₁) ((h.sim (I := fun _ => True) ?_ trivial).mono
    fun _ e => e.1) ?_)) ?_
  · rintro (o | q | p) s -
    · exact (EndsOn.triv ..).mono fun _ _ => ⟨trivial, trivial⟩
    · exact .query _ _ fun _ e => .pure _ ⟨e, trivial⟩
    · exact (EndsOn.triv ..).mono fun _ _ => ⟨trivial, trivial⟩
  · rintro (q | p)
    exacts [.query _ _ fun _ e => .pure _ e, .triv ..]
  · rintro ((e | q) | p)
    exacts [e.elim, .pure _ rfl, .triv ..]

variable {Qt : Type} {Rt : Qt → Type} [DecidableEq Qt] {β : Bridge Q A Qt Rt} {X} {pass rd a c}
  (h : X.Passes β pass rd a c) (fr : Q → Bool) (F : Q → A)

open Classical in
theorem look_prog {P : Log Q (RB Q A)} {p : Comp Q (RB Q A) α}
    (hp : p.Cost (fun b => if P.get b = none ∧ (fr b ∨ Passed β pass b) then 0 else 1) 0) (t) :
    ∀ o ∈ (p.run (lookF (outside K v (simAt K X H) ω) fr F P) t).support, ∀ T,
      (h.side o.2.1.2.1.1.1).Fits T → (h.side t.1.2.1.1.1).Fits T ∧
        o.1 ∈ (p.eval fun b => if fr b then F b else β.toLocal.Φ (rd H) T b).support := by
  induction p generalizing t with
  | pure x => intro o ho T hT; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨hT, by simp⟩
  | sample q k ih =>
    intro o ho T hT
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have := ih b (hp.of_sample b) t o ho T hT
    exact ⟨this.1, by rw [eval_sample, PMF.mem_support_bind_iff]; exact ⟨b, hb, this.2⟩⟩
  | query b k ih =>
    intro o ho T hT
    obtain ⟨h0, hk⟩ := hp.of_query
    obtain ⟨hP, hb⟩ : P.get b = none ∧ (fr b ∨ Passed β pass b) := by by_contra e; simp [e] at h0
    obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    obtain ⟨h1, h2⟩ := ih r.1 ((hk _).mono (by omega)) r.2 o ho T hT
    rw [eval_query]
    by_cases e : fr b
    · simp only [lookF, lookT, hP, e, if_true, eval_map, eval_ask, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      subst hr; rw [if_pos e]; exact ⟨h1, h2⟩
    · simp only [lookF, lookT, hP, e, Bool.false_eq_true, if_false, eval_coin] at hr
      have := outside_hash K X v H ω ((h.ask H b _ (hb.resolve_left e)).and (h.call H (.inl b) _)) r hr
      rw [if_neg e, ← this.1 T h1]; exact ⟨this.2 T h1, h2⟩

end Sylvanite.Final.Uc.Left
