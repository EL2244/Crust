import Signer.WrapDef
import Signer.Land
import Quant.Seeds
/-! The signer over the service: its value on a fixed table, and its budgets. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf sigW1 solOf)
open Quant (via_via pvia_bind)
open Cover (Rets)

section general
variable {X Q A α β : Type} {R : Reg X Y}
theorem budget_none (T : QP R Q A α) : T.Budget (fun _ => 0) 0 0 := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun b _ => ih b
  | meas I k ih => exact ih
  | qry u k ih => exact ⟨Nat.le_refl 0, ih⟩
theorem budget_fail (c : Q → Nat) (n : Nat) : (Prog.fail : Prog Q A α).Budget c n := fun b => b.elim
theorem budget_upTo {c : Q → Nat} {b : Nat} (stops : α → Bool) {f : Nat → Prog Q A α} (h : ∀ κ, (f κ).Budget c b) :
    ∀ n κ, (upTo stops f n κ).Budget c (b * n)
  | 0, _ => trivial
  | n + 1, κ => by
    refine ((h κ).bind (m := b * n) fun p => ?_).mono (by rw [Nat.mul_succ]; omega)
    split
    · trivial
    · exact Orc.budget_map (budget_upTo stops h n _) _
variable [DecidableEq X]
theorem ev_map₀ (h : X → Y) (g : β → Rat) (f : α → β) (U : QP R X Y α) (v : R.V) :
    ev h g (U.map f) v = ev h (fun a => g (f a)) U v := ev_bind_ofProg h g U (fun a => .ret (f a)) v
theorem ev_nil (h : X → Y) (U : QP R X Y α) (v : R.V) : ev h (fun _ => 0) U v = 0 := by
  have := ev_add h (fun _ => 0) (fun _ => 0) U v
  simp only [Rat.add_zero] at this
  grind
theorem pv_nonneg (h : X → Y) {g : α → Rat} (hg : ∀ a, 0 ≤ g a) (U : Prog X Y α) : 0 ≤ pv h g U := by
  induction U with
  | ret x => exact hg x
  | ask x k ih => exact ih _
  | coin d k ih => exact E_nonneg _ ih
theorem pv_gives {h : X → Y} (g : α → Rat) {U : Prog X Y α} {a : α} (e : Gives h U a) : pv h g U = g a := by
  induction U with
  | ret b => exact congrArg g (Eq.symm e)
  | ask x k ih => exact ih _ e
  | coin d k ih => exact e.elim
theorem pv_map₀ (h : X → Y) (g : β → Rat) (f : α → β) (U : Prog X Y α) : pv h g (U.map f) = pv h (fun a => g (f a)) U :=
  pv_bind h g U _
theorem via_map₀ {Q' A' τ : Type} (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → β) (t : τ) :
    (T.map k).via f t = (T.via f t).map fun r => (k r.1, r.2) := pvia_bind ..
end general

variable (E : Env) (pad : Orc.Pad) (ρ : Rho) (s : Nat → Int) {β : Type} (pre : Nat → Nm → Orc β) (msk : β → Nat → Orc (Nat → Int))
theorem upH_via (p : XQ) (m : MSt Nm β) : (upH p).via (svc pre msk) m = .ask p fun y => .ret (y, m) := rfl
/-- The verdict on the table h. -/
noncomputable def judged (h : XQ → Y) (strong : Bool) (r : Forgery × Both) : Rat :=
  match r.1.1, r.2.1.tr, sigW1 E (keyAt E ρ s) r.1.2.2.nat with
  | 0, some tr, some w1 =>
    let x := solOf E (keyAt E ρ s) r.1.2.2.nat w1 (h (hpt (bytesOf tr ++ r.1.2.1.nat)))
    ind (decide (x.Ok (E.xa ρ) (tOf (E.xa ρ) s) (E.chal (h (solPt x))) ∧ Fresh strong x r.2.2))
  | _, _, _ => 0
theorem judged_nonneg (h : XQ → Y) (strong : Bool) (r : Forgery × Both) : 0 ≤ judged E ρ s h strong r := by
  unfold judged
  split
  · exact ind_nonneg _
  · exact Rat.le_refl
theorem pv_judge (h : XQ → Y) (strong : Bool) (r : Forgery × Both) (m : MSt Nm β) :
    pv h (fun b => ind b.1) ((judge E ρ s strong r).via (svc pre msk) m) = judged E ρ s h strong r := by
  unfold judge judged
  generalize r.1.1 = a
  generalize r.2.1.tr = b
  generalize sigW1 E (keyAt E ρ s) r.1.2.2.nat = c
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rfl
noncomputable def comb (pats : List (List Nat)) (short : Prop) (tr : Y) (z : Both × MSt Nm β) (q : Cmd) : Orc (Ans × (Both × MSt Nm β)) :=
  ((sgn E pad ρ s pats short tr z.1 q).via (svc pre msk) z.2).map fun a => (a.1.1, (a.1.2, a.2))
variable {G : Reg XQ Y}
theorem ev_served (h : XQ → Y) (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (short : Prop) (v : (reg G).V) :
    ev (R := reg G) h ind (served pre msk (signer E pad ρ s strong A pats short)) v =
      ev (R := reg G) h (fun a => judged E ρ s h strong (a.1, a.2.1)) ((land E pad A).via
        (comb E pad ρ s pre msk pats short (h (hpt (keyAt E ρ s).pk))) (fun _ => []) (({}, []), ⟨[], none, 0⟩)) v := by
  have e := via_via (sgn E pad ρ s pats short (h (hpt (keyAt E ρ s).pk))) (fun _ => []) (svc pre msk) (fun _ => [])
    (land E pad A) ({}, []) ⟨[], none, 0⟩
  unfold served signer
  rw [ev_map₀, QP.via_bind, QP.via_ofProg, ev_ofProg_bind, upH_via]
  show ev h _ (QP.via _ _ (QP.bind _ _) _) v = _
  rw [QP.via_bind]
  simp only [QP.via_ofProg]
  rw [ev_bind_ofProg]
  refine Eq.trans ?_ (congrArg (fun U => ev h _ U v) e).symm
  rw [ev_map₀]
  exact congrArg (fun g => ev h g _ v) (funext fun r => pv_judge ..)

/-- Without a key there is no win. -/
theorem short_nil (h : XQ → Y) (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (v : (reg G).V) :
    ev (R := reg G) h ind (served pre msk (signer E pad ρ s strong A pats True)) v ≤ 0 := by
  rw [ev_served]
  refine Rat.le_trans (Quant.ev_via_le (f' := comb E pad ρ s pre msk pats True (h (hpt (keyAt E ρ s).pk))) (u' := fun _ => [])
    (g' := fun _ => 0) h h (fun t t' => t' = t ∧ t.1.1.tr = none)
    (fun _ _ _ => rfl) (fun t t' q g g' k _ hg => ?_) (fun _ => Rat.le_refl) (fun a t t' k => ?_) _ ⟨rfl, rfl⟩ v)
    (le_of_eq' (ev_nil ..))
  · obtain ⟨rfl, k⟩ := k
    refine Quant.pv_rets (p := fun r => r.2.1.1.tr = none) ?_ h g g' fun b hb => hg b.1 b.2 b.2 ⟨rfl, hb⟩
    unfold comb
    cases q with
    | xof p =>
      simp only [sgn]
      cases Orc.known E pad p with
      | none => exact fun _ => k
      | some y => exact k
    | make =>
      simp only [sgn]
      split
      · exact k
      · exact k
    | sign g quick ext msg rnd =>
      simp only [sgn, k]
      exact k
    | again g => exact fun b => b.elim
    | expose g => exact fun b => b.elim
  · unfold judged
    simp only [k.2]
    split
    · next c _ => cases c
    · exact Rat.le_refl

theorem budget_upH {c : MQ Nm → Nat} (p : XQ) : (upH p).Budget c (c (.xof p)) :=
  ⟨Nat.le_refl _, fun a => by cases a; exact trivial; exact budget_fail _ _⟩
/-- a, b, d: the costs of a query, of the start of a call and of a mask. -/
theorem budget_sgn {c : MQ Nm → Nat} {a b d : Nat} (ha : ∀ p, c (.xof p) = a) (hb : ∀ p, c (.begin p) = b) (hd : c .next = d)
    (pats short tr) (t : Both) (q : Cmd) :
    (sgn E pad ρ s pats short tr t q).Budget c (a * q.isXof + (a + b + (d + a) * 1024) * q.isSign) := by
  have H : ∀ p, (upH p).Budget c a := fun p => ha p ▸ budget_upH p
  cases q with
  | xof p =>
    refine Orc.budget_map ?_ _
    cases Orc.known E pad p with
    | none => exact (H p).mono (by simp [Cmd.isXof, Cmd.isSign])
    | some y => trivial
  | make =>
    simp only [sgn]
    split
    · trivial
    · split <;> trivial
  | sign g quick ext msg rnd =>
    simp only [sgn]
    split
    · split
      · trivial
      · refine (Prog.Budget.bind (n := a) (m := b + (d + a) * 1024) ?_ fun μ => ?_).mono (by simp [Cmd.isXof, Cmd.isSign]; omega)
        · split
          · trivial
          · exact H _
        · split
          · trivial
          · refine ⟨by rw [hb]; omega, fun _ => Orc.budget_map ((budget_upTo (b := d + a) _ (fun _ => ?_) 1024 0).mono
              (by rw [hb]; omega)) _⟩
            refine ⟨by rw [hd]; omega, fun y => ?_⟩
            cases y with
            | inl y => exact budget_fail _ _
            | inr y => exact Orc.budget_map ((H _).mono (by rw [hd]; omega)) _
    · trivial
  | again g => exact budget_fail _ _
  | expose g => exact budget_fail _ _
theorem budget_signer {c : MQ Nm → Nat} {a b d cq q n : Nat} (ha : ∀ p, c (.xof p) = a) (hb : ∀ p, c (.begin p) = b) (hd : c .next = d)
    (strong : Bool) {A : AdvQ G} (hA : A.Budget (fun q => a * q.isXof + (a + b + (d + a) * 1024) * q.isSign) cq n) (pats short) :
    (signer E pad ρ s strong A pats short).Budget c cq (n + 3 * a) := by
  have H : ∀ p, (upH p).Budget c a := fun p => ha p ▸ budget_upH p
  refine ((QP.Budget.ofProg (H _)).bind fun tr => (QP.Budget.via _ (budget_sgn E pad ρ s ha hb hd pats short tr)
    (land_budget E pad hA) _).bind (m := a + a) fun r => QP.Budget.ofProg ?_).mono (by omega)
  unfold judge
  split
  · exact (H _).bind fun μ => Orc.budget_map (H _) _
  · exact budget_fail _ _
end MlDsa.Signer.Sd
