import Sylvanite.Proof.Math.Uc.QMixFlagTools
import Sylvanite.Proof.Math.Uc.QMixBase
import Sylvanite.Proof.Math.Uc.QMixDev
import Sylvanite.Proof.Math.Uc.QMixClaims
import Sylvanite.Proof.Math.Uc.QMixReused
/-!
Lemmas on the flags of the middle game: rarity of the reused flag carries over to `midJ`, and the deviation flag stays
down when `v` is false.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF Privacy
open Sylvanite.Comp hiding pure

theorem reused_rareJ {Q O : Type} {R : Q → Type} {Leak α β : Type} [DecidableEq Q] {S : Scheme Q R Leak}
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
    (Y : Engine M W Leak) (v out u lim) {Z : Env (qrom R M) (fun _ => False) Leak α} {ε}
    (h : (mid D Y v out u lim Z).Rare (fun o => o.2.flags.reused) ε) (j : _ → Comp Q R β) :
    (midJ D Y v out u lim Z j).Rare (fun o => o.1.2.flags.reused) ε := fun σ g s => by
  refine le_trans ?_ (h σ g s)
  simp only [midJ, mid, Comp.run_bind, Comp.run_map, pr_bind_ex]
  refine ex_mono _ fun a _ => ex_mono _ fun b _ => ?_
  rw [Pr_map, pr_eq_ex]
  refine ex_mono _ fun o _ => ?_
  split_ifs with e
  · exact Pr_le_one _ _
  · exact (Pr_map ..).trans_le (pr_eq_zero fun _ _ => e).le

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} {T : Final.Setting C (Nz C c k)} {α : Type}
  {M : Reg Bytes} {V : Eng C c k RR M} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)}
  {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {blank : Digest} {nameOf : Site → Option (Name C)} {v : Bool} {u : ℕ} {lim : ℕ∞}
  {Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α} {qH qU qE qV qL qS qF Tq : ℕ}

theorem dev_false {β} {j : List (CK C c k × Bytes × List Bytes) → Comp Bytes (RB Bytes Block) β} :
    (judgedGame T V ι code blank nameOf false u lim Z j).Ends fun o => ¬ o.1.2.flags.dev := by
  refine .bind' _ fun a => .bind' _ fun t => Ends.bind (P := fun o => ¬ o.2.1.flags.dev) ?_ fun o h =>
    .bind' _ fun _ => .pure _ h
  suffices ∀ s : Mid (Dum T ι code) × Low (Yd V blank), ¬ s.1.flags.dev → (Comp.sim (step (Dum T ι code) (Yd V blank)
      false (outd V blank nameOf) a.1 lim) Z s).Ends fun o => ¬ o.2.1.flags.dev from this _ id
  induction Z with
  | pure a => exact fun _ h => .pure _ h
  | sample p f ih => exact fun s h => .sample _ _ fun b => ih b s h
  | query x f ih =>
    refine fun ⟨s, t⟩ h => Ends.bind (P := fun o => ¬ o.2.1.flags.dev) ?_ fun o => ih _ _
    rcases x with ((I | q) | q) | ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | ((_ | _) | _ | _)
    case inr.hash => exact e.elim
    all_goals
      simp only [step, answer, onLive, passOn]
      repeat' first
        | exact .pure _ h
        | exact .pure _ (by simpa using h)
        | exact .pure _ (by rename_i o; obtain ⟨⟨_, _ | _⟩, _⟩ := o <;> exact h)
        | exact ends_map _ fun _ => h
        | exact ends_map _ fun _ e => Or.elim e h fun e => Bool.noConfusion e.1
        | (refine ends_map _ ?_; rintro ⟨⟨_, _ | _⟩, _⟩ <;> exact h)
        | refine Uc.ends_map ?_
        | refine .bind' _ fun _ => ?_
        | split

end Sylvanite.Final.Uc.Mix
