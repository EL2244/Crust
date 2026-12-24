import Model.S2.Stmt
import Model.QT.Sim
import Model.S2.SpBase
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1}

abbrev St (K : Kem1) := (Sh K × SB K) × (Table (GK K) Big × List (GK K))
section
variable {R : Reg' K} {α : Type} (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big) (g₂ : IX K → Big) (named : Bool)
noncomputable def stepE (E : Env) (z : St K) (q : RCmd K) : Prog Cmd Ans (RAns K × St K) :=
  letI : Tb K := ⟨g⟩
  ((TS.sstep cd U cap E c.np c.nk c.cm named z.1 q).via (implE g₂ cd c.nk c.cm) z.2).map fun r => (r.1.1, (r.1.2, r.2))
/-- **The simulator around the adversary.** -/
noncomputable def runE (E : Env) : QP2 R (RCmd K) (RAns K) α → St K → QP R.toReg Cmd Ans (α × St K)
  | .ret x, z => .ret (x, z)
  | .ask q k, z => (QP.ofProg (stepE cd U cap c g g₂ named E z q)).bind fun r => runE E (k r.1) r.2
  | .coin d k, z => .coin d fun b => runE E (k b) z
  | .meas I k, z => .meas I fun o => runE E (k o) z
  | .qry u k, z => .qry u (runE E k z)
  | .qry' u k, z => .meas (R.snd.perm (Skel.Q.over u (@tabE K ⟨g⟩ g₂ z.1.2.1 z.2.1))).toFst fun _ => runE E k z
def z0 : St K := (({}, ({}, {})), ([], []))
noncomputable def simE (A : Adv2 R α) : QAdv R.toReg α := fun E => (runE cd U cap c g g₂ named E (A E) z0).map (·.1)
noncomputable def simSE (A : Adv2 R ((Party × Nat) × Vec)) : QAdv R.toReg (Party × Vec) := fun E =>
  (runE cd U cap c g g₂ false E (A E) z0).map fun r => TR.place cap r.2.1.1 r.1
end

/-- The mean over a table g₂ that is uniform on zs. -/
noncomputable def spare₂ (zs : List (IX K)) (F : (IX K → Big) → Rat) : Rat := (tabs (univ Big) Classical.ofNonempty zs).E F
def StmtSem (K : Kem1) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big) (named : Bool)
  (α : Type) (A : Adv2 R α) (E : Env) (h : Bytes → Y) (σ : Type) (st : Step σ Cmd Ans) (s : σ) (G : α → Sh K → σ → Rat), Ev fun zs =>
    (((simRun cd U cap c g named A E).born h R.toReg.v0).run st s).E (fun r => G r.1.1.1 r.1.1.2.1 r.2) =
      spare₂ zs fun g₂ => (((runE cd U cap c g g₂ named E (A E) z0).born h R.toReg.v0).run st s).E fun r => G r.1.1 r.1.2.1.1 r.2

end E2E.S2.Sp
