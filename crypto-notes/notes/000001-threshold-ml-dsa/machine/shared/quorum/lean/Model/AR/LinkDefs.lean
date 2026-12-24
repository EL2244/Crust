import Model.AR.FaceX
import Model.AR.Rules
/-! The game over ideal channels on lazy runs. -/
namespace E2E.AR
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

noncomputable def istA (cap : Caps) (E : Env) : Step (Setup × IW) AL.CmdA AL.AnsA := fun z q => match q with
  | .c y => (Prog.wrap (AL.ctrl1 z.1 cap E false) (vst E cap (unifT Om)) z.2 y).map fun r => (.a r.1, z.1, r.2)
  | .corrupt D i => let pl := AL.placesOf z.1 D i z.2.1; let ps := AL.writers z.1 D i z.2.1
    (expoAll pl z.2.2.2.2).map fun r =>
      (.opened (pl.zip r.1) (ps.zip (ps.map z.2.2.1.disk)), z.1.addOn D i, AL.killed z.1 D i z.2.1, z.2.2.1, z.2.2.2.1, r.2)
noncomputable def vstN (G : End) (E : Env) (cap : Caps) : Step (VSt × Table Bytes Y × List LSt) VQ VA :=
  (over (AL.vaultN G E) .init (low engL cap.run)).step
def StStage (K : Kem1) : Prop := ∀ (U : Setup) (cap : Caps) (E : Env) (α : Type) (T : PX K α) (g : α → Setup → IW → Rat),
  (∀ a W w, 0 ≤ g a W w) →
  ((T.via (implGA cap E) (U, [], [], iw0 cap)).run lzG []).E (fun r => g r.1.1 (wide r.1.2.1 cap) r.1.2.2.2.2) ≤
    ((T.via (implSA cap) ([], [])).run (istA cap E) (wide U cap, iw0 cap)).E fun r => g r.1.1 r.2.1 r.2.2
def StPlay : Prop := ∀ (G : End) (W : Setup) (cap : Caps) (α : Type) (A : AL.AdvA α) (fin : Env → AL.FinA α),
  envLaw.E (fun E => ((A E).run (istA cap E) (W, iw0 cap)).E fun r => ((fin E r.1 r.2.1 r.2.2.1).run (vstN G E cap) r.2.2.2).Pr (·.1)) ≤
    AL.playA G W cap false A fin AD.engA

end E2E.AR
