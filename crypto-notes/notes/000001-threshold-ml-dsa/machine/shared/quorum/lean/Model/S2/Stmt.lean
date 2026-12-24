import Model.S2.Game
import Model.TR.SimR
namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E.RO E2E.QM
variable {K : Kem1} {R : Reg' K} {α : Type}

section
variable (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big)
noncomputable def simRun (named : Bool) (A : Adv2 R α) (E : Env) :=
  letI : Tb K := ⟨g⟩
  ((A.on g E).via (TR.sstep cd U cap E c.np c.nk c.cm named) (fun _ => []) ({}, ({}, {}))).via TR.implS (fun _ => []) ([], [])
noncomputable def simG (named : Bool) (A : Adv2 R α) : QAdv R.toReg α := fun E => (simRun cd U cap c g named A E).map (·.1.1)
end

/-- The mean over a table that is uniform on zs. -/
noncomputable def spare (R : Reg' K) (zs : List (Call K)) (F : (Call K → Big) → Rat) : Rat := (tabs (univ Big) R.y0' zs).E F
def facD (e₁ e₃ : Rat) (q n : Nat) : Rat := (1 + e₁) ^ q * (1 + e₃) ^ n
def StmtSimQ (K : Kem1) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big)
    (named : Bool) (α : Type) (A : Adv2 R α) (fin : Env → α → World → Prog VQ VA Bool),
  play (wide U cap) cap false (@TR.simR K ⟨g⟩ cd U cap c.np c.nk c.cm named _ (A.on g).den) fin eng =
    play (wide U cap) cap false (simG cd U cap c g named A).den fin eng
def StmtAbove (K : Kem1) : Prop := ∀ T : Tb K, StmtRefG K fun cd U cap np nk cm named _ A => TR.simR K cd U cap np nk cm named A
structure Hops (K : Kem1) : Prop where
  real : StmtRealQ K
  count : StmtCountQ K
  draw : StmtDrawQ K
  kem : StmtKemQ K
  pub : StmtPubQ K
  link : StmtLinkQ K
  sim : StmtSimQ K
  above : StmtAbove K
  early : ∀ (_ : Tb K) cd nk cm, StmtEarly K (boxGSys K cd nk cm true false) (boxFSys K cd nk cm)
  nocut : ∀ _ : Tb K, StmtNoCut K (boxFSys K)

end E2E.S2
