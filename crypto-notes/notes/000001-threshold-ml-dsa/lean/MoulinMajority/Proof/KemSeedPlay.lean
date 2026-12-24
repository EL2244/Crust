import MoulinMajority.Proof.KemSeedLayer
import MoulinMajority.Proof.LinkPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Layer Game Nothing)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def mkSafe (host : (x : SecretCall G) → Safe G → Sf G (x.Reply × Safe G)) :
    Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := Safe G
  Z := Fun
  V := Fun.Ans
  ν := Fun.law
  first pk := pure (pk, { pk := pk })
  host := host
  last a _ := pure a
theorem safe_mk (seeded : Bool) : safe k seeded = mkSafe fun x s => s.answer k seeded x := rfl
theorem safeB_mk : safeB k = mkSafe fun x s => (SafeS.answer k s x).via (route (fun z => .ask z .ret) fun _ => sample (unif Stream)) := rfl

abbrev Low (G : Setup) := KemState G × Tab Fun.Ans
def hostLaw (host : (x : SecretCall G) → Safe G → Sf G (x.Reply × Safe G)) (x : SecretCall G) (s : Safe G × Low G) :
    PMF (x.Reply × Safe G × Low G) :=
  (lawWith (Shared.Gauss.Tool.Hyb.both (KemHyb.law k false fun _ => true) Fun.law) (host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)

theorem chance_mk (host : (x : SecretCall G) → Safe G → Sf G (x.Reply × Safe G)) (C : Linking.Caller G) :
    Game.chance ((mkSafe host).comp (kemGame k)) C = (avg (unif (Party G → Dig)) fun x =>
      val (hostLaw k host) (fun b _ => indB b) (C (KemHyb.keysOf k x)) ({ pk := KemHyb.keysOf k x }, (x, []), fun _ => none)).toReal := by
  unfold Game.chance
  rw [Hop.run_comp, ← Game.chance, kemGame, KemHyb.chance_ring]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  rw [Layer.run, val_aside, val_bind]
  dsimp only [mkSafe]
  rw [val_pure]
  refine (val_bind ..).trans ?_
  simp only [val_pure]
  exact val_project (h' := hostLaw k host) (fun s t => (s, t)) (fun y s t F => by
    simp only [hostLaw, Shared.Gauss.Tool.Hyb.avg_map]; rfl) (fun b _ => indB b) _ _ _
end MoulinMajority.KemSeed
