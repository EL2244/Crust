import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.EngineWitness.PathRun
import MoulinUnaided.Whole.Pads
import MoulinUnaided.Whole.Pairwise.Prf
import MoulinUnaided.Whole.Parts.Layouts
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open Moulin.Engine (Task Kept scene drawn)
open MoulinUnaided.Engine.Witness (Start Holds)
open MoulinUnaided.Engine.Witness.Calm (keptOf)
variable {G : MoulinUnaided.Box.Setup}
theorem calm_path {z : Engine.Spot → Fp} {σ} {t : Engine.Task (eng G)} {h} (hG : G.Ok) (ht : t.Ok) (hh : h ∈ t.old) (nb : ℕ)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s))
    (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Sources z) :
    let D := scene (MoulinUnaided.Whole.Parts.Layouts.rules G nb) (strOf z G) t
    ∃ (a : MoulinUnaided.Box.Party G → Engine.Kept (eng G)) (out : _), (fun j => if j ∈ D.t.old ∪ D.t.new then some (a j) else none) ∈
      (honestRun D 0 fun j => do D.party j (← drawn j)).support ∧ (∀ j ∈ D.t.old, (a j).out = some out) ∧
      ∀ e, MoulinUnaided.Engine.Witness.Holds D a out e → ∃ V, Entry z σ t h e V := by
  intro D
  have hF := layoutFits placing G.cls placed nb t ht
  have hD : Start D := ⟨(serves G).2.2.2 hG, ht, ⟨hF, _, plain ht (placed t ht) (G.cls (homeOf t)).row⟩, rfl,
    fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live ht (loneCrew h) D hD rfl rfl (lone_val rfl hh) hz hc).1
  exact ⟨keptOf (loneCrew h) D out, out, lone_calm hD ho, fun j hj => by rw [Calm.kept_old out hj],
    fun e he => lone_entry ht hD rfl rfl hh rfl hz hc ho he⟩
theorem enter_made {ρ rid} {e : Entered G} {s s₀ : MoulinUnaided.Box.State G} {r} (he : e.t = ⟨.make ρ⟩) (hs : s.made < G.R)
    (h : MoulinUnaided.Join.enter rid e s = pure (r, s₀)) : s₀.stored = s.stored ∧ s₀.reports = s.reports ∧ s₀.fair = s.runs.length :: s.fair := by
  rw [MoulinUnaided.Join.enter, he, if_pos (by exact hs)] at h
  obtain rfl := congrArg Prod.snd (Prog.ret.inj h)
  exact ⟨rfl, rfl, if_pos trivial⟩
end Moulin.Proof.Wit

namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Box.Wit (duet duet_ok key1 ones zero_on)
open Moulin.Proof.Wit (calm_path enter_made strOf)
theorem shared_gen {G : MoulinUnaided.Box.Setup} {s : MoulinUnaided.Box.State G} {a b c} (h : s.runs.getLast? = some (.keygen a b c)) (π) : shared s π = s := by
  simp only [shared, h]
end Moulin.Proof.Late.Wit
