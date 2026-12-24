import Refine.MoulinMajorityFull.Proof.KeyRunOnFive
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateAll
import Refine.MoulinMajorityFull.Proof.KeyRunOnMap
import Refine.MoulinMajorityFull.Proof.KeyRunOnThree
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

theorem run_on_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (hmem : member = true) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} (hi : i ∈ t.parties)
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {x : Self} {s : S} (hx : Rel x s) (ht : taskOf s = t) (hn : nOf s = 3)
    {c : program.Program} {pts0 pts : dealt.Points} (hc : SizesMade dealt.Sizes.KEY pts0 c pts)
    (hpts : DealtAt t i (p.own s) pts0) {cls : params.Params} (hcls : ClassReads cls (G.params t.committee)) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (key.run_on I x c cls)
      ((earlyP p (makeShows t i)).run s) (line x)
      fun r z v => Rel z.1 v.2 ∧ match v.1 with
        | .done (out, seen, n, _) => ∃ outs, r = .Ok outs ∧ n = 17 ∧ nOf v.2 = 17 ∧ p.own v.2 = p.own s ∧
            OutputsAt t i (p.own s) out outs pts z.2 ∧ Check.Ready t.plan t i seen (p.own s) z.2
        | .last _ => False := by
  have hkept : Check.Tab Check.IsP (pts.kept : alloc.vec.Vec field.Fp).val (t.plan.count t true).1
      (fun k => (t.plan.points t i (p.own s) true k).1) := by
    have e : pts.kept = pts0.kept := by
      by_cases hp : (pts0.plain : alloc.vec.Vec field.Fp).val = []
      · rw [(hc.1 hp).2]
      · exact (hc.2 hp).2.2.2.1
    rw [e]; exact hpts.1
  refine three_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hi hL hx hn (o := p.own s) rfl hc hpts
    (cls := cls) ?_
  intro x4 s4 c4 r hR4 hn4 ho4 his4 haud hcut hA4
  rw [earlyP_bind_done]
  refine meets_map ?_
  refine four_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hL hpts r hcut hR4 hn4 ho4 his4 ?_ hA4
  intro x5 s5 c5 m5 fourth sq pv e5 hR5 hn5 ho5 his5 hf5 hw5 hfx5 hsx5 htf5 htt5 hco5 hpr5 hkl5 hde5 hwi5 hli5 hfol5 hA5
  refine five_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hL hR5 hn5 ho5 his5 hf5 hw5 hfx5 hsx5 htf5 htt5
    hco5 hpr5 hkl5 hde5 hwi5 hli5 hfol5 ?_ hA5
  intro x6 s6 c6 m6 b6 cubes y K6 e6 hR6 hn6 ho6 his6 hf6 hw6 hfx6 hsx6 hF h0 hK6 hfree6 hlen6 htf6 htt6 hco6 hpr6 hkl6 hde6 hwi6
    hli6 hfol6 hA6
  refine six_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hL hR6 hn6 ho6 his6 hf6 hw6 hfx6 hsx6 hF h0 hK6
    hfree6 hlen6 htf6 htt6 hco6 hpr6 hkl6 hde6 hwi6 hli6 hfol6 hcls ?_ hA6
  intro x7 s7 c7 m7 b7 tied half tv hv K7 e7 hR7 hn7 ho7 his7 hf7 hw7 hfx7 hh7 hhl7 htv5 hhv5 hmt5 hmh5 hK7 hfree7 hlen7 htf7 htt7
    hco7 hpr7 hde7 hwi7 hli7 hfol7 hA7
  refine seven_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hL hR7 hn7 ho7 his7 hf7 hw7 hfx7 hh7 hhl7 hK7
    hfree7 hlen7 htf7 htt7 hco7 hpr7 hde7 hwi7 hli7 hfol7 hcls ?_ hA7
  intro x10 s10 c10 m10 bounds primed sum sv K e10 hR10 hn10 ho10 his10 hext10 hf10 hw10 hfx10 hpr10 hpl10 hsm10 hsl10 hK10
    hfree10 hlen10 htf10 htt10 hco10 hprod10 hde10 hfit10 hfol10 hA10
  refine meets_weaken (late_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf htask hL (pts := pts) hR10 hn10 ho10
    his10 hf10 hfx10 hpr10 hpl10 hsm10 hsl10 hK10 hfree10 hlen10 hcls hA10 (IsMasked.ext hmt5 hext10) (IsMasked.ext hmh5 hext10) hkept htf10
    htt10 hco10 hprod10 hde10 hfit10 hfol10 htv5 hhv5) (fun _ _ h => h) ?_
  rintro r' z ⟨v, σ⟩ ⟨hR, hv'⟩
  refine ⟨hR, ?_⟩
  rcases v with ⟨out, seen, n⟩ | mm
  · exact hv'
  · exact hv'.elim

end Refine.MoulinMajorityFull.Key
