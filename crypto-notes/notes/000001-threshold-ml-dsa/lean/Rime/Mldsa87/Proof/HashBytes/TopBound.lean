import Rime.Mldsa87.Proof.Bound.Bound
import Rime.Mldsa87.Proof.HashBytes.HopPass
import Rime.Mldsa87.Proof.HashBytes.Once
import Rime.Mldsa87.Proof.HashBytes.WideJoin
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Mldsa87.Bound (Choice Fit Layers sessions_le plus_under)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n}
theorem fit (h : ρ.Fine) (f : Bound.Fit C' ld) : Keygen.Fit (Streamed.signer ρ W) C' ld (signerWork ρ) :=
  Streamed.fit _ (Bound.fit h f) fun x => (flows_count x).1
variable (H : Layers) (F : Streamed.Facts)
include H F
theorem bound : Bound := by
  intro ρ W Cn _ _ C' ld x h _ f ok bases w whole i A v g N o p pl b gb gm n gr
  have ft := fit h f
  obtain ⟨n₁, b₁, gb₁, gm₁⟩ := (passing H.tools _ _).1 (code w) whole A v g N n
  have k (l) (e : Ending l) (u : ∀ D, (Whole.typed l).chance D ≤ (game (Streamed.signer ρ W) .released).chance D) :
      (both (code w) whole l).chance A ≤ terms w whole C' ld x A v g N := by
    refine joins H.tools H.key (Whole.steps H.tools) _ _ (code w) whole l .released C' ld _ A v N _ 0 (served h.1 i) ft e p b n
      ((u _).trans (add_zero _).ge) fun r => ?_
    obtain ⟨n₂, b₂, gb₂, gm₂⟩ := (passing H.tools _ _).2.2 C' ld _ r _ (v.under (Wide.weight whole) 0) (g.under (Wide.weight whole) 0) N ft n₁
    obtain ⟨n₃, b₃, gb₃, gm₃⟩ := Streamed.values_pass (Streamed.flows ρ W) n₂ (dealtGains whole (setting ρ W) (signerWork ρ) v N)
      (dealtMore W whole g N)
    refine (Streamed.hop (Streamed.flows ρ W) (by positivity) (F.2 ρ W bases).1 (fun _ => inferInstance)
      (fun y => (flows_count y).2) (fun g a r x l => ((Bound.fit h f).work g a r x l).1) .released C' (b₂ (b₁ b)) n₂).trans
      (add_le_add_left ?_ _)
    exact sessions_le H h f ok _ (plus_under (plus_under (plus_under pl _ _) _ _) _ _) (b₃ (b₂ (b₁ b))) (gb₃ (gb₂ (gb₁ gb)))
      (gm₃ (gm₂ (gm₁ gm))) n₃ gr
  exact ⟨k _ (ending_game .released) fun _ => le_rfl, k _ (ending_pair _) order⟩
theorem counted_of : Counted := fun ρ W Cn _ _ C' ld x h k f ok s w whole i A q N c n =>
  have m := (H.more _ _ _ _ _).1 A q c
  bound H F ρ W Cn C' ld x h k f ok s w whole i A _ _ N (pos_counted q) (fun _ _ _ _ _ => ⟨le_rfl,
    by simp only [Gains.counted]; positivity, le_rfl, by simp only [Gains.counted]; positivity⟩) ((H.tools.meets _ _ _ _ _).1 A q c) m.1
    (m.2 H.counted) n
theorem quantum_of (P : MeetsPaired) : Quantum := fun ρ W Cn _ _ C' ld x h l f ok s w whole i A q d j N c n =>
  have m := H.looks.2.1 _ _ _ _ _ A q d j c
  have b := bound H F ρ W Cn C' ld x h l f ok s w whole i A.shadow
  ⟨b _ _ N (fun k n => ⟨fun μ hμ => ⟨(((pos_quantum q d j) k n).1 μ hμ).1, (((pos_quantum q d j) k n).1 μ hμ).2.1,
      (H.looks.2.2 q d j k n).2 μ hμ⟩, (H.looks.2.2 q d j k n).1⟩)
      (fun _ _ _ _ _ => by simp only [looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity) m.1 m.2.1 (m.2.2 H.rule) n,
    b _ _ N (fun k n => ⟨fun μ hμ => ⟨(((pos_quantum q d j) k n).1 μ hμ).1, (((pos_quantum q d j) k n).1 μ hμ).2.1,
      P.2.2 q d j k n μ hμ⟩, (H.looks.2.2 q d j k n).1⟩)
      (fun _ _ _ _ _ => by simp only [paired, looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
      (P.2.1 _ _ _ _ _ A q d j c) m.2.1 (m.2.2 H.rule) n⟩
end Rime.Mldsa87.Joined
