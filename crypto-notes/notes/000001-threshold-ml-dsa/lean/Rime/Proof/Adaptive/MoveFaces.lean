import Rime.Proof.Adaptive.MoveCode
import Rime.Proof.Adaptive.MoveTop
import Rime.Proof.Shake.Game
open Common.Hop
noncomputable section
namespace Rime.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n) (x : Tests)

abbrev twin (Φ : Face (signer ρ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ρ (recast W cs))) → Prog Φ.Z Φ.V z.Ans) : Face (signer ρ (recast W cs)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem judged_twin (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren cs z).via t = Φ.text z)
    (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop) (A : Player Φ (Output ρ W)) :
    (judged (twin cs Φ sh t) x E).chance (carry cs A) = (judged Φ x fun s => E (mvAState cs s)).chance A := by
  have face {β : Type} (p : X (signer ρ W) β) : (p.via (ren cs)).via t = p.via Φ.text :=
    (via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (opening (W := recast W cs)).via t =
      (fun r => (r.1, mvAState cs r.2)) <$> ((opening (W := W)).via Φ.text).via fun z => call z := by
    rw [opening_up, Hop.via_map, face, via_call_self]
  have two (y s) : (fun r => (carryBack cs y r.1, r.2)) <$> host (twin cs Φ sh t) x (carryCall cs y) (mvAState cs s) =
      (fun r => (r.1, mvAState cs r.2)) <$> (host Φ x y s).via fun z => call z := by
    rw [via_call_self]
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (answer_up cs x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (face _)
  have three (f : Output ρ W) (s : State ρ W) : (judge (E (mvAState cs s)) (mvOut cs f) (mvAState cs s).1).via t =
      ((judge (E (mvAState cs s)) f s.1).via Φ.text).via fun z => call z := by
    rw [via_call_self, ← face, ← judge_up]; rfl
  have e := play_named (fun z => call z) (carryCall cs) (carryBack cs) (mvOut cs) (mvAState cs) _ _
    (fun f s => (judge (E (mvAState cs s)) f s.1).via Φ.text) _ _ (fun f s => (judge (E s) f s.1).via t) one two three A
  rw [via_call_self] at e
  unfold judged
  rw [chance_on, chance_on]
  exact congrArg (fun p => (lazy Φ.ν p (fun _ => none) true).toReal) e
variable (w : Encoding.Wire (setting ρ W)) (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop)
theorem judged_bytes (whole : Bool) (hs : whole = true ∨ ρ ∈ allowed ∧ Wired w) (A : Player (bytes (code w) whole) (Output ρ W)) :
    (judged (bytes (code (wire cs w)) whole) x E).chance (carry cs A) =
      (judged (bytes (code w) whole) x fun s => E (mvAState cs s)).chance A :=
  judged_twin cs x (bytes (code w) whole) (bytes (code (wire cs w)) whole).shown (reads cs w)
    (fun | .o y => congrArg (· <$> call (Whole.Hash.o y)) (funext (shown_any cs whole hs y)) | .a _ => rfl) (text_mv cs w) E A
theorem judged_full (A : Player (Shake.full (code w)) (Output ρ W)) :
    (judged (Shake.full (code (wire cs w))) x E).chance (carry cs A) =
      (judged (Shake.full (code w)) x fun s => E (mvAState cs s)).chance A :=
  judged_twin cs x (Shake.full (code w)) (fun z => call z) (fun z => (reads cs w z).via (Shake.reads (code w).L)) (fun _ => rfl)
    (fun z => (via_via ..).symm.trans (congrArg (Prog.via (Shake.reads (code w).L)) (text_mv cs w z))) E A
end Rime.Model.Adaptive.Moves
