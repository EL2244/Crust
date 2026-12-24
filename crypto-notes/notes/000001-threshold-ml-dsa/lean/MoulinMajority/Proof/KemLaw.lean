import Common.Hops.Proof.LawVal
import Moulin.Proof.Layer.Prim.Law
import MoulinMajority.Model.Bytes.Game
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G) {Q' τ α : Type} {R' : Q' → Type}

def law (table : Bool) (own : ℕ → Bool) : (x : KemCall G) → KemState G → PMF (x.Reply × KemState G)
  | .enc h, s => if s.2.length < k.m ∧ k.host h = h then (unif (Coins × Coins)).map fun m =>
      let y := k.K.enc (k.K.gen (s.1 h)).1 m.1
      let x := (y.1, List.ofFn (if own s.2.length then y.2 else m.2)); (some x, s.1, s.2 ++ [(h, x)])
    else .pure (none, s)
  | .dec h ct, s => let y := s.2.find? fun y => y.1 = h ∧ y.2.1 = ct
    .pure ((((y.filter fun _ => table).map (·.2.2)).getD (List.ofFn (k.K.dec (k.K.gen (s.1 h)).2 ct)), y.isSome), s)

theorem val_answer (g : (y : Q') → τ → PMF (R' y × τ)) (table : Bool) (own : ℕ → Bool) (x : KemCall G) (s : KemState G)
    (F : x.Reply × KemState G → τ → ℝ≥0∞) (t : τ) :
    Hop.val g F (KemCall.answer (Q := Q') (R := R') k table own x s) t = avg (law k table own x s) fun r => F r t := by
  rcases x with h | ⟨h, ct⟩
  · simp only [KemCall.answer, law]
    split_ifs
    all_goals first | rw [val_map, val_sample, Shared.Gauss.Tool.Hyb.avg_map] | rw [val_pure, avg_pure]
  · simp only [KemCall.answer, law, val_pure, avg_pure]

def keysOf (x : Party G → Dig) : Party G → Bytes := fun h => (k.K.gen (x h)).1

theorem chance_ring (table : Bool) (own : ℕ → Bool) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) :
    Game.chance (Game.on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k table own)
      fun b _ => pure b) B =
    (avg (unif (Party G → Dig)) fun x => Hop.val (law k table own) (fun b _ => indB b) (B (keysOf k x)) (x, [])).toReal := by
  rw [Shared.Gauss.Tool.Hyb.chance_on fixes, play, val_bind, KemState.first, val_map, val_sample]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  rw [val_bind]
  simp only [val_pure]
  exact val_project (h' := law k table own) (fun s _ => s)
    (fun y s t G => val_answer k _ table own y s _ t) (fun b _ => indB b) _ _ _
end MoulinMajority.KemHyb
