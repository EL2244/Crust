import MoulinMajority.Proof.KemLaw
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

abbrev Held := Bytes × (Bytes × Coins) × Bool
def gameLaw (K : Kem) : (q : Option Bytes) → Held → PMF (CcaReply q × Held)
  | none, s => .pure (s.2.1, s.1, s.2.1, true)
  | some ct, s => .pure (if s.2.2 ∧ ct = s.2.1.1 then none else some (K.dec s.1 ct), s)
def start (K : Kem) (own : Bool) (x : Common.Dig × Coins × Coins) : Bytes × Held :=
  let y := K.enc (K.gen x.1).1 x.2.1; ((K.gen x.1).1, (K.gen x.1).2, (y.1, if own then y.2 else x.2.2), false)

theorem chance_game (K : Kem) (own : Bool) (D : Bytes → Prog (Option Bytes) CcaReply Bool) :
    Game.chance (K.game own) D = (avg (unif (Common.Dig × Coins × Coins)) fun x =>
      Hop.val (gameLaw K) (fun b _ => indB b) (D (start K own x).1) (start K own x).2).toReal := by
  rw [Kem.game, Tool.Hyb.chance_on fixes, play, val_bind, val_map, val_sample]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  rw [val_bind]
  simp only [val_pure]
  refine val_project (h' := gameLaw K) (fun s _ => s) (fun q s t F => ?_) (fun b _ => indB b) _ _ _
  rcases q with _ | ct <;> simp only [gameLaw, val_pure, avg_pure]

abbrev Solving (G : Setup) := (KemState G × Bytes) × Held
variable (n : ℕ) (h : Party G)
def solving : (x : KemCall G) → Solving G → PMF (x.Reply × Solving G)
  | .enc i, ((s, y), q) => if i = h ∧ s.2.length < k.m ∧ k.host i = i then
      if s.2.length = n then .pure (some (q.2.1.1, List.ofFn q.2.1.2), ((s.1, s.2 ++ [(i, (q.2.1.1, List.ofFn q.2.1.2))]), y),
        q.1, q.2.1, true)
      else (unif (Coins × Coins)).map fun m => let e := k.K.enc y m.1
        let x := (e.1, List.ofFn (if n < s.2.length then e.2 else m.2)); (some x, ((s.1, s.2 ++ [(i, x)]), y), q)
    else (law k true (n < ·) (.enc i) s).map fun r => (r.1, (r.2, y), q)
  | .dec i ct, ((s, y), q) => if i = h ∧ ∀ x ∈ s.2, ¬ (x.1 = i ∧ x.2.1 = ct) then
      .pure ((List.ofFn ((if q.2.2 ∧ ct = q.2.1.1 then none else some (k.K.dec q.1 ct)).getD 0), false), ((s, y), q))
    else (law k true (n < ·) (.dec i ct) s).map fun r => (r.1, (r.2, y), q)
def flagged (b : Bool) (z : Solving G) : ℝ≥0∞ := indB (decide (b = true ∧ z.1.1.2[n]?.map (·.1) = some h))

theorem toKem_step (x : KemCall G) (s : KemState G × Bytes) (t : Held × Tab Nothing) (F : x.Reply × Solving G → ℝ≥0∞) :
    Hop.val (Tool.Hyb.both (gameLaw k.K) (toKem k n h).ν) (fun r t' => F (r.1, (r.2, t'.1))) ((toKem k n h).host x s) t =
      avg (solving k n h x (s, t.1)) F := by
  obtain ⟨s, y⟩ := s
  obtain ⟨q, T⟩ := t
  rcases x with i | ⟨i, ct⟩ <;> dsimp only [toKem, solving]
  · by_cases g : i = h ∧ s.2.length < k.m ∧ k.host i = i
    · rw [if_pos g, if_pos g]
      by_cases e : s.2.length = n
      · simp only [if_pos e, val_map, Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret]
      · simp only [if_neg e, val_map, val_sample, Tool.Hyb.avg_map]
    · rw [if_neg g, if_neg g, val_map, val_answer, Tool.Hyb.avg_map]
  · by_cases g : i = h ∧ ∀ x ∈ s.2, ¬ (x.1 = i ∧ x.2.1 = ct)
    · rw [if_pos g, if_pos g]
      simp only [Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret]
    · rw [if_neg g, if_neg g, val_map, val_answer, Tool.Hyb.avg_map]

theorem run_toKem (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) (y : Bytes) (q : Held) :
    Hop.val (gameLaw k.K) (fun b _ => indB b) ((toKem k n h).run B y) q =
      avg (unif (Party G → Common.Dig)) fun w => Hop.val (solving k n h) (flagged n h) (B (update (keysOf k w) h y)) (((w, []), y), q) := by
  rw [Layer.run, val_aside, val_bind]
  dsimp only [toKem]
  rw [val_map, KemState.first, val_map, val_sample]
  refine congrArg _ (funext fun w => ?_)
  refine (val_bind ..).trans ?_
  simp only [val_pure]
  exact val_project (h' := solving k n h) (fun s t => (s, t.1)) (fun x s t F => toKem_step k n h x s t F) (flagged n h) _ _ _
end MoulinMajority.KemHyb
