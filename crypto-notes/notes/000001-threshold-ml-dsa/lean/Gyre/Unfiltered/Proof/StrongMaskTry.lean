import Gyre.Unfiltered.Proof.MaskTry
import Gyre.Unfiltered.Proof.View
import Gyre.Unfiltered.StrongStatement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongMask
open Classical Finset Gyre.Unfiltered.Mask
open scoped ENNReal

attribute [local irreducible] Coin.unif box

theorem ahead_shown (H : Bytes → Coin.P Out) (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) :
    ahead H (shown d v lam ok) = pure (List.ofFn (pack 308 5 16 (digits d v.1)), List.ofFn v.2.1,
      if ok then List.ofFn (pack 320 4 32 (lam + const 16)) else []) := by
  by_cases h : ok
  · simp only [shown, h, if_true]
    rfl
  · simp only [shown, h, if_false]
    rfl

def unsetIf (s : St) (sw : Prop) (c : Attempt × St) : Coin.P (Attempt × St) :=
  ahead s.hash c.1 >>= fun a => pure (c.1, if a.2.2 = [] ∧ sw then s else c.2)
def mark (set : Table) (x : Bytes) (out : Out) (free : Prop) : Table :=
  if free then set else Function.update set x (some out)

variable (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq)

theorem drawFree_eq (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) (s : St) (r : Ready Fq) (mu : Bytes) :
    drawFree A s1 s2 t b swap s r mu = draw A s1 s2 t b swap s r mu >>= unsetIf s (swap s.msgs.length) := rfl

theorem drawFree_congr {b b' : ℕ → Option (Vec 6 Fq)} {swap swap' : ℕ → Prop} {s : St}
    (hb : b s.msgs.length = b' s.msgs.length) (hs : swap s.msgs.length ↔ swap' s.msgs.length) :
    drawFree A s1 s2 t b swap s = drawFree A s1 s2 t b' swap' s := by
  funext r mu
  rw [drawFree_eq, drawFree_eq, draw_congr A s1 s2 t hb hs, propext hs]

theorem keeping_drawFree (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) : Keeping (drawFree A s1 s2 t b swap) := by
  intro s r mu c h
  obtain ⟨c', hc, h⟩ := leaf_bind.1 (drawFree_eq A s1 s2 t b swap s r mu ▸ h)
  obtain ⟨a, -, h⟩ := leaf_bind.1 h
  obtain rfl := leaf_pure.1 h
  dsimp only
  split
  · rfl
  · exact keeping_draw A s1 s2 t b swap s r mu c' hc

variable {s : St} {r : Ready Fq} {mu : Bytes} {out : Out} {v : View} {lam lam' : Vec 5 Fq} {sw sw' : Prop}

theorem unsetIf_shown (d : Vec 6 Fq) (ok : Prop) (x : Bytes) :
    unsetIf s sw (shown d v lam ok, { s with set := Function.update s.set x (some out) }) =
      pure (shown d v lam ok, { s with set := mark s.set x out (¬ ok ∧ sw) }) := by
  unfold unsetIf mark
  rw [ahead_shown, pure_bind]
  by_cases h : ok
  · simp only [h, if_true, List.ofFn_eq_nil_iff, not_true, false_and, if_false]
    rw [if_neg fun h => absurd h.1 (by decide)]
  · by_cases h' : sw <;> simp only [h, h', if_false, not_false_iff, and_true, and_false, if_true]

def pick (d : Vec 6 Fq) (v : View) (sw : Prop) : Coin.P View :=
  if ¬ accepts d v.2.1 v.2.2 ∧ sw then Subtype.val <$> Coin.unif {v : View // ¬ accepts d v.2.1 v.2.2} else pure v

theorem noAsk_pick (d : Vec 6 Fq) (v : View) (sw : Prop) : NoAsk (pick d v sw) := by
  unfold pick
  split
  · exact (NoAsk.unif _).map _
  · exact .pure _

theorem tail_unset : tail s r mu out v lam sw >>= unsetIf s sw = pick r.d v sw >>= fun v' =>
    pure (shown r.d v' lam (accepts r.d v.2.1 v.2.2),
      { s with set := mark s.set (mu ++ w1Encode v'.1) out (¬ accepts r.d v.2.1 v.2.2 ∧ sw) }) := by
  have : tail s r mu out v lam sw = pick r.d v sw >>= fun v' => pure (shown r.d v' lam (accepts r.d v.2.1 v.2.2),
      { s with set := Function.update s.set (mu ++ w1Encode v'.1) (some out) }) := by
    unfold tail pick
    rw [Base.ite_bind]
  rw [this, bind_assoc]
  exact congrArg _ (funext fun v' => unsetIf_shown _ _ _)

theorem tail_balance (K : Attempt × St → Coin.P Bool) :
    Balance (tail s r mu out v lam sw >>= fun c => unsetIf s sw c >>= K)
      (tail s r mu out v lam' sw' >>= fun c => unsetIf s sw' c >>= K)
      (tail s r mu out v lam sw' >>= fun c => unsetIf s sw' c >>= K)
      (tail s r mu out v lam' sw >>= fun c => unsetIf s sw c >>= K) := by
  intro T
  by_cases h : accepts r.d v.2.1 v.2.2
  · simp only [← bind_assoc, tail_unset, pick, h, not_true, false_and, if_false]
  · rw [tail_rejected (lam := lam') (lam' := lam) h, tail_rejected (lam := lam') (lam' := lam) h, add_comm]

theorem try_balance (s : St) (r : Ready Fq) (mu : Bytes) (sw sw' : Prop) (K : Attempt × St → Coin.P Bool) :
    Balance (drawFree A s1 s2 t (fun _ => none) (fun _ => sw) s r mu >>= K)
      ((Unfiltered.Mask.sample A >>= fun b => drawFree A s1 s2 t (fun _ => some (b + 1)) (fun _ => sw') s r mu) >>= K)
      (drawFree A s1 s2 t (fun _ => none) (fun _ => sw') s r mu >>= K)
      ((Unfiltered.Mask.sample A >>= fun b => drawFree A s1 s2 t (fun _ => some (b + 1)) (fun _ => sw) s r mu) >>= K) := by
  have own (sw : Prop) := (((Eqv.of_eq (draw_tail A s1 s2 t (fun _ => none) (fun _ => sw) s r mu)).trans
    (reorder _ _ _ _ _)).bind_left (unsetIf s sw)).bind_left K
  have given (sw : Prop) :=
    (sample_flip A fun U => drawFree A s1 s2 t (fun _ => some U) (fun _ => sw) s r mu).bind_left K
  refine Balance.eqv ?_ (own sw) (given sw') (own sw') (given sw)
  simp only [drawFree_eq, draw_tail, bind_assoc, Option.getD_none, Option.getD_some]
  iterate 8 refine Balance.bind fun _ _ => ?_
  exact tail_balance K

def flat (sw : Prop) : Finisher := fun s r mu =>
  Coin.unif (Vec 6 (ZMod 16)) >>= fun w => Coin.unif (Vec 5 Fq × Vec 6 Fq) >>= fun p => box 5 (-16) 31 >>= fun lam =>
    Coin.unif Out >>= fun out => pure (shown r.d (w, p) lam (accepts r.d p.1 p.2),
      { s with set := mark s.set (mu ++ w1Encode w) out (¬ accepts r.d p.1 p.2 ∧ sw) })

theorem keeping_flat (sw : Prop) : Keeping (flat sw) := by
  intro s r mu c h
  iterate 4 obtain ⟨_, -, h⟩ := leaf_bind.1 h
  obtain rfl := leaf_pure.1 h
  rfl

theorem try_flat (s : St) (r : Ready Fq) (mu : Bytes) (sw : Prop) :
    Eqv (Coin.unif (Vec 6 Fq) >>= fun b => drawFree A s1 s2 0 (fun _ => some (b + 1)) (fun _ => sw) s r mu)
      (flat sw s r mu) := by
  refine (Eqv.unif_equiv (Equiv.addRight (1 : Vec 6 Fq))
    fun b => drawFree A s1 s2 0 (fun _ => some b) (fun _ => sw) s r mu).symm.trans ?_
  simp only [drawFree_eq, ← bind_assoc]
  refine ((Views.draw_unif A s1 s2 _ s r mu).bind_left _).trans ?_
  simp only [bind_assoc, Views.result, pure_bind, unsetIf_shown]
  refine (Eqv.bind_right fun out _ => (Eqv.drop _ _).trans (Eqv.bind_right fun lam _ => Eqv.drop _ _)).trans ?_
  refine (Eqv.comm _ _ _).trans ((Eqv.bind_right fun lam _ => Eqv.comm _ _ _).trans ((Eqv.comm _ _ _).trans ?_))
  exact Eqv.unif_prod _

end Gyre.Unfiltered.StrongMask
