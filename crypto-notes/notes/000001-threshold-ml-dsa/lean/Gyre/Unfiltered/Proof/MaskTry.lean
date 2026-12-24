import Gyre.Unfiltered.Proof.MaskServe
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Mask
open Classical Finset
open scoped ENNReal

variable {α β γ δ : Type}

def viewOf (A : Mat) (s1 : Vec 5 Fq) (s2 t d : Vec 6 Fq) (o : Out) (U : Vec 6 Fq) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) : View :=
  let c := sampleInBall o
  let x := 16 • (A.app (yOf xi) - U - scale c t + const 253696) + fun k => ((u k).val : Fq)
  (fun k => u k - lift (d k) (x k), xi + 8 • scale c s1, x - 16 • scale c s2)

def tail (s : St) (r : Ready Fq) (mu : Bytes) (out : Out) (v : View) (lam : Vec 5 Fq) (sw : Prop) :
    Coin.P (Attempt × St) := do
  let ok := accepts r.d v.2.1 v.2.2
  let v ← if ¬ ok ∧ sw then Subtype.val <$> Coin.unif {v : View // ¬ accepts r.d v.2.1 v.2.2} else pure v
  pure (shown r.d v lam ok, { s with set := Function.update s.set (mu ++ w1Encode v.1) out })

variable (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq)

theorem draw_tail (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) (s : St) (r : Ready Fq) (mu : Bytes) :
    draw A s1 s2 t b swap s r mu = Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o =>
      box 5 (-16) 31 >>= fun lam => box 6 (-64) 127 >>= fun lam' => Coin.unif (Vec 5 Fq) >>= fun xi =>
      Coin.unif (Vec 6 (ZMod 16)) >>= fun u =>
        tail s r mu out (viewOf A s1 s2 t r.d o ((b s.msgs.length).getD (A.app lam - lam')) xi u) lam
          (swap s.msgs.length) := rfl

theorem draw_congr {b b' : ℕ → Option (Vec 6 Fq)} {swap swap' : ℕ → Prop} {s : St}
    (hb : b s.msgs.length = b' s.msgs.length) (hs : swap s.msgs.length ↔ swap' s.msgs.length) :
    draw A s1 s2 t b swap s = draw A s1 s2 t b' swap' s := by
  funext r mu
  rw [draw_tail, draw_tail, hb, propext hs]

variable {s : St} {r : Ready Fq} {mu : Bytes} {out : Out} {v : View} {lam lam' : Vec 5 Fq} {sw sw' : Prop}

theorem leaf_tail {c : Attempt × St} (h : Leaf (tail s r mu out v lam sw) c) : c.2.msgs = s.msgs := by
  unfold tail at h
  dsimp only at h
  split at h <;>
  · obtain ⟨a, -, h⟩ := leaf_bind.1 h
    obtain rfl := leaf_pure.1 h
    rfl

theorem keeping_draw (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) : Keeping (draw A s1 s2 t b swap) := by
  intro s r mu c h
  rw [draw_tail] at h
  iterate 6 obtain ⟨_, -, h⟩ := leaf_bind.1 h
  exact leaf_tail h

theorem tail_accepted (h : accepts r.d v.2.1 v.2.2) : tail s r mu out v lam sw = tail s r mu out v lam sw' := by
  unfold tail
  dsimp only
  rw [if_neg fun h' => h'.1 h, if_neg fun h' => h'.1 h]

theorem tail_rejected (h : ¬ accepts r.d v.2.1 v.2.2) : tail s r mu out v lam sw = tail s r mu out v lam' sw := by
  unfold tail shown
  simp only [h, if_false]

theorem tail_balance (K : Attempt × St → Coin.P Bool) :
    Balance (tail s r mu out v lam sw >>= K) (tail s r mu out v lam' sw' >>= K)
      (tail s r mu out v lam sw' >>= K) (tail s r mu out v lam' sw >>= K) := by
  intro T
  by_cases h : accepts r.d v.2.1 v.2.2
  · rw [tail_accepted (sw := sw) (sw' := sw') h, tail_accepted (sw := sw) (sw' := sw') h]
  · rw [tail_rejected (lam := lam') (lam' := lam) h, tail_rejected (lam := lam') (lam' := lam) h, add_comm]

theorem box_flip (n : ℕ) (k : Vec n Fq → Coin.P α) :
    Eqv (box n (-64) 127 >>= fun e => k (e + 1)) (box n (-64) 127 >>= fun e => k (-e)) := by
  unfold box
  rw [bind_map_left, bind_map_left]
  have hr : Function.Involutive fun (v : Vec n (Fin (127 + 1))) i => (v i).rev := fun v => by simp
  refine (Eqv.unif_bijective hr.bijective _).trans (Eqv.of_eq (congrArg _ (funext fun v => congrArg k ?_)))
  funext i
  have h : ((v i).rev.val : ℤ) = 127 - (v i).val := by have := (v i).isLt; rw [Fin.val_rev]; omega
  simp only [Pi.add_apply, Pi.neg_apply, Pi.one_apply, h]
  push_cast
  ring

theorem reorder {ε : Type} (a : Coin.P α) (b : Coin.P β) (x : Coin.P γ) (h : γ → Coin.P δ) (k : γ → δ → α → β → Coin.P ε) :
    Eqv (x >>= fun c => h c >>= fun d => a >>= fun l => b >>= fun l' => k c d l l')
      (a >>= fun l => b >>= fun l' => x >>= fun c => h c >>= fun d => a >>= fun _ => b >>= fun _ => k c d l l') := by
  refine (Eqv.bind_right fun c _ => Eqv.comm (h c) a _).trans ((Eqv.comm x a _).trans (Eqv.bind_right fun l _ => ?_))
  refine (Eqv.bind_right fun c _ => Eqv.comm (h c) b _).trans ((Eqv.comm x b _).trans (Eqv.bind_right fun l' _ => ?_))
  exact Eqv.bind_right fun c _ => Eqv.bind_right fun d _ => ((Eqv.drop a _).trans (Eqv.drop b _)).symm

def sample (A : Mat) : Coin.P (Vec 6 Fq) := do pure (A.app (← box 5 (-16) 31) + (← box 6 (-64) 127))

theorem sample_flip (k : Vec 6 Fq → Coin.P α) : Eqv (sample A >>= fun b => k (b + 1))
    (box 5 (-16) 31 >>= fun lam => box 6 (-64) 127 >>= fun lam' => k (A.app lam - lam')) := by
  simp only [sample, bind_assoc, pure_bind, add_assoc, sub_eq_add_neg]
  exact Eqv.bind_right fun lam _ => box_flip 6 fun e => k (A.app lam + e)

theorem try_balance (s : St) (r : Ready Fq) (mu : Bytes) (sw sw' : Prop) (K : Attempt × St → Coin.P Bool) :
    Balance (draw A s1 s2 t (fun _ => none) (fun _ => sw) s r mu >>= K)
      ((sample A >>= fun b => draw A s1 s2 t (fun _ => some (b + 1)) (fun _ => sw') s r mu) >>= K)
      (draw A s1 s2 t (fun _ => none) (fun _ => sw') s r mu >>= K)
      ((sample A >>= fun b => draw A s1 s2 t (fun _ => some (b + 1)) (fun _ => sw) s r mu) >>= K) := by
  have own (sw : Prop) := ((Eqv.of_eq (draw_tail A s1 s2 t (fun _ => none) (fun _ => sw) s r mu)).trans
    (reorder _ _ _ _ _)).bind_left K
  have given (sw : Prop) :=
    (sample_flip A fun U => draw A s1 s2 t (fun _ => some U) (fun _ => sw) s r mu).bind_left K
  refine Balance.eqv ?_ (own sw) (given sw') (own sw') (given sw)
  simp only [draw_tail, bind_assoc, Option.getD_none, Option.getD_some]
  iterate 8 refine Balance.bind fun _ _ => ?_
  exact tail_balance K

theorem try_uniform (h : UniformView) (s : St) (r : Ready Fq) (mu : Bytes) (sw sw' : Prop) :
    Eqv (Coin.unif (Vec 6 Fq) >>= fun b => draw A s1 s2 0 (fun _ => some (b + 1)) (fun _ => sw) s r mu)
      (Coin.unif (Vec 6 Fq) >>= fun b => draw A s1 s2 0 (fun _ => some (b + 1)) (fun _ => sw') s r mu) :=
  have shift (sw : Prop) := Eqv.unif_equiv (Equiv.addRight (1 : Vec 6 Fq))
    fun b => draw A s1 s2 0 (fun _ => some b) (fun _ => sw) s r mu
  (shift sw).symm.trans ((h A s1 s2 _ _ s r mu).trans (shift sw'))

end Gyre.Unfiltered.Mask
