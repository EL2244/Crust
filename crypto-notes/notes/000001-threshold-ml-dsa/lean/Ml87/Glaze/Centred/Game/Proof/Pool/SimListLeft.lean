import Ml87.Glaze.Centred.Game.Proof.Pool.SimTools
import Ml87.Glaze.Centred.Game.Proof.Pool.Tossed
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimListLeft` at the constants of ML-DSA-87.
/-! # Step 2 of a pool in the last hybrid -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)

theorem top_look' (i id) (s : Below Γ) : lawWith (topHost C Qa Qr) (mid (.look i id)) s =
    .pure ((s.2.1.seats i id).map fun p => (p.set, p.own), s) := by
  rw [mid, lawWith_call]; simp only [topHost, flat, under, upper, lawWith_pure, PMF.pure_map]
theorem top_hash' (x) (s : Below Γ) : lawWith (topHost C Qa Qr) (hash x) s =
    (ro (V := fun _ => Out) (fun _ => Common.unif Out) x s.1).map fun r => (r.1, r.2, s.2) := lawWith_call ..
theorem top_pool' {i id} (hi : i ∉ C) (tr x) (s : Below Γ) {p} (hp : s.2.1.seats i id = some p) (h : s.2.1.tr.getD tr = tr) :
    lawWith (topHost C Qa Qr) (mid (.pool i tr id x)) s =
    (lawWith (lower C true true true) (pooling C i tr id p { s.2.1 with tr := some tr } x) s.2.2).map fun r => (r.1.1, s.1, r.1.2, r.2) := by
  rw [mid, lawWith_call]; simp only [topHost, flat, under, upper, if_pos hi, hp, h, Option.elim_some, PMF.map_comp]; rfl
theorem left_list {i run id L} (s : Left Γ) (g : i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows s.log i run (.inr (.pool2 id L))) {p : Seat Γ}
    (hp : s.up.seats i id = some p) (tr : ∀ x ∈ s.up.tr, ∃ o ∈ s.hash k.pk.encode, x = take 64 o) :
    left C Qa Qs Qr k (.step i run (.inr (.pool2 id L))) s =
    (ro (V := fun _ => Out) (fun _ => Common.unif Out) k.pk.encode s.hash).bind fun o =>
      (lawWith (lower C true true true) (pooling C i (take 64 o.1) id p { s.up with tr := some (take 64 o.1) } (.pool2 id L)) s.2.2.2).map
        fun r => (some (r.1.1.getD (.inner .refused), []),
          (s.log.add (.step i run (.inr (.pool2 id L)) (r.1.1.getD (.inner .refused)) []), s.1.2), o.2, r.1.2, r.2) := by
  simp only [left, under, calling]
  rw [if_pos ⟨g.1, g.2, by simp⟩]
  simp only [stepping, lawWith_map, lawWith_seq]
  erw [top_look']
  simp only [PMF.pure_bind, hp, Option.map_some, reduceCtorEq, if_false, lawWith_seq, lawWith_map, top_hash', PMF.bind_map, PMF.map_bind,
    PMF.map_comp]
  refine bind_congr_support _ fun o ho => ?_
  simp only [comp_apply]
  erw [top_pool' C Qa Qr g.1 _ _ (o.2, s.2.2) hp]
  · simp only [PMF.map_comp, comp_def, update_eq_self]
  · rcases e : s.up.tr with _ | x
    · rfl
    · obtain ⟨o', h, rfl⟩ := tr x e
      rw [(mem_ro _ ho).2 o' h]; rfl
theorem left_list_none {i run id L} (s : Left Γ) (g : i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows s.log i run (.inr (.pool2 id L)))
    (hp : s.up.seats i id = none) : left C Qa Qs Qr k (.step i run (.inr (.pool2 id L))) s =
    .pure (some (.inner .refused, []), (s.log.add (.step i run (.inr (.pool2 id L)) (.inner .refused) []), s.1.2), s.2) := by
  simp only [left, under, calling]
  rw [if_pos ⟨g.1, g.2, by simp⟩]
  simp only [stepping, lawWith_map, lawWith_seq]
  erw [top_look']
  simp only [PMF.pure_bind, hp, Option.map_none, if_true, lawWith_pure, PMF.pure_map, update_eq_self]
theorem list_sec (x : SecOp Γ) (s : CoinSt Γ × BaseSt Γ) : lawWith (lower C true true true) (sec x) s =
    (secHost x s.2.2.1).map fun r => (r.1, s.1, s.2.1, r.2, s.2.2.2) := by
  rw [sec, lawWith_call]; simp only [lower, under, coinLayer, lawWith_map]; erw [lawWith_call]; simp only [base, PMF.map_comp]; rfl
theorem list_toss (x : TossOp Γ) (s : CoinSt Γ × BaseSt Γ) : lawWith (lower C true true true) (toss x) s =
    (tossHost true x s.2.2.2).map fun r => (r.1, s.1, s.2.1, s.2.2.1, r.2) := by
  rw [toss, lawWith_call]; simp only [lower, under, coinLayer, lawWith_map]; erw [lawWith_call]; simp only [base, PMF.map_comp]; rfl
theorem list_named (id) (s : CoinSt Γ × BaseSt Γ) : lawWith (lower C true true true) (coin (.named id)) s = .pure
    ((s.1.coins id).elim 0 fun p n => if n < p.order.size then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0, s) := by
  rw [coin, lawWith_call]; simp only [lower, under, coinLayer, lawWith_pure, PMF.pure_map]
/-- The roots once those of a list are accepted. -/
def accepted (bound : Root Γ → Option (Option (Option (Party Γ.ρ) × (ℕ → Option Leaf)))) (id : B32) (S : Finset (Party Γ.ρ))
    (L : Party Γ.ρ → Line) (r : Root Γ) := if r.1 = id ∧ r.2.1 ∈ S ∧ r.2.2 = (L r.2.1).1 then (bound r).or (some none) else bound r
/-- The upper layer after step 2. -/
def Up.listed (u : Up Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (L : Party Γ.ρ → Line) : Up Γ :=
  { u.sit i id { p with step := 2, lines := L } with board := { u.board with bound := accepted u.board.bound id p.set L } }
theorem pooling_list {i tr id L x m} {p : Seat Γ} (u : Up Γ) (s : CoinSt Γ × BaseSt Γ) (h : p.step = 1 ∧ L i = p.own)
    (hx : s.2.2.1.names (0, id, i) = some x) (hm : s.2.2.1.made (0, id, i) = some m) :
    lawWith (lower C true true true) (pooling C i tr id p u (.pool2 id L)) s =
    (lawWith (lower C true true true) (completing C tr id { p with step := 2, lines := L } (u.listed i id p L))
      (s.1, s.2.1, { s.2.2.1 with seen := update s.2.2.1.seen ((0, id, i), m.1, x) (some m.2) }, s.2.2.2)).map
      fun r => ((some (.secret x), r.1), r.2) := by
  simp only [pooling, if_pos h, lawWith_seq]
  erw [list_sec]
  simp only [secHost]
  erw [ro_some _ hx]
  simp only [PMF.pure_map, PMF.pure_bind, hm, Option.elim_some, lawWith_map]
  rfl
theorem pooling_list_not {i tr id L} {p : Seat Γ} (u : Up Γ) (s : CoinSt Γ × BaseSt Γ) (h : ¬ (p.step = 1 ∧ L i = p.own)) :
    lawWith (lower C true true true) (pooling C i tr id p u (.pool2 id L)) s =
    (lawWith (lower C true true true) (completing C tr id p u) s).map fun r => ((none, r.1), r.2) := by
  simp only [pooling, if_neg h, lawWith_map]
theorem completing_eq (tr id) (p : Seat Γ) (u : Up Γ) (s : CoinSt Γ × BaseSt Γ) (ht : u.lists id = none → s.2.2.2.tags id = none) :
    lawWith (lower C true true true) (completing C tr id p u) s =
    if h : u.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, s.2.2.1.seen ((0, id, l), 0, sd l) = some (p.lines l).2.1 then
      let u' := { u with lists := update u.lists id (some p.lines) }
      let named := (s.1.coins id).elim 0 fun p n => if n < p.order.size then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0
      (Common.unif Dig).map fun tag => (u', s.1, s.2.1, s.2.2.1, s.2.2.2.fixed id tr p.order.sn
        (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, h.2.2.choose l)) p.size (fun n =>
          ∑ l ∈ p.set ∩ C, (u'.leaf id l n).elim 0 (·.2) - ((u'.due C id p.set named n).1, (u'.due C id p.set named n).2.1)) tag)
    else .pure (u, s) := by
  simp only [completing, lawWith_seq]
  erw [list_sec]
  simp only [secHost, PMF.pure_map, PMF.pure_bind]
  split
  next h =>
    simp only [lawWith_seq]
    erw [list_named, PMF.pure_bind, list_toss, toss_fix, if_pos (ht h.1)]
    simp only [PMF.map_comp, PMF.bind_map, lawWith_pure]
    rfl
  next => rfl

end Glaze.Game.Hybrid
