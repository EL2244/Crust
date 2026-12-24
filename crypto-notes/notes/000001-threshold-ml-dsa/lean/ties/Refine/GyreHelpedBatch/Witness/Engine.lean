import Refine.GyreHelpedBatch.Main.Engine
import Refine.GyreHelpedBatch.Main.Hash
import Refine.GyreHelped.Proof.Exists
import GyreHelped.Engine.Proof.Deal.Points
/-! # A program that meets `Implements`, and a run of the translated helper that passes

The program keeps the square of one fresh value. A refusal ends a batch for good, so in a run that passes each round gave a reply. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial
namespace Witness

/-! ## A program -/
/-- One round that keeps the square of a fresh value. -/
def square : shows.Program (Bool × U32) where
  fresh _ := ok 1#usize
  shows _ := ok (Array.make 2#usize [1#usize, 0#usize])
  ask p f := if p.1 then ok (alloc.vec.Vec.new _, p, f) else do
    let (a, f') ← f.take
    let s ← shows.Show.product a a .Keep
    let v ← (alloc.vec.Vec.new _).push s
    ok (v, p, f')
  take _ outs := do
    let o ← outs.index_usize 0#usize
    let r ← o.point
    ok (true, r)
def squared {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) (τ : ℕ → Fq) : Circ κ Fq Fq :=
  .ask [⟨[(τ 0, τ 0)], -τ 1⟩] fun o => .ret (kept pub (τ 1) (o.getD 0 0))
theorem implements [Wide] {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) :
    Implements pub square ⟨1, 1, 0⟩ (fun p a => p.2.val = a.val) (false, 0#u32) (squared pub) where
  fresh := (WP.spec_ok _).2 rfl
  shows := (WP.spec_ok _).2 (by rw [made]; rfl)
  small := by decide
  runs := fun _ τ f hf h0 => by
    simp only [squared, Runs, square, Bool.false_eq_true, if_false]
    step with fresh_take f hf (by omega) as ⟨a, f', ha, _, hn⟩
    rw [h0] at ha hn
    step with show_product .Keep ha ha as ⟨s, hs, hk⟩
    step as ⟨v, hv⟩
    replace hv : v.val = [s] := hv
    have kp : keptIn [s] = 1 := by simp [keptIn, hk]
    have ms : masks τ 1 [s] = [τ 1] := by simp [masks, hk]
    refine ⟨by simp, ⟨hn.le, (WP.spec_ok _).2 rfl⟩, ?_, by rw [hv, kp]; rfl, by simp [Sizes.covers], fun o outs ho ha => ?_⟩
    · rw [Asks, hv, ms]
      exact .cons ⟨by simpa using hs, by simp [GyreHelped.Small]⟩ .nil
    · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 ho
      rw [Answers, hv, ms] at ha
      obtain ⟨out, eo⟩ := List.length_eq_one_iff.1 (show outs.val.length = 1 by simpa using ha.length_eq.symm)
      rw [eo] at ha
      obtain ⟨p, rfl, hp⟩ : ∃ p, out = .Kept p ∧ p.val = (kept pub (τ 1) l).val := by simpa [hk] using ha
      step as ⟨o', ho'⟩
      obtain rfl : o' = .Kept p := by simpa [eo] using ho'
      simp only [shows.Out.point, bind_tc_ok, WP.spec_ok, if_true]
      exact ⟨rfl, ⟨hn.le, (WP.spec_ok _).2 rfl⟩, hp⟩

/-! ## Messages that a helper takes -/
section
variable [Wide] {M : ℕ}
theorem read_routed {n : Fin M → ℕ} {v t} (h : ∀ a, (v a).length = n a ∧ (t a).length = 32) (hn : ∀ a, n a < 2 ^ 32) :
    readDelivery n (routed v t) = some (v, t) := by
  rw [readDelivery, show routed v t = (fun x : {x : (Fin M → List Fq) × (Fin M → Bytes) // ∀ a, (x.1 a).length = n a ∧ (x.2 a).length = 32} =>
    routed x.1.1 x.1.2) ⟨(v, t), h⟩ from rfl, read_enc]
  · rfl
  rintro ⟨⟨v', t'⟩, h'⟩ e
  simp only [routed_eq] at e
  have ok {v : Fin M → List Fq} {t : Fin M → Bytes} (h : ∀ a, (v a).length = n a ∧ (t a).length = 32) :
      ∀ x ∈ ofFn fun a => (v a, t a), Small x.1 ∧ x.2.length = 32 := fun x hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨by unfold GyreHelped.Small; rw [(h a).1]; exact hn a, (h a).2⟩
  have := (flat_inj part _ part_inj _ _ [] [] (ok h') (ok h) (by simp) (by simpa using e)).1
  rw [List.take_of_length_le (by simp)] at this
  have := List.ofFn_injective this
  exact Subtype.ext (Prod.ext (funext fun a => congrArg Prod.fst (congrFun this a)) (funext fun a => congrArg Prod.snd (congrFun this a)))
theorem read_lists {n : ℕ} {L : Fin M → List Fq} (h : ∀ a, (L a).length = n) (hn : n < 2 ^ 32) :
    readLists M n (le 4 M ++ (ofFn fun a => wire (L a)).flatten) = some L := by
  rw [readLists, show le 4 M ++ (ofFn fun a => wire (L a)).flatten = (fun x : {x : Fin M → List Fq // ∀ a, (x a).length = n} =>
    le 4 M ++ (ofFn fun a => wire (x.1 a)).flatten) ⟨L, h⟩ from rfl, read_enc]
  · rfl
  rintro ⟨L', h'⟩ e
  simp only [lists_eq, List.append_cancel_left_eq] at e
  have ok {L : Fin M → List Fq} (h : ∀ a, (L a).length = n) : ∀ x ∈ ofFn L, Small x := fun x hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    rwa [GyreHelped.Small, h a]
  have := (flat_inj wire _ wire_inj' _ _ [] [] (ok h') (ok h) (by simp) (by simpa using e)).1
  rw [List.take_of_length_le (by simp)] at this
  exact Subtype.ext (List.ofFn_injective this)
theorem read_lanes {κ : ℕ} (o : List (Fin κ → Fq)) (h : κ * o.length < 2 ^ 32) : readLanes κ o.length (wire (o.flatMap ofFn)) = some o := by
  rw [readLanes, show wire (o.flatMap ofFn) = (fun x : {x : List (Fin κ → Fq) // x.length = o.length} => wire (x.1.flatMap ofFn)) ⟨o, rfl⟩
    from rfl, read_enc]
  · rfl
  rintro ⟨o', h'⟩ e
  exact Subtype.ext (lanes_inj _ _ h' (wire_append_inj (a := []) (b := []) (by rwa [GyreHelped.Small, lanes_length, h'])
    (by rwa [GyreHelped.Small, lanes_length]) (by simpa using e)).1)
theorem flatten_le {n : ℕ} (f : Fin M → Bytes) (h : ∀ a, (f a).length ≤ n) : (ofFn f).flatten.length ≤ M * n := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ n fun a _ => h a).trans (by simp)
theorem routed_small {v : Fin M → List Fq} {t : Fin M → Bytes} (hM : M ≤ 128) (h : ∀ a, (v a).length ≤ 2 ^ 14 ∧ (t a).length = 32) :
    Small (routed v t) := by
  have := flatten_le (n := 2 ^ 16) (fun a => wire (v a) ++ t a) fun a => by
    have := h a; rw [List.length_append, wire_length]; omega
  have : M * 2 ^ 16 ≤ 128 * 2 ^ 16 := Nat.mul_le_mul_right _ hM
  unfold GyreHelped.Small routed; omega
end

/-! ## Runs of the specification -/
variable {g : Geometry} {α : Type} {O : Oracles} {w : Part g α} {y : Helper g}
/-- The node after a coin of ones. -/
def drawn : Plan g.κ Fq α → Plan g.κ Fq α
  | .coin _ k => k 1
  | c => c
/-- Plans that pass on zero lanes and coins of ones. -/
inductive Ends : Plan g.κ Fq α → Prop
  | pass (a) : Ends (.pass a)
  | echo (k) : (∀ k', k ≠ .take k') → Ends (drawn k) → Ends (.echo k)
  | shown (v k) : v.length ≤ 512 → Ends (drawn (k (List.replicate v.length 0))) → Ends (.show v k)
  | list (v : List Fq) (k) : v.length ≤ 64 → (∀ ps, ps.length = v.length → (∀ Q ∈ ps, toLanes g.κ Q = 0) → Ends (drawn (k ps))) →
      Ends (.list (v.map (·, g.D₀)) k)
/-- Some short messages lead to the end. -/
def Reach (O : Oracles) (w : Part g α) (y : Helper g) : Prop :=
  ∃ bs : List Bytes, (∀ b ∈ bs, Small b) ∧ (bs.foldl (fun y b => (y.round O w b).2) y).stage = .passed
theorem Reach.of {b : Bytes} {y' r} (hb : Small b) (h : y.round O w b = (r, y')) (h' : Reach O w y') : Reach O w y := by
  obtain ⟨bs, h1, h2⟩ := h'
  exact ⟨b :: bs, by simpa using ⟨hb, h1⟩, by rw [List.foldl_cons, h]; exact h2⟩
theorem Reach.heard {b : Bytes} {y1} (st : y.stage = .running) (hb : Small b) (h : y.hear O w b = .ok y1)
    (h' : ∃ r y', (y1.toss O w).speak O w = .ok (r, y') ∧ Reach O w y') : Reach O w y := by
  obtain ⟨r, y', e, h'⟩ := h'
  exact .of (r := .ok r) hb (by rw [Helper.round, st]; simp only [h, Except.bind, e]) h'
theorem toss_node (hO : ∀ l p n, O.values l p n = 1) : (y.toss O w).node O w = drawn (y.node O w) ∧ (y.toss O w).stage = y.stage := by
  unfold Helper.toss
  split
  · rename_i t k e
    rw [(same_after y rfl).node rfl, e, show y.coin O t = 1 by cases t <;> exact funext fun _ => hO _ _ _]
    exact ⟨by simp [Plan.run, Plan.after, drawn], rfl⟩
  · rename_i no
    refine ⟨?_, rfl⟩
    cases e : y.node O w <;> first | rfl | exact absurd e (no _ _)
theorem mac_length (i j s) : (y.mac O w i j s).length = 32 := List.length_ofFn
theorem Ends.reach [Wide] [Streams] (hv : Valid g) (hh : 1 ≤ g.h) (hO : ∀ l p n, O.values l p n = 1) {c : Plan g.κ Fq α} (h : Ends c) :
    ∀ y : Helper g, y.stage = .running → y.node O w = c → ∃ r y', y.speak O w = .ok (r, y') ∧ Reach O w y' := by
  obtain ⟨k1, k2, m1, m2, -⟩ := hv.bounds
  induction h with
  | pass a => exact fun y _ e => ⟨_, _, by rw [Helper.speak, e], [], by simp, rfl⟩
  | echo k hk _ ih =>
    refine fun y st e => ⟨_, y, speak_echo e, .heard (y1 := y.after [.echoed]) st (routed_small (v := fun _ => [])
      (t := fun i => y.mac O w i w.me (y.echoStage (.echo k))) m2 fun _ => ⟨by simp, mac_length ..⟩) ?_
      (ih _ ((toss_node hO).2.trans st) (by rw [(toss_node hO).1, (same_after y rfl).node rfl, e]; rfl))⟩
    unfold Helper.hear
    rw [e]
    have := read_routed (n := (0 : Fin g.M → ℕ)) (v := fun _ => []) (t := fun i => y.mac O w i w.me (y.echoStage (.echo k)))
      (fun _ => ⟨rfl, mac_length ..⟩) (by simp)
    cases k <;> first | exact absurd rfl (hk _) | simp only [this, implies_true, if_true]
  | shown v k hl _ ih =>
    have bd : g.κ * v.length ≤ 128 * 512 := Nat.mul_le_mul k2 hl
    have := read_lanes (List.replicate v.length (0 : Fin g.κ → Fq)) (by simp; omega)
    rw [List.length_replicate] at this
    refine fun y st e => ⟨_, y, by rw [Helper.speak, e], .heard st (b := wire ((List.replicate v.length (0 : Fin g.κ → Fq)).flatMap ofFn))
      (y1 := { (y.absorb O _).after [.shown (List.replicate v.length 0)] with pairs := y.pairs + (v.map (·.pairs.length)).sum })
      (by unfold GyreHelped.Small; rw [wire_length, lanes_length, List.length_replicate]; omega) (by unfold Helper.hear; simp only [e, this]; rfl)
      (ih _ ((toss_node hO).2.trans st) ?_)⟩
    refine (toss_node hO).1.trans (congrArg drawn (((same_heard O y _ (l := [.shown _]) rfl).node rfl).trans ?_))
    rw [e]
    simp [Plan.run, Plan.after]
  | list v k hl _ ih =>
    intro y st e
    let Z : Fq[X] := ∏ s : Fin g.κ, (X - C (lanePt s))
    have dZ : Z.natDegree ≤ g.κ := (natDegree_prod_le _ _).trans (by simp)
    have nZ : Z.eval (helperPt w.me) ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun s _ => by simpa [sub_eq_zero] using Deal.helper_ne_lane (by omega) (by omega) w.me s
    let L (a : Fin g.M) : List Fq := v.map fun x => (C (x * (Z.eval (helperPt w.me))⁻¹) * Z).eval (helperPt a)
    have col (i : ℕ) (a : Fin g.M) : (C (v.getD i 0 * (Z.eval (helperPt w.me))⁻¹) * Z).eval (helperPt a) = (L a).getD i 0 := by
      by_cases hi : i < v.length
      · simp [L, List.getD_eq_getElem?_getD, hi]
      · simp [L, List.getD_eq_getElem?_getD, not_lt.1 hi]
    have deg (x : Fq) : (C x * Z).natDegree ≤ g.D₀ := (natDegree_C_mul_le _ _).trans (by unfold Geometry.D₀; omega)
    have d2 := hv.facts.2.2.1
    have sz := flatten_le (n := 2 ^ 9) (fun a => wire (L a)) fun a => by rw [wire_length]; simp only [L, List.length_map]; omega
    have : g.M * 2 ^ 9 ≤ 128 * 2 ^ 9 := Nat.mul_le_mul_right _ m2
    refine ⟨_, y, speak_list e, .heard st (b := le 4 g.M ++ (ofFn fun a => wire (L a)).flatten)
      (y1 := (y.absorb O (le 4 g.M ++ (ofFn fun a => wire (L a)).flatten)).after [.listed (polysOf g.M v.length L)]) (by unfold GyreHelped.Small; rw [List.length_append, le_length]; omega) ?_
      (ih (polysOf g.M v.length L) (polysOf_length ..) (fun Q hQ => ?_) _ ((toss_node hO).2.trans st) ?_)⟩
    · rw [hear_list e, read_lists (by simp [L]) (by omega)]
      simp only []
      rw [if_neg (not_not.2 ?_), if_pos fun i _ => ⟨_, deg _, fun a _ => col i a⟩]
      simp only [L, eval_mul, eval_C, mul_assoc, inv_mul_cancel₀ nZ, mul_one, List.map_id']
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
      rw [lanes_through, throughLanes_of_fit (by unfold q; omega) _ (lt_of_le_of_lt degree_le_natDegree
        (by exact_mod_cast (deg _).trans_lt (by simp; omega))) fun a _ => col i a]
      funext s
      simp only [toLanes, GyreHelped.Engine.evalAt, LinearMap.pi_apply, leval_apply, eval_mul, Z, eval_prod, Pi.zero_apply]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) (by simp))
    · rw [(toss_node hO).1, (same_heard O y _ rfl).node rfl, e]
      simp [Plan.run, Plan.after, polysOf_length]
theorem opening_ends (hv : Valid g) (pub τ' n τ l) (a : α) (h : ¬ 16 < pairsOf l) : Ends (.echo (opening (g := g) pub τ' n τ l (.pass a))) := by
  have cs := coinShares_le hv.bounds.1
  refine .echo _ (by simp [opening, coinPlan]) ?_
  rw [opening, coinPlan_eq]
  refine .list _ _ (by simp; omega) fun _ _ _ => ?_
  obtain ⟨V, e, hV⟩ := Claim.plan_eq pub τ' ⟨7, 0, coinShares g.κ, 0, pairsOf l, ((lefts l 1).getD · 0), ((rights l).getD · 0), total l 1⟩
    fun i F G H => lastOpen g n τ τ' i F G H (.pass a)
  rw [drawn, e]
  have := shownOf_le (pairsOf l)
  refine .shown _ _ (by have := congrArg List.length hV; simp at this; omega) (.echo _ (by simp [Claim.opens, coinPlan]) ?_)
  rw [Claim.opens, coinPlan_eq]
  refine .list _ _ (by simp; omega) fun _ _ _ => ?_
  rw [drawn, Claim.tossed, if_neg, if_neg h]
  · refine .echo _ (by simp) (.list _ _ (by simp) fun ps hl hz => ?_)
    have z (i s) : laneExt (κ := g.κ) ps i s = 0 := funext fun c => by
      rw [laneExt, List.getD_eq_getElem?_getD]
      cases e : ps[i + c]? with
      | none => simp
      | some Q => exact congrFun (hz Q (List.mem_of_getElem? e)) s
    rw [if_pos fun s => by rw [z, z, z]; funext c; simp [Ext.mul, Ext.act]]
    exact .echo _ (by simp) (.pass a)
  · rintro ⟨j, -, e⟩
    simpa [Ext.of] using congrFun e 1

/-- **The specification passes** on some short messages. -/
theorem reach [Wide] [Streams] (hv : Valid g) (hh : 1 ≤ g.h) (hO : ∀ l p n, O.values l p n = 1) (w : Part g Fq) (hz : w.z = ⟨1, 1, 0⟩)
    (hc : w.c = squared w.pub) (ht : Small w.task) : Reach O w (.new g) := by
  obtain ⟨k1, k2, m1, m2, -⟩ := hv.bounds
  have ln : (w.nonce O).length = 64 := List.length_ofFn
  have plan (τ τ') : w.planOf τ τ' = .deal 2 1 (.take ((squared w.pub τ).plan (w.ending τ τ') [])) := by
    rw [Part.planOf, batch, ← hc, if_neg (by rw [hz]; decide)]; unfold Part.ending; rw [hz]; rfl
  have lg (τ : ℕ → Fq) : Logged w.pub [(⟨[(τ 0, τ 0)], -τ 1⟩, w.pub 0)] ([] ++ List.zip [⟨[(τ 0, τ 0)], -τ 1⟩] [0]) := .cons ⟨rfl, rfl⟩ .nil
  have ends (τ τ' a) : w.ending τ τ' a ([] ++ List.zip [⟨[(τ 0, τ 0)], -τ 1⟩] [0]) = _ :=
    (check_eq τ' (lg τ) _ τ (.pass a) (by rw [hz]; simp [Sizes.randoms])).trans (if_neg (by simp [pairsOf]))
  refine .of (r := .ok (1 :: w.nonce O)) (y' := { Helper.new g with stage := .nonces }) ht (by simp only [Helper.round, Helper.new, if_true]) ?_
  have lb : (List.replicate g.M (w.nonce O)).flatten.length = 64 * g.M := by simp [ln, mul_comm]
  have own : ((List.replicate g.M (w.nonce O)).flatten.drop (64 * w.me)).take 64 = w.nonce O := by
    obtain ⟨n, hn⟩ : ∃ n, g.M = w.me + (n + 1) := ⟨g.M - w.me - 1, by have := w.me.2; omega⟩
    rw [show List.replicate g.M (w.nonce O) = List.replicate w.me (w.nonce O) ++ w.nonce O :: List.replicate n (w.nonce O) by
      rw [← List.replicate_succ, ← List.replicate_add, ← hn], List.flatten_append, List.drop_left' (by simp [ln, mul_comm]),
      List.flatten_cons, List.take_left' ln]
  generalize hr : ofFn (O.digest (label "batch") [w.kid, w.task, (List.replicate g.M (w.nonce O)).flatten]) = rid
  refine .of (y' := ⟨.running, rid, rid, [.dealt], [⟨2, 1⟩], [], 0⟩) (b := (List.replicate g.M (w.nonce O)).flatten)
    (by unfold GyreHelped.Small; rw [lb]; omega) (by
      simp only [Helper.round, lb, own, hr, ne_eq, not_true, if_false, Helper.speak, node_eq, plan]; rfl) ?_
  have due (c : Deal.Count) (h : c.random + c.cover ≤ 2 ^ 14) (i : Fin g.M) : sentCount c i w.me ≤ 2 ^ 14 := (sent_le hv c 0 i w.me).trans h
  have rd (c : Deal.Count) (h : c.random + c.cover ≤ 2 ^ 14) (t : Fin g.M → Bytes) (ht : ∀ i, (t i).length = 32) :=
    read_routed (n := fun i => sentCount c i w.me) (v := fun i => List.replicate (sentCount c i w.me) 0) (t := t)
      (fun i => ⟨by simp, ht i⟩) fun i => (due c h i).trans_lt (by norm_num)
  generalize hg : (fun i => List.replicate (sentCount ⟨2, 1⟩ i w.me) (0 : Fq)) = got
  refine .heard (y1 := ⟨.running, rid, rid, [.dealt, .taken], [⟨2, 1⟩], [got], 0⟩) rfl (b := routed got fun _ => List.replicate 32 0)
    (hg ▸ routed_small m2 fun i => ⟨by simpa using due ⟨2, 1⟩ (by decide) i, by simp⟩) (by
      subst hg
      unfold Helper.hear
      simp only [node_eq, plan, Plan.run, List.foldl, Plan.after, List.getLastD_cons, List.getLastD_nil, rd ⟨2, 1⟩ (by decide) (fun _ => List.replicate 32 0) (fun _ => List.length_replicate)]
      rfl) ?_
  rw [toss_eq (by simp [node_eq, plan, Plan.run, Plan.after, squared, Circ.plan])]
  refine ⟨_, _, by simp only [Helper.speak, node_eq, plan, Plan.run, List.foldl, Plan.after, squared, Circ.plan]; rfl, ?_⟩
  have rl := read_lanes [(0 : Fin g.κ → Fq)] (by simp; omega)
  generalize hd : ofFn (O.digest (label "common") [rid, wire ([(0 : Fin g.κ → Fq)].flatMap ofFn)]) = dg
  refine .heard (y1 := ⟨.running, rid, dg, [.dealt, .taken, .shown [0]], [⟨2, 1⟩], [got], 1⟩) rfl (b := wire ([(0 : Fin g.κ → Fq)].flatMap ofFn))
    (by unfold GyreHelped.Small; rw [wire_length, lanes_length]; simp; omega) (by
      unfold Helper.hear
      simp only [node_eq, plan, Plan.run, List.foldl, Plan.after, squared, Circ.plan, List.length_singleton] at rl ⊢
      rw [rl, ← hd]; rfl) ?_
  have run3 (τ τ') := (congrArg (Plan.run · [.dealt, .taken, .shown [0]]) (plan τ τ')).trans (ends τ τ' (kept w.pub (τ 1) 0))
  rw [toss_eq (by simp [node_eq, run3])]
  generalize hc1 : (⟨(checkCounts g.κ 1).1, (checkCounts g.κ 1).2⟩ : Deal.Count) = c1
  have b1 : c1.random + c1.cover ≤ 2 ^ 14 := by have := checkCounts_le k1 1; subst hc1; simp only; omega
  refine ⟨_, ⟨.running, rid, dg, [.dealt, .taken, .shown [0], .dealt], [⟨2, 1⟩, c1], [got], 1⟩,
    by subst hc1; simp only [Helper.speak, node_eq, run3]; rfl, ?_⟩
  have run4 (τ τ') := (run_append (w.planOf τ τ') [.dealt, .taken, .shown [0]] [.dealt]).trans (congrArg (Plan.run · [.dealt]) (run3 τ τ'))
  generalize hy : (⟨.running, rid, dg, [.dealt, .taken, .shown [0], .dealt], [⟨2, 1⟩, c1], [got], 1⟩ : Helper g) = y5
  have n5 : ∃ k, y5.node O w = .echo (.take k) := ⟨_, by subst hy; exact run4 _ _⟩
  obtain ⟨k5, n5⟩ := n5
  refine .heard (y1 := { y5.after [.echoed, .taken] with got := y5.got ++ [fun i => List.replicate (sentCount c1 i w.me) 0] })
    (by subst hy; rfl) (b := routed (fun i => List.replicate (sentCount c1 i w.me) 0) fun i => y5.mac O w i w.me 0)
    (routed_small m2 fun i => ⟨by simpa using due c1 b1 i, mac_length ..⟩) (by
      unfold Helper.hear
      rw [n5, show y5.counts = [⟨2, 1⟩, c1] by subst hy; rfl]
      simp only [List.getLastD_cons, List.getLastD_nil, rd c1 b1 _ (fun _ => mac_length ..), Helper.echoStage, implies_true, if_true]) ?_
  subst hy
  have run6 (τ τ') := (run_append _ [.dealt, .taken, .shown [0], .dealt] [.echoed, .taken]).trans
    (congrArg (Plan.run · [.echoed, .taken]) (run4 τ τ'))
  exact Ends.reach hv hh hO (opening_ends hv w.pub _ w.z.randoms _ [_] _ (by simp [pairsOf])) _ (toss_node hO).2
    ((toss_node hO).1.trans (congrArg drawn (run6 _ _)))

/-- The helper after a list of messages. -/
def rounds [Streams] {P : Type} (I : shows.Program P) (geo : pack.Geometry) : engine.Helper P → List (Slice U8) → Result (engine.Helper P)
  | x, [] => ok x
  | x, b :: l => do let r ← x.round I geo b; rounds I geo r.2 l
/-- **The translated helper passes.** With three helpers and one lane, some oracles and messages take it through a whole batch. -/
theorem passes : Wide → ∃ (X : Streams) (O : Oracles) (geo : pack.Geometry) (keys : alloc.vec.Vec _) (kid : Array U8 64#usize)
    (task seed : Array U8 32#usize) (bs : List (Slice U8)), Draws X O ∧ IsGeometry geo ⟨3, 1, 1⟩ ∧
    (do let x ← engine.Helper.new square geo 0#usize keys kid task seed (false, 0#u32); rounds square geo x bs) ⦃ x => x.step = .Passed ⦄ := by
  intro _
  have hv : Valid ⟨3, 1, 1⟩ := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
  let O : Oracles := ⟨0, 0, 1⟩
  obtain ⟨X, hX, -⟩ := (streamed ‹_›).2 O 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists ((packs ‹_›).1 3#usize 1#usize 1#usize)
  obtain _ | geo := r
  · exact absurd hv hr
  let z : Array U8 32#usize := Array.repeat 32#usize 0#u8
  let kid : Array U8 64#usize := Array.repeat 64#usize 0#u8
  obtain ⟨keys, hk⟩ : ∃ v : alloc.vec.Vec (Array U8 32#usize), v.val = [z, z, z] := ⟨⟨(Array.make 3#usize [z, z, z]).to_slice⟩, by simp [made]⟩
  let w : Part ⟨3, 1, 1⟩ Fq := ⟨0, fun _ => bytes z.val, bytes kid.val, bytes z.val, bytes z.val, ⟨1, 1, 0⟩, squared (At 1 (helperPt (0 : Fin 3)))⟩
  obtain ⟨R, h0, hR⟩ := follows ‹_› X O hX geo _ hr square _ w _ (implements _) 0#usize keys kid z z rfl (by rw [Strings, hk]; rfl) rfl rfl rfl
  obtain ⟨bs, h1, h2⟩ := reach (O := O) hv le_rfl (fun _ _ _ => rfl) w rfl rfl (by simp [w, GyreHelped.Small])
  have go : ∀ (bs : List Bytes) x y, (∀ b ∈ bs, Small b) → R x y → (bs.foldl (fun y b => (y.round O w b).2) y).stage = .passed →
      ∃ ss, rounds square geo x ss ⦃ x => x.step = .Passed ⦄ := fun bs => by
    induction bs with
    | nil => exact fun x y _ h e => ⟨[], (WP.spec_ok _).2 (((WP.spec_ok _).1 (hR x y h).1.step).1.2 e)⟩
    | cons b bs ih =>
      intro x y hs h e
      obtain ⟨s, rfl⟩ := exists_slice (hs b List.mem_cons_self)
      obtain ⟨⟨r, x'⟩, e1, -, h'⟩ := WP.spec_imp_exists ((hR x y h).2 s (by simpa [GyreHelped.Small] using hs _ List.mem_cons_self))
      obtain ⟨ss, hss⟩ := ih x' _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h' e
      exact ⟨s :: ss, by rw [rounds, e1, bind_tc_ok]; exact hss⟩
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists h0
  obtain ⟨ss, hss⟩ := go bs x _ h1 hx h2
  exact ⟨X, O, geo, keys, kid, z, z, ss, hX, hr, by rw [e, bind_tc_ok]; exact hss⟩
end Witness
end Refine.GyreHelpedBatch
