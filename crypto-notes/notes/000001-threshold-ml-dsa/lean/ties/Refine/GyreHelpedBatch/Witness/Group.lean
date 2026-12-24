import Refine.GyreHelpedBatch.Witness.Engine
import Refine.GyreHelpedBatch.Main.Outputs
import Refine.GyreHelped.Witness
import GyreHelped.Engine.Witness.RunCircuit
/-! # A batch of one group that passes, and its sender

The run is not an honest one. The oracles are constants, all lanes open as zero, so all lanes are void, and the lists of the other
helpers are made up to fit. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open gyre_helped.wire (Abort)
open Polynomial
namespace Witness
variable {g : Geometry} {α : Type} {O : Oracles} {w : Part g α}

theorem routed_small' [Wide] {M : ℕ} {v : Fin M → List Fq} {t : Fin M → Bytes} (hM : M ≤ 128) (h : ∀ a, (v a).length ≤ 2 ^ 19 ∧ (t a).length = 32) :
    Small (routed v t) := by
  have := flatten_le (n := 2 ^ 21) (fun a => wire (v a) ++ t a) fun a => by
    have := h a; rw [List.length_append, wire_length]; omega
  have : M * 2 ^ 21 ≤ 128 * 2 ^ 21 := Nat.mul_le_mul_right _ hM
  unfold GyreHelped.Small routed; omega
/-- The folds pass on zero lanes and coins of ones. -/
theorem claim_ends (hv : Valid g) (pub τ' n τ) (a : α) : ∀ (fuel : ℕ) (c : Claim), c.fuel = fuel → c.len ≤ 16 ^ (fuel + 1) →
    Ends (c.plan pub τ' fun i F G H => lastOpen g n τ τ' i F G H (.pass a)) := fun fuel => by
  have cs := coinShares_le hv.bounds.1
  induction fuel using Nat.strong_induction_on with | _ fuel ih => ?_
  intro c hf hl
  obtain ⟨V, e, hV⟩ := Claim.plan_eq pub τ' c fun i F G H => lastOpen g n τ τ' i F G H (.pass a)
  rw [e]
  have := shownOf_le c.len
  refine .shown _ _ (by have := congrArg List.length hV; simp at this; omega) (.echo _ (by simp [Claim.opens, coinPlan]) ?_)
  rw [Claim.opens, coinPlan_eq]
  refine .list _ _ (by simp; omega) fun _ _ _ => ?_
  rw [drawn, Claim.tossed, if_neg]
  swap
  · rintro ⟨j, -, e⟩
    simpa [Ext.of] using congrFun e 1
  split
  · rename_i big
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by
      rcases fuel with _ | f
      · omega
      · exact ⟨f, rfl⟩
    generalize hd : c.next τ' g.κ _ 1 = d
    have f1 : d.fuel = f := by rw [← hd, Claim.next, hf]; rfl
    have := ih f (by omega) d f1 (by
      rw [← hd, Claim.next]; simp only [entries, chunksOf, loOf, big, if_true, one_ne_zero, if_false]
      rw [pow_succ] at hl; omega)
    rwa [Claim.plan, f1, ← hf] at this
  · refine .echo _ (by simp) (.list _ _ (by simp) fun ps hl hz => ?_)
    have z (i s) : laneExt (κ := g.κ) ps i s = 0 := funext fun c => by
      rw [laneExt, List.getD_eq_getElem?_getD]
      cases e : ps[i + c]? with
      | none => simp
      | some Q => exact congrFun (hz Q (List.mem_of_getElem? e)) s
    rw [if_pos fun s => by rw [z, z, z]; funext c; simp [Ext.mul, Ext.act]]
    exact .echo _ (by simp) (.pass a)
theorem opening_ends' (hv : Valid g) (pub τ' n τ l) (a : α) (h : pairsOf l ≤ 2 ^ 28) :
    Ends (.echo (opening (g := g) pub τ' n τ l (.pass a))) := by
  have cs := coinShares_le hv.bounds.1
  refine .echo _ (by simp [opening, coinPlan]) ?_
  rw [opening, coinPlan_eq]
  exact .list _ _ (by simp; omega) fun _ _ _ => claim_ends hv pub τ' n τ a 7 _ rfl (h.trans (by norm_num))

variable [Wide] [Streams] (hv : Valid g) (hh : 1 ≤ g.h) (hO : ∀ l p n, O.values l p n = 1)
include hv hh hO
/-- From the first take on, a circuit with few shows and pairs passes on zero lanes. -/
theorem reach_run {rid c₀ got} (m : ℕ) : ∀ (c : Circ g.κ Fq α) (N : ℕ) log dg V pairs, 1 ≤ takesIn V →
    (∀ dg' V' cs more n τ', 1 ≤ takesIn V' → ∀ y : Helper g, y = ⟨.running, rid, dg', V', cs, got :: more, n⟩ →
      (w.planOf (y.held O w 0).1 τ').run V = c.plan (w.ending (y.held O w 0).1 τ') log) →
    pairs = (log.map (·.1.pairs.length)).sum → c.Asks N → GyreHelped.Engine.Witness.Few m c →
    w.z.randoms + log.length + N ≤ 2 ^ 19 → pairs + N * m ≤ 2 ^ 28 →
    ∃ r y', (Helper.toss O w ⟨.running, rid, dg, V, [c₀], [got], pairs⟩).speak O w = .ok (r, y') ∧ Reach O w y' := by
  obtain ⟨k1, k2, m1, m2, -⟩ := hv.bounds
  intro c
  induction c with
  | ask v k ih =>
    intro N log dg V pairs hV at' hp hN few b1 b2
    have nd := (node_eq O w _).trans (at' dg V [c₀] [] pairs _ hV _ rfl)
    have le := hN.1
    have bd : g.κ * v.length ≤ 128 * 2 ^ 19 := Nat.mul_le_mul k2 (by omega)
    have rl := read_lanes (List.replicate v.length (0 : Fin g.κ → Fq)) (by simp; omega)
    rw [List.length_replicate] at rl
    have sm : (v.map (·.pairs.length)).sum ≤ v.length * m := GyreHelped.Engine.Witness.pairs_le v few.1
    have sp : v.length * m + (N - v.length) * m = N * m := by rw [← Nat.add_mul]; congr 1; omega
    rw [toss_eq (by rw [nd]; simp [Circ.plan])]
    refine ⟨_, _, by rw [Helper.speak, nd]; rfl, .heard rfl (b := wire ((List.replicate v.length (0 : Fin g.κ → Fq)).flatMap ofFn))
      (by unfold GyreHelped.Small; rw [wire_length, lanes_length, List.length_replicate]; omega)
      (by unfold Helper.hear; simp only [nd, Circ.plan, rl]; rfl)
      (ih (List.replicate v.length 0) (N - v.length) (log ++ v.zip (List.replicate v.length 0)) _ (V ++ [.shown (List.replicate v.length 0)])
        (pairs + (v.map (·.pairs.length)).sum) (by rw [takesIn_append]; omega) ?_ ?_
        (hN.2 _ List.length_replicate) (few.2 _) (by rw [List.length_append, List.length_zip, List.length_replicate, min_self]; omega) (by omega))⟩
    · intro dg' V' cs more n τ' h y e
      rw [run_append, at' dg' V' cs more n τ' h y e]
      simp [Plan.run, Plan.after, Circ.plan]
    · rw [hp, List.map_append, List.sum_append]
      congr 2
      exact List.ext_getElem (by simp) fun i _ _ => by simp
  | ret a =>
    intro N log dg V pairs hV at' hp _ _ b1 b2
    let l := log.map fun x => (x.1, w.pub x.2)
    have lg : Logged w.pub l log := by
      rw [Logged, List.forall₂_map_left_iff]; exact List.forall₂_same.2 fun _ _ => ⟨rfl, rfl⟩
    have pl : pairsOf l = pairs := by rw [hp]; exact lg.parts.2.1
    have ends (τ τ') : w.ending τ τ' a log = _ :=
      (check_eq τ' lg _ τ (.pass a) (by simp only [l, List.length_map]; omega)).trans (if_neg (by rw [pl]; omega))
    have run (dg' V' cs more n τ') (h) := (at' dg' V' cs more n τ' h _ rfl).trans (ends _ τ')
    have nd := (node_eq O w _).trans (run dg V [c₀] [] pairs _ hV)
    generalize hc1 : (⟨(checkCounts g.κ (pairsOf l)).1, (checkCounts g.κ (pairsOf l)).2⟩ : Deal.Count) = c1
    have due (i : Fin g.M) : sentCount c1 i w.me ≤ 2 ^ 14 :=
      (sent_le hv c1 0 i w.me).trans (by have := checkCounts_le k1 (pairsOf l); subst hc1; simp only; omega)
    rw [toss_eq (by rw [nd]; simp)]
    refine ⟨_, ⟨.running, rid, dg, V ++ [.dealt], [c₀, c1], [got], pairs⟩, by
      subst hc1; rw [Helper.speak, nd]; simp only; rw [if_neg (by omega)]; rfl, ?_⟩
    have t1 : 1 ≤ takesIn (V ++ [.dealt]) := by rw [takesIn_append]; omega
    generalize hy : (⟨.running, rid, dg, V ++ [.dealt], [c₀, c1], [got], pairs⟩ : Helper g) = y5
    obtain ⟨k5, n5⟩ : ∃ k, y5.node O w = .echo (.take k) :=
      ⟨_, by subst hy; exact (run_append ..).trans (congrArg (Plan.run · [.dealt]) (run dg _ _ [] pairs _ t1))⟩
    refine .heard (y1 := { y5.after [.echoed, .taken] with got := y5.got ++ [fun i => List.replicate (sentCount c1 i w.me) 0] })
      (by subst hy; rfl) (b := routed (fun i => List.replicate (sentCount c1 i w.me) 0) fun i => y5.mac O w i w.me 0)
      (routed_small m2 fun i => ⟨by simpa using due i, mac_length ..⟩) (by
        have rd := read_routed (n := fun i => sentCount c1 i w.me) (v := fun i => List.replicate (sentCount c1 i w.me) 0)
          (t := fun i => y5.mac O w i w.me 0) (fun i => ⟨by simp, mac_length ..⟩) fun i => (due i).trans_lt (by norm_num)
        unfold Helper.hear
        rw [n5, show y5.counts = [c₀, c1] by subst hy; rfl]
        simp only [List.getLastD_cons, List.getLastD_nil, rd, Helper.echoStage, implies_true, if_true]) ?_
    subst hy
    have last (more) : ∃ τ τ', Helper.node O w ⟨.running, rid, dg, V ++ [.dealt] ++ [.echoed, .taken], [c₀, c1], got :: more, pairs⟩ =
        .echo (opening w.pub τ' w.z.randoms τ l (.pass a)) := by
      have r := run dg (V ++ [.dealt] ++ [.echoed, .taken]) [c₀, c1] more pairs
      rw [node_eq]
      generalize (Helper.held O w _ 0).1 = τ at r ⊢
      generalize (Helper.held O w _ 1).1 = τ'
      refine ⟨τ, τ', ?_⟩
      show Plan.run _ (V ++ [.dealt] ++ [.echoed, .taken]) = _
      rw [List.append_assoc, run_append, r τ' (by rw [takesIn_append]; omega)]
      rfl
    obtain ⟨τ, τ', e⟩ := last [fun i => List.replicate (sentCount c1 i w.me) 0]
    exact Ends.reach hv hh hO (opening_ends' hv w.pub τ' w.z.randoms τ l a (by omega)) _ (toss_node hO).2
      ((toss_node hO).1.trans (congrArg drawn e))
/-- The specification passes on each circuit with few shows and pairs. -/
theorem reach_any (m : ℕ) (hN : ∀ τ, (w.c τ).Asks w.z.covers) (few : ∀ τ, GyreHelped.Engine.Witness.Few m (w.c τ))
    (b1 : w.z.randoms + w.z.covers ≤ 2 ^ 19) (b2 : w.z.covers * m ≤ 2 ^ 28) (ht : Small w.task) : Reach O w (.new g) := by
  obtain ⟨k1, k2, m1, m2, -⟩ := hv.bounds
  have ln : (w.nonce O).length = 64 := List.length_ofFn
  have plan (τ τ') : w.planOf τ τ' = .deal w.z.randoms w.z.covers (.take ((w.c τ).plan (w.ending τ τ') [])) := by
    rw [Part.planOf, batch, if_neg (by omega)]; rfl
  refine .of (r := .ok (1 :: w.nonce O)) (y' := { Helper.new g with stage := .nonces }) ht (by simp only [Helper.round, Helper.new, if_true]) ?_
  have lb : (List.replicate g.M (w.nonce O)).flatten.length = 64 * g.M := by simp [ln, mul_comm]
  have own : ((List.replicate g.M (w.nonce O)).flatten.drop (64 * w.me)).take 64 = w.nonce O := by
    obtain ⟨n, hn⟩ : ∃ n, g.M = w.me + (n + 1) := ⟨g.M - w.me - 1, by have := w.me.2; omega⟩
    rw [show List.replicate g.M (w.nonce O) = List.replicate w.me (w.nonce O) ++ w.nonce O :: List.replicate n (w.nonce O) by
      rw [← List.replicate_succ, ← List.replicate_add, ← hn], List.flatten_append, List.drop_left' (by simp [ln, mul_comm]),
      List.flatten_cons, List.take_left' ln]
  generalize hr : ofFn (O.digest (label "batch") [w.kid, w.task, (List.replicate g.M (w.nonce O)).flatten]) = rid
  refine .of (y' := ⟨.running, rid, rid, [.dealt], [w.first], [], 0⟩) (b := (List.replicate g.M (w.nonce O)).flatten)
    (by unfold GyreHelped.Small; rw [lb]; omega) (by
      simp only [Helper.round, lb, own, hr, ne_eq, not_true, if_false, Helper.speak, node_eq, plan]; rfl) ?_
  have due (i : Fin g.M) : sentCount w.first i w.me ≤ 2 ^ 19 := (sent_le hv w.first 0 i w.me).trans b1
  have rd := read_routed (n := fun i => sentCount w.first i w.me) (v := fun i => List.replicate (sentCount w.first i w.me) 0)
    (t := fun _ => List.replicate 32 0) (fun i => ⟨by simp, by simp⟩) fun i => (due i).trans_lt (by norm_num)
  generalize hg : (fun i => List.replicate (sentCount w.first i w.me) (0 : Fq)) = got at rd
  refine .heard (y1 := ⟨.running, rid, rid, [.dealt, .taken], [w.first], [got], 0⟩) rfl (b := routed got fun _ => List.replicate 32 0)
    (hg ▸ routed_small' m2 fun i => ⟨by simpa using due i, by simp⟩) (by
      unfold Helper.hear
      simp only [node_eq, plan, Plan.run, List.foldl, Plan.after, List.getLastD_cons, List.getLastD_nil, rd]
      rfl) ?_
  let τ := Deal.tape g (streams O w.me w.key rid 1) got w.me
  refine reach_run hv hh hO m (w.c τ) _ [] _ _ _ (by simp [takesIn]) ?_ rfl (hN τ) (few τ) (by simpa using b1) (by simpa using b2)
  rintro dg' V' cs more n τ' h y rfl
  rw [show (Helper.held O w ⟨.running, rid, dg', V', cs, got :: more, n⟩ 0).1 = τ by rw [Helper.held, if_pos (by exact h)]; rfl, plan]
  rfl
omit hv hh hO

omit [Wide] [Streams] in
attribute [local irreducible] Circuit.prepareBy Circuit.place in
theorem groups_few {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) (B A τ) : GyreHelped.Engine.Witness.Few (23 * κ + 23) (Circuit.groups pub B A τ) := by
  unfold Circuit.groups Circuit.prepare
  exact GyreHelped.Engine.Witness.Few.all fun _ => GyreHelped.Engine.Witness.prepareBy_few _ _ _ A
omit [Wide] [Streams] in
attribute [local irreducible] Circuit.groups Circuit.shows Circuit.size in
/-- **A group of the crate's circuit passes and reaches a sender.** With three helpers and one lane, some oracles and messages take
the translated helper on one group through its batch, and its caller then gets a sender. -/
theorem group_passes : Wide → ∃ (X : Streams) (O : Oracles) (P : Setting) (p : key.Public) (geo : pack.Geometry) (k : key.HelperKey)
    (y : HelperKey P) (task seed : Array U8 32#usize) (bs : List (Slice U8)), Draws X O ∧ IsPublic p P ∧ IsGeometry geo ⟨P.m, P.h, P.k⟩ ∧
    IsHelperKey k y ∧ (do let x ← makeHelper geo p k 1 task seed; let x ← rounds groupsOf geo x bs; makeSender p k x) ⦃ s _ => s ≠ none ⦄ := by
  intro W
  have hv : Valid ⟨3, 1, 1⟩ := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
  let O : Oracles := ⟨0, 0, 1⟩
  obtain ⟨X, hX, -⟩ := (streamed W).2 O 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists ((packs W).1 3#usize 1#usize 1#usize)
  obtain _ | geo := r
  · exact absurd hv hr
  obtain ⟨rho, A, hA⟩ := GyreHelped.Witness.expands
  let P : Setting := ⟨(rho, Fips204.toMat A), 0, List.replicate 64 0, 2, 2, 3, 1, 1, 1, rfl, by decide, by decide⟩
  obtain ⟨p, hp⟩ := GyreHelped.Witness.exists_public P rfl ⟨A, hA, rfl⟩
  let y : HelperKey P := ⟨(0 : Fin 3), 0, fun _ => List.replicate 32 0, fun _ => List.replicate 32 0⟩
  obtain ⟨k, hk⟩ := exists_helperKey y (fun _ => rfl) fun _ => rfl
  let z : Array U8 32#usize := Array.repeat 32#usize 0#u8
  obtain ⟨R, h0, hR⟩ := hands W X O hX P p hp geo hr k y hk 1 z z (by norm_num)
  generalize hw : (⟨y.me, y.peer, P.kid, bytes z.val, bytes z.val, sizes P.k 1, Circuit.groups (At P.k (helperPt y.me)) 1 P.a.2⟩ :
    Part ⟨P.m, P.h, P.k⟩ (Fin 1 → Circuit.Out P.k Fq)) = w at hR
  have sz : w.z = ⟨98416, 20532, 99952⟩ := by rw [← hw]; exact (Attempt.sizes_eq 1 1).trans (by norm_num)
  have wc : w.c = Circuit.groups (At 1 (helperPt (0 : Fin 3))) 1 P.a.2 := by rw [← hw]
  obtain ⟨bs, h1, h2⟩ := reach_any (w := w) (O := O) hv le_rfl (fun _ _ _ => rfl) (23 * 1 + 23)
    (fun τ => by rw [wc, ← hw, (asInGame.2.1 _ 1).2.1]; exact Circuit.counts 1 1 _ _ τ)
    (fun τ => by
      rw [wc]; exact groups_few ..)
    (by rw [sz]; decide) (by rw [sz]; decide) (by rw [← hw]; simp [GyreHelped.Small])
  have go : ∀ (bs : List Bytes) x u, (∀ b ∈ bs, Small b) → R x u → (bs.foldl (fun y b => (y.round O w b).2) u).stage = .passed →
      ∃ ss, (do let x ← rounds groupsOf geo x ss; makeSender p k x) ⦃ s _ => s ≠ none ⦄ := fun bs => by
    induction bs with
    | nil =>
      refine fun x u _ h e => ⟨[], ?_⟩
      rw [rounds, bind_tc_ok]
      exact WP.spec_mono (hR x u h).2 fun ⟨s, _⟩ c n => by subst n; exact c e
    | cons b bs ih =>
      intro x u hs h e
      obtain ⟨s, rfl⟩ := exists_slice (hs b List.mem_cons_self)
      obtain ⟨⟨r, x'⟩, e1, -, h'⟩ := WP.spec_imp_exists ((hR x u h).1 s (by simpa [GyreHelped.Small] using hs _ List.mem_cons_self))
      obtain ⟨ss, hss⟩ := ih x' _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h' e
      exact ⟨s :: ss, by rw [rounds, e1, bind_tc_ok]; exact hss⟩
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists h0
  obtain ⟨ss, hss⟩ := go bs x _ h1 hx h2
  exact ⟨X, O, P, p, geo, k, y, z, z, ss, hX, hp, hr, hk, by rw [e, bind_tc_ok]; exact hss⟩
end Witness
end Refine.GyreHelpedBatch
