-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgTop`.
import MoulinHelped.Adaptive.Static.Proof.Invariants.Passed
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgJoin
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgLawAll
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolveAll
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSplit
open Common Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem first_law (h : Ok t) (hz : Sized t) (hs : Shaped t γ) (hki : Kinds t) (hk : Kron) (h3 : Test t γ 3) (h11 : Test t γ 11)
    (hV : Met t V (checked t γ) (spent t γ)) :
    (Common.given (unif Fresh) fun x => Met t (mergeWith (Free t (γ 3)) V x) (checked t γ) (spent t γ)).map
      (fun x n k => (outs t γ).shared n k (mergeWith (Free t (γ 3)) V x)) =
      Prog.lawGuarded t.row (fun τ => ((outs t γ).revealed τ).isSome) t.macCount.1 := by
  set Fr := Free t (γ 3)
  obtain ⟨K4, K32, Kd⟩ := tries_facts h
  obtain ⟨M, fill, hM, offA, offG, offM, offT, hdep, hoff, hfill, hself⟩ := solvable G t h γ hz hs hki hk h3
  have split := splits G t h γ
  have mean := fun v => means G t h γ v hz hs hki hk h3 h11
  obtain ⟨vR, vM, vG⟩ := (split V hs).1 hV
  obtain ⟨good, told, vGoods, -⟩ := mean V vR vM
  obtain ⟨p1, p2, -⟩ := placed G t h hz
  have self : mergeWith Fr V (fun b i => V b i) = V := funext fun b => funext fun n => by
    unfold mergeWith; split_ifs with f
    · simp only [nth]; rw [dif_pos (free_lt hz h3 f)]
    · rfl
  have hne : ∃ x, Met t (mergeWith Fr V x) (checked t γ) (spent t γ) := ⟨_, self.symm ▸ hV⟩
  have hΦ (v) : Met t v (checked t γ) (spent t γ) ↔ (∀ z ∈ M, v z.1 z.2 = fill v z.1 z.2) ∧ Met t (fill v) (checked t γ) (spent t γ) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hself v ((split v hs).1 x).2.1]; exact ⟨fun _ _ => rfl, x⟩
    · have : fill v = v := funext fun b => funext fun n => by
        by_cases m : (b, n) ∈ M
        · exact (x.1 _ m).symm
        · exact hoff v b n m
      exact this ▸ x.2
  let pos (n : ℕ) := t.slots * (rest t false + aOf t n) + sOf t n
  let β (n : ℕ) := betaAt t V (aOf t n) (sOf t n); let δ (n : ℕ) := deltaAt t V (aOf t n) (sOf t n)
  let E (x : Fresh) (n : ℕ) := mergeWith Fr V x false (pos n) * δ n
  let Φ (x : Fresh) := (∀ n < 62716 * t.attempts, (mergeWith Fr V x false (pos n) - β n) * (mergeWith Fr V x false (pos n) + β n) = 0) ∧
    ∀ j < 2 * t.attempts, goodOf (ysOf t γ) j = if gateVal t.attempts (E x) j < Moulin.P then 1 else 0
  have key (x : Fresh) : (Met t (fill (mergeWith Fr V x)) (checked t γ) (spent t γ) ↔ Φ x) ∧
      (Met t (fill (mergeWith Fr V x)) (checked t γ) (spent t γ) → (fun n k => (outs t γ).shared n k (fill (mergeWith Fr V x))) =
        withSpare t.macCount.1 (spareOf (mid t) t.macCount.1 (mergeWith Fr V x))
          (batchFirst t.row (toldOf t.attempts (ysOf t γ)) (fun j => if j < 2816 then mergeWith Fr V x true (rest t true + j) else 0)
            (zOf t.attempts (ysOf t γ) (E x)))) := by
    set v := fill (mergeWith Fr V x)
    have ha {e s} (he : e < roots t) (hst : s < t.slots) : aAt t v e s = mergeWith Fr V x false (t.slots * (rest t false + e) + s) :=
      hoff _ false _ (offA e he s hst)
    have keep : Keeps t V v := ⟨fun n hn => (hoff _ false n (offG n hn)).trans (if_neg (not_free_given hz hn)),
      fun e he s hst sp => (ha he hst).trans (if_neg fun f => (free_a hz he hst).1 f sp)⟩
    have hE : ∀ n < 62716 * t.attempts, signsOf t v n = E x n := fun n hn => by
      rw [signsOf, signAt, ha (p1 n hn).1 (p1 n hn).2.1, keep.delta]
    have hR : Rooted t v ↔ ∀ n < 62716 * t.attempts,
        (mergeWith Fr V x false (pos n) - β n) * (mergeWith Fr V x false (pos n) + β n) = 0 :=
      (keep.rooted (hz := hz) h vR).trans (forall₂_congr fun n hn => by rw [ha (p1 n hn).1 (p1 n hn).2.1])
    have hG : Goods t γ v ↔ ∀ j < 2 * t.attempts, goodOf (ysOf t γ) j = if gateVal t.attempts (E x) j < Moulin.P then 1 else 0 :=
      (keep.goods (hz := hz) (vGoods.1 vG)).trans (forall₂_congr fun j hj => by
        rw [gateVal, gateVal, Prog.numAt_local fun l hl => hE _ (by omega)])
    rw [split v hs]
    refine ⟨⟨fun y => ⟨hR.1 y.1, hG.1 ((mean v y.1 y.2.1).2.2.1.1 y.2.2)⟩, fun y => ?_⟩, fun y => ?_⟩
    · exact ⟨hR.2 y.1, hfill _, (mean v (hR.2 y.1) (hfill _)).2.2.1.2 (hG.2 y.2)⟩
    · funext n k
      rw [(mean v y.1 y.2.1).2.2.2 y.2.2 n k, Prog.batchFirst_local _ _ K32 Kd hE,
        spareOf_congr fun i _ => hoff _ true _ (offT _ ((Solve.mid_facts (t := t)).1.trans (Nat.le_add_right _ _))),
        show mAt t v = fun j => if j < 2816 then mergeWith Fr V x true (rest t true + j) else 0 from funext fun j => by
          unfold mAt; split_ifs with hj
          · exact hoff _ true _ (offM j hj)
          · rfl]
  have hne' : ∃ x, Φ x := let ⟨x, hx⟩ := hne; ⟨x, (key x).1.1 ((hΦ _).1 hx).2⟩
  rw [lawSolved Fr V M fill (fun v => Met t v (checked t γ) (spent t γ)) (fun v n k => (outs t γ).shared n k v) hM hdep hoff hΦ hne,
    show (fun x => Met t (fill (mergeWith Fr V x)) (checked t γ) (spent t γ)) = Φ from funext fun x => propext (key x).1,
    Prog.map_congr_support fun x hx => (key x).2 ((key x).1.2
      (Prog.support_given (p := unif Fresh) (E := Φ) ⟨_, PMF.mem_support_uniformOfFintype _, hne'.choose_spec⟩ hx))]
  have c2 := hz.counts.2.1
  have c3 := Solve.count_true (t := t)
  have c4 := Solve.mid_facts (t := t)
  rw [top, if_pos rfl] at c4
  refine (law_spare (by omega) (fun i hi => free_guard hi) V
    (E := fun v => (∀ n < 62716 * t.attempts, (v false (pos n) - β n) * (v false (pos n) + β n) = 0) ∧
      ∀ j < 2 * t.attempts, goodOf (ysOf t γ) j = if gateVal t.attempts (fun n => v false (pos n) * δ n) j < Moulin.P then 1 else 0) hne'
    (fun v => batchFirst t.row (toldOf t.attempts (ysOf t γ)) (fun j => if j < 2816 then v true (rest t true + j) else 0)
      (zOf t.attempts (ysOf t γ) fun n => v false (pos n) * δ n)) (fun v v' h => ?_) (withSpare t.macCount.1)).trans ?_
  · have e : v false = v' false := funext fun n => h false n nofun
    have e' : (fun j => if j < 2816 then v true (rest t true + j) else 0) = fun j => if j < 2816 then v' true (rest t true + j) else 0 :=
      funext fun j => by split_ifs; exacts [h true _ (by omega), rfl]
    rw [e, e']
    exact ⟨Iff.rfl, rfl⟩
  refine congrArg (PMF.bind · _) ((lawAt t.row t.attempts (ysOf t γ) Fr V pos (rest t true) β δ K4 K32 Kd (fun n hn => ?_)
    (fun n hn n' hn' e => ?_) (by omega) (fun j hj => free_m hj) good hne').trans ?_)
  · obtain ⟨a1, a2, a3⟩ := p1 n hn
    have f := (free_a (r := γ 3) hz a1 a2).2 a3
    exact ⟨free_lt hz h3 f, f, (vR _ a1 _ a2).2⟩
  · obtain ⟨e1, e2⟩ := Solve.radix_inj (p1 n hn).2.1 (p1 n' hn').2.1 e
    exact p2 n hn n' hn' (by omega) e2
  · rw [show toldOf t.attempts (ysOf t γ) = fun τ => ((outs t γ).revealed τ).isSome = true from funext fun τ => propext (told τ).symm]
    rfl
theorem programs (sizes : Sizes) (shapes : Shapes) (kinds : KindsAll) (hk : Kron) : Programs := by
  intro G w hG c a κ hf hkept hs h0
  have ok : Ok a.transcript.task := ⟨hG, hf.task.1, h0⟩
  obtain ⟨-, goes, -, rfl⟩ := (done_iff hG hf.task.1 h0).1 ((hf.kept κ).1 hkept)
  obtain ⟨S, key, K, k, w', T, hT⟩ := Task.packed h0
  obtain ⟨h, hmin⟩ := Prog.lead_some hG a.transcript.task hf.task.1
  have law := first_law ok (sizes G _ ok) (shapes G _ ok _ (goes 3 (by decide))) (kinds G _ ok) hk (goes 3 (by decide))
    (goes 11 (by decide)) (hs.2 h0).2
  have tf := tries_facts ok
  rw [Prog.ideal_batch hT hmin (by omega) tf.2.1, World.redraw, if_pos h0, World.redrawK, hmin]
  change _ = (Prog.lawGuarded _ (fun τ => ((outs a.transcript.task a.transcript.reply).revealed τ).isSome) _).bind _
  rw [← law, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  refine congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun δ => congrArg pure (funext fun n => funext fun k => ?_)))
  cases n <;> rfl
end MoulinHelped.Adaptive.Packed.Prog
