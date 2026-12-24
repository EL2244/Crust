import Aggregate.Circuit.Proof.Fidelity.VerifierForces
import Aggregate.Circuit.Proof.Fidelity.VerifierJoin
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Unregistered.Proof.Fidelity.InnerFront
import Aggregate.Unregistered.Proof.Fidelity.InnerStack
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any Aggregate.Iop.InnerGame.Any

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner hiding Parts Rm itemLen itemsA nItems packA packB pinnedClasses frontA
open Aggregate.Iop.Inner.Any (Rm itemLen itemsA nItems packA packB pinnedClasses any6 any8 any10)
open Aggregate.Iop.InnerGame hiding half openingQ trees
open Aggregate.Iop.InnerGame.Any (half openingQ trees)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Any.Class} {Z : Digested}

structure Pieces (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K) (p : Top.Pins) (c : Ran.Any.Class)
    (Z : Digested) : Prop where
  a : FrontAOk X σ p Z
  q : QueryDrawsOk X σ p
  r : RegistryOk X σ p
  o : OracleOk X φ σ p Z
  op : OpeningsOk X σ p c Z
  cnt : CountedOk X σ p
  reg : RegionOk (R := R) σ p Z
  st : StackOk X φ σ p Z

theorem t_front (H : Pieces X φ σ p c Z) (A : Agree p c Z) (salt : ℕ → Lc R) (com : List (Lc R)) :
    SpecT X σ (front X.O salt p (digestsOf (2 ^ p.capLog) (com.drop 1))) fun m r m' =>
    com.length = 1 + 7 * 2 ^ p.capLog →
    r.2.1.1.length = 7 * p.cap2 ∧ (∀ a ∈ r.2.1.1, IsWord σ a) ∧ r.1.length = Any.nItems p.n p.queries ∧
    (∀ o ∈ r.2.2, o.tree = 0 ∧ ∃ tr ∈ (Ran.Any.sizes Z)[0]?, Ran.Any.Opens X c (fun l => vk σ (salt l)) tr
      ((com.map (vk σ)).drop 1) (opened σ o)) ∧
    ∃ t₀ m₁ s₂ m₂ d m₃ s fu, Runs X Z.parts.frontA (stepsA X p) m t₀ m₁ ∧
      Runs X (sampled Z.pins.g₁ 0) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
        (m₁.digests X p.cap2 (r.2.1.1.map (vk σ))) s₂ m₂ ∧ IsClaim φ σ Z.pins.g₁ r.2.1.2 s₂ ∧
      Runs X (ground p.gReg ((Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret)
        (stepsQ X p) m₂ d m₃ ∧
      (∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
        fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) m₃ (F s fu) m') ∧
      ∀ (Row : Type) (wd : Row → ℕ → K) (e : Trees K Row), Holding wd e (r.2.2.map (opened σ)) →
        let qs := queryList p.queries p.capLog d.1
        (∀ h : Fin p.queries, e.seen 0 (index p.capLog (qs.getD h 0))) ∧
        ItemsAre σ p r.1 0 fun π i =>
          if _h : 5 * p.n + 271 ≤ i ∧ i - (5 * p.n + 271) < p.queries then
            half wd p.n π (e.row 0 (index p.capLog (qs.getD (i - (5 * p.n + 271)) 0)))
          else Any.packB β Z.l p.n p.queries t₀ d.2 qs s fu π i := by
  refine monoT (bindT H.a fun a => bindT (H.o 0 (by omega) _) fun o => bindT H.q fun q =>
    bindT (liftT (H.op salt com q.1)) fun rows => bindT H.r fun r => pureT _) ?_
  rintro - m _ _ ⟨a, m₁, ⟨t₀, ha, la, ia⟩, o, m₂, ⟨lo, wo, s₂, hs, cs⟩, q, m₃, ⟨d, hd, dq, x, hx, wx⟩,
    rows, _, ⟨hrows, rfl⟩, r, _, ⟨s, fu, hr, lr, ir⟩, rfl, rfl⟩ hc
  obtain ⟨w0, w1⟩ := hrows hc
  obtain ⟨lq, hop, hx'⟩ := w1 _ dq
  have lx : q.2.length = 1 := by rw [hx]; rfl
  refine ⟨lo, wo, by simp [la, lx, lq, lr, Any.itemsA, Any.nItems]; omega,
    fun o ho => ⟨(w0 o ho).1, hop o ho⟩, t₀, m₁, s₂, m₂, d, _, s, fu, ha, by simpa using hs, cs, hd,
    hr, fun Row wd e he => ?_⟩
  have at' : ∀ i (hi : i < rows.length),
      e.seen 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD i 0)) ∧
      ∀ w, wd (e.row 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD i 0))) w =
        (rows[i].row.map (vk σ)).getD w 0 := fun i hi => by
    have h := he _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [hx' i (lq ▸ hi) rows[i] (by simp), show (opened σ rows[i]).tree = 0 from
      (w0 _ (List.getElem_mem hi)).1] at h
    exact h
  refine ⟨fun h => (at' h (by rw [lq]; exact h.2)).1, ((ItemsAre.join ?_ ?_).join ?_).join ?_⟩
  · refine ia.congr fun i hi π => ?_
    rw [la, Any.itemsA] at hi
    rw [dif_neg (by omega), Any.packB, if_pos (by rw [Any.itemsA]; omega)]
  · rw [hx, la]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have e9 : Any.itemLen p.n p.queries (0 + Any.itemsA p.n + 0) = 9 := by simp [Any.itemLen, Any.itemsA]
    have : ∀ π, Any.packB β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π
        (0 + Any.itemsA p.n + 0) = point d.2 := fun π => by simp [Any.packB, Any.itemsA]
    dsimp only
    rw [e9, dif_neg (by rw [Any.itemsA]; omega), dif_neg (by rw [Any.itemsA]; omega), this, this]
    exact ⟨wx, wx⟩
  · intro i hi
    rw [List.length_map] at hi
    have hp : 0 + (a ++ q.2).length + i = 5 * p.n + 271 + i := by simp [la, lx, Any.itemsA]
    have el : Any.itemLen p.n p.queries (5 * p.n + 271 + i) = (132 + np p.n) / 2 := by
      rw [Any.itemLen, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    dsimp only
    rw [hp, el, dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    have w := w0 _ (List.getElem_mem hi)
    exact words_half A.front.2.2.2.2.1 A.front.2.2.2.2.2.1 w.2.1 w.2.2 (at' i hi).2
  · have hp : 0 + (a ++ q.2 ++ rows.map fun x => halvesOf p x.row).length =
        5 * p.n + 271 + p.queries := by simp [la, lx, lq, Any.itemsA]; omega
    rw [hp]
    exact (ir Z.l t₀ d.2 _).congr fun i _ π => dif_neg (by omega)

theorem two_more {S : Type} {q : Prot S} {ss m ws m₁ s m'} (h : squeezes X [4, 4] m = some (ws, m₁))
    (r : Runs X q ss m₁ s m') : Runs X q (.more 4 :: .more 4 :: ss) m s m' := by
  simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, _, ⟨b, hb, _, hc, rfl⟩, he⟩ := h
  obtain rfl := Option.some.inj hc
  obtain rfl : b.2 = m₁ := congrArg Prod.snd he
  exact .more (ws := a.1) (m₁ := a.2) ha (.more (ws := b.1) hb r)

theorem inner_runs {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e : Trees K Row}
    {sm sb so : List (Step K)} {l v t₀ s₂ s₃ s fu om ob ws}
    {d : (Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)} {m m0 m1 ma mb mc m2 m3 m4 m5 m6 m'}
    (A : Agree p c Z) (hd : Draws X σ m l m0) (hl : l.length = p.n + 17) (hr : Reads X σ m0 [v] m1)
    (ra : Runs X Z.parts.frontA (stepsA X p) m1 t₀ ma) (l2 : (e.cap 2).length = 7 * p.cap2)
    (r2 : Runs X (sampled Z.pins.g₁ 0) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
      (ma.digests X p.cap2 (e.cap 2)) s₂ mb)
    (rq : Runs X (ground p.gReg _ ret) (stepsQ X p) mb d mc)
    (seen : ∀ h : Fin p.queries, e.seen 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD h 0)))
    (rr : ∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
      fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) mc (F s fu) m2)
    (l3 : (e.cap 3).length = 7 * p.cap3)
    (r3 : Runs X (sampled Z.pins.g₁ 1) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
      (m2.digests X p.cap3 (e.cap 3)) s₃ m3)
    (rm : Runs X (Z.parts.machine fun π i =>
      if _h : 5 * p.n + 271 ≤ i ∧ i - (5 * p.n + 271) < p.queries then half wd p.n π (e.row 0 (index
        p.capLog ((queryList p.queries p.capLog d.1).getD (i - (5 * p.n + 271)) 0)))
      else Any.packB β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π i)
      sm m3 om m4)
    (rl : squeezes X [4, 4] m4 = some (ws, m5))
    (rb : Runs X (Z.parts.boolean (Z.parts.links om) (point (vec (p.n + 17) (pv φ σ (Tree.ofList l))))
      (val φ σ v)) sb m5 ob m6)
    (ro : RunsQ X e (openingQ wd Ran.e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃
      ob.1 (Any.Parts.seven s₂ s₃ om) (ob.2.1 :: ob.2.2 :: List.ofFn om.wires)) (so ++ [.skip [.boundary]]) m6
      (ob.2.1 :: ob.2.2 :: List.ofFn om.wires) m') : RunsQ X e (Any.innerQ wd Ran.e4 Z)
      (innerSteps X φ p sm sb so) m (ob.2.1 :: ob.2.2 :: List.ofFn om.wires) m' := by
  obtain ⟨hn, ht, hc, -⟩ := A.front
  obtain ⟨-, -, -, -, hg, hg'⟩ := A.nonces
  have h1 := hd.runs (φ := φ) (μ := PMF.uniformOfFintype _) (parse := vec (p.n + 17))
    (k := fun p₁ => send E4 fun v₁ => Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) hl
    (hr.runs (φ := φ) (n := 1) (parse := Walk.first) rfl (ra.map _))
  have h2 := rm.bind (f := fun m => (Z.parts.boolean (Z.parts.links m)
    (point (vec (p.n + 17) (pv φ σ (Tree.ofList l)))) (val φ σ v)).map fun o => (m, o))
    (two_more rl (rb.map _))
  cases p
  dsimp only at hn ht hc hg hg'
  subst hn ht hc hg hg'
  refine (h1.after (.cap l2 (r2.after (rq.after (.read seen ((rr _).after (.cap l3 (r3.after
    (h2.after ro))))))))).congr rfl ?_ rfl rfl rfl
  simp [innerSteps, stepsS]

variable {P G : Type} {Y : Parts R P G} {salt tsl : ℕ → Lc R}
  {rd : G → List (Opening K) × (ℕ → List K)} {sm sb so : List (Step K)}

noncomputable def capsOf (σ : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K)) (r : Leaves R G)
    (i : ℕ) : List K :=
  if i = 1 then r.cap1.map (vk σ) else if i = 2 then r.cap2.map (vk σ)
    else if i = 3 then r.cap3.map (vk σ) else (rd r.rest).2 i

theorem t_steps (com digest sBits : List (Lc R)) (cnt : Lc R)
    (A : Agree p c Z) (W : PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd sm sb so)
    (H : Pieces X φ σ p c Z) :
    SpecT X σ (steps X.O tsl p Y com digest sBits cnt) fun m r m' =>
    ∀ st, st = statement X.O p com [] cnt digest → com.length = 1 + 7 * 2 ^ p.capLog →
    (∀ a ∈ p.vk.map (const X.O) ++ [] ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear,
      IsWord σ a) ∧ r.com = com ∧ r.clear.length = 2928 ∧ r.spare.length = p.saltWords ∧
    r.cap1.length = 7 * p.cap1 ∧
    (∀ o ∈ r.opened, o.tree = 0 ∧ ∃ tr ∈ (Ran.Any.sizes Z)[0]?, Ran.Any.Opens X c (fun l => vk σ (tsl l)) tr
      ((com.map (vk σ)).drop 1) (opened σ o)) ∧
    (∀ o ∈ (rd r.rest).1, 1 ≤ o.tree ∧ ∃ tr ∈ (Ran.Any.sizes Z)[o.tree]?,
      Ran.Any.Opens X c (fun l => vk σ (salt l)) tr (capsOf σ rd r o.tree) o) ∧
    (∃ z : E4, Vals φ σ r.pub.slot Z.pins.n (fun i => z ^ 2 ^ (13 + i)) ∧ Vals φ σ r.pub.row 13 fun i => z ^ 2 ^ i) ∧
    (r.block.row = r.sig.row ∧ r.block.lambda = r.sig.lambda ∧ ∃ pj ps : List (Lc R), pj.length = 17 ∧
      ps.length = 6 ∧ r.sig.col = pj.take 8 ++ pj.drop 12 ++ [[]] ++ ps ∧
      r.block.col = pj.take 7 ++ pj.drop 12 ++ [[], one X.O] ++ ps) ∧
    (Spells σ sBits (p.n + 1) Z.M.s → Holds X σ cnt Z.l.s → IsDigest σ Z r.clear → IsPublic φ σ Z r.pub →
      ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      (∀ i, 2 ≤ i → e.cap i = capsOf σ rd r i) → Holding wd e (r.opened.map (opened σ) ++ (rd r.rest).1) →
      ∃ s b w, RunsQ X e (Any.innerQ wd Ran.e4 Z) (innerSteps X φ p sm sb so) ((m.absorbAll X
        ((p.vk.map (const X.O) ++ [] ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear ++
          r.spare).map (vk σ))).digests X p.cap1 (r.cap1.map (vk σ))) (s :: b :: List.ofFn w) m' ∧
        IsTable φ σ r.sig s ∧ IsTable φ σ r.block b ∧
        ∀ k : Fin 4, IsWire φ σ Z.data k.succ (r.wires.getD k ⟨[], [], []⟩) (w k)) := by
  refine monoT (bindT (t_start [] _) fun s => bindT (t_scope (t_front H A tsl com)) fun f =>
    bindT (H.o 1 (by omega) _) fun o3 => bindT (liftT (spec_need _)) fun _ =>
    bindT (W.machine _ _) fun m => bindT (W.links m.1.l m.1.a s.2.1) fun l =>
    bindT (andT (W.boolean s.1 l.2.1 cnt _ (W.weights l.1)) (W.two s.1 l.2.1 cnt _ (W.weights l.1))) fun cl =>
    bindT (t_scope (W.opening _ _ _ _ _)) fun g => bindT spec_boundary fun _ => pureT _) ?_
  rintro h1 m _ _ ⟨s, m1, ⟨ws, -, lcw, lsw, lc1, ltau, lpj, m0, hdr, hrd⟩, f, m2, hf, o3, m3,
    ⟨lc3, wc3, s₃, r3, c3⟩, _, _, ⟨nreg, rfl⟩, mm, m4, hm, l, m5, ⟨us, hus, hcs, hcw, hl⟩, cl, m6, ⟨hb, -, htwo⟩, g, m7,
    hg, _, _, rfl, rfl, rfl⟩ _ rfl n1
  rw [Bool.and_eq_true] at nreg
  obtain ⟨lc2, wc2, lit, hop, t₀, ma, s₂, mb, d, mc, sr, fu, ra, r2, c2, rq, rr, hit⟩ := hf n1
  obtain ⟨gop, grun⟩ := hg (fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact (List.mem_append.1 ha).elim (fun h => ws a (List.mem_append_right _ h)) (wc2 a)
    · exact wc3 a ha) (by
    obtain ⟨⟨a1, e1, h1⟩, ⟨a2, e2, h2⟩, a3, e3, h3⟩ := cap_sizes A
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨a1, e1, (List.length_map _).trans (h1 ▸ lc1)⟩, ⟨a2, e2, (List.length_map _).trans (h2 ▸ lc2)⟩,
      a3, e3, (List.length_map _).trans (h3 ▸ lc3)⟩)
  refine ⟨fun a ha => ws a (List.mem_append_left _ ha), rfl, by rw [lcw, A.oracles.2.2.2.1], lsw, lc1, hop,
    gop, ⟨_, hcs, hcw⟩, htwo, fun cn hc hdigest hpub Row _ wd e hcap hold => ?_⟩
  obtain ⟨seen, it⟩ := hit Row wd e fun o ho => hold o (List.mem_append_left _ ho)
  obtain ⟨g0, g1⟩ := H.reg sBits f.1 _ h1 cn lit it nreg.1 nreg.2
  obtain ⟨om, rm, b0, b2, k2, k3, lw, hwires, eu, eu'⟩ := hm _ g0 g1
  obtain ⟨lk, el, il⟩ := hl _ _ b0 b2 hdigest hpub
  rw [ahead, hus, Option.map_some, Option.getD_some] at eu eu'
  rw [← eu, ← eu'] at il
  have ltp : (s.1.bind.tau ++ s.1.bind.pJ).length = p.n + 17 := by
    rw [List.length_append, ltau, lpj, A.oracles.1]
  have vp := vals_point (φ := φ) (σ := σ) ltp
  have seven : List.Forall₂ (IsClaim φ σ Z.pins.g₁)
      ([f.2.1.2, o3.2, onC2 p mm.1.toLinkOut] ++ mm.2.c3.map (onC3 p))
      (List.ofFn (Any.Parts.seven s₂ s₃ om)) := by
    simp only [Any.Parts.seven, List.ofFn_succ (n := 6), List.ofFn_succ (n := 5), List.ofFn_succ (n := 4),
      Fin.cons_zero, Fin.cons_succ]
    exact .cons c2 (.cons c3 (.cons k2 k3))
  have e2 : e.cap 2 = f.2.1.1.map (vk σ) := hcap 2 le_rfl
  have e3 : e.cap 3 = o3.1.map (vk σ) := hcap 3 (by omega)
  obtain ⟨ob, rb, pt, ts, tb⟩ := hb lk (Z.parts.links om) _ el il (A.front.1 ▸ ltau) (A.front.1 ▸ vp) hc
  have ro := runs_closed (grun ob.1 _ Row wd e (ob.2.1 :: ob.2.2 :: List.ofFn om.wires) pt seven
    (fun i hi => hcap i (by omega)) fun o ho => hold o (List.mem_append_right _ ho))
  exact ⟨_, _, _, inner_runs A hdr ltp hrd ra (by rw [e2, List.length_map, lc2]) (e2 ▸ r2) rq seen rr
    (by rw [e3, List.length_map, lc3]) (by rw [e3]; simpa using r3) rm hus (A.front.1 ▸ rb) ro, ts, tb, hwires⟩

theorem message0 {digest com clear spare : List (Lc R)} {cnt : Lc R} (T : Tied X φ lb)
    (A : Agree p c Z) (h1 : σ (stmt 0) = 1) (size : 2 ^ p.capLog ≤ 2 ^ 13)
    (lc : com.length = 1 + 7 * 2 ^ p.capLog) (ld : digest.length = 7) (lcl : clear.length = 2928) :
    (p.vk.map (const X.O) ++ [] ++ [const X.O ((statement X.O p com [] cnt digest).length +
      p.clearWords)] ++ statement X.O p com [] cnt digest ++ clear ++ spare).map (vk σ) =
      opening0 p [] (com.map (vk σ)) [] (vk σ cnt) (digest.map (vk σ)) (clear.map (vk σ)) (spare.map (vk σ)) := by
  have big := A.oracles.2.2.2.2
  have lt : (statement X.O p com [] cnt digest).length + p.clearWords < 2 ^ 64 := by
    simp only [statement, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, List.length_nil, lc, A.oracles.2.2.2.1]
    omega
  simp only [opening0, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_left _ hk),
    List.map_cons, List.map_nil, vk_const T h1 lt]
  simp only [statement, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_right _ hk),
    List.map_cons, List.map_nil, List.map_replicate, vk_nil, List.length_append, List.length_map,
    List.length_replicate, List.length_cons, List.length_nil, lcl, A.oracles.2.2.2.1]

theorem inner_of {Cz : ℕ} {key : List (ClaimFold.Entry E4)} (digest com : List (Lc R)) (cnt : Lc R)
    (T : Tied X φ lb) (size : 2 ^ p.capLog ≤ 2 ^ 13) (hZ : Z.M.s = Z.l.s) (A : Agree p c Z)
    (S : Stacked Z p.stack.mu p.stack.m Cz key)
    (W : PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd sm sb so) (H : Pieces X φ σ p c Z) :
    Spec X σ (verify X.O salt tsl p Y digest com cnt)
      (Forced X φ σ p c Z salt tsl rd (innerSteps X φ p sm sb so) Cz key digest com cnt) := by
  refine (bindM (bindM (spec_need _) fun _ => bindM (H.cnt cnt) fun cn =>
    bindM (Transcript.steps.startConst salt p.tag) fun t => bindM (t_steps com digest cn cnt A W H t) fun r =>
    bindM (spec_need _) fun _ => pureM _) fun r => pureM _).mono ?_
  rintro _ h1 ⟨_, ⟨_, n1, cn, ⟨hs, hc, hsp⟩, t, ⟨htag, ht⟩, r, hr, _, nfit, rfl⟩, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at n1
  obtain ⟨ws, hcom, lcl, lsp, lc1, hop, gop, hpub, htwo, run⟩ := hr _ rfl n1.2
  obtain ⟨st1, st2⟩ := H.st Cz key r.1.sig r.1.block _ r.1.pub h1 S nfit htwo
  rw [message0 T A h1 size n1.2 n1.1 lcl, ht, T.word _ (by omega)] at run
  unfold Forced
  dsimp only [runOf]
  refine ⟨fun a ha => ws a ?_, n1.1, by rw [hcom]; rfl, n1.2, (List.length_map _).trans lcl,
    (List.length_map _).trans lsp, (List.length_map _).trans lc1, hs, fun o ho => ?_, st1,
    ⟨rfl, A.front.1 ▸ hpub⟩, fun hsz hdigest hms Row _ wd e hcap hold => ?_⟩
  · simp only [List.mem_append, statement] at ha ⊢
    rcases ha with ((h | h) | h) | h <;> simp only [h, true_or, or_true]
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      obtain ⟨h0, h⟩ := hop o ho'
      rw [show (opened σ o).tree = 0 from h0, if_pos rfl, if_pos rfl, hcom]
      exact h
    · obtain ⟨h0, h⟩ := gop o ho
      rw [if_neg (show o.tree ≠ 0 by omega), if_neg (show o.tree ≠ 0 by omega)]
      exact h
  · obtain ⟨s', b', w, h, ts, tb, hw'⟩ := run (hsz ▸ hsp) (hZ ▸ hsz ▸ hc) hdigest hms Row wd e (fun i hi => by
      rw [hcap]; exact if_neg (by omega)) hold
    exact ⟨_, h, st2 _ _ _ ts tb hw'⟩

theorem inner_sound : InnerStmt := by
  intro R _ _ X φ lb σ P G p Y c Z salt ts rd sm sb so Cz key digest com cnt T F A S W
  refine inner_of digest com cnt T ?_ F.count.1 A S W ⟨frontAOk T A, queryDrawsOk T F A, registryOk T,
    oracleOk T F A, openingsOk T F A, countedOk T F A, regionOk F A, stackOk A⟩
  exact Nat.pow_le_pow_right (by norm_num) (fits_queries F A).1

theorem digest_head (c : Ran.Any.Class) (s ρ) {cw : List (Lc R)} (hl : cw.length = 2928)
    (hw : ∀ a ∈ cw, IsWord σ a) : IsDigest σ ((c.head clearAt s (cw.map (vk σ))).on ρ 0 0) cw := by
  refine ⟨fun i => (cw.map (vk σ)).getD i 0, ⟨hl, fun i hi => ?_⟩, fun k hk x hx hc => ?_⟩
  · dsimp only
    rw [getD_vk, List.getD_eq_getElem _ _ (hl ▸ hi)]; exact hw _ (List.getElem_mem _)
  · have e : ∀ a, Fields.word (BitVec.ofNat 64 (Ran.num a)).toNat = a := fun a => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_num a).2, (word_num a).1]
    simp only [IsClear, mem_union, mem_Icc] at hc
    show Fields.word ((clearAt k x).elim 0 fun a =>
      BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD a 0))).toNat = _
    simp only [clearAt, mem_Icc]
    by_cases h1 : 7 ≤ x / 16 ∧ x / 16 ≤ 14
    · rw [if_pos h1, if_pos (by omega), Option.elim_some, e]
    by_cases h2 : k < 11
    · rw [if_neg h1, if_pos ⟨by omega, h2⟩, if_neg (by omega), if_pos h2, Option.elim_some, e]
    · rw [if_neg h1, if_neg (fun h => h2 h.2), if_neg (by omega), if_neg h2]; simp [Fields.word]

theorem sizes_same {Z Z' : Digested} (h1 : Z.pins = Z'.pins) (h2 : Z.ids₁ = Z'.ids₁) (h3 : Z.M.ids₂ = Z'.M.ids₂)
    (h4 : Z.M.ids₃ = Z'.M.ids₃) : Ran.Any.sizes Z = Ran.Any.sizes Z' := by
  simp only [Ran.Any.sizes, trees, proofTree, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, h1, h2, h3, h4]

theorem sizes_head (c : Ran.Any.Class) (s s' cl ρ) :
    Ran.Any.sizes (c.head clearAt s cl).blank = Ran.Any.sizes ((c.head clearAt s' cl).on ρ 0 0) :=
  have e : ∀ (T : Any.Pin.Tabs) s s', (T.rm β s).ids₃ = (T.rm β s').ids₃ := fun T s s' => by
    simp only [Any.Rm.ids₃, Any.Rm.kept, Any.Pin.Tabs.rm]
    congr
  sizes_same rfl rfl rfl (e c.tabs s s')

theorem forces_of (L : InnerStmt) (hP : Any.PinnedTablesStmt) : ForcesStmt := by
  intro R _ _ X φ lb σ P G p Y c salt ts rd sm sb so Cz key digest com cnt sg T hc hids htag hpad
    hclear hspare hbefore H s g
  have k7 : c.pins.g₀.kappa = 7 ∧ 17 ≤ 2 ^ c.pins.n := by
    have := (hP.2.2 _ hc ∅ ⟨0, 0, [([], [])], 0⟩ ⟨le_rfl, ?_⟩ (empty_subset _)).1.pin
    · simp only [Any.pinnedInner, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h <;> rw [h] <;> decide
    · simp only [Any.pinnedClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
      rcases hc with h | h | h <;> simp only [h.1] <;> decide
  have fits : ∀ cl (ρ : List FoldGame.Any.Pair), 1 ≤ ρ.length → ρ.length ≤ 2 ^ c.pins.n - 16 →
      ((c.head clearAt (16 + ρ.length) cl).on ρ 0 0).Fits := fun cl ρ h1 h2 =>
    (hP.2.2 _ hc c.ids₁ ((c.head clearAt (16 + ρ.length) cl).on ρ 0 0).l ⟨h1, h2⟩ (by simpa [k7.1] using hids)).1
  have one := fun cl ρ h1 h2 => L R X φ lb σ P G p Y c _ salt ts rd sm sb so Cz key digest com cnt T
    (fits cl ρ h1 h2) (H _ cl ρ).1 (H _ cl ρ).2.1 ((H _ cl ρ).2.2 (fits cl ρ h1 h2)) s g
  have hn : p.n = c.pins.n := (H 0 [] []).1.front.1
  have hcap : p.capLog = c.pins.capLog := (H 0 [] []).1.front.2.2.1
  have base := fun cl => one cl [([], [])] le_rfl (by have := k7.2; simp; omega)
  refine ⟨(base []).1, ?_⟩
  generalize (verify X.O salt ts p Y digest com cnt s).1 = r at one base ⊢
  revert r
  as_aux_lemma =>
  intro r one base v t claim
  obtain ⟨ws, ld, c0, lc, lcl, lsp, lc1, hs, hop, hcl, ⟨m1, z, ⟨m2, z2⟩, m3, z3⟩, -⟩ := (base t.clear).2
  have wc : ∀ a ∈ r.rest.1.clear, IsWord σ a := fun a ha => ws a (List.mem_append_right _ ha)
  have cs : vals φ σ r.slot = t.left.cs := by simp only [t, runOf, m1, leftOf]
  have cw : vals φ σ r.row = t.left.cw := by simp only [t, runOf, m1, leftOf]
  have pv : val φ σ r.value = t.left.Pv := by simp only [t, runOf, m1, leftOf]
  have m0 : Ran.started X sg (Fields.word c.tag) (c.first (v com) (vk σ cnt) (v digest) t) (t.cap 1) =
      ((Mach.init X sg (Fields.word p.tag)).absorbAll X (opening0 p [] (v com) [] (vk σ cnt) (v digest)
        t.clear t.spare)).digests X p.cap1 (t.cap 1) := by
    rw [Ran.started, htag, lc1, Nat.mul_div_cancel_left _ (by omega)]
    congr 2
    simp only [opening0, Ran.Any.Class.first, hbefore, hpad, v, List.map_append,
      List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil,
      lc, ld, show t.clear.length = 2928 from lcl]
    simp [Nat.add_assoc]
  refine ⟨fun a ha => ws a (List.mem_append_left _ ha), hcl, ⟨m2, cs⟩, ⟨m3, cw⟩, pv,
    hn ▸ hs, (List.length_map _).trans ld, (List.length_map _).trans (hcap ▸ lc), c0, hclear ▸ lcl, hspare ▸ lsp, ?_,
    ?_, fun i hi => ?_, fun i hi => ?_, fun ρ Row _ wd e h1 h2 hs' hpt he hold => ?_⟩
  · obtain ⟨a, e, h⟩ := (cap_sizes (H 17 t.clear [([], [])]).1).1
    rw [sizes_head c _ 17 _ [([], [])]]
    exact ⟨a, e, h ▸ lc1⟩
  · rw [sizes_head c _ (16 + [(([], []) : FoldGame.Any.Pair)].length) _ [([], [])]]
    exact hop
  · rw [← cw]
    exact (z3 i hi).symm.trans (by rw [show vals φ σ r.row 0 = z from (z3 0 (by omega)).symm.trans (by simp)])
  · rw [← cw, ← cs]
    exact (z2 i (hn ▸ hi)).symm.trans (by rw [show vals φ σ r.row 0 = z from (z3 0 (by omega)).symm.trans (by simp)])
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, run⟩ := (one t.clear ρ h1 h2).2
    rw [m0, ← hn, hs']
    refine run hs'.symm (digest_head c _ ρ ((List.length_map _).symm.trans lcl) wc) ?_ Row wd e he hold
    rw [m1]
    exact ⟨_, _, ⟨hn ▸ m2, fun _ _ => rfl⟩, ⟨m3, fun _ _ => rfl⟩, by rw [← cs, ← cw, ← pv] at hpt; exact hpt.symm⟩

end Aggregate.Iop.Fidelity.Top.Any
