import Aggregate.Circuit.Proof.Fidelity.VerifierTop
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.Inner

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Statement}

structure Pieces (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K) (p : Top.Pins) (c : Ran.Class)
    (Z : Statement) : Prop where
  a : FrontAOk X σ p Z
  q : QueryDrawsOk X σ p
  r : RegistryOk X σ p
  o : OracleOk X φ σ p Z
  op : OpeningsOk X σ p c Z
  cnt : CountedOk X σ p Z
  reg : RegionOk (R := R) σ p Z
  st : StackOk X φ σ p Z

theorem t_front (H : Pieces X φ σ p c Z) (A : Agree p c Z) (salt : ℕ → Lc R) (com : List (Lc R)) :
    SpecT X σ (front X.O salt p (digestsOf (2 ^ p.capLog) (com.drop 1))) fun m r m' =>
    com.length = 1 + 7 * 2 ^ p.capLog →
    r.2.1.1.length = 7 * p.cap2 ∧ (∀ a ∈ r.2.1.1, IsWord σ a) ∧ r.1.length = nItems p.n p.queries ∧
    (∀ o ∈ r.2.2, o.tree = 0 ∧ ∃ tr ∈ (Ran.sizes Z)[0]?, Ran.Opens X c (fun l => vk σ (salt l)) tr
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
          if _h : 5 * p.n + 278 ≤ i ∧ i - (5 * p.n + 278) < p.queries then
            half wd p.n π (e.row 0 (index p.capLog (qs.getD (i - (5 * p.n + 278)) 0)))
          else packB β Z.l p.n p.queries t₀ d.2 qs s fu π i := by
  refine monoT (bindT H.a fun a => bindT (H.o 0 (by omega) _) fun o => bindT H.q fun q =>
    bindT (liftT (H.op salt com q.1)) fun rows => bindT H.r fun r => pureT _) ?_
  rintro - m _ _ ⟨a, m₁, ⟨t₀, ha, la, ia⟩, o, m₂, ⟨lo, wo, s₂, hs, cs⟩, q, m₃, ⟨d, hd, dq, x, hx, wx⟩,
    rows, _, ⟨hrows, rfl⟩, r, _, ⟨s, fu, hr, lr, ir⟩, rfl, rfl⟩ hc
  obtain ⟨w0, w1⟩ := hrows hc
  obtain ⟨lq, hop, hx'⟩ := w1 _ dq
  have lx : q.2.length = 1 := by rw [hx]; rfl
  refine ⟨lo, wo, by simp [la, lx, lq, lr, itemsA, nItems]; omega,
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
    rw [la, itemsA] at hi
    rw [dif_neg (by omega), packB, if_pos (by rw [itemsA]; omega)]
  · rw [hx, la]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have e9 : itemLen p.n p.queries (0 + itemsA p.n + 0) = 9 := by simp [itemLen, itemsA]
    have : ∀ π, packB β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π
        (0 + itemsA p.n + 0) = point d.2 := fun π => by simp [packB, itemsA]
    dsimp only
    rw [e9, dif_neg (by rw [itemsA]; omega), dif_neg (by rw [itemsA]; omega), this, this]
    exact ⟨wx, wx⟩
  · intro i hi
    rw [List.length_map] at hi
    have hp : 0 + (a ++ q.2).length + i = 5 * p.n + 278 + i := by simp [la, lx, itemsA]
    have el : itemLen p.n p.queries (5 * p.n + 278 + i) = (276 + np p.n) / 2 := by
      rw [itemLen, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    dsimp only
    rw [hp, el, dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    have w := w0 _ (List.getElem_mem hi)
    exact words_half A.front.2.2.2.2.1 A.front.2.2.2.2.2.1 w.2.1 w.2.2 (at' i hi).2
  · have hp : 0 + (a ++ q.2 ++ rows.map fun x => halvesOf p x.row).length =
        5 * p.n + 278 + p.queries := by simp [la, lx, lq, itemsA]; omega
    rw [hp]
    exact (ir Z.l t₀ d.2 _).congr fun i _ π => dif_neg (by omega)

theorem vals_point {l : List (Lc R)} {n : ℕ} (h : l.length = n) :
    Vals φ σ l n (point (vec n (pv φ σ (Tree.ofList l)))) := ⟨h, fun i _ => by rw [point_vec h]; rfl⟩

theorem andT {α} {q : T R α} {Φ Ψ} (h : SpecT X σ q Φ) (h' : SpecT X σ q Ψ) :
    SpecT X σ q fun m a m' => Φ m a m' ∧ Ψ m a m' := fun t s g => ⟨(h t s g).1, (h t s g).2, (h' t s g).2⟩

theorem ifT {α} {q : T R α} {b : Prop} {Φ Ψ} (h : b → SpecT X σ q Φ) (h' : SpecT X σ q Ψ) :
    SpecT X σ q fun m a m' => b → Φ m a m' := fun t s g => ⟨(h' t s g).1, fun hb => (h hb t s g).2⟩

theorem inner_runs {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e : Trees K Row}
    {sm sl sb so : List (Step K)} {l v t₀ s₂ s₃ s fu om l₁ ob}
    {d : (Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)} {m m0 m1 ma mb mc m2 m3 m4 m5 m6 m'}
    (A : Agree p c Z) (hd : Draws X σ m l m0) (hl : l.length = p.n + 13) (hr : Reads X σ m0 [v] m1)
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
      if _h : 5 * p.n + 278 ≤ i ∧ i - (5 * p.n + 278) < p.queries then half wd p.n π (e.row 0 (index
        p.capLog ((queryList p.queries p.capLog d.1).getD (i - (5 * p.n + 278)) 0)))
      else packB β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π i)
      sm m3 om m4)
    (rl : Runs X Z.parts.link1 sl m4 l₁ m5)
    (rb : Runs X (Z.parts.boolean om.link0 l₁ (point (vec (p.n + 13) (pv φ σ (Tree.ofList l))))
      (val φ σ v)) sb m5 ob m6)
    (ro : RunsQ X e (openingQ wd Ran.e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃
      ob.1 (Parts.nine s₂ s₃ om) (ob.2 :: List.ofFn om.wires)) (so ++ [.skip [.boundary]]) m6
      (ob.2 :: List.ofFn om.wires) m') : RunsQ X e (innerQ wd Ran.e4 Z)
      (innerSteps X φ p sm sl sb so) m (ob.2 :: List.ofFn om.wires) m' := by
  obtain ⟨hn, ht, hc, -⟩ := A.front
  obtain ⟨-, -, -, -, hg, hg'⟩ := A.nonces
  have h1 := hd.runs (φ := φ) (μ := PMF.uniformOfFintype _) (parse := vec (p.n + 13))
    (k := fun p₁ => send E4 fun v₁ => Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) hl
    (hr.runs (φ := φ) (n := 1) (parse := Walk.first) rfl (ra.map _))
  have h2 := rm.bind (f := fun m => Z.parts.link1.bind fun l₁ => (Z.parts.boolean m.link0 l₁
    (point (vec (p.n + 13) (pv φ σ (Tree.ofList l)))) (val φ σ v)).map fun o => (m, o))
    (rl.bind (rb.map _))
  cases p
  dsimp only at hn ht hc hg hg'
  subst hn ht hc hg hg'
  refine (h1.after (.cap l2 (r2.after (rq.after (.read seen ((rr _).after (.cap l3 (r3.after
    (h2.after ro))))))))).congr rfl ?_ rfl rfl rfl
  simp [innerSteps, stepsS]

variable {P G : Type} {Y : Parts R P G} {salt : ℕ → Lc R}
  {rd : G → List (Opening K) × (ℕ → List K)} {each : Bool} {sm sl sb so : List (Step K)}

noncomputable def capsOf (σ : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K)) (r : Leaves R G)
    (i : ℕ) : List K :=
  if i = 1 then r.cap1.map (vk σ) else if i = 2 then r.cap2.map (vk σ)
    else if i = 3 then r.cap3.map (vk σ) else (rd r.rest).2 i

theorem t_steps (lanes com bitmap digest sBits : List (Lc R)) (cnt : Lc R) (bs : List (Lc R))
    (A : Agree p c Z) (W : PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd each sm sl sb so)
    (H : Pieces X φ σ p c Z) :
    SpecT X σ (steps X.O salt p Y lanes com bitmap digest sBits cnt bs) fun m r m' =>
    ∀ st, st = statement X.O p com bitmap cnt digest → com.length = 1 + 7 * 2 ^ p.capLog →
    (∀ a ∈ p.vk.map (const X.O) ++ lanes ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear,
      IsWord σ a) ∧ r.com = com ∧ r.clear.length = 2928 ∧ r.spare.length = p.saltWords ∧
    r.cap1.length = 7 * p.cap1 ∧
    (∀ o ∈ r.opened, o.tree = 0 ∧ ∃ tr ∈ (Ran.sizes Z)[0]?, Ran.Opens X c (fun l => vk σ (salt l)) tr
      ((com.map (vk σ)).drop 1) (opened σ o)) ∧
    (∀ o ∈ (rd r.rest).1, 1 ≤ o.tree ∧ ∃ tr ∈ (Ran.sizes Z)[o.tree]?,
      Ran.Opens X c (fun l => vk σ (salt l)) tr (capsOf σ rd r o.tree) o) ∧
    (each = true → ∃ a ∈ r.message, a.slot.length = Z.pins.n ∧ a.row.length = 20 ∧ a.row = r.table.row) ∧
    (each = false → r.message = none) ∧
    (IsCount σ Z bs sBits → Holds X σ cnt Z.M.s → IsDigest σ Z r.clear → IsMessages φ σ Z lanes r.message →
      ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      (∀ i, 2 ≤ i → e.cap i = capsOf σ rd r i) → Holding wd e (r.opened.map (opened σ) ++ (rd r.rest).1) →
      ∃ t w, RunsQ X e (innerQ wd Ran.e4 Z) (innerSteps X φ p sm sl sb so) ((m.absorbAll X
        ((p.vk.map (const X.O) ++ lanes ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear ++
          r.spare).map (vk σ))).digests X p.cap1 (r.cap1.map (vk σ))) (t :: List.ofFn w) m' ∧
        IsTable φ σ r.table t ∧ ∀ k : Fin 4, IsWire φ σ Z.data k.succ (r.wires.getD k ⟨[], [], []⟩) (w k)) := by
  refine monoT (bindT (t_start lanes _) fun s => bindT (t_scope (t_front H A salt com)) fun f =>
    bindT (H.o 1 (by omega) _) fun o3 => bindT (liftT (spec_need _)) fun _ =>
    bindT (W.machine _ _ bs sBits) fun m => bindT (W.links m.1.l s.2.1) fun l =>
    have w := fun (_ : ℕ) ps pj => W.weights l.1 (m.1.l.bit ++ m.1.l.word) ps pj
    have b := W.boolean s.1 l.2 cnt _ w
    bindT (andT b (andT (ifT (fun he => W.message he s.1 l.2 cnt _ w) b)
      (ifT (fun he => W.none he s.1 l.2 cnt _ w) b))) fun cl =>
    bindT (t_scope (W.opening _ _ _ _ _)) fun g => bindT spec_boundary fun _ => pureT _) ?_
  rintro h1 m _ _ ⟨s, m1, ⟨ws, hpub, lcw, lsw, lc1, ltau, lpj, m0, hdr, hrd⟩, f, m2, hf, o3, m3,
    ⟨lc3, wc3, s₃, r3, c3⟩, _, _, ⟨nreg, rfl⟩, mm, m4, hm, l, m5, hl, cl, m6, ⟨hb, hmsg, hnone⟩, g, m7, hg,
    _, _, rfl, rfl, rfl⟩ _ rfl n1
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
    gop, hmsg, hnone, fun cn hc hdigest hms Row _ wd e hcap hold => ?_⟩
  obtain ⟨seen, it⟩ := hit Row wd e fun o ho => hold o (List.mem_append_left _ ho)
  obtain ⟨g0, g1⟩ := H.reg sBits f.1 _ h1 (A.front.1 ▸ cn.2.1) lit it nreg.1 nreg.2
  obtain ⟨om, rm, b0, k2, k3, lw, hwires⟩ := hm _ g0 g1 cn
  obtain ⟨l₁, la, lb', rl, el, i0, i1⟩ := hl _ b0 hdigest
  have ltp : (s.1.bind.tau ++ s.1.bind.pJ).length = p.n + 13 := by
    rw [List.length_append, ltau, lpj, A.oracles.1]
  have vp := vals_point (φ := φ) (σ := σ) ltp
  have nine : List.Forall₂ (IsClaim φ σ Z.pins.g₁) ([f.2.1.2, o3.2, onC2 p mm.1] ++ mm.2.c3.map (onC3 p))
      (List.ofFn (Parts.nine s₂ s₃ om)) := by
    simp only [Parts.nine, List.ofFn_succ (n := 8), List.ofFn_succ (n := 7), List.ofFn_succ (n := 6),
      Fin.cons_zero, Fin.cons_succ]
    exact .cons c2 (.cons c3 (.cons k2 k3))
  have e2 : e.cap 2 = f.2.1.1.map (vk σ) := hcap 2 le_rfl
  have e3 : e.cap 3 = o3.1.map (vk σ) := hcap 3 (by omega)
  obtain ⟨ob, rb, pt, tb, -⟩ := hb la lb' _ _ _ el i0 i1 (A.front.1 ▸ ltau) (A.front.1 ▸ vp) hc
    (hpub ▸ hms)
  have ro := runs_closed (grun ob.1 _ Row wd e (ob.2 :: List.ofFn om.wires) pt nine
    (fun i hi => hcap i (by omega)) fun o ho => hold o (List.mem_append_right _ ho))
  exact ⟨_, _, inner_runs A hdr ltp hrd ra (by rw [e2, List.length_map, lc2]) (e2 ▸ r2) rq seen rr
    (by rw [e3, List.length_map, lc3]) (by rw [e3]; simpa using r3) rm rl (A.front.1 ▸ rb) ro, tb, hwires⟩

theorem message0 {lanes digest com bitmap clear spare : List (Lc R)} {cnt : Lc R} (T : Tied X φ lb)
    (A : Agree p c Z) (h1 : σ (stmt 0) = 1) (size : 2 ^ p.capLog ≤ 2 ^ 13 ∧ 2 ^ p.n ≤ 2 ^ 12)
    (lc : com.length = 1 + 7 * 2 ^ p.capLog) (lb' : bitmap.length = 2 ^ p.n / 64)
    (ld : digest.length ≤ 7) (lcl : clear.length = 2928) :
    (p.vk.map (const X.O) ++ lanes ++ [const X.O ((statement X.O p com bitmap cnt digest).length +
      p.clearWords)] ++ statement X.O p com bitmap cnt digest ++ clear ++ spare).map (vk σ) =
      opening0 p (lanes.map (vk σ)) (com.map (vk σ)) (bitmap.map (vk σ)) (vk σ cnt)
        (digest.map (vk σ)) (clear.map (vk σ)) (spare.map (vk σ)) := by
  have big := A.oracles.2.2.2.2
  have lt : (statement X.O p com bitmap cnt digest).length + p.clearWords < 2 ^ 64 := by
    simp only [statement, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, lc, lb', A.oracles.2.2.2.1]
    omega
  simp only [opening0, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_left _ hk),
    List.map_cons, List.map_nil, vk_const T h1 lt]
  simp only [statement, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_right _ hk),
    List.map_cons, List.map_nil, List.map_replicate, vk_nil, List.length_append, List.length_map,
    List.length_replicate, List.length_cons, List.length_nil, lcl, A.oracles.2.2.2.1]

theorem inner_of {Cz : ℕ} {key : List (ClaimFold.Entry E4)} (lanes digest com bitmap : List (Lc R))
    (T : Tied X φ lb) (size : 2 ^ p.capLog ≤ 2 ^ 13 ∧ 2 ^ p.n ≤ 2 ^ 12) (A : Agree p c Z)
    (S : Stacked Z p.stack.mu p.stack.m Cz key)
    (W : PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd each sm sl sb so) (H : Pieces X φ σ p c Z) :
    Spec X σ (verify X.O salt p Y lanes digest com bitmap)
      (Forced X φ σ p c Z salt rd each (innerSteps X φ p sm sl sb so) Cz key lanes digest com bitmap) := by
  refine (bindM (bindM (spec_need _) fun _ => bindM (spec_need _) fun _ => bindM (H.cnt bitmap) fun cn =>
    bindM (Transcript.steps.startConst salt p.tag) fun t =>
    bindM (t_steps lanes com bitmap digest cn.1 cn.2.1 cn.2.2 A W H t) fun r =>
    bindM (spec_need _) fun _ => pureM _) fun r => pureM _).mono ?_
  rintro _ h1 ⟨_, ⟨_, n1, _, n2, cn, ⟨wb, hs, hc, hcnt⟩, t, ⟨htag, ht⟩, r, hr, _, nfit, rfl⟩, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at n1 n2
  obtain ⟨ws, hcom, lcl, lsp, lc1, hop, gop, hmsg, hnone, run⟩ := hr _ rfl n1.1
  have hw : vk σ cn.2.1 = word (Ran.num (vk σ cn.2.1)) := by
    rw [← T.word _ hc.1]; exact vk_eq hc.2
  obtain ⟨st1, st2⟩ := H.st Cz key r.1.table _ (r.1.message.getD ⟨[], [], []⟩) h1 S nfit
  rw [message0 T A h1 size n1.1 n1.2 (by rcases n2 with h | h <;> simp [h]) lcl, ht,
    T.word _ (by omega), hw] at run
  unfold Forced
  dsimp only [runOf]
  refine ⟨fun a ha => ws a ?_, n2, by rw [hcom]; rfl, n1.1, n1.2, (List.length_map _).trans lcl,
    (List.length_map _).trans lsp, (List.length_map _).trans lc1, hs, fun o ho => ?_, st1,
    fun he => ?_, hnone, fun hbm hsz hdigest hms Row _ wd e hcap hold => ?_⟩
  · simp only [List.mem_append, statement] at ha ⊢
    rcases ha with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true]
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      obtain ⟨h0, h⟩ := hop o ho'
      rw [show (opened σ o).tree = 0 from h0, if_pos rfl, hcom]
      exact h
    · obtain ⟨h0, h⟩ := gop o ho
      rw [if_neg (show o.tree ≠ 0 by omega)]
      exact h
  · obtain ⟨a, ha, h2, h3, h4⟩ := hmsg he
    rw [Option.mem_def] at ha
    simp only [ha, Option.getD_some]
    exact ⟨trivial, A.front.1 ▸ h2, h3, h4⟩
  · obtain ⟨t', w, h, tb, hw'⟩ := run (hcnt n1.2 hbm hsz) (hsz ▸ hc) hdigest hms Row wd e (fun i hi => by
      rw [hcap]; exact if_neg (by omega)) hold
    exact ⟨_, h, st2 _ _ tb hw'⟩

end Aggregate.Iop.Fidelity.Top
