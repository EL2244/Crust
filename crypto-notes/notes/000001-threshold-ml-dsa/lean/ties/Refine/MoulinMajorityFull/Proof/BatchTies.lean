import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.CircuitSets
import Refine.MoulinMajorityFull.Proof.CircuitStart
open Moulin moulin_majority_full.program
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def tieVals (b : ℕ → Fp) (p : ℕ → Fp) (K : List (List (Fp × Fp))) (s : ℕ → Ys → ℕ → Fp) (k : ℕ) (ys : Ys) : ℕ → Fp
  | 0 => coinGn b (resultOf K) + (coinGate b p k).val
  | j + 1 => hotEnd (s k ys) j

theorem zipWith_left {α β γ : Type} (f : α → γ) : ∀ (l : List α) (r : List β), r.length = l.length →
    List.zipWith (fun a _ => f a) l r = l.map f
  | [], _, _ => by simp
  | a :: l, [], h => by simp at h
  | a :: l, b :: r, h => by simp only [List.zipWith_cons_cons, List.map_cons, zipWith_left f l r (by simpa using h)]
theorem products_boards {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {c : List (Relation Fp)} (h : Boards pts ys m m' c) :
    m'.products = m.products + (c.map (·.pairs.length)).sum := by
  have e := congrArg (fun l : List (List (Fp × Fp) × Fp) => (l.map (·.1.length)).sum) h.1
  simp only [board, List.map_map, List.map_append, List.sum_append] at e
  simp only [Prog.products]
  have e1 : ∀ x : Prog, (x.claims.map (·.pairs.length)) = x.claims.map ((fun z => z.1.length) ∘
      fun c => (c.pairs.map fun p => (x.val ys p.1, x.val ys p.2), x.added ys c)) := fun x => by simp [Function.comp_def]
  rw [e1 m', e1 m, e]
  congr 1
  rw [List.map_zipWith]
  exact congrArg List.sum (zipWith_left (fun c : Relation Fp => c.pairs.length) c _ (masks_length (pts := pts) c m.taken))

def TieOne (pts : Bool → ℕ → Fp) (c : program.Program) (m : Prog) (b : ℕ → Fp) (p : Ys → ℕ → Fp) (K : Ys → List (List (Fp × Fp)))
    (s : ℕ → Ys → ℕ → Fp) (k : ℕ) (z : program.Masked × program.Program) : Prop :=
  ∃ m', Went pts c m z.2 m' 650 ∧ m'.taken false = m.taken false ∧ m'.taken true = m.taken true + 121 ∧
    m'.count = m.count + 121 ∧ m'.products = m.products ∧ Places z.1.masks (m.taken true, m.taken true + 121) ∧
    Places z.1.revealed (m.count, m.count + 121) ∧
    m'.Has (wv z.1.values) 121 (fun ys => below 121 fun j => pts true (m.taken true + j) + ys (m.count + j)) ∧
    ∀ ys, Steps pts ys m m' [maskedOpen true 121 [] (tieVals b (p ys) (K ys) s k ys)]
      [.done (below 121 fun j => pts true (m.taken true + j) + ys (m.count + j))]

theorem tie_one_bind {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (x : circuit.Coin) {B : ℕ} {b : ℕ → Fp}
    {K : Ys → List (List (Fp × Fp))} {s : ℕ → Ys → ℕ → Fp} (hb : CoinBits m x B b)
    (hK : ∀ ys, m.SegsAt ys (segsOf x.comparisons) (K ys)) (w : m.SegsFree (segsOf x.comparisons))
    (e : (segsOf x.comparisons).map (·.length) = List.replicate 15 1)
    (hs : CoinSets m x made2 s) (ws : CoinSetsFree m x made2) (k : Usize) (hk : k.val < 2) (p : Ys → ℕ → Fp)
    (pt : m.PreTake true 121) (hu : ∀ j < 121, m.first true + m.taken true + j ∉ m.used) (fit : m.Fits 650) (hc : m.Spare 121)
    {β : Type} (kk : program.Masked × program.Program → Result β) {Q : β → Prop} (hkk : ∀ z, TieOne pts c m b p K s k.val z → kk z ⦃ Q ⦄) :
    (do
      let (gn, c2) ← x.gn_gr c k
      let (hot, c3) ← x.hot c2 k
      let w ← program.Wires.run gn 1#usize
      let sl ← lift (Array.to_slice (Array.make 2#usize [w, hot]))
      let (both, c4) ← c3.concat sl
      let z ← c4.tie both
      kk z) ⦃ Q ⦄ := by
  refine spec_bind (gn_gr_spec h f hb (fun _ => 0) k hk hK w e (fit.mono (by norm_num))) fun z hz => ?_
  obtain ⟨gn, c2⟩ := z
  obtain ⟨m1, a1, wt1, v1⟩ := hz
  have g1 := a1.adds.grows
  refine spec_bind (hot_spec a1.is a1.adds.fine (fun j hj => (hs j hj).grows g1) (fun j hj => (ws j hj).grows (hs j hj) g1) k hk
    (Fits.after (fit.mono (by norm_num)) g1)) fun z hz => ?_
  obtain ⟨hot, c3⟩ := z
  obtain ⟨m2, a2, hh⟩ := hz
  have g2 := a2.adds.grows
  have hrun : m2.Has (Wv.run gn.val 1) 1 (fun ys _ => coinGn b (resultOf (K ys)) + (coinGate b (fun _ => 0) k.val).val) := by
    refine (show m1.Has (Wv.run gn.val 1) 1 _ from ⟨by simp [Wv.run], fun hl => absurd hl (by simp [Wv.run]), fun i hi => ?_⟩).grows g2
    rw [get_run, show i = 0 by omega, add_zero]; exact v1
  have rrun : ¬ m2.Waits (Wv.run gn.val 1) := fun ⟨i, hi, hw⟩ => by
    rw [get_run, show i = 0 by simp [Wv.run] at hi; omega, add_zero, (g2.old gn.val v1.1).1] at hw; rw [wt1] at hw; exact Bool.false_ne_true hw
  step with Wires.run_spec c3 gn 1#usize (by decide) as ⟨wr, hwr⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (concat_spec a2.is (Array.to_slice (Array.make 2#usize [wr, hot])) [Wv.run gn.val 1, wv hot]
    (by simp [Array.to_slice, Array.make]; exact ⟨hwr, hh.isW c3⟩) (by simp; exact ⟨hrun.made, hh.has.made⟩) ?_) fun z hz => ?_
  · unfold PreList; simp [Wv.all, Wv.run, hh.has.len]
    have := fit.2; have := g1.lists.2; have := g2.lists.2; omega
  obtain ⟨both, c4⟩ := z
  obtain ⟨is4, iw4, ex4⟩ := hz
  set l : List Wv := [Wv.run gn.val 1, wv hot] with hl
  have ad := concat_adds a2.adds.fine l
  have hx : (m2.concat l).2.Has (m2.concat l).1 121 (fun ys i => tieVals b (p ys) (K ys) s k.val ys i) :=
    (concat_two hrun hh.has).congr fun ys i hi => by
      cases i with
      | zero => rfl
      | succ j => simp [tieVals]
  have rd := concat_ready (m := m2) (l := l) (by simp [hl]; exact ⟨rrun, hh.ready⟩)
  have q3 := (a1.adds.quiet.trans a2.adds.quiet).trans ad.quiet
  have g3 := (g1.trans g2).trans ad.grows
  have ln : (m2.concat l).1.len = 121 := hx.len
  have tk3 : (m2.concat l).2.taken = m.taken := q3.2
  have pt3 : (m2.concat l).2.PreTake true 121 := by
    unfold PreTake at pt ⊢; rw [tk3, g3.same.2.2.1]; exact pt
  have hu3 : ∀ j < (m2.concat l).1.len, (m2.concat l).2.first true + (m2.concat l).2.taken true + j ∉ (m2.concat l).2.used := by
    intro j hj hm
    rw [tk3, g3.first] at hm
    rcases g3.used _ hm with a | ⟨b', j', j1, j2, -⟩
    · exact hu j (by omega) a
    · rw [tk3] at j2; omega
  have wires3 := g3.wires.2
  have sl : (l.map (·.len)).sum = 121 := by simp [hl, Wv.run, hh.has.len]
  rw [sl] at wires3
  refine spec_bind (tie_spec is4 iw4 (by rw [ln]; exact pt3) hu3 ⟨hx.made, rd⟩
    (by unfold PreNode; rw [ln]; have := fit.1; omega)
    (by rw [q3.count]; have := hc.1; omega)
    ⟨by rw [q3.count, ln]; have := hc.1; omega, by rw [q3.products]; have := hc.2; omega⟩) ?_
  rintro ⟨mk, c5⟩ ⟨is5, im5, ex5⟩
  apply hkk
  obtain ⟨tg, tf, tpl, thas, tst⟩ := tie_calls ad.fine pt3 hx
  have bd := (steps_one.1 (tst (fun _ => 0))).2.1
  have hfirst : (maskedOpen true 121 [] (tieVals b ((p (fun _ => 0))) (K (fun _ => 0)) s k.val (fun _ => 0))).first.length = 121 := by
    rw [maskedOpen, Program.first_map]; simp [openRelations, Program.first]
  obtain ⟨iw5, pm5, ps5⟩ := im5
  have hmask : ∀ x ∈ (maskedOpen true 121 [] (tieVals b ((p (fun _ => 0))) (K (fun _ => 0)) s k.val (fun _ => 0))).first,
      x.mask = some true := by
    rw [maskedOpen, Program.first_map]; simp [openRelations, Program.first]
  have htk := bd.2
  rw [masks_same hmask] at htk
  rw [tpl] at pm5 ps5
  refine ⟨_, (((a1.went.trans a2.went).trans ⟨is4, ex4, ad.grows, ad.fine⟩).trans ⟨is5, ex5, tg, tf⟩).mono
    (by rw [sl]; omega), ?_, ?_, ?_, ?_, by rw [tk3] at pm5; exact pm5, by rw [q3.count] at ps5; exact ps5, ?_, fun ys => ?_⟩
  · rw [congrFun htk false]; simp [tk3]
  · rw [congrFun htk true]; simp [tk3, hfirst]
  · rw [bd.count, hfirst, q3.count]
  · rw [products_boards bd, q3.products]
    rw [maskedOpen, Program.first_map]; simp [openRelations, Program.first, Function.comp_def]
  · rw [← iw5.1]; simpa [tk3, q3.count] using thas
  · simpa [tk3, q3.count] using (tst ys).before (q3.boards f g3)

theorem vec_index_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val] ⦄ := by
    step as ⟨x, hx⟩
    simpa using hx
  obtain ⟨x, e, hx⟩ := spec_imp_exists h
  rw [e, hx]

theorem ties_coin_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (v : alloc.vec.Vec circuit.Coin)
    (i : Usize) (hi : i.val < v.val.length) (B : ℕ) (b : ℕ → Fp) (p : Ys → ℕ → Fp) (K : Ys → List (List (Fp × Fp)))
    (s : ℕ → Ys → ℕ → Fp) (hb : CoinBits m v.val[i.val] B b)
    (hK : ∀ ys, m.SegsAt ys (segsOf v.val[i.val].comparisons) (K ys)) (w : m.SegsFree (segsOf v.val[i.val].comparisons))
    (e : (segsOf v.val[i.val].comparisons).map (·.length) = List.replicate 15 1)
    (hs : CoinSets m v.val[i.val] made2 s) (ws : CoinSetsFree m v.val[i.val] made2)
    (pt : m.PreTake true 242) (hu : ∀ k < 242, m.first true + m.taken true + k ∉ m.used) (fit : m.Fits 1300) (hc : m.Spare 242) (tied : alloc.vec.Vec (Option program.Masked)) (ht : tied.val.length + 2 ≤ Usize.max) :
    batch.Circuit.run_loop5_loop0 ⟨0#usize, CANDIDATES⟩ v c tied i ⦃ z => ∃ m', Went pts c m z.1 m' 1300 ∧
      m'.taken false = m.taken false ∧ m'.taken true = m.taken true + 242 ∧ m'.count = m.count + 242 ∧
      m'.products = m.products ∧ ∃ mks : List program.Masked, mks.length = 2 ∧ z.2.val = tied.val ++ mks.map some ∧
      (∀ k (hk : k < mks.length), Places mks[k].masks (m.taken true + 121 * k, m.taken true + 121 * k + 121) ∧
        Places mks[k].revealed (m.count + 121 * k, m.count + 121 * k + 121) ∧
        m'.Has (wv mks[k].values) 121 (fun ys => below 121 fun j => pts true (m.taken true + 121 * k + j) + ys (m.count + 121 * k + j))) ∧
      ∀ ys, Steps pts ys m m' [maskedOpen true 121 [] (tieVals b (p ys) (K ys) s 0 ys),
          maskedOpen true 121 [] (tieVals b (p ys) (K ys) s 1 ys)]
        [.done (below 121 fun j => pts true (m.taken true + j) + ys (m.count + j)),
          .done (below 121 fun j => pts true (m.taken true + 121 + j) + ys (m.count + 121 + j))] ⦄ := by
  unfold batch.Circuit.run_loop5_loop0
  refine Fips.range_loop _ 2 (fun k (z : program.Program × alloc.vec.Vec (Option program.Masked)) => ∃ m', Went pts c m z.1 m' (650 * k) ∧
      m'.taken false = m.taken false ∧ m'.taken true = m.taken true + 121 * k ∧ m'.count = m.count + 121 * k ∧
      m'.products = m.products ∧ ∃ mks : List program.Masked, mks.length = k ∧ z.2.val = tied.val ++ mks.map some ∧
      (∀ j (hj : j < mks.length), Places mks[j].masks (m.taken true + 121 * j, m.taken true + 121 * j + 121) ∧
        Places mks[j].revealed (m.count + 121 * j, m.count + 121 * j + 121) ∧
        m'.Has (wv mks[j].values) 121 (fun ys => below 121 fun t => pts true (m.taken true + 121 * j + t) + ys (m.count + 121 * j + t))) ∧
      ∀ ys, Steps pts ys m m' ((List.range k).map fun j => maskedOpen true 121 [] (tieVals b (p ys) (K ys) s j ys))
        ((List.range k).map fun j => .done (below 121 fun t => pts true (m.taken true + 121 * j + t) + ys (m.count + 121 * j + t))))
    _ _ _ (by unfold CANDIDATES; rfl) (by simp) ⟨m, ⟨h, .refl c, .refl m _, f⟩, rfl, by simp, by simp, rfl, [], rfl, by simp,
      fun _ h => absurd h (by simp), fun ys => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨c1, td⟩ hk enx ⟨m1, w1, tf1, tt1, n1, p1, mks, lm, etd, hmk, st⟩
    unfold batch.Circuit.run_loop5_loop0.body
    simp only [enx, bind_tc_ok, vec_index_eq v i hi]
    have g1 := w1.grows
    have hk2 : k.val < 2 := hk
    refine tie_one_bind w1.is w1.fine v.val[i.val] (hb.grows g1) (fun ys => (hK ys).grows g1) (w.grows g1) e
      (fun j hj => (hs j hj).grows g1) (fun j hj => (ws j hj).grows (hs j hj) g1) k hk2 p ?_ ?_ ?_ ?_ _ fun z hz => ?_
    · unfold PreTake at pt ⊢; rw [tt1, g1.same.2.2.1]; omega
    · intro j hj hm
      rw [g1.first, tt1] at hm
      rcases g1.used _ hm with a | ⟨b', j', j1, j2, ej⟩
      · exact hu (121 * k.val + j) (by omega) (by rwa [show m.first true + (m.taken true + 121 * k.val) + j =
          m.first true + m.taken true + (121 * k.val + j) by ring] at a)
      · cases b'
        · rw [tf1] at j2; omega
        · have : m.first true + (m.taken true + 121 * k.val) + j = m.first true + j' := ej
          rw [tt1] at j2; omega
    · exact Fits.after (fit.mono (show 650 * k.val + 650 ≤ 1300 by omega)) g1
    · exact ⟨by rw [n1]; have := hc.1; omega, by rw [p1]; have := hc.2; omega⟩
    obtain ⟨mk, c5⟩ := z
    obtain ⟨m2, w2, tf2, tt2, n2, p2, pm, ps, has2, st2⟩ := hz
    have hlen : td.val.length + 1 ≤ Usize.max := by
      have := congrArg List.length etd; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec td (some mk) hlen) fun td' htd => ?_
    refine ⟨_, rfl, m2, (w1.trans w2).mono (by ring_nf; omega), by rw [tf2, tf1], by rw [tt2, tt1]; ring,
      by rw [n2, n1]; ring, by rw [p2, p1], mks ++ [mk], by simp [lm], by simp [htd, etd], fun j hj => ?_, fun ys => ?_⟩
    · rw [List.getElem_append]
      split
      · obtain ⟨a1, a2, a3⟩ := hmk j (by assumption)
        exact ⟨a1, a2, a3.grows w2.grows⟩
      · have : j = mks.length := by simp at hj; omega
        subst this
        simp only [List.getElem_singleton]
        rw [lm]; rw [tt1] at pm; rw [n1] at ps; rw [tt1, n1] at has2
        refine ⟨by simpa [add_assoc] using pm, by simpa [add_assoc] using ps, has2.congr fun ys t ht => ?_⟩
        simp only [below, add_assoc]
    · rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.map_append, List.map_append]
      have s2 := st2 ys
      rw [tt1, n1] at s2
      simpa [add_assoc] using (st ys).append s2
  · rintro it ⟨c1, td⟩ enx h'
    unfold batch.Circuit.run_loop5_loop0.body
    simp only [enx, bind_tc_ok]
    obtain ⟨m1, w1, tf1, tt1, n1, p1, mks, lm, etd, hmk, st⟩ := h'
    refine (spec_ok _).2 ⟨_, rfl, m1, w1, tf1, tt1, n1, p1, mks, lm, etd, fun j hj => ?_, fun ys => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hmk j hj
      exact ⟨a1, a2, a3⟩
    · have := st ys
      simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, mul_zero, add_zero, mul_one] at this
      exact this

end Refine.MoulinMajorityFull.Batch
