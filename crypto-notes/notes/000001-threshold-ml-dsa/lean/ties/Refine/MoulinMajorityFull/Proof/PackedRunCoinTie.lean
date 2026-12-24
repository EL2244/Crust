import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PackedProgTie
import Refine.MoulinMajorityFull.Proof.PackedRunCoinRec
import Refine.MoulinMajorityFull.Proof.PackedRunCoinRound
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G}
  {m₀ ms : Prog} {c₀ : packed.program.Packed}

def tieVal (b : ℕ → Fp) (L : List (List (Fp × Fp))) (s : ℕ → ℕ → Fp) (k : ℕ) : ℕ → Fp
  | 0 => coinGn b (resultOf L) + (coinGate b 0 k).val
  | j + 1 => hotEnd (s k) j
def nameOf (e : Usize × Reveal × packed.program.Ends) : ℕ × Kind × List ℕ :=
  (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))
def tieBase (t : MoulinMajority.Task G) : ℕ := Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates
structure Tied (t : MoulinMajority.Task G) (seat keeps : Bool) (V : Dealt) (vq : ℕ → Fq) (cov : ℕ → Fp) (γ : ℕ → Broadcast G)
    (c₀ : packed.program.Packed) (m₀ ms : Prog) (u : Ys → ℕ → ℕ → Fp) (j : ℕ) (c : packed.program.Packed) (m : Prog) (tied : List Usize) : Prop where
  is : Packed.Is c t seat keeps V vq cov γ 11 m ms
  grows : m₀.Grows m (650 * j)
  moves : Moves m₀ m 0 (121 * j) 0
  board : ∀ ys, m.board ys = m₀.board ys ++ rowsOf j fun k => (List.range 121).map fun i => ([], u ys k i)
  same : Same c₀ c ∧ c.wide.received = c₀.wide.received ∧ c.ties.val = 121 * j ∧ c.outs.val.length = c₀.outs.val.length + j
  lens : lensOf c.wide = lensOf c₀.wide ++ List.replicate j 121
  named : c₀.named.val <+: c.named.val ∧ c.named.val.map nameOf = c₀.named.val.map nameOf ++
    (List.range j).map fun k => (m₀.count + 121 * k, .Tie, (List.range 121).map fun i => tieBase t + 121 * k + i)
  outs : tied.length = j ∧ ∀ k (hk : k < tied.length), ∃ e ∈ c.named.val, e.1.val = m₀.count + 121 * k ∧ e.2.1.kind = .Tie ∧
    e.2.1.covers.val.length = 121 ∧ outNumber e.2.2 = some tied[k].val

theorem ties_eq {c : packed.program.Packed} {n m} (h : Packed.Is c t seat keeps V vq cov γ n m ms) :
    c.ties.val = (((c.named.val.map nameOf).filter fun e => e.2.1 = .Tie).map (·.2.2.length)).sum := by
  rw [h.ties, List.filter_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun e _ => by simp [nameOf])

theorem tie_step (ht : Ok t) {u : Ys → ℕ → ℕ → Fp} {j : ℕ} {c m tied} (h : Tied t seat keeps V vq cov γ c₀ m₀ ms u j c m tied)
    (hj : j < 2 * attemptGroups t) {x : circuit.Coin} {b p L s} (hx : CoinAt 11 m₀ x b p L s) (k : Usize) (hk : k.val < 2)
    (hu : ∀ ys, u ys j = tieVal b (L ys) (s · ys) k.val) (fit : m₀.Fits (2 ^ 20)) (sp : m₀.Spare (2 ^ 19)) (ho : c₀.outs.val.length ≤ 2 ^ 31)
    {β : Type} (kk : Usize × packed.program.Packed → Result β) {Q : β → Prop}
    (hkk : ∀ z m', Tied t seat keeps V vq cov γ c₀ m₀ ms u (j + 1) z.2 m' (tied ++ [z.1]) → kk z ⦃ Q ⦄) :
    (do
      let (gn, c2) ← x.gn_gr c.wide k
      let (hot, c3) ← x.hot c2 k
      let w ← program.Wires.run gn 1#usize
      let sl ← Std.lift (Array.to_slice (Array.make 2#usize [w, hot]))
      let (both, c4) ← c3.concat sl
      let z ← packed.program.Packed.tie { c with wide := c4 } both
      kk z) ⦃ Q ⦄ := by
  have T := ht.facts.T_le
  have hx := hx.grows h.grows
  obtain ⟨B, hb⟩ := hx.bits
  have sg := hx.segs
  rw [if_neg (by omega)] at sg
  have st := hx.sets (by omega)
  rw [if_neg (by omega)] at st
  have fit : m.Fits 650 := Fits.after (fit.mono (by omega)) h.grows
  refine spec_bind (gn_gr_spec h.is.wide.1 h.is.wide.2.1 hb 0 k hk sg.2.1 sg.2.2 sg.1 (fit.mono (by norm_num))) fun z hz => ?_
  obtain ⟨gn, c2⟩ := z
  obtain ⟨m1, a1, wt1, v1⟩ := hz
  have g1 := a1.adds.grows
  refine spec_bind (hot_spec a1.is a1.adds.fine (fun j hj => (st.1 j hj).grows g1) (fun j hj => (st.2 j hj).grows (st.1 j hj) g1) k hk
    (Fits.after (fit.mono (by norm_num)) g1)) fun z hz => ?_
  obtain ⟨hot, c3⟩ := z
  obtain ⟨m2, a2, hh⟩ := hz
  have g2 := a2.adds.grows
  have hrun : m2.Has (Wv.run gn.val 1) 1 (fun ys _ => coinGn b (resultOf (L ys)) + (coinGate b 0 k.val).val) := by
    refine (show m1.Has (Wv.run gn.val 1) 1 _ from ⟨by simp [Wv.run], fun hl => absurd hl (by simp [Wv.run]), fun i hi => ?_⟩).grows g2
    rw [get_run, show i = 0 by omega, add_zero]; exact v1
  have rrun : ¬ m2.Waits (Wv.run gn.val 1) := fun ⟨i, hi, hw⟩ => by
    rw [get_run, show i = 0 by simp [Wv.run] at hi; omega, add_zero, (g2.old gn.val v1.1).1] at hw; rw [wt1] at hw; exact Bool.false_ne_true hw
  step with Wires.run_spec c3 gn 1#usize (by decide) as ⟨wr, hwr⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (concat_spec a2.is (Array.to_slice (Array.make 2#usize [wr, hot])) [Wv.run gn.val 1, wv hot]
    (by simp [Array.to_slice, Array.make]; exact ⟨hwr, hh.isW c3⟩) (by simp; exact ⟨hrun.made, hh.has.made⟩) ?_) fun z hz => ?_
  · unfold PreList; simp [Wv.all, Wv.run, hh.has.len]
    have := fit.2; have := g1.lists.2; have := g2.lists.2; omega
  obtain ⟨both, c4⟩ := z
  obtain ⟨is4, iw4, ex4⟩ := hz
  set l : List Wv := [Wv.run gn.val 1, wv hot] with hl
  have ad := concat_adds a2.adds.fine l
  have has : (m2.concat l).2.Has (m2.concat l).1 121 (fun ys i => u ys j i) :=
    (concat_two hrun hh.has).congr fun ys i hi => by
      rw [hu]
      cases i with
      | zero => rfl
      | succ j => simp [tieVal]
  have rd := concat_ready (m := m2) (l := l) (by simp [hl]; exact ⟨rrun, hh.ready⟩)
  have ads := (a1.adds.trans a2.adds).trans ad
  have sl : (l.map (·.len)).sum = 121 := by simp [hl, Wv.run, hh.has.len]
  rw [sl] at ads
  have ex := (a1.ext.trans a2.ext).trans ex4
  have i4 := h.is.went ⟨is4, ex, ads.grows, ads.fine⟩
  have rec4 := same_records h.is.wide.1 is4 ex h.is.records.1 ads.quiet.count
  have ld4 := landed_of h.is.wide.1 is4 ex.2.2.1 i4.records.1 ads.grows.same.2.2.2.1
  have room : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ Packed.width t * Packed.tied t := ht.facts.rests.2.2.2.2.1
  obtain ⟨sm, ld, ti, ou⟩ := h.same
  have big : 2 ^ 32 ≤ Usize.size := by scalar_tac
  refine spec_bind (Packed.tie_spec i4 iw4 (by rw [has.len, mul_add]; show _ + c.ties.val + _ ≤ _; omega)
    ⟨⟨(none_ready _).1, (none_ready _).1, has.made, (none_ready _).2, (none_ready _).2, rd⟩, by rw [has.len]; omega,
      by show c.outs.val.length + 1 < _; omega, by rw [has.len, ads.quiet.count, h.moves.2.2.1]; have := sp.1; omega,
      by rw [ads.quiet.products, h.moves.2.2.2]; have := sp.2; omega⟩) ?_
  rintro z ⟨i5, -, g5, s5, o5, ⟨r, r1, r2, r3⟩, ⟨n1, n2⟩, n3, n4⟩
  obtain ⟨-, -, -, bd⟩ := shows_calls ads.fine has
  have cnt : (m2.concat l).2.count = m₀.count + 121 * j := ads.quiet.count.trans h.moves.2.2.1
  have n1 : z.2.named.val.map nameOf = c.named.val.map nameOf ++
      [(m₀.count + 121 * j, .Tie, (List.range 121).map fun i => tieBase t + 121 * j + i)] := by
    rw [← cnt, ← ti, ← has.len]; exact n1
  refine hkk z _ ⟨i5, ((h.grows.trans ads.grows).trans g5).mono (by omega), ⟨?_, ?_, ?_, ?_⟩, fun ys => ?_,
    ⟨⟨s5.layout.trans sm.layout, s5.summed.trans sm.summed, s5.next.trans sm.next, s5.reads.trans sm.reads, s5.shows.trans sm.shows,
      s5.outputs.trans sm.outputs⟩, r3.trans (ld4.trans ld), ?_, by rw [o5]; show c.outs.val.length + 1 = _; omega⟩, ?_,
    ⟨h.named.1.trans n2, by rw [n1, h.named.2, List.range_succ (n := j), List.map_append, List.append_assoc]; rfl⟩, by simp [h.outs.1], fun q hq => ?_⟩
  · exact (congrFun ads.quiet.2 false).trans h.moves.1
  · exact (congrFun ads.quiet.2 true).trans h.moves.2.1
  · rw [(bd 0).count, cnt]; simp [lanesOf]; ring
  · rw [← h.moves.2.2.2, ← ads.quiet.products]; simp [Prog.shows, Prog.claim, Prog.products, Function.comp_def]
  · rw [(bd ys).1, less_lanes, ((ads.boards h.is.wide.2.1 ys).1.trans (List.append_nil _)), h.board, rowsOf_succ, List.append_assoc]
    simp
  · rw [ties_eq i5, n1, List.filter_append, List.map_append, List.sum_append, ← ties_eq h.is, ti]; simp; ring
  · rw [lensOf, r1, List.map_append, show ({ c with wide := c4 } : packed.program.Packed).wide.claims.val = _ from rec4, ← lensOf, h.lens,
      List.replicate_succ', List.append_assoc]
    simp [r2, has.len]
  · by_cases cq : q < tied.length
    · obtain ⟨e, he, a⟩ := h.outs.2 q cq
      exact ⟨e, n2.subset he, by rwa [List.getElem_append_left cq]⟩
    · have eq : q = j := by have := h.outs.1; simp at hq; omega
      obtain ⟨e, he, a⟩ := Option.bind_eq_some_iff.1 n3
      have := congrArg List.getLast? n1
      rw [List.getLast?_map, he, List.getLast?_concat] at this
      simp only [Option.map_some, Option.some.injEq, nameOf, Prod.mk.injEq] at this
      refine ⟨e, List.mem_of_getLast? he, eq ▸ this.1, this.2.1, by simpa using congrArg List.length this.2.2, ?_⟩
      rw [List.getElem_append_right (by omega), a]; simp [n4]

theorem ties_spec (ht : Ok t) (fl : packed.prepare.Flow) (h : Packed.Is fl.packed t seat keeps V vq cov γ 11 m₀ ms) (h0 : fl.packed.ties.val = 0)
    (cs : Slice circuit.Coin) (hl : cs.val.length = attemptGroups t) {b : ℕ → ℕ → Fp} {p : ℕ → Ys → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))} {s : ℕ → ℕ → Ys → ℕ → Fp}
    (hx : ∀ i (hi : i < cs.val.length), CoinAt 11 m₀ cs.val[i] (b i) (p i) (L i) (s i)) (fit : m₀.Fits (2 ^ 20)) (sp : m₀.Spare (2 ^ 19))
    (ho : fl.packed.outs.val.length ≤ 2 ^ 31) {tied : alloc.vec.Vec Usize} (he : tied.val = []) :
    coin_rounds_loop2 ⟨0#usize, Slice.len cs⟩ fl cs tied ⦃ z => z.1 = { fl with packed := z.1.packed } ∧ ∃ m,
      Tied t seat keeps V vq cov γ fl.packed m₀ ms (fun ys k => tieVal (b (k / 2)) (L (k / 2) ys) (s (k / 2) · ys) (k % 2))
        (2 * attemptGroups t) z.1.packed m z.2.val ⦄ := by
  have T := ht.facts.T_le
  set u : Ys → ℕ → ℕ → Fp := fun ys k => tieVal (b (k / 2)) (L (k / 2) ys) (s (k / 2) · ys) (k % 2) with hu
  let I (j : ℕ) (z : packed.prepare.Flow × alloc.vec.Vec Usize) : Prop := z.1 = { fl with packed := z.1.packed } ∧
    ∃ m, Tied t seat keeps V vq cov γ fl.packed m₀ ms u j z.1.packed m z.2.val
  unfold coin_rounds_loop2
  refine Fips.range_loop _ (attemptGroups t) (fun g z => I (2 * g) z) _ _ _ (by simpa using hl) (by simp)
    ⟨rfl, m₀, h, .refl _ _, ⟨rfl, rfl, rfl, rfl⟩, fun _ => (List.append_nil _).symm, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, h0, rfl⟩,
      (List.append_nil _).symm, ⟨List.prefix_rfl, (List.append_nil _).symm⟩, by simp [he], fun k hk => by simp [he] at hk⟩ ?_ ?_
  · rintro g it it' ⟨f1, t1⟩ hg en hI
    unfold coin_rounds_loop2.body coin_rounds_loop2_loop0
    simp only [en, bind_tc_ok]
    refine spec_bind (Fips.range_loop _ 2 (fun k z => I (2 * g.val + k) z) (I (2 * (g.val + 1))) _ _ (by simp [dist.CANDIDATES]) (by simp) hI ?_ ?_)
      fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · rintro k it it' ⟨f2, t2⟩ hk en ⟨e2, m, hT⟩
      unfold coin_rounds_loop2_loop0.body
      simp only [en, bind_tc_ok]
      have hg' : g.val < cs.val.length := by omega
      have ix : Slice.index_usize cs g = ok cs.val[g.val] := by
        obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.index_usize_spec cs g hg'); rw [e, hy]
      simp only [ix, bind_tc_ok]
      refine tie_step ht hT (by omega) (hx g.val hg') k hk (fun ys => by
        rw [hu]; simp only [show (2 * g.val + k.val) / 2 = g.val by omega, show (2 * g.val + k.val) % 2 = k.val by omega]) fit sp ho _ ?_
      rintro ⟨i, p3⟩ m' hT'
      have := hT.outs.1
      step as ⟨t3, e3⟩
      exact ⟨_, rfl, by dsimp only at e2 ⊢; rw [e2], m', e3 ▸ hT'⟩
    · rintro it ⟨f2, t2⟩ en hI
      unfold coin_rounds_loop2_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro it ⟨f1, t1⟩ en hI
    unfold coin_rounds_loop2.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
end Refine.MoulinMajorityFull.PackedRun
