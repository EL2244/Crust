import Refine.MoulinMajorityFull.Proof.PackedProgReadyCount
import Refine.MoulinMajorityFull.Proof.PackedRunCoinLast
import Refine.MoulinMajorityFull.Proof.PackedRunCoinTie
import MoulinMajority.Proof.PostPut
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G}
  {m₀ ms : Prog} {c₀ : packed.program.Packed}

structure Due11 (t : MoulinMajority.Task G) (seat keeps : Bool) (V : Dealt) (vq : ℕ → Fq) (cov : ℕ → Fp) (γ : ℕ → Broadcast G)
    (c₀ : packed.program.Packed) (m₀ ms : Prog) (c : packed.program.Packed) (m : Prog) (coins : List circuit.Coin) (tied : List Usize) : Prop where
  is : Packed.Is c t seat keeps V vq cov γ 11 m ms
  boards : Boardable c t seat V γ 11 m
  grows : m₀.Grows m (2 ^ 20) ∧ Moves m₀ m 0 (244 * attemptGroups t) 0
  same : Same c₀ c
  kinds : ∀ e ∈ c.named.val.drop c.next.val, e.2.1.kind = .Tie
  lens : ∃ l, l.sum = placesTo t 11 ∧ lensOf c.wide = l ++ List.replicate (attemptGroups t) 2 ++ List.replicate (2 * attemptGroups t) 121
  bounds : coins.length = attemptGroups t ∧ ∀ g (hg : g < coins.length), coins[g].bounds.val = placesTo t 11 + 2 * g
  outs : tied.length = 2 * attemptGroups t ∧ ∀ k (hk : k < tied.length), ∃ e ∈ c.named.val, e.1.val = placesTo t 11 + (2 * attemptGroups t + 121 * k) ∧
    e.2.1.kind = .Tie ∧ e.2.1.covers.val.length = 121 ∧ outNumber e.2.2 = some tied[k].val
  last : ∃ b p lt hot, Follows t V 11 (coinsLast (attemptGroups t) b p lt hot)

theorem ties_zero (h : Packed.Is c₀ t seat keeps V vq cov γ 11 m₀ ms) (hn : c₀.next.val = c₀.named.val.length) : c₀.ties.val = 0 := by
  have b := h.boarded
  rw [hn, List.take_length] at b
  have f := flat_count c₀.reveals.val .Tie
  have z : ((Packed.roundsTo t (γ 3) 11).filter fun x => x.1 = .Tie).length = 0 := by
    rw [Packed.roundsTo, List.filter_flatMap, List.length_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range'_1.1 he
    rw [Packed.round_ties, if_neg (by omega)]
  rw [h.shows, z] at f
  rw [h.ties]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨he, hk⟩ := List.mem_filter.1 he
  have : (e.1.val, e.2.1) ∈ Packed.placed 0 c₀.reveals.val := (List.mem_filter.1 (b ▸ List.mem_map_of_mem he)).1
  have : e.2.1 ∈ c₀.reveals.val := placed_snd 0 c₀.reveals.val ▸ List.mem_map_of_mem (f := (·.2)) this
  exact List.sum_eq_zero_iff.1 f.symm _ (List.mem_map_of_mem (List.mem_filter.2 ⟨this, hk⟩))
theorem outs_few {n} (h : Packed.Is c₀ t seat keeps V vq cov γ n m₀ ms) : c₀.outs.val.length ≤ m₀.count := by
  have a := congrArg List.length h.named.2.2.2.2.2
  rw [List.length_range] at a
  have b : (c₀.named.val.map (·.1.val)).length ≤ (List.range m₀.count).length :=
    (List.Nodup.subperm (h.named.2.1.imp Nat.ne_of_lt) fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := h.inWide e he
      exact List.mem_range.2 (by omega)).length_le
  rw [List.length_map, List.length_range] at b
  exact a ▸ (List.length_filterMap_le ..).trans b

theorem eleven_bind (ht : Ok t) (fl : packed.prepare.Flow) (h : Packed.Is fl.packed t seat keeps V vq cov γ 11 m₀ ms)
    (hn : fl.packed.next.val = fl.packed.named.val.length) (hc : m₀.count = placesTo t 11) (cs : Slice circuit.Coin)
    (hx : CoinsAt t V 11 m₀ cs.val) (fit : m₀.Fits (2 ^ 21)) (sp : m₀.Spare (2 ^ 20)) {tied : alloc.vec.Vec Usize} (he : tied.val = [])
    {β : Type} (kk : Slice circuit.Coin → packed.prepare.Flow × alloc.vec.Vec Usize → Result β) {Q : β → Prop}
    (hkk : ∀ cs' z m, z.1 = { fl with packed := z.1.packed } → Due11 t seat keeps V vq cov γ fl.packed m₀ ms z.1.packed m cs'.val z.2.val →
      kk cs' z ⦃ Q ⦄) :
    (do
      let (flow2, coins2) ← coin_rounds_loop1 ⟨0#usize, Slice.len cs⟩ fl cs
      let z ← coin_rounds_loop2 ⟨0#usize, Slice.len coins2⟩ flow2 coins2 tied
      kk coins2 z) ⦃ Q ⦄ := by
  obtain ⟨l, b, p, L, s, hx, hf⟩ := hx
  have T := ht.facts.T_le
  have sg (i) (hi : i < cs.val.length) := (if_neg (show 11 ≠ 6 by omega)) ▸ (hx i hi).segs
  unfold coin_rounds_loop1
  refine spec_bind (each_coin (D := ℕ) (pts := ptsW t V) (fun f : packed.prepare.Flow => f.packed.wide)
    (fun f c => { f with packed := { f.packed with wide := c } }) (fun _ _ => rfl) (fun _ _ _ => rfl) fl rfl
    (fun x c => circuit.Coin.impl.bounds x c) _ (fun _ _ _ _ _ e => by
      show coin_rounds_loop1.body _ _ _ = _
      unfold coin_rounds_loop1.body; simp only [e, bind_tc_ok]; rfl)
    (fun _ _ _ e => by
      show coin_rounds_loop1.body _ _ _ = _
      unfold coin_rounds_loop1.body; simp only [e, bind_tc_ok]; rfl) h.wide.1 h.wide.2.1 cs 0 2 0 2
    (fun _ i x d => d = m₀.count + 2 * i ∧ ∀ hi : i < cs.val.length, x = { cs.val[i] with bounds := x.bounds } ∧ x.bounds.val = d)
    (fun _ _ _ _ _ _ h _ => h) (fun i ys => [reveal 2 [] fun k => resultOf (L i ys) (13 + k)])
    (fun d ys => [.done (below 2 (after d ys))]) (fun i c => lensOf c = lensOf fl.packed.wide ++ List.replicate i 2) (List.append_nil _).symm
    fun i hi c1 m1 j1 w mv => ?_) ?_
  · obtain ⟨⟨x', c2⟩, ez, m2, a1, a2, a3, a4, a5, a6, a7⟩ := spec_imp_exists (bounds_spec w.is w.fine (fun ys => ((sg i hi).2.1 ys).grows w.grows)
      ((sg i hi).2.2.grows w.grows) (sg i hi).1 (Fits.after (fit.mono (by omega)) w.grows)
      ⟨by have := sp.1; rw [mv.2.2.1]; omega, by have := sp.2; rw [mv.2.2.2]; omega⟩)
    have rc := bounds_records ez w.is a1.is a1.ext a3
    rw [ez]
    exact (spec_ok _).2 ⟨by rw [rc, j1, List.replicate_succ', List.append_assoc], m2, m1.count, a1,
      ⟨congrFun a2 false, congrFun a2 true, a3, a4⟩, ⟨mv.2.2.1, fun _ => ⟨a5, a6⟩⟩, fun ys => (a7 ys).tell rfl⟩
  rintro ⟨f2, cs2⟩ ⟨⟨e2, j2⟩, m1, d, w1, mv1, l2, d2, st⟩
  dsimp only at e2 j2 w1 l2 d2
  rw [l] at j2 w1 mv1 l2 st
  have i1 : Packed.Is f2.packed t seat keeps V vq cov γ 11 m1 ms := by rw [e2]; exact h.went w1
  have ld1 := landed_of h.wide.1 w1.is w1.ext.2.2.1 i1.records.1 w1.grows.same.2.2.2.1
  have c1 : m1.count = placesTo t 11 + 2 * attemptGroups t := by rw [mv1.2.2.1, hc]
  have nm : f2.packed.named = fl.packed.named ∧ f2.packed.next = fl.packed.next ∧ Same fl.packed f2.packed := by
    rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx2 (i) (hi : i < cs2.val.length) : CoinAt 11 m1 cs2.val[i] (b i) (p i) (L i) (s i) := by
    obtain ⟨⟨B, a1⟩, ⟨Q, a2, a3⟩, a4, a5⟩ := (hx i (by omega)).grows w1.grows
    rw [((d2 i hi).2 (by omega)).1]
    exact ⟨⟨B, a1.numbers, a1.noise, a1.candidates, a1.has, a1.ready⟩, ⟨Q, ⟨a2.parts, a2.has⟩, a3⟩, a4, a5⟩
  refine spec_bind (ties_spec ht f2 i1 (ties_zero i1 (by rw [nm.1, nm.2.1, hn])) cs2 l2 hx2 (Fits.after (fit.mono (by omega)) w1.grows)
    ⟨by have := sp.1; omega, by have := sp.2; rw [mv1.2.2.2]; omega⟩ ((outs_few i1).trans (by have := sp.1; omega)) he) ?_
  rintro z ⟨e3, m, hT⟩
  have sum0 : (lensOf fl.packed.wide).sum = placesTo t 11 := (lens_sum h.wide.1).trans hc
  have cnt : m.count = placesTo t 11 + 244 * attemptGroups t := by rw [hT.moves.2.2.1, c1]; ring
  have drop : (z.1.packed.named.val.drop z.1.packed.next.val).map nameOf = (List.range (2 * attemptGroups t)).map fun k =>
      (m1.count + 121 * k, .Tie, (List.range 121).map fun i => tieBase t + 121 * k + i) := by
    rw [List.map_drop, hT.named.2, hT.same.1.next, nm.2.1, hn, nm.1, List.drop_left' (by simp)]
  have mem (e) (he : e ∈ z.1.packed.named.val.drop z.1.packed.next.val) : ∃ k < 2 * attemptGroups t, e.1.val = m1.count + 121 * k ∧
      e.2.1.kind = .Tie ∧ e.2.1.covers.val.map (·.val) = (List.range 121).map fun i => tieBase t + 121 * k + i := by
    obtain ⟨k, hk, e⟩ := List.mem_map.1 (drop ▸ List.mem_map_of_mem (f := nameOf) he)
    simp only [nameOf, Prod.mk.injEq] at e
    exact ⟨k, List.mem_range.1 hk, e.1.symm, e.2.1.symm, e.2.2.symm⟩
  have lens : lensOf z.1.packed.wide = lensOf fl.packed.wide ++ List.replicate (attemptGroups t) 2 ++ List.replicate (2 * attemptGroups t) 121 := by
    rw [hT.lens, j2]
  have last (ys : Ys) := left_last (K := attemptGroups t) (b := b) (p := (p · ys)) (L · ys) fun i k => s i k ys
  refine hkk cs2 z m (by rw [e3, e2]) ⟨hT.is, ⟨fun ys => ?_, by rw [cnt, hT.is.places.2.1, shown_11], fun e he => ?_, fun j hj hN => ?_⟩,
    ⟨(w1.grows.trans hT.grows).mono (by omega), by rw [hT.moves.1, mv1.1]; omega, hT.moves.2.1.trans mv1.2.1, by rw [cnt, hc],
      by rw [hT.moves.2.2.2, mv1.2.2.2]; omega⟩, ⟨hT.same.1.layout.trans nm.2.2.layout, hT.same.1.summed.trans nm.2.2.summed,
      hT.same.1.next.trans nm.2.2.next, hT.same.1.reads.trans nm.2.2.reads, hT.same.1.shows.trans nm.2.2.shows,
      hT.same.1.outputs.trans nm.2.2.outputs⟩, fun e he => (mem e he).choose_spec.2.2.1, ⟨_, sum0, lens⟩,
    ⟨l2, fun g hg => by rw [((d2 g hg).2 (by omega)).2, (d2 g hg).1, hc]⟩, ⟨hT.outs.1, fun k hk => ?_⟩, ?_⟩
  · generalize m.path ys = y
    obtain ⟨hot, e, hh⟩ := last y
    have len15 (i) (hi : i < attemptGroups t) : (L i y).length = 15 := by
      have := congrArg List.length (sg i (by omega)).1
      rw [← ((sg i (by omega)).2.1 y).length_eq, ← List.length_map (f := List.length), this]; rfl
    have res (i) (hi : i < attemptGroups t) (u) (hu : u < 15) : resultOf (rowsOf (attemptGroups t) (L · y)) (15 * i + u) = resultOf (L i y) u := by
      rw [resultOf, rowsOf, getD_parts len15 hi hu]; rfl
    rw [shows_last ht (e ▸ hf y), last_facts.2.1, hT.board, (st y).2.1.1, List.append_assoc, List.drop_left' (by
      rw [Prog.board, List.length_map, hT.is.places.2.1]; exact hc)]
    refine congrArg₂ _ ?_ (rowsOf_congr fun k hk => List.map_congr_left fun j _ => congrArg _ ?_)
    · rw [masks_same (o := none) (by
        intro x hx
        obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
        obtain rfl := List.mem_singleton.1 hq
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rfl), range_mul, rowsOf, List.flatMap_assoc]
      have zw (c : List (Relation Fp)) : List.zipWith (fun c r => (c.pairs, c.v - r)) c ((List.range c.length).map fun i =>
          (none : Option Bool).elim (0 : Fp) fun b => ptsW t V b (m₀.taken b + i)) = c.map fun c => (c.pairs, c.v) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [zw, List.map_flatMap]
      refine List.flatMap_congr fun i hi => ?_
      have hi := List.mem_range.1 hi
      simp only [List.flatMap_singleton, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, List.range_succ, List.range_zero,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega,
        add_assoc, res i hi 13 (by omega), res i hi (13 + 1) (by omega), add_zero]
      rfl
    · cases j with
      | succ j => simp only [tieVal, coinTie, hh k hk]
      | zero =>
        simp only [tieVal, coinTie, coinGn, after]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun u hu => ?_) rfl) rfl
        rw [res _ (by omega) u (by have := Finset.mem_range.1 hu; omega)]
  · obtain ⟨k, hk, a1, a2, a3⟩ := mem e he
    have ln : e.2.1.covers.val.length = 121 := by simpa using congrArg List.length a3
    refine ⟨2 * attemptGroups t + 121 * k, by rw [a1, c1, add_assoc], fun x hx => ⟨.inr (.inr ⟨rfl, by omega⟩), ?_, ?_⟩,
      (lensOf fl.packed.wide).length + attemptGroups t + k, ?_, ?_, ?_⟩
    · rw [a2, kindAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, by omega⟩]
    · have := congrArg (·[x]?) a3
      simp only [List.getElem?_map, List.getElem?_eq_getElem hx, List.getElem?_range (ln ▸ hx), Option.map_some, Option.some.injEq] at this
      rw [List.getD_eq_getElem _ _ hx, this, coverOf, if_neg (by omega), if_pos (.inr ⟨rfl, by omega⟩), tiedOf]
      simp only [tieBase, show (11 : ℕ) ≠ 6 by omega, if_false]; omega
    · have := h.wide.1.landed.1
      rw [hT.same.2.1, ld1, lensOf, List.length_map]; omega
    · rw [recStart, List.map_take, ← lensOf, lens, List.take_append, List.take_of_length_le (by simp), List.sum_append, List.sum_append,
        sum0, a1, c1]
      simp [min_eq_left hk.le]; ring
    · rw [← List.getElem?_map, ← lensOf, lens, List.getElem?_append_right (by simp), ln]
      simp [hk]
  · have hj' : 2 * attemptGroups t ≤ j := by
      rcases hN with h | h | h
      · omega
      · simp [Packed.ahead] at h
      · exact h.2
    rw [shown_11] at hj
    have : (m1.count + 121 * ((j - 2 * attemptGroups t) / 121), packed.reveal.Kind.Tie, (List.range 121).map fun i =>
        tieBase t + 121 * ((j - 2 * attemptGroups t) / 121) + i) ∈ (z.1.packed.named.val.drop z.1.packed.next.val).map nameOf :=
      drop ▸ List.mem_map_of_mem (List.mem_range.2 (by omega))
    obtain ⟨e, he, a⟩ := List.mem_map.1 this
    simp only [nameOf, Prod.mk.injEq] at a
    have ln : e.2.1.covers.val.length = 121 := by simpa using congrArg List.length a.2.2
    exact ⟨e, he, by rw [a.1, c1]; omega, by rw [a.1, c1, ln]; omega⟩
  · obtain ⟨e, he, a1, a⟩ := hT.outs.2 k hk
    exact ⟨e, he, by rw [a1, c1, add_assoc], a⟩
  · obtain ⟨hot, e, -⟩ := last 0
    exact ⟨_, _, _, hot, e ▸ hf 0⟩
end Refine.MoulinMajorityFull.PackedRun
