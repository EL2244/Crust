import Refine.MoulinMajorityFull.Proof.CircuitCoinParts
import Refine.MoulinMajorityFull.Proof.KeyMakingFiveLoops
import Refine.MoulinMajorityFull.Proof.KeyMakingVecSq
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open Moulin
open moulin_majority_full.key moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem round5_spec (h : Is c m) (f : m.Fine pts) (hw : ∀ w, m.wait w = false)
    {x : key.Fourth} {A e : ℕ → Fp} {sq : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hx : FourthAt m x e pv) (hs : SourcesAt m x A e sq)
    (tp : m.PreTake false 126) (fit : m.Fits 1000) (hq : m.count + 5758 < 2 ^ 31 ∧ m.products + 5758 < 2 ^ 32) :
    round5 c x ⦃ z c' => ∃ m' m1, ∃ K' : Ys → List (List (Fp × Fp)), Went pts c m c' m' 1000 ∧
      m'.taken false = m.taken false + 126 ∧ m'.taken true = m.taken true ∧ m'.count = m.count + 5758 ∧
      m'.products = m.products + 5758 ∧ m'.kept = m.kept ∧ Places z.1 (m.count, m.count + 5632) ∧
      (segsOf z.2).map (·.length) = List.replicate 6 11 ∧
      ∀ ys, m'.SegsAt ys (segsOf z.2) (K' ys) ∧
        Steps pts ys m m1 [reveal 5632 [(A, sq ys)] 0] [Program.done (below 5632 (after m.count ys))] ∧
        ∀ n, Steps pts ys m1 m' (((List.range 6).map fun i => (candNum e i (pv i ys)).segments P).map (mergeRounds (n + 1)))
          ((K' ys).map (mergeRounds n)) ⦄ := by
  unfold round5
  have kt : KEY_TRITS.val = 5632 := by simp [KEY_TRITS]
  obtain ⟨⟨B, wa⟩, ⟨B', ws⟩, -⟩ := hs.runs
  have free (u : Wv) : ¬ m.Waits u := fun ⟨_, _, q⟩ => by rw [hw] at q; cases q
  have la := hs.sources.len
  have ls := hs.squares.len
  step with Prog.show_products_spec h (Array.make 2#usize [x.sources, x.squares] rfl) (d := x.sources) (vx := wv x.sources)
    (vy := wv x.squares) none none KEY_TRITS (isW_plain c rfl (by rw [wa]; rfl)) (isW_plain c rfl (by rw [ws]; rfl)) .none
    ⟨la.trans ls.symm, by rw [kt, la]; rfl, by simp, ⟨hs.sources.made, hs.squares.made, (none_ready m).1, free _, free _, free _⟩,
      by rw [kt]; norm_num⟩ (by rw [kt, la]; omega) as ⟨cubes, c1, i1, pl1, x1, _⟩
  rw [kt] at i1 pl1
  have em : m.showProducts (wv x.sources) (wv x.squares) none 5632 = m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none := by
    simp only [Prog.showProducts, la]; rfl
  rw [em] at i1 pl1
  have g1 := claim_grows m (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none
  have ct1 : (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2.count = m.count + 5632 := by
    simp [Prog.claim, Prog.count]
  have pr1 : (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2.products = m.products + 5632 := by
    simp only [Prog.products, Prog.claim, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have f1 : (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2.Fine pts := by
    refine { f with claims := fun z hz => ?_, shown := f.shown.trans (ct1 ▸ Nat.le_add_right ..) }
    simp only [Prog.claim, List.mem_append, List.mem_map, List.mem_range] at hz
    rcases hz with hz | ⟨k, hk, rfl⟩
    · exact f.claims z hz
    refine ⟨?_, by simp [Prog.noWires]⟩
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨(hs.sources.val _ (by omega)).1, (hs.squares.val _ (by omega)).1⟩
  have bd (ys : Ys) : Boards pts ys m (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2
      (lanesOf none 5632 1 A (sq ys) 0) := by
    refine ⟨?_, by rw [masks_lanes]; rfl⟩
    rw [less_lanes]
    simp only [Prog.board, Prog.claim, List.map_append, List.map_map]
    refine congrArg₂ _ rfl (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.1 hk
    simp [Prog.added, Prog.noWires, (hs.sources.val k hk).2, (hs.squares.val k hk).2]
  have tk1 : (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2.taken = m.taken := rfl
  have kp1 : (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2.kept = m.kept := rfl
  replace pl1 : Places cubes (m.count, m.count + 5632) := pl1
  generalize (m.claim (wv x.sources) (wv x.squares) Prog.noWires 5632 1 false none).2 = m1 at *
  step as ⟨t0, ht0⟩
  have rp : ∀ i < 6, ¬ m1.Waits (wv x.paired.val[i]!) := fun i hi => (hx.each i hi).2.2.1.ready g1 (free _)
  have ft1 : m1.Fits 1000 := Fits.after (n := 0) (by simpa using fit) g1
  step with round5_loop_spec i1 f1 (hx.grows g1) rp t0 ht0 (ft1.mono (by omega)) as ⟨c2, b1, m2, kp2, ad2, sg2, sf2⟩
  have q2 := ad2.adds.quiet
  have hlen : (segsOf b1).map (·.length) = List.replicate 6 22 := by
    have : ∀ {L : List (List (ℕ × ℕ))} {K : List (List (Fp × Fp))}, m2.SegsAt 0 L K → L.map (·.length) = K.map (·.length) := fun h => by
      induction h with
      | nil => rfl
      | cons a _ ih => rw [List.map_cons, List.map_cons, a.length, ih]
    rw [this (sg2 0)]
    simp [List.map_map, Function.comp_def, Num.segments, candNum]
  have hrs : roundSize (segsOf b1) = 126 := by
    have e : roundSize (segsOf b1) = (((segsOf b1).map (·.length)).map joinCount).sum := by
      simp [roundSize, List.map_map, Function.comp_def]
    rw [e, hlen]; simp [joinCount]
  have hrr : roundRoom (segsOf b1) = 570 := by
    have e : roundRoom (segsOf b1) = 4 * roundSize (segsOf b1) + (((segsOf b1).map (·.length)).map (· / 2)).sum := by
      simp [roundRoom, List.map_map, Function.comp_def]
    rw [e, hrs, hlen]; simp
  step with round_kept ad2.is ad2.adds.fine b1 sg2 sf2
    (by unfold PreTake at tp ⊢; rw [hrs, q2.2, tk1, ad2.adds.grows.same.2.2.1, g1.same.2.2.1]; exact tp)
    (by rw [hrr]; exact Fits.after (n := 264) (ft1.mono (by omega)) ad2.adds.grows)
    ⟨by rw [hrs, q2.count, ct1]; omega, by rw [hrs, q2.products, pr1]; omega⟩ as ⟨b2, c3, m3, kp3, wt3, tk3, ln3, K', hK'⟩
  obtain ⟨t3f, t3t, t3c, t3p⟩ := tk3
  rw [hrr] at wt3
  rw [hrs] at t3f t3c t3p
  refine ⟨m3, m1, K', (((⟨i1, x1, g1, f1⟩ : Went pts c m c1 m1 0).trans ad2.went).trans wt3).mono (by omega),
    by rw [t3f, q2.2, tk1], by rw [t3t, q2.2, tk1], by rw [t3c, q2.count, ct1], by rw [t3p, q2.products, pr1],
    by rw [kp3, kp2, kp1], pl1, ?_, fun ys => ⟨(hK' ys).1, (bd ys).tell (by simp [lanesOf]), fun n => ((hK' ys).2 n).before (ad2.adds.boards f1 ys)⟩⟩
  rw [ln3, show (segsOf b1).map (fun l => (l.length + 1) / 2) = ((segsOf b1).map (·.length)).map (fun n => (n + 1) / 2) by
    simp [List.map_map, Function.comp_def], hlen]
  simp

theorem round7_spec (h : Is c m) (f : m.Fine pts) (hw : ∀ w, m.wait w = false)
    {x1 : program.Masked} {hv : Ys → ℕ → Fp} (hhas : m.Has (wv x1.values) 128 hv) (hh : (wv x1.values).listed = 0)
    (cls : Params) (row : Row) (hc : ScalesOf cls row) (hsc : ∀ b, (scaleAt cls b).natAbs < 2 ^ 31)
    (tp : m.PreTake false 1) (hu : m.first false + m.taken false ∉ m.used) (fit : m.Fits 1000)
    (hq : m.count + 1 < 2 ^ 31 ∧ m.products + 127 < 2 ^ 32) :
    key.round7 c x1 cls ⦃ z c' => ∃ m', ∃ sv : Ys → Fp, Went pts c m c' m' 1000 ∧
      m'.taken false = m.taken false + 1 ∧ m'.taken true = m.taken true ∧ m'.count = m.count + 1 ∧
      m'.products = m.products + 127 ∧
      m'.Has (wv z.1) 128 (fun ys i => ((row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i) ∧ (wv z.1).listed = 0 ∧
      m'.Has (wv z.2) 1 (fun ys _ => sv ys) ∧ (wv z.2).listed = 0 ∧
      ∀ ys, Steps pts ys m m' [gramRest row (hv ys)] [Program.done (gmOf (hv ys), sv ys)] ⦄ := by
  unfold key.round7
  have hvw := isW_plain c rfl hh
  step with round7_loop_spec h hvw hhas.made hhas.len as ⟨both, hb⟩
  obtain ⟨L, hL⟩ : ∃ L : List ℕ, L = (List.range 256).map fun k => (wv x1.values).get m.lists (min k (255 - k)) :=
    ⟨_, rfl⟩
  have hb' : (alloc.vec.Vec.deref both).val.map (·.val) = L := by rw [deref_val, hL]; exact hb
  step with list_spec h (alloc.vec.Vec.deref both) (by rw [hb']; show m.lists.length + _ < _; have := fit.2; have hLl : L.length = 256 := (by simp [hL]); omega) as ⟨bw, c2, is2, bww, ex2⟩
  rw [hb'] at is2 bww
  have a1 := list_adds f L
  have has1 := list_has (m := m) (l := L) (n := 256) (f := fun ys k => hv ys (min k (255 - k))) (by simp [hL])
    (fun i hi => by
      rw [show L.getD i 0 = (wv x1.values).get m.lists (min i (255 - i)) by simp [hL, hi]]
      exact hhas.val _ (by omega))
  have rd1 := list_ready (m := m) (l := L) (by simp [hL, hw])
  have g1 : m.Grows (m.list L).2 256 := a1.grows.mono (by simp [hL])
  have ft1 := Fits.after (n := 256) (k := 256) (fit.mono (by omega)) g1
  step with map_spec is2 bww program.Mapping.Coefficients ⟨by simp [Prog.PreNode, has1.len]; have := ft1.1; omega, has1.made⟩
    as ⟨w, c3, is3, ww, ex3⟩
  have a2 := map_adds a1.fine has1.len (mapOf program.Mapping.Coefficients)
  have has2 := map_has has1 (mapOf program.Mapping.Coefficients)
  have rd2 := map_ready rd1 (mapOf program.Mapping.Coefficients)
  have wrun : wv w = Wv.run (m.list L).2.wires 256 := by rw [← ww.1]; simp [Prog.map, Prog.node, Prog.list, hL]
  have hw32 : (m.list L).2.wires + 256 < 2 ^ 32 := by have := ft1.1; omega
  step with slice_run c3 wrun ⟨0#usize, key.GRAM⟩ (by simp) (by simp [key.GRAM]) hw32 as ⟨gm, hgm⟩
  have gr : key.GRAM.val = 128 := by simp [key.GRAM]
  rw [gr] at hgm
  step as ⟨s0, hs0⟩
  have sc : s0.val = row.sc1 := by
    have := hc 0; simp [scaleAt] at this; rw [hs0]; simpa using this
  have sc31 : s0.val.natAbs < 2 ^ 31 := by have := hsc 0; simp [scaleAt] at this; rw [hs0]; simpa using this
  step with pow2_spec s0 sc31 as ⟨s2, hs2⟩
  step with from_i64_spec as ⟨f2, hf2⟩
  step with inv_spec f2 _ hf2 as ⟨f3, hf3⟩
  step with number_spec f3 _ hf3 as ⟨by0, hby⟩
  step as ⟨sl1, hsl1⟩
  have sv1 : sl1.val = [(gm, by0)] := by rw [hsl1]; rfl
  have hgm' : wv gm = Wv.run (m.list L).2.wires 128 := by rw [hgm]; simp [hL]
  have sInv : ((s2.val : ℤ) : Fp)⁻¹ = ((row.sc1 : Fp) ^ 2)⁻¹ := by rw [hs2, sc]; push_cast; ring
  have hasG : ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.Has (Wv.run (m.list L).2.wires 128) 128
      (fun ys i => gmOf (hv ys) i) := by
    have hs := has2.slice (a := 0) (b := 128) (by omega) (by omega)
    have e0 : ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).1.slice 0 128 = Wv.run (m.list L).2.wires 128 := by
      simp [Prog.map, Prog.node, Wv.slice, Wv.run]
    rw [e0] at hs
    exact hs.congr fun ys i hi => by simp only [after, zero_add]; exact coef_gm (hv ys) hi
  have ft2 := Fits.after (n := 256 + 256) (k := 128) (fit.mono (by omega)) (g1.trans a2.grows)
  step with lanes_spec is3 sl1 (by rw [sv1]; simp) [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]
    (by rw [sv1]; exact .cons ⟨isW_plain c3 hgm' rfl, sInv ▸ hby⟩ .nil)
    ⟨by simp, by show _ + 128 < _; exact ft2.1, fun z hz => by rcases List.mem_singleton.1 hz with rfl; exact ⟨rfl, hasG.made, by simp [By.reads]⟩⟩ (by simp)
    as ⟨primed, c4, is4, pw, ex4⟩
  have a3 := lanes_adds a2.fine (l := [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]) (n := 128) (by simp [Wv.run])
  have has3 := (lanes_has ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2
    (l := [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]) (n := 128) (by simp [Wv.run])).congr
    (g := fun ys i => ((row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i) fun ys i hi => by
      have := (hasG.val i hi).2 ys
      simp only [Wv.get, Wv.run, one_mul, if_true] at this
      simp [By.lane, Wv.get, Wv.run]
      try (left; exact this)
  have rdG : ¬ ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.Waits (Wv.run (m.list L).2.wires 128) := by
    have := ready_slice rd2 (a := 0) (b := 128) (by simp [Prog.map, Prog.node, Wv.run, Prog.list, hL])
    simpa [Prog.map, Prog.node, Wv.slice, Wv.run] using this
  have rd3 := lanes_ready (m := ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2)
    (l := [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]) (by simp [By.reads, rdG])
  have prun : wv primed = Wv.run ((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.wires 128 := by
    rw [← pw.1]; simp [Prog.lanes, Prog.node, Wv.run]; try rfl
  have g2 := a2.grows
  have g3 := a3.grows
  step with slice_run c4 prun ⟨1#usize, key.GRAM⟩ (by simp [key.GRAM]) (by simp [key.GRAM]) (by have := ft2.1; omega)
    as ⟨tail, htail⟩
  rw [gr] at htail
  have T := has3.slice (a := 1) (b := 128) (by omega) (by omega)
  have eT : (((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.lanes
      [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]).1.slice 1 128 = wv tail := by
    rw [htail]; simp [Prog.lanes, Prog.node, Wv.slice, Wv.run]; try rfl
  rw [eT] at T
  have rT : ¬ (((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.lanes
      [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]).2.Waits (wv tail) := by
    have := ready_slice rd3 (a := 1) (b := 128) (by simp [Prog.lanes, Prog.node, Wv.run])
    rwa [eT] at this
  have tl : (wv tail).listed = 0 := by rw [htail]; rfl
  have qs := (a1.quiet.trans a2.quiet).trans a3.quiet
  have g13 := (g1.trans g2).trans g3
  have f3 := a3.fine
  generalize hM3 : (((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.lanes
      [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]).2 = M3 at *
  have used3 : m.first false + m.taken false ∉ M3.used := fun q => by
    rcases g13.used _ q with q | ⟨b, k, k1, k2, -⟩
    · exact hu q
    · rw [qs.2] at k2; omega
  have ft3 := Fits.after (n := 256 + 256 + 128) (k := 2) (fit.mono (by omega)) g13
  have dk : dealtKind program.Dealt.Plain = false := rfl
  have gd0 : (Array.make 2#usize [tail, tail] rfl).val.getD 0 tail = tail := rfl
  have gd1 : (Array.make 2#usize [tail, tail] rfl).val.getD 1 tail = tail := rfl
  step with masked_spec is4 program.Dealt.Plain 1#usize (Array.make 2#usize [tail, tail] rfl) none none (d := tail)
    (vx := wv tail) (vy := wv tail) (gd0 ▸ isW_plain c4 rfl tl) (gd1 ▸ isW_plain c4 rfl tl) .none (by rw [dk]; unfold PreTake; rw [qs.2, g13.same.2.2.1]; exact tp)
    (by
      rw [dk]
      refine ⟨rfl, by simp [T.len, Prog.take, Wv.run], fun i hi => ?_, fun i hi j hj _ => by simp [Prog.take, Wv.run] at hi hj; omega⟩
      have hi0 : i = 0 := by simp [Prog.take, Wv.run] at hi; omega
      subst hi0
      have d3 := g13.same.2.2.1
      have t3 := qs.2
      simp only [Prog.take, get_run, add_zero, t3]
      refine ⟨?_, ?_⟩
      · simp [Prog.first, Prog.one, d3]; unfold PreTake at tp; omega
      · simpa [Prog.first] using used3)
    ⟨T.made, T.made, (none_ready _).1, rT, rT, (none_ready _).2⟩ (by simp) (by simp [Prog.PreNode]; have := ft3.1; omega)
    (by simp [qs.count]; omega) ⟨by simp [qs.count]; omega, by rw [show M3.products = m.products by unfold Prog.products; rw [qs.1]]; simp [T.len]; omega⟩
    as ⟨mk, c5, is5, mm, ex5⟩
  rw [dk] at is5 mm
  have T' : M3.Has (wv tail) (127 * 1) fun ys => after 1 fun i => ((row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i := by simpa using T
  have tp3 : M3.PreTake false 1 := by unfold PreTake; rw [qs.2, g13.same.2.2.1]; exact tp
  obtain ⟨g4, f4, -, has4, bd4⟩ := masked_calls (per := 127) (b := false) (o := none) (f := fun _ _ => 0) f3 tp3 T' T' rfl
  have ml : (M3.masked false 1 (wv tail) (wv tail) none).1.1.listed = 0 := by
    simp [Prog.masked, Prog.unmasked, Prog.lanes, Prog.node, Wv.run]
  have pM4 : (M3.masked false 1 (wv tail) (wv tail) none).2.products = M3.products + 127 := by
    have hl : (wv tail).len = 127 := by simpa using T.len
    simp [Prog.masked, Prog.showLess, Prog.claim, Prog.unmasked, Prog.lanes, Prog.node, Prog.take, Prog.products, hl, Wv.run,
      Function.comp_def]
  generalize hM4 : (M3.masked false 1 (wv tail) (wv tail) none) = M4 at *
  have gAll := (g13.trans g4)
  have tk4 := (bd4 0).2
  rw [masks_lanes] at tk4
  have cn4 := (bd4 0).count
  have ep : (((m.list L).2.map (m.list L).1 (mapOf program.Mapping.Coefficients)).2.lanes
      [(Wv.run (m.list L).2.wires 128, By.num ((row.sc1 : Fp) ^ 2)⁻¹)]).1 = wv primed := by
    rw [prun]; simp [Prog.lanes, Prog.node, Wv.run]
  refine ⟨M4.2, fun ys => pts false (m.taken false) + ys m.count,
    ⟨is5, ((ex2.trans ex3).trans ex4).trans ex5, gAll.mono (by omega), f4⟩,
    ?_, ?_, ?_, ?_, (ep ▸ has3).grows g4, by rw [prun]; rfl, ?_, mm.1.1 ▸ ml, fun ys => ?_⟩
  · rw [tk4, qs.2]; simp
  · rw [tk4, qs.2]; simp
  · rw [cn4, qs.count]; simp [lanesOf]
  · rw [pM4, show M3.products = m.products by unfold Prog.products; rw [qs.1]]
  · refine (mm.1.1 ▸ has4).congr fun ys i hi => ?_
    obtain rfl : i = 0 := by omega
    simp [qs.2, qs.count]
  · have bdAll := ((a1.boards f ys).trans ((a2.boards a1.fine ys).trans ((a3.boards a2.fine ys).trans
      (bd4 ys))))
    simp only [List.nil_append, List.append_nil] at bdAll
    rw [gramRest_eq]
    have e : lanesOf (some false) 1 127 (after 1 fun i => ((row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i)
        (after 1 fun i => ((row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i) (fun _ => 0) =
        (List.range 1).map fun i => ⟨((List.range 127).map fun i => ((fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf (hv ys) (i + 1)),
          (fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf (hv ys) (i + 1)))).map fun x => (x.1 i, x.2 i), (0 : ℕ → Fp) i, some false⟩ := by
      simp [lanesOf, after, smul_eq_mul, add_comm, List.map_map, Function.comp_def]
    have st := bdAll.masked e
    have fl : (maskedOpen false 1 ((List.range 127).map fun i => ((fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf (hv ys) (i + 1)),
        (fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf (hv ys) (i + 1)))) 0).Flies := by
      unfold maskedOpen openRelations; rw [Program.map_step]; trivial
    have st' := st.bind fl (fun r => pure (gmOf (hv ys), r 0))
    rw [Program.bind_done''] at st'
    convert st' using 4
    simp [below]
    rfl

end Refine.MoulinMajorityFull.Key
