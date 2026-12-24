import Refine.MoulinMajorityFull.Proof.PackedDealAcrossOuter
open Moulin
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Finset
open moulin_majority_full.program (Program)

@[step] theorem across_units_spec {pts : Bool → ℕ → Fp} {c : Program} {m : Prog} (h : Is c m) (hf : m.Fine pts)
    {x : program.Wires} {vx : Wv} (hw : IsW c x vx) {n : ℕ} {f : Ys → ℕ → Fp} (hh : m.Has vx (44 * n) f)
    (hn : ¬ m.Waits vx) (cc : Usize) (hcc : cc.val = n) (hn0 : 0 < n) (hn1 : n ≤ 128) (hfit : m.Fits (45 * 44 * n))
    (hk : m.kept.length + 44 * 44 * n < 2 ^ 31 - 1) :
    packed.blocks.across_units c x cc ⦃ r => ∃ m', Added pts c m r.2 m' (45 * 44 * n) ∧
      Holds m' r.1 (44 * n) (fun ys p => if m.follows then 0 else
        ∑ e ∈ range 44, (Nonce.Pal (p / n) e : Fp) * f ys (n * e + p % n)) ∧
      m'.kept.length ≤ m.kept.length + 44 * 44 * n ⦄ := by
  have hx32 : vx.len < 2 ^ 32 := by rw [hw.1]; simp only [wv]; scalar_tac
  unfold packed.blocks.across_units
  step with Wires.len_spec hw as ⟨i, hi⟩
  have hp := paley_val
  step as ⟨i1, hi1⟩
  have e : i = i1 := UScalar.eq_of_val_eq (by rw [hi, hi1, hp, hcc, hh.len])
  simp only [e, massert, if_true, bind_tc_ok]
  have inv0 : AcrossInv pts c m vx n (0#usize : Usize).val c
      (alloc.vec.Vec.with_capacity (program.Wires × program.By) PALEY) := by
    refine ⟨m, (Added.refl h hf _), by simp, by split_ifs <;> simp, ?_⟩
    simp [insModel, alloc.vec.Vec.with_capacity]
  step with across_outer h hf hw hh cc hcc hn0 hn1 hfit hk { start := 0#usize, «end» := PALEY } c
    (alloc.vec.Vec.with_capacity _ PALEY) (Nat.zero_le _) hp inv0 (by simp [alloc.vec.Vec.with_capacity])
    as ⟨c4, ins4, hinv4⟩
  obtain ⟨m4, hA4, hl4, hk4, hins4⟩ := hinv4
  set L := insModel m n 44 with hLdef
  have hg4 := hA4.adds.grows
  have hfol4 : m4.follows = m.follows := hg4.same.1
  have hdi : (alloc.vec.Vec.deref ins4).val = ins4.val := by simp [alloc.vec.Vec.deref]
  have hins4l : ins4.val.length = 44 := by have := hins4.length_eq; simpa [hLdef, insModel] using this
  have hhead : (L.headD (⟨0, 0, 0, 0⟩, .one)).1.len = 44 * n := by simp [hLdef, insModel, List.range_succ_eq_map]
  have hmem : ∀ z ∈ L, ∃ b < 44, z = (⟨m.lists.length + 44 * n * b, 44 * n, 1, 1⟩,
      By.kept 1 (m.kept.length + if m.follows then 0 else 44 * n * b)) := by
    intro z hz; simp only [hLdef, insModel, List.mem_map, List.mem_range] at hz
    obtain ⟨b, hb, rfl⟩ := hz; exact ⟨b, hb, rfl⟩
  have hmade : ∀ j < 44 * n, vx.get m.lists j < m.wires := fun j hj => (hh.val j hj).1
  have hget : ∀ b < 44, ∀ i < 44 * n,
      Wv.get m4.lists ⟨m.lists.length + 44 * n * b, 44 * n, 1, 1⟩ i = vx.get m.lists (n * b + i % n) := by
    intro b hb i hi
    have hin : n * b + i % n < 44 * n := by
      have := Nat.mod_lt i hn0; have : n * b + n ≤ 44 * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb
      omega
    simp only [Wv.get, one_ne_zero, if_false]
    rw [hl4, Nat.add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      flat_getD (lb m vx n) (44 * n) 44 b i (lb_length m vx n) hb hi]
    simp [lb, List.getD_eq_getElem?_getD, hi, Wv.get]
  have hval : ∀ ys, ∀ j < 44 * n, m4.val ys (vx.get m.lists j) = f ys j := by
    intro ys j hj
    have := ((hh.grows hg4).val j hj).2 ys
    rwa [hh.get_grows hg4 hj] at this
  have hwait : ∀ j < 44 * n, m4.wait (vx.get m.lists j) = false := by
    intro j hj
    rw [(hg4.old _ (hmade j hj)).1]
    by_contra e
    exact hn ⟨j, by rw [hh.len]; exact hj, by simpa using e⟩
  have hkl4 : m.follows = false → m4.kept.length = m.kept.length + 44 * n * 44 := by
    intro h0; rw [hk4, if_neg (by simp [h0]), List.length_append, flatk_length]
  have hpre : m4.PreLanes L := by
    refine ⟨by simp [hLdef, insModel], ?_, fun z hz => ?_⟩
    · unfold Prog.PreNode; rw [hhead]; have := hg4.wires.2; have := hfit.1; omega
    · obtain ⟨b, hb, rfl⟩ := hmem z hz
      refine ⟨by rw [hhead], fun i hi => ?_, fun e he => by simp [By.reads] at he⟩
      have hi' : i < 44 * n := hi
      rw [hget b hb i hi']
      have := Nat.mod_lt i hn0
      have : n * b + i % n < 44 * n := by
        have : n * b + n ≤ 44 * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb
        omega
      exact lt_of_lt_of_le (hmade _ this) hg4.wires.1
  have hkc : ∀ z ∈ L, ∀ s f', z.2 = .kept s f' → m4.follows = false → f' + z.1.len ≤ m4.kept.length := by
    intro z hz s f' e h0
    obtain ⟨b, hb, rfl⟩ := hmem z hz
    rw [hfol4] at h0
    simp only [By.kept.injEq] at e
    rw [← e.2, hkl4 h0, if_neg (by simp [h0])]
    have : 44 * n * b + 44 * n ≤ 44 * n * 44 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
    simp only []; omega
  step with lanes_spec hA4.is (alloc.vec.Vec.deref ins4) (by rw [hdi, hins4l]; norm_num) L (by rw [hdi]; exact hins4)
    hpre hkc as ⟨r5, hc5, hw5, he5⟩
  have hrun : (m4.lanes L).1 = Wv.run m4.wires (44 * n) := by simp only [Prog.lanes, Prog.node]; rw [hhead]
  have hlh := lanes_has m4 hhead
  refine ⟨(m4.lanes L).2, (hA4.trans ⟨hc5, he5, lanes_adds hA4.adds.fine hhead⟩).mono (by ring_nf; omega), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hw5.1, hrun]; rfl
  · rw [← hw5.1]
    refine ⟨hlh.len, hlh.listed, fun i hi => ⟨(hlh.val i hi).1, fun ys => ((hlh.val i hi).2 ys).trans ?_⟩⟩
    have hi' : i < 44 * n := hi
    beta_reduce
    rw [hLdef, insModel, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    by_cases h0 : m.follows = true
    · rw [if_pos h0]
      apply Finset.sum_eq_zero
      intro b _
      simp [Function.comp, By.lane, hk4, h0, hf.bare h0]
    · rw [if_neg h0]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mem_range] at hb
      have hin : n * b + i % n < 44 * n := by
        have := Nat.mod_lt i hn0
        have : n * b + n ≤ 44 * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb
        omega
      simp only [Function.comp, By.lane]
      rw [hget b hb i hi', hval ys _ hin, hk4, if_neg h0, if_neg h0, Nat.add_assoc,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        flat_getD (kb n) (44 * n) 44 b i (kb_length n) hb hi']
      simp [kb, List.getD_eq_getElem?_getD, hi']
  · rw [← hw5.1]
    exact lanes_ready fun z hz => by
      obtain ⟨b, hb, rfl⟩ := hmem z hz
      refine ⟨fun _ => rfl, fun ⟨i, hi, e⟩ => ?_⟩
      have hi' : i < 44 * n := hi
      rw [hget b hb i hi'] at e
      have := Nat.mod_lt i hn0
      have : n * b + i % n < 44 * n := by
        have : n * b + n ≤ 44 * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb
        omega
      rw [hwait _ this] at e; exact absurd e (by simp)
  · have : (m4.lanes L).2.kept = m4.kept := by simp [Prog.lanes, Prog.node]
    rw [this, hk4]; split_ifs
    · omega
    · rw [List.length_append, flatk_length]; omega

theorem by_coefficient_inner {c : Program} {m : Prog} (h : Is c m) {x : program.Wires} {vx : Wv} (hw : IsW c x vx)
    (hmade : m.Made vx) (kk nn uu : Usize) (hk0 : 0 < kk.val) (hn0 : 0 < nn.val)
    (hidx : ∀ q < 256, kk.val * (nn.val * uu.val + q % nn.val) + q / nn.val < vx.len) (hx32 : vx.len < 2 ^ 32)
    (it : core.ops.range.Range Usize) (wires : alloc.vec.Vec program.Wire) (base : List ℕ)
    (h1 : it.start.val ≤ 256) (he : it.end.val = 256) (hb : base.length + 256 < 2 ^ 32)
    (h3 : wires.val.map (·.val) = base ++ (List.range it.start.val).map fun q =>
      vx.get m.lists (kk.val * (nn.val * uu.val + q % nn.val) + q / nn.val)) :
    packed.blocks.by_coefficient_loop0_loop0 it c x kk nn wires uu ⦃ r => r.val.map (·.val) = base ++
      (List.range 256).map fun q => vx.get m.lists (kk.val * (nn.val * uu.val + q % nn.val) + q / nn.val) ⦄ := by
  unfold packed.blocks.by_coefficient_loop0_loop0
  refine loop.spec_decr_nat (fun z => 256 - z.1.start.val)
    (fun z => z.1.start.val ≤ 256 ∧ z.1.end = it.end ∧ z.2.val.map (·.val) = base ++ (List.range z.1.start.val).map fun q =>
      vx.get m.lists (kk.val * (nn.val * uu.val + q % nn.val) + q / nn.val)) _ _ _ ?_ ⟨h1, rfl, h3⟩
  rintro ⟨it', ws⟩ ⟨a1, a2, a3⟩
  unfold packed.blocks.by_coefficient_loop0_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨q, it'', hq, hs, he'⟩
    subst hq
    simp only []
    have hq256 : it'.start.val < 256 := by rw [a2, he] at hlt; exact hlt
    have b := hidx _ hq256
    have e1 : nn.val * uu.val + it'.start.val % nn.val ≤ kk.val * (nn.val * uu.val + it'.start.val % nn.val) :=
      Nat.le_mul_of_pos_left _ hk0
    have e2 : it'.start.val % nn.val < nn.val := Nat.mod_lt _ hn0
    have e3 : nn.val * uu.val ≤ nn.val * uu.val + it'.start.val % nn.val := by omega
    have hwl : ws.val.length = base.length + it'.start.val := by
      have := congrArg List.length a3; simpa using this
    step as ⟨i, hi⟩
    step as ⟨s, hs'⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = kk.val * (nn.val * uu.val + it'.start.val % nn.val) + it'.start.val / nn.val := by
      rw [hi4, hi3, hi2, hi1, hi, hs']
    step with at_spec h hw hmade i4 (by rw [hi4']; exact b) as ⟨w, hw'⟩
    step as ⟨ws', hws'⟩
    refine ⟨by omega, by rw [he', a2], ?_, by omega⟩
    rw [hws', hs, List.map_append, a3, List.range_succ, List.map_append, List.append_assoc]
    simp [hw', hi4']
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨q, it'', hq, hr'⟩
    subst hq
    simp only [spec_ok]
    rw [a3, show it'.start.val = 256 by rw [a2, he] at hlt; omega]

theorem by_coefficient_outer {c : Program} {m : Prog} (h : Is c m) {x : program.Wires} {vx : Wv} (hw : IsW c x vx)
    (hmade : m.Made vx) (kk nn : Usize) (u : ℕ) (hk0 : 0 < kk.val) (hn0 : 0 < nn.val)
    (hidx : ∀ uu q, uu < u → q < 256 → kk.val * (nn.val * uu + q % nn.val) + q / nn.val < vx.len) (hx32 : vx.len < 2 ^ 32)
    (hu : 256 * u < 2 ^ 32)
    (it : core.ops.range.Range Usize) (ws : alloc.vec.Vec program.Wire) (h1 : it.start.val ≤ u) (he : it.end.val = u)
    (h3 : ws.val.map (·.val) = (List.range (256 * it.start.val)).map fun g =>
      vx.get m.lists (kk.val * (nn.val * (g / 256) + g % 256 % nn.val) + g % 256 / nn.val)) :
    packed.blocks.by_coefficient_loop0 it c x kk nn ws ⦃ r => r.val.map (·.val) = (List.range (256 * u)).map fun g =>
      vx.get m.lists (kk.val * (nn.val * (g / 256) + g % 256 % nn.val) + g % 256 / nn.val) ⦄ := by
  unfold packed.blocks.by_coefficient_loop0
  refine loop.spec_decr_nat (fun z => u - z.1.start.val)
    (fun z => z.1.start.val ≤ u ∧ z.1.end = it.end ∧ z.2.val.map (·.val) = (List.range (256 * z.1.start.val)).map fun g =>
      vx.get m.lists (kk.val * (nn.val * (g / 256) + g % 256 % nn.val) + g % 256 / nn.val)) _ _ _ ?_ ⟨h1, rfl, h3⟩
  rintro ⟨it', ws'⟩ ⟨a1, a2, a3⟩
  unfold packed.blocks.by_coefficient_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨uu, it'', hq, hs, he'⟩
    subst hq
    simp only []
    have huu : it'.start.val < u := by rw [a2, he] at hlt; exact hlt
    step with by_coefficient_inner h hw hmade kk nn it'.start hk0 hn0 (fun q hq => hidx _ q huu hq) hx32
      { start := 0#usize, «end» := 256#usize } ws' ((List.range (256 * it'.start.val)).map fun g =>
        vx.get m.lists (kk.val * (nn.val * (g / 256) + g % 256 % nn.val) + g % 256 / nn.val)) (by simp) (by simp)
      (by simp; omega) (by simpa using a3) as ⟨ws'', hws⟩
    refine ⟨by omega, by rw [he', a2], ?_, by omega⟩
    rw [hws, hs, show 256 * (it'.start.val + 1) = 256 * it'.start.val + 256 by ring, List.range_add, List.map_append,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    simp only [Function.comp]
    have e1 : (256 * it'.start.val + q) / 256 = it'.start.val := by omega
    have e2 : (256 * it'.start.val + q) % 256 = q := by omega
    rw [e1, e2]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨q, it'', hq, hr'⟩
    subst hq
    simp only [spec_ok]
    rw [a3, show it'.start.val = u by rw [a2, he] at hlt; omega]

@[step] theorem by_coefficient_spec {pts : Bool → ℕ → Fp} {c : Program} {m : Prog} (h : Is c m) (_hf : m.Fine pts)
    {x : program.Wires} {vx : Wv} (hw : IsW c x vx) {u k n : ℕ} {f : Ys → ℕ → Fp} (hh : m.Has vx (u * k * n) f)
    (kk nn : Usize) (hkk : kk.val = k) (hnn : nn.val = n) (h256 : 256 ≤ n * k) (hkn : n * k < 2 ^ 16) (hfit : m.Fits (256 * u)) :
    packed.blocks.by_coefficient c x kk nn ⦃ r => ∃ l, Is r.2 (m.list l).2 ∧ IsW r.2 r.1 (m.list l).1 ∧ Ext c r.2 ∧
      l.length = 256 * u ∧ ∀ g < 256 * u, l.getD g 0 = vx.get m.lists (k * (n * (g / 256) + g % 256 % n) + g % 256 / n) ⦄ := by
  set F : ℕ → ℕ := fun g => vx.get m.lists (k * (n * (g / 256) + g % 256 % n) + g % 256 / n) with hF
  have hn0 : 0 < n := by by_contra h0; simp at h0; subst h0; simp at h256
  have hk0 : 0 < k := by by_contra h0; simp at h0; subst h0; simp at h256
  have hlen : vx.len = u * k * n := hh.len
  have hmade : m.Made vx := fun i hi => (hh.val i (by omega)).1
  have hx32 : vx.len < 2 ^ 32 := by rw [hw.1]; simp only [wv]; scalar_tac
  have hidx : ∀ uu q, uu < u → q < 256 → k * (n * uu + q % n) + q / n < vx.len := by
    intro uu q hu hq
    have h1 : q % n < n := Nat.mod_lt _ hn0
    have h2 : q / n < k := Nat.div_lt_of_lt_mul (by omega)
    have : k * (n * uu + q % n) + q / n < k * (n * uu + n) := by
      have : k * (n * uu + q % n) + k ≤ k * (n * uu + n) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    rw [hlen]; calc _ < k * (n * uu + n) := this
      _ = k * n * (uu + 1) := by ring
      _ ≤ k * n * u := Nat.mul_le_mul_left _ hu
      _ = u * k * n := by ring
  have hfit' := hfit.2
  have hu32 : 256 * u < 2 ^ 32 := by have := hfit.2; omega
  have hkn' : kk.val * nn.val < 2 ^ 16 := by rw [hkk, hnn, Nat.mul_comm]; exact hkn
  unfold packed.blocks.by_coefficient
  step with Wires.len_spec hw as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨units, hunits⟩
  have hun : units.val = u := by
    rw [hunits, hi, hi1, hkk, hnn, hlen, show u * k * n = u * (k * n) by ring]; exact Nat.mul_div_cancel _ (by positivity)
  have hb3 : units.val * kk.val < 2 ^ 32 := by
    rw [hun, hkk]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) (hlen ▸ hx32)
  step with Wires.len_spec hw as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hb4 : i3.val * nn.val < 2 ^ 32 := by rw [hi3, hun, hkk, hnn, ← hlen]; exact hx32
  step as ⟨i4, hi4⟩
  have e24 : i2 = i4 := UScalar.eq_of_val_eq (by rw [hi2, hi4, hi3, hun, hkk, hnn, hlen])
  simp only [e24, massert, if_true, bind_tc_ok]
  step as ⟨i5, hi5⟩
  have h5 : i5 ≥ 256#usize := (UScalar.le_equiv _ _).2 (by rw [hi5, hnn, hkk]; exact h256)
  simp only [h5, if_true, bind_tc_ok]
  step as ⟨i6, hi6⟩
  step with by_coefficient_outer h hw hmade kk nn u (by rw [hkk]; exact hk0) (by rw [hnn]; exact hn0)
    (fun uu q hu hq => by rw [hkk, hnn]; exact hidx uu q hu hq) hx32 hu32 { start := 0#usize, «end» := units }
    (alloc.vec.Vec.with_capacity U32 i6) (Nat.zero_le _) hun (by rfl) as ⟨ws, hws⟩
  have hdv : (alloc.vec.Vec.deref ws).val = ws.val := by simp [alloc.vec.Vec.deref]
  have hwl : ws.val.length = 256 * u := by have := congrArg List.length hws; simpa using this
  have hpre : m.PreList ((alloc.vec.Vec.deref ws).val.map (·.val)) := by
    unfold Prog.PreList; rw [hdv, List.length_map, hwl]; exact hfit'
  step with list_spec h (alloc.vec.Vec.deref ws) hpre as ⟨r, hr1, hr2, hr3⟩
  refine ⟨_, hr1, hr2, hr3, by rw [hdv, List.length_map, hwl], fun g hg => ?_⟩
  rw [hdv, hws, ← hkk, ← hnn, List.getD_eq_getElem _ _ (by simp; exact hg)]
  simp
end Refine.MoulinMajorityFull.Packed
