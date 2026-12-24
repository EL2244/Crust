import Refine.MoulinMajorityFull.Proof.KeyMakingLate
import Refine.MoulinMajorityFull.Proof.KeyMakingVecNum
open Moulin
open moulin_majority_full.dist moulin_majority_full.key
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem round11_spec (h : Is c m) (f : m.Fine pts) (hw : ∀ w, m.wait w = false)
    {x : key.Fourth} {e : ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hx : FourthAt m x e pv)
    {primed sum : program.Wires} {pr : Ys → ℕ → Fp} {sv : Ys → Fp} (hp : m.Has (wv primed) 128 pr) (hp' : (wv primed).listed = 0)
    (hs : m.Has (wv sum) 1 (fun ys _ => sv ys)) (hs' : (wv sum).listed = 0) (a : Array Usize 2#usize)
    (ha : ∀ i < 2, (a.val[i]!).val < 6) (fit : m.Fits 8) (hq : m.count + 2 < 2 ^ 31 ∧ m.products < 2 ^ 32) (row : Row) :
    round11 c primed sum (alloc.vec.Vec.deref x.candidates) a ⦃ s c' => ∃ m', Went pts c m c' m' 8 ∧
      Places s (m.count, m.count + 2) ∧ m'.count = m.count + 2 ∧ m'.products = m.products ∧ m'.taken = m.taken ∧
      ∀ ys, Steps pts ys m m' [keyTestC row (fun i => candNum e (a.val[i]!).val (pv (a.val[i]!).val ys))
          fun i => if i = 0 then pr ys 0 else sv ys]
        [keyTestRest row (fun i => candNum e (a.val[i]!).val (pv (a.val[i]!).val ys)) (below 2 (after m.count ys))] ⦄ := by
  unfold round11
  step with Wires.at_wire_spec (isW_plain c rfl hp') hp' (by rw [hp.len]; norm_num) as ⟨w0, hw0⟩
  step with Wires.at_wire_spec (isW_plain c rfl hs') hs' (by rw [hs.len]; norm_num) as ⟨w1, hw1⟩
  step as ⟨s, hs1⟩
  have la : a.val.length = 2 := a.property
  have lc : x.candidates.val.length = 6 := hx.cands
  have v0 : m.Val w0.val (pr · 0) := by
    have := hp.val 0 (by norm_num); simpa [Wv.get, hp', hw0] using this
  have v1 : m.Val w1.val sv := by
    have := hs.val 0 (by norm_num); simpa [Wv.get, hs', hw1] using this
  have sv' : s.val.map (·.val) = [w0.val, w1.val] := by rw [hs1]; rfl
  step with list_spec h s (by rw [sv']; show m.lists.length + 2 < _; have := fit.2; omega) as ⟨xv, c2, is2, xw, ex2⟩
  rw [sv'] at is2 xw
  have a1 := list_adds f [w0.val, w1.val]
  have has1 := list_has (m := m) (l := [w0.val, w1.val]) (n := 2) (f := fun ys k => if k = 0 then pr ys 0 else sv ys) rfl
    (fun i hi => match i, hi with | 0, _ => by simpa using v0 | 1, _ => by simpa using v1)
  have rd1 := list_ready (m := m) (l := [w0.val, w1.val]) (by simp [hw])
  have g1 : m.Grows (m.list [w0.val, w1.val]).2 2 := a1.grows
  have cb : CANDIDATE_BITS.val = 44 := by simp [CANDIDATE_BITS]
  step as ⟨i0, hi0⟩
  have i06 : i0.val < 6 := by have := ha 0 (by norm_num); rwa [getElem!_pos a.val 0 (by omega), ← hi0] at this
  have ld : i0.val < (alloc.vec.Vec.deref x.candidates).val.length := by simp [alloc.vec.Vec.deref]; omega
  step as ⟨w2, hw2⟩
  obtain ⟨hc0, ⟨B0, hb0⟩, -, -⟩ := hx.each i0.val i06
  rw [getElem!_pos x.candidates.val i0.val (by omega)] at hc0 hb0
  have hw2' : w2 = x.candidates.val[i0.val] := by rw [hw2]; simp [alloc.vec.Vec.deref]
  rw [← hw2'] at hc0 hb0
  step with numbers_spec is2 a1.fine CANDIDATE_BITS (k := 1) (by rw [cb]; exact hb0) (by rw [cb]; exact hc0.grows g1)
    (by rw [cb]; norm_num) (by rw [cb]; norm_num) (by norm_num) (Fits.after (n := 2) (k := 1) (fit.mono (by omega)) g1)
    as ⟨first, c3, m2, ad2, fw, fh⟩
  have g2 := ad2.adds.grows
  step as ⟨i1, hi1⟩
  have i16 : i1.val < 6 := by have := ha 1 (by norm_num); rwa [getElem!_pos a.val 1 (by omega), ← hi1] at this
  have ld1 : i1.val < (alloc.vec.Vec.deref x.candidates).val.length := by simp [alloc.vec.Vec.deref]; omega
  step as ⟨w3, hw3⟩
  obtain ⟨hc1, ⟨B1, hb1⟩, -, -⟩ := hx.each i1.val i16
  rw [getElem!_pos x.candidates.val i1.val (by omega)] at hc1 hb1
  have hw3' : w3 = x.candidates.val[i1.val] := by rw [hw3]; simp [alloc.vec.Vec.deref]
  rw [← hw3'] at hc1 hb1
  step with numbers_spec ad2.is ad2.adds.fine CANDIDATE_BITS (k := 1) (by rw [cb]; exact hb1)
    (by rw [cb]; exact (hc1.grows g1).grows g2) (by rw [cb]; norm_num) (by rw [cb]; norm_num) (by norm_num)
    (Fits.after (n := 2 + 1) (k := 1) (fit.mono (by omega)) (g1.trans g2)) as ⟨second, c4, m3, ad3, sw, sh⟩
  have g3 := ad3.adds.grows
  have f3 := ad3.adds.fine
  step as ⟨s1, hs1'⟩
  have sv1 : s1.val = [first, second] := by rw [hs1']; rfl
  have fh3 := fh.grows g3
  have ft3 := Fits.after (n := 2 + 1 + 1) (k := 2) (fit.mono (by omega)) ((g1.trans g2).trans g3)
  have cl : [wv first, wv second].flatMap (·.all m3.lists) = [(m.list [w0.val, w1.val]).2.wires, m2.wires] := by
    simp [Wv.all, fw, sw, Wv.run, Wv.get]
  step with concat_spec ad3.is s1 [wv first, wv second] (by rw [sv1]; exact .cons (fh3.isW c4) (.cons (sh.isW c4) .nil))
    (by simp [fh3.has.made, sh.has.made]) (by rw [cl]; show m3.lists.length + 2 < _; have := ft3.2; omega)
    as ⟨grs, c5, is5, gw, ex5⟩
  rw [Prog.concat, cl] at is5 gw
  have a4 := list_adds f3 [(m.list [w0.val, w1.val]).2.wires, m2.wires]
  have hasC := list_has (m := m3) (l := [(m.list [w0.val, w1.val]).2.wires, m2.wires]) (n := 2)
    (f := fun ys k => if k = 0 then ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i0.val) (keyB e) j
      else ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i1.val) (keyB e) j) rfl
    (fun i hi => match i, hi with
      | 0, _ => by
        have := fh3.has.val 0 (by norm_num); simpa [Wv.get, fw, Wv.run, cb] using this
      | 1, _ => by
        have := sh.has.val 0 (by norm_num); simpa [Wv.get, sw, Wv.run, cb] using this)
  have rdC := list_ready (m := m3) (l := [(m.list [w0.val, w1.val]).2.wires, m2.wires]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · have := fh3.ready; simp [Prog.Waits, fw, Wv.run, Wv.get] at this; exact this
    · have := sh.ready; simp [Prog.Waits, sw, Wv.run, Wv.get] at this; exact this)
  set m4 := (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).2 with hm4
  have g4 : m3.Grows m4 2 := a4.grows
  have f4 := a4.fine
  have ex := ((ex2.trans ad2.ext).trans ad3.ext).trans ex5
  have g14 : (m.list [w0.val, w1.val]).2.Grows m4 (1 + 1 + 2) := (g2.trans g3).trans g4
  have hasX := has1.grows g14
  have rdX := has1.ready g14 rd1
  have ft4 := Fits.after (n := 2 + 1 + 1 + 2) (k := 2) (fit.mono (by omega)) (((g1.trans g2).trans g3).trans g4)
  step with combine_spec is5 (xw.ext (((ad2.ext).trans ad3.ext).trans ex5)) gw field.Fp.ONE field.Fp.ONE one_fp.1 one_fp.1
    ⟨by simp, by simp [Prog.PreNode, hasX.len]; have := ft4.1; omega, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> simp [hasX.len, hasC.len, hasX.made, hasC.made, By.reads]⟩
    as ⟨o, c6, is6, ow, ex6⟩
  have one : fpOf field.Fp.ONE = 1 := one_fp.2
  rw [one] at is6 ow
  have a5 : Adds pts m4 (m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).2 2 :=
    lanes_adds f4 (by simp [hasX.len])
  have hasO := combine_has hasX hasC 1 1
  have rdO := combine_ready rdX rdC 1 1
  have ft5 := Fits.after (n := 2 + 1 + 1 + 2 + 2) (k := 0) (fit.mono (by omega)) ((((g1.trans g2).trans g3).trans g4).trans a5.grows)
  have q5 : (m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).2.count = m.count ∧
      (m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).2.taken = m.taken ∧
      (m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).2.products = m.products := by
    have qs := ((((a1.quiet.trans ad2.adds.quiet).trans ad3.adds.quiet).trans a4.quiet).trans a5.quiet)
    refine ⟨qs.count, qs.2, ?_⟩
    unfold Prog.products; rw [qs.1]
  step with show_spec is6 ow ⟨(none_ready _).1, (none_ready _).1, hasO.made, (none_ready _).2, (none_ready _).2, rdO⟩
    ⟨by rw [hasO.len, q5.1]; omega, by rw [q5.2.2]; omega⟩ as ⟨pl, c7, is7, hp7, ex7⟩
  obtain ⟨g6, f6, e6, bd6⟩ := shows_calls a5.fine hasO
  refine ⟨_, ⟨is7, ((((((ex2.trans ad2.ext).trans ad3.ext).trans ex5).trans ex6).trans ex7)),
    (((((g1.trans g2).trans g3).trans g4).trans a5.grows).trans g6).mono (by norm_num), f6⟩,
    by rw [e6, q5.1] at hp7; exact hp7, ?_, ?_, ?_, fun ys => ?_⟩
  · rw [(bd6 0).count, q5.1]; simp [lanesOf]
  · simpa [Prog.shows, Prog.claim, Prog.products, Function.comp_def] using q5.2.2
  · simpa [Prog.shows, Prog.claim] using q5.2.1
  · have bA : Boards pts ys m ((m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).2.shows
        (m4.combine (m.list [w0.val, w1.val]).1 1 (m3.list [(m.list [w0.val, w1.val]).2.wires, m2.wires]).1 1).1).2 (lanesOf none 2 0 0 0 fun i => 1 * (if i = 0 then pr ys 0 else sv ys) +
        1 * (if i = 0 then ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i0.val) (keyB e) j
          else ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i1.val) (keyB e) j)) := by
      have b := ((((a1.boards f ys).trans (ad2.adds.boards a1.fine ys)).trans (ad3.adds.boards ad2.adds.fine ys)).trans
        (a4.boards f3 ys)).trans (a5.boards f4 ys)
      simpa using b.trans (bd6 ys)
    have a0 : (a.val[0]!).val = i0.val := by rw [hi0, getElem!_pos a.val 0 (by omega)]
    have a1' : (a.val[1]!).val = i1.val := by rw [hi1, getElem!_pos a.val 1 (by omega)]
    have eq : lanesOf none 2 0 0 0 (fun i => 1 * (if i = 0 then pr ys 0 else sv ys) +
        1 * (if i = 0 then ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i0.val) (keyB e) j
          else ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * i1.val) (keyB e) j)) =
        (List.range 2).map fun i => ⟨([] : Pairs Fp).map fun z => (z.1 i, z.2 i),
          (if i = 0 then pr ys 0 else sv ys) + (candNum e (a.val[i]!).val (pv (a.val[i]!).val ys)).val, none⟩ := by
      unfold lanesOf
      refine List.map_congr_left fun i hi => ?_
      have hi : i < 2 := List.mem_range.1 hi
      have v (q : ℕ) (hq : q < 6) (p : ℕ → Fp) : (candNum e q p).val =
          ∑ j ∈ Finset.range 44, (2 : Fp) ^ j * after (30720 + 44 * q) (keyB e) j := by
        simp only [candNum, Num.val, smul_eq_mul, show 2 * 22 = 44 from rfl]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [a0, v _ i06]; simp
      · rw [a1', v _ i16]; simp
    have st := bA.tell eq
    have fl : (reveal 2 ([] : Pairs Fp) fun i => (if i = 0 then pr ys 0 else sv ys) +
        (candNum e (a.val[i]!).val (pv (a.val[i]!).val ys)).val).Flies := by
      unfold reveal openRelations; rw [Program.map_step]; trivial
    have st' := st.bind fl (keyTestRest row fun i => candNum e (a.val[i]!).val (pv (a.val[i]!).val ys))
    rw [Program.bind_done''] at st'
    rw [keyTestC_eq]
    exact st'

end Refine.MoulinMajorityFull.Key
