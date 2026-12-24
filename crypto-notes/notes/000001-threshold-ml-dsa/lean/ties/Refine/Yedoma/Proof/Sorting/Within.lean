import Refine.Yedoma.Proof.Sorting.Sim
/-! # The place inside a block -/
noncomputable section
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std yedoma
open _root_.ExactSeeds.Sorter (Row Bit)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n : ℕ} (hC : Units G V n)
include hC

theorem group_holds {f ρ first : List (Member W)} {low high : Member W} (hf : V.Fits u n f) (hρ : V.Fits u n ρ)
    (h1 : V.Fits u n first) (hl : V.Fits u n [low]) (hh : V.Fits u n [high]) (len : first.length = 5) :
    V.Gives 555 u (G.group f ρ first low high) fun r u' => r.1.length = 4 ∧ V.Fits u' n r.1 ∧ V.Fits u' n r.2 ∧ V.Each u' n fun x =>
      (vals V r.1 x, vals V r.2 x) = groupP (vals V f x) (vals V ρ x) (vals V first x) (V.value low x) (V.value high x) := by
  refine (fold_sim hC (n := n) (k := 185) (l := List.range' 1 3) (fun a x => (vals V a.1 x, vals V a.2 x))
    (fun i a u' => a.1.length = i + 1 ∧ V.Fits u' n a.1 ∧ V.Fits u' n a.2) (fun x a r =>
      (a.1 ++ [V.value high x * ((vals V ρ x).getD r 0 + innerP (vals V first x) ((vals V ρ x).drop r)) + (vals V ρ x).getD r 0],
        a.2 ++ [V.value low x * (vals V f x).getD (r - 1) 0 + V.value high x * (vals V f x).getD (r + 3) 0]))
    ⟨rfl, by simp, by simp⟩ ?_).imp fun r u' _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  rintro i hi a u1 l1 ⟨e, a1, a2⟩
  generalize (List.range' 1 3)[i] = r
  refine hC.bind (inner_one hC (l1.fits h1) ((l1.fits hρ).sub fun _ => List.mem_of_mem_drop (i := r)) (by omega)) (by omega) ?_
  rintro p u2 l2 ⟨p1, p2⟩
  refine hC.bind (sum2 hC ((l2.fits (l1.fits hρ)).get r) p1) (by omega) ?_
  rintro q u3 l3 ⟨q1, q2⟩
  have l := hC.next (hC.next l1 l2) l3
  refine hC.bind (place_one hC (l := [ρ[r]!]) (p := [(high, q)]) ((l.fits hρ).get r) (by simp)
    (by simpa using ⟨l.fits hh, q1⟩)) (by simp [len]) ?_
  rintro s u4 l4 ⟨s1, s2⟩
  have l' := hC.next l l4
  refine hC.bind (place_one hC (l := []) (p := [(low, f[r - 1]!), (high, f[r + 3]!)]) (by simp) (by simp)
    (by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using
      ⟨⟨l'.fits hl, (l'.fits hf).get _⟩, l'.fits hh, (l'.fits hf).get _⟩)) (by simp [len]) ?_
  rintro t u5 l5 ⟨t1, t2⟩
  have m := hC.next (hC.next (hC.next l2 l3) l4) l5
  refine hC.pure ⟨⟨by simp [e], Reading.fits_append.2 ⟨m.fits a1, l5.fits s1⟩, Reading.fits_append.2 ⟨m.fits a2, t1⟩⟩, fun ag x hx => ?_⟩
  have a4 := l5.agrees ag
  have a3 := l4.agrees a4
  simp only [vals_append, vals_cons, vals_nil, t2 ag x hx, s2 a4 x hx, q2 a3 x hx, p2 (l3.agrees a3) x hx, value_get, vals_drop,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem inGroup_many {rank g : List (Member W)} {ν : Member W} (hr : V.Fits u n rank) (hg : V.Fits u n g) (hν : V.Fits u n [ν])
    (len : rank.length = 4) : Many 1390 u n (G.inGroup rank g ν) 4 fun x => inGroupP (vals V rank x) (vals V g x) (V.value ν x) := by
  refine hC.bind (fold_sim hC (n := n) (k := 460) (l := List.range 3) (fun a x => (vals V a.1 x, vals V a.2.1 x, vals V a.2.2 x))
    (fun i a u' => a.1.length = i + 1 ∧ a.2.2.length = i ∧ V.Fits u' n a.1 ∧ V.Fits u' n a.2.1 ∧ V.Fits u' n a.2.2) (fun x a t =>
      (bothP a.1 [1, (vals V g x).getD t 0], moreP (hotP (bothP a.1 [1, (vals V g x).getD t 0])),
        a.2.2 ++ [innerP (vals V rank x) (gapsP (moreP (hotP (bothP a.1 [1, (vals V g x).getD t 0]))) a.2.1)]))
    ⟨rfl, rfl, by simp, by simp, by simp⟩ ?_) (by simp) ?_
  · rintro i hi a u1 l1 ⟨e1, e2, a1, a2, a3⟩
    have hi : i < 3 := by simpa using hi
    generalize (List.range 3)[i] = t
    refine hC.bind ((both_many hC (b := [.One, g[t]!]) a1 (Reading.fits_cons.2 ⟨by simp, (l1.fits hg).get t⟩) (by omega)).more
      (k' := 330) (by simp only [e1, List.length_cons, List.length_nil]; nlinarith)) (by omega) ?_
    rintro p u2 l2 ⟨p0, p1, p2⟩
    have p0 : p.length = i + 2 := by simp only [p0, e1, List.length_cons, List.length_nil]; omega
    refine hC.bind (hot_many hC p1 (by omega)) (by omega) ?_
    rintro q u3 l3 ⟨q0, q1, q2⟩
    refine hC.bind (more_many hC q1) (by omega) ?_
    rintro r u4 l4 ⟨r0, r1, r2⟩
    have m := hC.next (hC.next l2 l3) l4
    refine hC.bind (gaps_many hC r1 (m.fits a2)) (by omega) ?_
    rintro s u5 l5 ⟨s0, s1, s2⟩
    refine hC.bind (inner_one hC ((hC.next (hC.next l1 m) l5).fits hr) s1 (by omega)) (by omega) ?_
    rintro y u6 l6 ⟨y1, y2⟩
    have m' := hC.next l5 l6
    refine hC.pure ⟨⟨p0, by simp [e2], (hC.next (hC.next l3 l4) m').fits p1, m'.fits r1,
      Reading.fits_append.2 ⟨(hC.next m m').fits a3, y1⟩⟩, fun ag x hx => ?_⟩
    have a5 := l6.agrees ag
    have a4 := l5.agrees a5
    have a3 := l4.agrees a4
    simp only [vals_append, vals_cons, vals_nil, y2 ag x hx, s2 a5 x hx, r2 a4 x hx, q2 a3 x hx, p2 (l3.agrees a3) x hx, value_get,
      Reading.value_one]
  · rintro ⟨a, b, last⟩ u1 l1 ⟨⟨-, e, -, -, h1⟩, h2⟩
    have e : last.length = 3 := e
    refine hC.bind (sum_one hC (l := ν :: last) (Reading.fits_cons.2 ⟨l1.fits hν, h1⟩)) (by simp [e]) ?_
    rintro y u2 l2 ⟨y1, y2⟩
    refine hC.pure ⟨by simp [e], Reading.fits_append.2 ⟨l2.fits h1, y1⟩, fun ag x hx => ?_⟩
    have := congrArg (·.2.2) (h2 (l2.agrees ag) x hx)
    simp only [vals_cons, vals_nil, Reading.value_one] at this
    simp only [vals_append, vals_cons, vals_nil, y2 ag x hx, List.sum_cons, inGroupP, this]

theorem halves_many {last : List (Member W)} {high : Member W} (hl : V.Fits u n last) (hh : V.Fits u n [high]) (len : last.length = 4) :
    Many 120 u n (G.halves last high) 8 fun x => halvesP (vals V last x) (V.value high x) := by
  refine hC.bind (map_sim hC (n := n) (k := 34) (l := List.range' 1 3) (fun t x => V.value high x * (vals V last x).getD t 0)
    fun t _ u' j la => (mul_one' hC (la.fits hh) ((la.fits hl).get t)).imp fun _ _ _ h =>
      ⟨h.1, h.2.mono fun x _ e => by simp only [e, value_get]⟩) (by simp) ?_
  rintro p u1 l1 ⟨p0, p1, p2⟩
  have p0 : p.length = 3 := p0
  refine hC.bind (fill_many hC (l := .Zero :: p) (Reading.fits_cons.2 ⟨by simp, p1⟩) (l1.fits hh)) (by simp [p0]) ?_
  rintro q u2 l2 ⟨q0, q1, q2⟩
  refine hC.bind (gaps_many hC ((hC.next l1 l2).fits hl) q1) (by simp [p0, len]) ?_
  rintro r u3 l3 ⟨r0, r1, r2⟩
  refine hC.pure ⟨by simp [r0, q0, p0, len], Reading.fits_append.2 ⟨r1, l3.fits q1⟩, fun ag x hx => ?_⟩
  have a2 := l3.agrees ag
  simp only [vals_append, vals_cons, r2 ag x hx, q2 a2 x hx, p2 (l2.agrees a2) x hx, halvesP, Reading.value_zero]

theorem within_many {f ρ : List (Member W)} {ν : Member W} (hf : V.Fits u n f) (hρ : V.Fits u n ρ) (hν : V.Fits u n [ν])
    (len : ρ.length ≤ 8) : Many 3100 u n (G.within f ρ ν) 8 fun x => withinP (vals V f x) (vals V ρ x) (V.value ν x) := by
  have two {u' : V.World} (h : V.Fits u' n f) (i : ℕ) : V.Fits u' n [.One, f[i]!] := Reading.fits_cons.2 ⟨by simp, h.get i⟩
  refine hC.bind (both_many hC (two hf 0) (two hf 1) (by simp)) (by simp) ?_
  rintro a u1 l1 ⟨a0, a1, a2⟩
  refine hC.bind (both_many hC (two (l1.fits hf) 2) (two (l1.fits hf) 3) (by simp)) (by simp) ?_
  rintro b u2 l2 ⟨b0, b1, b2⟩
  have a0 : a.length = 3 := a0
  have b0 : b.length = 3 := b0
  refine hC.bind (both_many hC (l2.fits a1) b1 (by omega)) (by simp [a0, b0]) ?_
  rintro c u3 l3 ⟨c0, c1, c2⟩
  have c0 : c.length = 5 := by omega
  refine hC.bind (hot_many hC c1 (by omega)) (by simp [a0, b0, c0]) ?_
  rintro d u4 l4 ⟨d0, d1, d2⟩
  have d0 : d.length = 5 := by omega
  refine hC.bind (more_many hC d1) (by simp [a0, b0, c0, d0]) ?_
  rintro e u5 l5 ⟨e0, e1, e2⟩
  have m := hC.next (hC.next (hC.next (hC.next l1 l2) l3) l4) l5
  refine hC.bind ((inner_one hC (m.fits hρ) e1 (by omega)).more (k' := 146) (by omega)) (by simp [a0, b0, c0, d0]) ?_
  rintro low u6 l6 ⟨g1, g2⟩
  refine hC.bind (sum2 hC ((hC.next m l6).fits hν) g1) (by simp [a0, b0, c0, d0]) ?_
  rintro high u7 l7 ⟨i1, i2⟩
  have m' := hC.next (hC.next m l6) l7
  refine hC.bind (group_holds hC (m'.fits hf) (m'.fits hρ) ((hC.next (hC.next l5 l6) l7).fits d1) (l7.fits g1) i1 d0)
    (by simp [a0, b0, c0, d0]) ?_
  rintro ⟨rank, g⟩ u8 l8 ⟨j0, j1, j2, j3⟩
  have j0 : rank.length = 4 := j0
  refine hC.bind (fill_many hC j1 ((hC.next m' l8).fits hν)) (by simp [a0, b0, c0, d0, j0]) ?_
  rintro k u9 l9 ⟨k0, k1, k2⟩
  refine hC.bind (inGroup_many hC k1 (l9.fits j2) ((hC.next (hC.next m' l8) l9).fits hν) (by omega)) (by simp [a0, b0, c0, d0, j0]) ?_
  rintro last u10 l10 ⟨o0, o1, o2⟩
  refine ((halves_many hC o1 ((hC.next (hC.next l8 l9) l10).fits i1) o0).more (by simp [a0, b0, c0, d0, j0])).imp ?_
  rintro r u11 l11 ⟨r0, r1, r2⟩
  refine ⟨r0, r1, fun ag x hx => ?_⟩
  have a10 := l11.agrees ag
  have a9 := l10.agrees a10
  have a8 := l9.agrees a9
  have a7 := l8.agrees a8
  have a6 := l7.agrees a7
  have a5 := l6.agrees a6
  have a4 := l5.agrees a5
  have a3 := l4.agrees a4
  have a2' := l3.agrees a3
  have first : vals V d x = firstP (vals V f x) := by
    simp only [d2 a4 x hx, c2 a3 x hx, b2 a2' x hx, a2 (l2.agrees a2') x hx, vals_cons, vals_nil, value_get, Reading.value_one, firstP]
  have j := j3 a8 x hx
  have j' := congrArg (·.1) j
  have j'' := congrArg (·.2) j
  simp only at j' j''
  simp only [r2 ag x hx, o2 a10 x hx, k2 a9 x hx, j', j'', i2 a7 x hx, g2 a6 x hx, e2 a5 x hx, first, withinP]
end Refine.Yedoma.Proof.Sorting
