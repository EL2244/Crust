import Refine.MoulinMajorityFull.Proof.BatchCrossSpec
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def crossPairs (r : Row) (xb : ℕ → Ys → ℕ → Fp) (xm : Ys → ℕ → Fp) (ys : Ys) (i : ℕ) : Pairs Fp :=
  (List.range 11).map fun b => (fun k' => scaleOf r b • slot (fun g => xb (i / 4) ys (2816 * (i % 4) + g)) b k',
    fun k' => xm ys (11 * k' + b))

theorem vec_index_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i = ok v.val[i.val] := by
  have h : alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val] ⦄ := by
    step as ⟨x, hx⟩
    simpa using hx
  obtain ⟨x, e, hx⟩ := spec_imp_exists h
  rw [e, hx]

theorem cross_all_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (K : ℕ)
    (ns : alloc.vec.Vec ((core.ops.range.Range Usize) × program.Wires)) (hK : K ≤ 4 * ns.val.length)
    (xb : ℕ → Ys → ℕ → Fp) (st : ℕ → ℕ)
    (hn : ∀ b (hb : b < ns.val.length), (wv ns.val[b].2).listed = 0 ∧ m.Has (wv ns.val[b].2) 11264 (xb b) ∧
      ¬ m.Waits (wv ns.val[b].2) ∧ ns.val[b].1.start.val = st b ∧ st b + 11264 < 2 ^ 32)
    {mir : program.Wires} {vm : Wv} {xm : Ys → ℕ → Fp} (hm : IsW c mir vm) (hmh : m.Has vm 2816 xm) (hmr : ¬ m.Waits vm)
    (cls : params.Params) {k : Proof.Class} (hk : ClassReads cls k) (t : m.PreTake true (256 * K))
    (hu : ∀ j < 256 * K, m.first true + m.taken true + j ∉ m.used) (fit : m.Fits (16384 * K))
    (hq : m.count + 256 * K < 2 ^ 31 ∧ m.products + 2816 * K < 2 ^ 32)
    (starts : alloc.vec.Vec Usize) (made : alloc.vec.Vec (Option program.Masked))
    (hs : starts.val.length + K ≤ Usize.max) (hmd : made.val.length + K ≤ Usize.max) (iK : Usize) (hiK : iK.val = K) :
    batch.Circuit.run_loop2 ⟨0#usize, iK⟩ c cls ns mir starts made ⦃ z => ∃ m', Went pts c m z.1 m' (16384 * K) ∧
      m'.taken true = m.taken true + 256 * K ∧ m'.taken false = m.taken false ∧ m'.count = m.count + 256 * K ∧
      m'.products = m.products + 2816 * K ∧
      z.2.1.val.map (·.val) = starts.val.map (·.val) ++ (List.range K).map (fun i => st (i / 4) + 2816 * (i % 4)) ∧
      ∃ mks : List program.Masked, mks.length = K ∧ z.2.2.val = made.val ++ mks.map some ∧
      (∀ j (hj : j < mks.length), Places mks[j].masks (m.taken true + 256 * j, m.taken true + 256 * j + 256) ∧
        Places mks[j].revealed (m.count + 256 * j, m.count + 256 * j + 256) ∧
        m'.Has (wv mks[j].values) 256 (fun ys => below 256 fun t => pts true (m.taken true + 256 * j + t) + ys (m.count + 256 * j + t))) ∧
      ∀ ys, Steps pts ys m m' ((List.range K).map fun i => maskedOpen true 256 (crossPairs k.row xb xm ys i) 0)
        ((List.range K).map fun i => .done (below 256 fun t => pts true (m.taken true + 256 * i + t) + ys (m.count + 256 * i + t))) ⦄ := by
  have hKl := hK
  unfold batch.Circuit.run_loop2
  refine Fips.range_loop _ K (fun n (z : program.Program × alloc.vec.Vec Usize × alloc.vec.Vec (Option program.Masked)) => ∃ m',
      Went pts c m z.1 m' (16384 * n) ∧ m'.taken true = m.taken true + 256 * n ∧ m'.taken false = m.taken false ∧
      m'.count = m.count + 256 * n ∧ m'.products = m.products + 2816 * n ∧
      z.2.1.val.map (·.val) = starts.val.map (·.val) ++ (List.range n).map (fun i => st (i / 4) + 2816 * (i % 4)) ∧
      ∃ mks : List program.Masked, mks.length = n ∧ z.2.2.val = made.val ++ mks.map some ∧
      (∀ j (hj : j < mks.length), Places mks[j].masks (m.taken true + 256 * j, m.taken true + 256 * j + 256) ∧
        Places mks[j].revealed (m.count + 256 * j, m.count + 256 * j + 256) ∧
        m'.Has (wv mks[j].values) 256 (fun ys => below 256 fun t => pts true (m.taken true + 256 * j + t) + ys (m.count + 256 * j + t))) ∧
      ∀ ys, Steps pts ys m m' ((List.range n).map fun i => maskedOpen true 256 (crossPairs k.row xb xm ys i) 0)
        ((List.range n).map fun i => .done (below 256 fun t => pts true (m.taken true + 256 * i + t) + ys (m.count + 256 * i + t))))
    _ _ _ hiK (by simp) ⟨m, ⟨h, .refl c, .refl m _, f⟩, by simp, rfl, by simp, by simp, by simp, [], rfl, by simp,
      fun _ h => absurd h (by simp), fun ys => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro i it it' ⟨c1, s1, d1⟩ hi enx ⟨m1, w1, tt1, tf1, n1, p1, es1, mks, lm, ed1, hmk, st1⟩
    unfold batch.Circuit.run_loop2.body
    simp only [enx, bind_tc_ok]
    have hiK' : i.val < K := hi
    have hb : i.val / 4 < ns.val.length := by omega
    obtain ⟨pl, hh, hr, hst, hst2⟩ := hn (i.val / 4) hb
    have g1 := w1.grows
    step as ⟨t4, ht4⟩
    step as ⟨i2, hi2⟩
    have hi2' : i2.val = i.val / 4 := by rw [hi2, ht4]
    rw [vec_index_usize_eq ns i2 (by omega)]
    simp only [bind_tc_ok]
    generalize hp : ns.val[i2.val]'(by omega) = p
    obtain ⟨shown, nx⟩ := p
    have ep : ns.val[i.val / 4] = (shown, nx) := by rw [← hp]; congr 1; exact hi2'.symm
    rw [ep] at pl hh hr hst
    dsimp only at pl hh hr hst ⊢
    step as ⟨t4', ht4'⟩
    step as ⟨i4, hi4⟩
    unfold dist.COORDINATES
    step as ⟨at', hat⟩
    step as ⟨i5, hi5⟩
    have hs1len : s1.val.length + 1 ≤ Usize.max := by
      have := congrArg List.length es1; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec s1 i5 hs1len) fun s2 hs2 => ?_
    step as ⟨i6, hi6⟩
    have hlen := hh.len
    have hmade := hh.made
    have hget : ∀ l n, (wv nx).get l n = (wv nx).base + (wv nx).step * n := fun l n => by simp [Wv.get, pl]
    have hat' : at'.val = 2816 * (i.val % 4) := by rw [hat, hi4, ht4']
    have hbase : (wv nx).base + (wv nx).step * at'.val < 2 ^ 32 := by
      have := hmade at'.val (by rw [hlen, hat']; omega); rw [hget] at this
      have := lt_missing h this; omega
    step with Wires.slice_spec (isW_plain c1 rfl pl) ⟨at', i6⟩ (by simp; omega) (by simp [hlen]; omega)
      (by simp only [pl, ne_eq, not_true_eq_false, if_false]; exact hbase) as ⟨w, hw⟩
    have hi6' : i6.val = 2816 * (i.val % 4) + 2816 := by rw [hi6, hat']
    rw [hat', hi6'] at hw
    have hnx : m1.Has ((wv nx).slice (2816 * (i.val % 4)) (2816 * (i.val % 4) + 2816)) 2816
        (fun ys g => xb (i.val / 4) ys (2816 * (i.val % 4) + g)) := by
      have := (hh.grows g1).slice (a := 2816 * (i.val % 4)) (b := 2816 * (i.val % 4) + 2816) (by omega) (by omega)
      rw [show 2816 * (i.val % 4) + 2816 - 2816 * (i.val % 4) = 2816 by omega] at this
      exact this.congr fun _ _ _ => rfl
    have hnxr : ¬ m1.Waits ((wv nx).slice (2816 * (i.val % 4)) (2816 * (i.val % 4) + 2816)) :=
      ready_slice (hh.ready g1 hr) (by omega)
    have t1 : m1.PreTake true 256 := by unfold PreTake at t ⊢; rw [tt1, g1.same.2.2.1]; omega
    have hu1 : ∀ j < 256, m1.first true + m1.taken true + j ∉ m1.used := by
      intro j hj hmu
      rw [g1.first, tt1] at hmu
      rcases g1.used _ hmu with a | ⟨b', j', j1, j2, ej⟩
      · exact hu (256 * i.val + j) (by omega) (by rwa [show m.first true + (m.taken true + 256 * i.val) + j =
          m.first true + m.taken true + (256 * i.val + j) by ring] at a)
      · cases b'
        · rw [tf1] at j2; omega
        · have : m.first true + (m.taken true + 256 * i.val) + j = m.first true + j' := ej
          rw [tt1] at j2; omega
    refine spec_bind (cross_spec w1.is w1.fine hw hnx hnxr (hm.ext w1.ext) (hmh.grows g1) (hmh.ready g1 hmr) cls hk t1 hu1
      (Fits.after (fit.mono (show 16384 * i.val + 16384 ≤ 16384 * K by omega)) g1)
      ⟨by rw [n1]; have := hq.1; omega, by rw [p1]; have := hq.2; omega⟩) fun z hz => ?_
    obtain ⟨g, c2⟩ := z
    obtain ⟨m2, w2, tt2, tf2, n2, p2, im2, has2, st2, -⟩ := hz
    have hd1len : d1.val.length + 1 ≤ Usize.max := by
      have := congrArg List.length ed1; simp [lm] at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec d1 (some g) hd1len) fun d2 hd2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine ⟨m2, (w1.trans w2).mono (by ring_nf; omega), by rw [tt2, tt1]; ring, by rw [tf2, tf1], by rw [n2, n1]; ring,
      by rw [p2, p1]; ring, ?_, mks ++ [g], by simp [lm], by simp [hd2, ed1], fun j hj => ?_, fun ys => ?_⟩
    · rw [hs2, List.map_append, es1, List.range_succ, List.map_append, List.append_assoc]
      simp [hi5, hat', hst]
    · rw [List.getElem_append]
      split
      · obtain ⟨a1, a2, a3⟩ := hmk j (by assumption)
        exact ⟨a1, a2, a3.grows w2.grows⟩
      · have : j = mks.length := by simp at hj; omega
        subst this
        simp only [List.getElem_singleton]
        obtain ⟨-, pm, ps⟩ := im2
        rw [lm]; rw [tt1] at pm; rw [n1] at ps; rw [tt1, n1] at has2
        refine ⟨by simpa [add_assoc] using pm, by simpa [add_assoc] using ps, has2.congr fun ys t ht => ?_⟩
        simp only [below, add_assoc]
    · rw [show List.range (i.val + 1) = List.range i.val ++ [i.val] from List.range_succ, List.map_append, List.map_append]
      have s2 := st2 ys
      rw [tt1, n1] at s2
      have := (st1 ys).append s2
      simpa [add_assoc, crossPairs] using this
  · rintro it ⟨c1, s1, d1⟩ enx h'
    unfold batch.Circuit.run_loop2.body
    simp only [enx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

end Refine.MoulinMajorityFull.Batch
