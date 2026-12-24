import Refine.SeedEngine.Proof.Link.ExpandRows
import Refine.SeedEngine.Proof.Link.ExpandCoin
/-! # The powers that the second coin gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)
open Refine.Mldsa (Gives read)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo}

theorem gamma_pos : ∀ i < 23, ((List.range 23).map fun i => gammaWeight (.ofNat 23 i))[i]! ≠ 0 := by decide +kernel
theorem gamma_at (i : ℕ) : ((List.range 23).map fun i => gammaWeight (.ofNat 23 i))[i % 23]! = gammaWeight (.ofNat 23 i) := by
  have : i % 23 < 23 := Nat.mod_lt _ (by norm_num)
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_range]
  congr 1
  exact Fin.ext (Nat.mod_mod _ _)
theorem rows_congr {v n f g} (h : Rows v n f) (e : ∀ i < n, f i = g i) : Rows v n g := ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩

/-- The powers of the first M moduli. -/
def Made (χ : ℕ → Expo) (M : ℕ) (a : alloc.vec.Vec (alloc.vec.Vec k.K)) (b : alloc.vec.Vec link.powers.Tables)
    (c : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)) : Prop :=
  a.val.map (elsK ·.val) = (List.range M).map (fun m => (List.range (sumCount m)).map fun t => gen ^ (-χ (9 * m + t)).val) ∧
  (b.val.length = M ∧ ∀ m (h : m < b.val.length),
    Tabled b.val[m] ((List.range (sumCount m)).map fun t => gen ^ (χ (9 * m + t)).val) (widthN m)) ∧
  c.val.length = M ∧ ∀ m (h : m < c.val.length), ∃ u v, c.val[m].val = [u, v] ∧
    Rows u.val (widthN m * sumCount m) (fun i => gen ^ (etaN m χ i).val + 1) ∧
    Rows v.val (widthK m * sumCount m) fun i => gen ^ (etaK m χ i).val + 1
theorem all_snoc {α : Type} {l l' : List α} {a : α} {n : ℕ} {p : ℕ → α → Prop} (e : l' = l ++ [a]) (hl : l.length = n)
    (h : ∀ m (h : m < l.length), p m l[m]) (ha : p n a) : l'.length = n + 1 ∧ ∀ m (h : m < l'.length), p m l'[m] := by
  subst e hl
  refine ⟨by simp, fun m hm => ?_⟩
  by_cases c : m < l.length
  · rw [List.getElem_append_left c]; exact h m c
  · obtain rfl : m = l.length := by simp at hm; omega
    simpa using ha

theorem moduli_loop (W : Words64) (h : LinkOk P) {T : Tape} {n : ℕ} (st : mldsa.keccak.Stream) (g : Gives st T 0)
    (gamma : alloc.vec.Vec U32) (hg : nats gamma.val = (List.range 23).map fun i => gammaWeight (.ofNat 23 i)) (top : Usize)
    (h1 : 1 ≤ top.val) (h2 : top.val ≤ 2) (hn : 20 * top.val - 11 ≤ Nat.count (Taken T) n) :
    link.State.expand_loop1 ⟨0#usize, top⟩ P st gamma (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ p inverses tables fixed => p = P ∧ Made (chi T) top.val inverses tables fixed ⦄ := by
  unfold link.State.expand_loop1
  refine index_loop _ (fun t (z : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec k.K) × alloc.vec.Vec link.powers.Tables ×
      alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)) =>
    (t ≤ 1 → ∃ j, Gives z.1 T (32 * j) ∧ Nat.count (Taken T) j = 9 * t) ∧ Made (chi T) t z.2.1 z.2.2.1 z.2.2.2) _ _ _ _ (by simp)
    ⟨fun _ => ⟨0, g, rfl⟩, rfl, ⟨rfl, fun _ c => by simp at c⟩, rfl, fun _ c => by simp at c⟩ ?_ ?_
  · rintro m it it' ⟨st', a, b, c⟩ hm e ⟨hj, ha, hb, hc⟩
    have m1 : m.val ≤ 1 := by omega
    obtain ⟨j, j1, j2⟩ := hj m1
    dsimp only at ha hb hc j1
    have sz := sizes m1
    have := @usize_big
    have la : a.val.length = m.val := by simpa using congrArg List.length ha
    have lb := hb.1
    have lc := hc.1
    simp only [link.State.expand_loop1.body, e, bind_tc_ok]
    step with moduli_spec m m1 as ⟨M, _, _, M1, _⟩
    step with chis_spec (n := n) st' m M.sums m1 M1 (by unfold sumCount; split <;> omega) j1 j2 as ⟨s1, bases, inv, scaled, j', e0, e0', e1, e2, e3⟩
    step with counts_spec W P.numbers m h.lengths.2.1 (fun n hn => (h.numbers n hn).2.1) as ⟨count⟩
    obtain ⟨l1, g1⟩ := elK_of_elsK e1
    obtain ⟨l2, g2⟩ := elK_of_elsK e2
    obtain ⟨l3, g3⟩ := elK_of_elsK e3
    apply spec_bind (Pₘ := fun r : alloc.vec.Vec (Array k.K 64#usize) =>
      Rows r.val (widthN m.val * sumCount m.val) fun i => gen ^ (etaN m.val (chi T) i).val + 1)
    · split <;> rename_i z
      · have z : m.val = 0 := by rw [z]; rfl
        rw [z] at l2 g2 ⊢
        refine spec_mono (fixed_spec W inv.deref gamma.deref (by simpa [sumCount] using l2) (by simpa using congrArg List.length hg)
          (by rw [deref_val, hg]; exact gamma_pos)) fun r hr => rows_congr hr fun i hi => ?_
        rw [deref_val, deref_val, g2 (i / 23) (Nat.div_lt_of_lt_mul hi), hg, gamma_at, etaN, ← mul_neg, pw_mul]; rfl
      · have z : m.val = 1 := by have : m.val ≠ 0 := fun c => z (UScalar.eq_of_val_eq c); omega
        step with moduli_spec m m1 as ⟨M2, _, _, _, M3, _⟩
        refine spec_mono (doubled_spec inv.deref M2.bits (by simpa using l2) (by omega) M3 (by omega) (by omega)) fun r hr =>
          rows_congr hr fun i hi => ?_
        rw [deref_val, g2 _ (Nat.div_lt_of_lt_mul hi), etaN, ← mul_neg, pw_mul, z]; rfl
    intro first hfirst
    step with moduli_spec m m1 as ⟨M2, _, _, _, _, M3⟩
    step with doubled_spec scaled.deref M2.quotient (c := sumCount m.val) (by simpa using l3) (by omega) M3 (by omega) (by omega) as ⟨second, hsecond⟩
    step as ⟨c1, hc1⟩
    step with moduli_spec m m1 as ⟨M4, _, _, _, M5, _⟩
    step with (tables_holds W).1 bases.deref M4.bits count (by simp [l1]; omega) (by rw [M5]; unfold widthN; split <;> simp) as ⟨tab, htab⟩
    step as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, fun c => ⟨j', e0, by rw [e0', show m.val = 0 by omega]; rfl⟩, ?_,
      all_snoc (p := fun m s => Tabled s ((List.range (sumCount m)).map fun t => gen ^ (chi T (9 * m + t)).val) (widthN m)) hb1 lb hb.2 ?_,
      all_snoc (p := fun m (s : Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize) => ∃ u v, s.val = [u, v] ∧
        Rows u.val (widthN m * sumCount m) (fun i => gen ^ (etaN m (chi T) i).val + 1) ∧
        Rows v.val (widthK m * sumCount m) fun i => gen ^ (etaK m (chi T) i).val + 1) hc1 lc hc.2 ⟨first, second, rfl, hfirst, ?_⟩⟩
    · dsimp only
      rw [ha1, List.map_append, ha, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, e2]
    · rwa [deref_val, e1, M5] at htab
    · refine rows_congr hsecond fun i hi => ?_
      rw [deref_val, g3 _ (Nat.div_lt_of_lt_mul hi), ← pow_mul, ← pw_mul, etaK, ← mul_neg, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  · rintro it it' ⟨st', a, b, c⟩ e ⟨-, h1⟩
    simp only [link.State.expand_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1⟩

theorem expand_spec (h : Showing P s x) (y : Linked) (rid g : Array U8 64#usize) (t : (replyAt P x (coinPlace P 1)).There) {n : ℕ}
    (hn : 20 * moduli P - 11 ≤ Nat.count (Taken (coinTape P (bytes rid.val) x 1)) n) :
    link.State.expand P rid g s ⦃ w => Expanded P y (bytes g.val) (chi (coinTape P (bytes rid.val) x 1)) w ⦄ := by
  unfold link.State.expand
  step with coin_spec h rid 2#u8 (j := 1) (by norm_num) rfl t as ⟨st, hst⟩
  step with gammas_spec as ⟨gamma, hg⟩
  step with linked_spec (P := P) (ring := .P26) h.link.ties as ⟨b, _, hb, _⟩
  step as ⟨i, hi⟩
  have ei : 1 + i.val = moduli P := by
    rw [moduli, hi]
    cases b
    · rw [if_neg fun c => by simpa using hb.2 c]; simp
    · rw [if_pos (hb.1 rfl)]; simp
  have mb := moduli_bounds (P := P)
  have := @usize_big
  step as ⟨i1, hi1⟩
  have e1 : i1.val = moduli P := by rw [← ei]; simpa using hi1
  refine spec_bind (moduli_loop (n := n) h.words h.link st hst gamma hg i1 (by omega) (by omega) (e1 ▸ hn)) ?_
  rintro ⟨p, a, b', c⟩ ⟨e, h1, h2, h3⟩
  subst e
  rw [e1] at h1 h2 h3
  step with fromElem_spec (core.clone.CloneallocvecVec (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone)) _
    (vecClone_eq _ laneClone _) as ⟨v, hv⟩
  exact ⟨rfl, h1, h2, h3, by simp [hv], fun l hl => .inl (by simp [hv])⟩

theorem root_inner {g w} (hw : Expanded P y g χ w) (e : Slice U32) (m : Usize) (out : k.K) (hm : m.val < moduli P)
    (hl : e.val.length = sumCount m.val) (he : ∀ z ∈ e.val, z.val < modValue m.val) :
    link.State.root_loop0_loop0 ⟨0#usize, e.len⟩ w out e m ⦃ w' r => w' = w ∧
      elK r = elK out * ∏ t ∈ range (sumCount m.val), gen ^ (χ (9 * m.val + t) * (((e.val[t]!).val : Expo) - modValue m.val)).val ⦄ := by
  have m1 : m.val ≤ 1 := by have := moduli_bounds (P := P); omega
  have sz := sizes m1
  have lw : w.inverses.val.length = moduli P := by simpa using congrArg List.length hw.inverses
  have ev : elsK (w.inverses.val[m.val]'(by omega)).val = (List.range (sumCount m.val)).map fun t => gen ^ (-χ (9 * m.val + t)).val := by
    have := congrArg (·[m.val]?) hw.inverses
    simpa [hm, lw] using this
  obtain ⟨lv, gv⟩ := elK_of_elsK ev
  unfold link.State.root_loop0_loop0
  refine index_loop _ (fun i (r : k.K) =>
    elK r = elK out * ∏ t ∈ range i, gen ^ (χ (9 * m.val + t) * (((e.val[t]!).val : Expo) - modValue m.val)).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r ht en I
    have ht : t.val < sumCount m.val := by simpa [hl] using ht
    simp only [link.State.root_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨v', hv'⟩
    subst hv'
    step as ⟨a, ha⟩
    step with moduli_spec m m1 as ⟨M, _, M1, _⟩
    step as ⟨i, hi⟩
    have hq : i.val < modValue m.val := hi ▸ he _ (List.getElem_mem _)
    step as ⟨i1, hi1⟩
    step with short_power_spec a i1 (by rw [hi1, M1]; omega) as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [hc, I, hb, prod_range_succ, mul_assoc, get_at ha rfl, gv _ ht, ← pw_mul', hi1, M1, Nat.cast_sub hq.le, ← get_at hi rfl,
      neg_mul, ← mul_neg, neg_sub]
  · intro it it' r en I
    simp only [link.State.root_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hl] using I⟩

theorem root_spec (h : Showing P s x) (hd : DealerOk P d) {g w} (hw : Expanded P y g χ w)
    (t : ∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There) : link.State.root P d w s ⦃ r => elK r = claimOf χ d (noteAt P x) ⦄ := by
  unfold link.State.root link.State.root_loop0
  refine index_loop _ (fun i (z : link.Powers × k.K) => z.1 = w ∧ elK z.2 = gen ^ ((d.sums.val.take i).map fun u =>
    claimed (modValue u.modulus.val) (fun t : Fin (sumCount u.modulus.val) => noteAt P x u t) fun t => χ (9 * u.modulus.val + t)).sum.val)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w', r⟩ hi en ⟨rfl, I⟩
    have hi : i.val < d.sums.val.length := by simpa using hi
    have mem := List.getElem_mem hi
    simp only [link.State.root_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    subst ha
    step with reply_is h _ (hd.sums _ mem).2.1 (t _ mem) as ⟨v, hv⟩
    step as ⟨e, he⟩
    step as ⟨b, hb⟩
    subst hb
    obtain ⟨-, r2, r3⟩ := tied_words hv
    have r1 := tied_word hv
    rw [← he] at r1 r2 r3
    step with root_inner hw e _ r (sums_moduli h.link hd mem) (r3 (t _ mem)) r2 as ⟨w1, z, z1, z2⟩
    refine ⟨_, rfl, z1, ?_⟩
    dsimp only at I ⊢
    rw [z2, I, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append, pw_add, Option.toList_some,
      List.map_singleton, List.sum_singleton, claimed, pw_sum, prod_range]
    simp only [r1, noteAt]
  · rintro it it' ⟨w', r⟩ en ⟨-, I⟩
    simp only [link.State.root_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at I

end Refine.SeedEngine.Batch.Proof.Link
