import Refine.GlazeKeygen.Proof.Tables.New
import Refine.GlazeKeygen.Proof.Worker
/-! # One level of a pass -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Tb
open Refine.Pingo.Sto (bang_set vget sget aget vmut)
open ControlFlow

abbrev Small := Std.Array I16 16#usize
abbrev Lines := Z (Vec Line)
def short (y : Std.Array I16 16#usize) : Row := fun c => (((y.val[c.val]!).val : ℤ) : Z64)
/-- The sums for each size hold the values G. -/
def Sums (k : Held) (v : List Lines) (G : ℕ → ℕ → Row) : Prop :=
  v.length = k.c.sizes.length ∧ ∀ x < k.c.sizes.length, Is (k.c.N - 1) (k.c.N - k.c.sizes[x]!) (v[x]!).val.val (G x)
/-- What the levels below a add for the size at place x. -/
def added (k : Held) (F : ℕ → Row) (a x J : ℕ) : Row := ∑ b ∈ Finset.range a, if cnt J ≤ b then
  dif (cnt J) (fun j => (k.c.W k.c.sizes[x]! b j : Z64)) 0 • sup (k.c.N - 1) b (fun A => if cnt A = b then F A else 0) J else 0
/-- The parts of the workers, and how far they are read. -/
def Parts (k : Held) (p : ℕ) (drawn : List Small) (F : ℕ → Row) : Prop :=
  drawn.map short = ((range p).flatMap fun w => k.upTo p w k.c.m).map F
def start (k : Held) (p w : ℕ) : ℕ := ((range w).map fun v => (k.upTo p v k.c.m).length).sum
def Next (k : Held) (p : ℕ) (next : List Usize) (a : ℕ → ℕ) : Prop :=
  next.length = p ∧ ∀ w < p, (next[w]!).val = start k p w + (k.upTo p w (a w)).length

theorem upTo_succ (k : Held) (p w a) : k.upTo p w (a + 1) = k.upTo p w a ++ k.cut p w a := by simp [Held.upTo, List.range_succ]
theorem upTo_split (k : Held) (p w) {a m} (h : a ≤ m) : ∃ r, k.upTo p w m = k.upTo p w a ++ r := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => obtain ⟨r, e⟩ := ih; exact ⟨_, by rw [upTo_succ, e, List.append_assoc]⟩
theorem flat_split (g : ℕ → List ℕ) {w p} (h : w < p) : ∃ r, (range p).flatMap g = (range w).flatMap g ++ (g w ++ r) := by
  induction h with
  | refl => exact ⟨[], by simp [List.range_succ]⟩
  | step _ ih => obtain ⟨r, e⟩ := ih; exact ⟨_, by rw [List.range_succ, List.flatMap_append, e, List.append_assoc, List.append_assoc]⟩
theorem idle_lt {k : Held} (h : Facts k.c) {x} (hx : x < k.c.sizes.length) : k.c.N - k.c.sizes[x]! < k.c.m := by
  have := h.listed.2.2.2.1 _ (Pingo.Sto.bang_mem hx); unfold Class.m; omega

variable [pingo.Keys]
theorem put_row (s : Slice U32) (drawn : Slice (Std.Array I16 16#usize)) (v : Slice Line) (x : Usize) (h1 : x.val < s.val.length)
    (h2 : x.val < drawn.val.length) (h3 : (s.val[x.val]!).val < v.val.length) : rests.put_loop0_loop0 ⟨0#usize, rests.SIDE⟩ s drawn v x ⦃ u =>
      u.val.map row = (v.val.map row).set (s.val[x.val]!).val (short drawn.val[x.val]!) ⦄ := by
  have := side
  generalize hi : (s.val[x.val]!).val = n at h3
  unfold rests.put_loop0_loop0
  refine index_loop _ (fun j (u : Slice Line) => u.val.length = v.val.length ∧ (∀ y, y ≠ n → u.val[y]! = v.val[y]!) ∧
    ∀ c : Fin 16, c.val < j → row u.val[n]! c = short drawn.val[x.val]! c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u hc e ⟨l, e1, e2⟩
    have hc : i.val < 16 := by omega
    simp only [rests.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with sget drawn x h2 as ⟨d, ed⟩
    step with aget d i hc as ⟨y, ey⟩
    step with sget s x h1 as ⟨p, ep⟩
    have ec : (UScalar.cast .Usize p).val = n := by rw [Pingo.Sto.cast_small p (by scalar_tac) (.inl rfl), ep, hi]
    step with smut u (UScalar.cast .Usize p) (by omega) as ⟨o, back, eo, hb⟩
    step as ⟨o', eo'⟩
    rw [ec] at eo hb
    refine ⟨_, rfl, by simp [hb, l], fun y hy => by rw [hb, bang_set _ _ _ _ (by omega), if_neg hy, e1 y hy], fun c hc' => ?_⟩
    rw [hb, bang_set _ _ _ _ (by omega), if_pos rfl, row, eo', Array.set_val_eq, bang_set _ _ _ _ (by simpa using hc)]
    split
    · rename_i q; rw [u_cast, ey, ed, short, q]
    · rw [eo]; exact e2 c (by omega)
  · rintro it it' u e ⟨l, e1, e2⟩
    simp only [rests.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine List.ext_getElem (by simp [l]) fun y p1 p2 => ?_
    have p : y < u.val.length := by simpa using p1
    rw [List.getElem_map, List.getElem_set, ← getElem!_pos u.val y p]
    split
    · subst y; exact funext fun c => e2 c (by omega)
    · rw [List.getElem_map, e1 y (by omega), getElem!_pos]
theorem put_spec {n a : ℕ} (s : Slice U32) (drawn : Slice (Std.Array I16 16#usize)) (v : Slice Line) (L r : List ℕ) (F X : ℕ → Row)
    (hs : nats s.val = L.map (spot n a)) (hL : ∀ w ∈ L, w < 2 ^ n ∧ cnt w ≤ a) (hd : drawn.val.map short = (L ++ r).map F) (h : Is n a v.val X) :
    rests.put s drawn v ⦃ u => Is n a u.val fun A => if A ∈ L then F A else X A ⦄ := by
  obtain ⟨ls, hs⟩ := nats_map hs
  have ld : drawn.val.length = L.length + r.length := by simpa using congrArg List.length hd
  unfold rests.put rests.put_loop0
  refine index_loop _ (fun j (u : Slice Line) => Is n a u.val fun A => if A ∈ L.take j then F A else X A) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' u hi e hu
    have hi : i.val < L.length := by simpa [ls] using hi
    have m := hL _ (Pingo.Sto.bang_mem hi)
    simp only [rests.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with put_row s drawn u i (by omega) (by omega) (by rw [hs _ hi]; exact (hu.at m.1 m.2).1) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    have ed : short drawn.val[i.val]! = F L[i.val]! := by
      have := congrArg (·[i.val]?) hd
      rw [getElem!_pos drawn.val i.val (by omega), getElem!_pos L i.val hi]
      simpa [List.getElem?_eq_getElem (show i.val < drawn.val.length by omega), List.getElem?_append_left, hi] using this
    rw [Is, hy, hu, hs _ hi, set_map (lay_nodup n a) (lay_spot n a _ m.1 m.2), ed, List.take_succ_eq_append_getElem hi, getElem!_pos L i.val hi]
    congr 1; funext A
    by_cases c : A = L[i.val] <;> simp only [Function.update_apply, c, List.mem_append, List.mem_singleton, or_true, or_false, if_true, if_false]
  · rintro it it' u e hu
    simp only [rests.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    simpa [ls] using hu

variable (hw : Words64) {t : rests.Tables} {k : Held} (h : Made t k) (a : Usize) (ha : a.val < k.c.m) {F : ℕ → Row}
include h ha
theorem spots_at : ∃ v, t.at.index_usize a = ok v ∧ nats v.val = (k.level a.val).map (spot (k.c.N - 1) a.val) ∧ v.val.length ≤ 2 ^ 20 := by
  obtain ⟨l, e⟩ := map_at h.spots
  obtain ⟨v, ev, f⟩ := spec_imp_exists (Pingo.Sto.uget t.at a (by omega))
  have := e _ ha
  rw [← f] at this
  exact ⟨v, ev, this, by rw [(nats_map this).1, Held.level, lex_length]; exact h.facts.counts.1 _ ha⟩
theorem weigh_all (table : Slice Line) {X} (ht : Is (k.c.N - 1) a.val table.val X) (v : Vec Lines) {G} (hv : Sums k v.val G) :
    rests.Tables.level_loop1 ⟨0#usize, v.len⟩ t.n t.lines t.at t.terms a v table ⦃ u => Sums k u.val fun x J => G x J +
      if cnt J ≤ a.val then dif (cnt J) (fun j => (k.c.W k.c.sizes[x]! a.val j : Z64)) 0 • X J else 0 ⦄ := by
  unfold rests.Tables.level_loop1
  refine index_loop _ (fun j (u : Vec Lines) => Sums k u.val fun x J => G x J + if x < j then
    (if cnt J ≤ a.val then dif (cnt J) (fun j => (k.c.W k.c.sizes[x]! a.val j : Z64)) 0 • X J else 0) else 0) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro i it it' u hi e ⟨l, hu⟩
    have hi : i.val < k.c.sizes.length := by simpa [hv.1] using hi
    have lt := h.terms.1
    obtain ⟨e1, e2, e3⟩ := h.terms.2 _ hi
    simp only [rests.Tables.level_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
    step with Pingo.Sto.umut u i (by omega) as ⟨z, back, ez, hb⟩
    obtain ⟨⟨d, r⟩, ep, f⟩ := spec_imp_exists (Pingo.Sto.uget t.terms i (by scalar_tac))
    rw [← f] at e1 e2 e3
    simp only [ep, bind_tc_ok, uncurry_apply_pair]
    step with Pingo.Sto.uget r a (by scalar_tac) as ⟨τ, eτ⟩
    obtain ⟨lτ, hτ⟩ := e3 _ ha
    rw [← eτ] at lτ hτ
    replace lτ : τ.val.length = _ := lτ
    step with weigh_spec h.counts _ t.n d a z.val.slice table (alloc.vec.Vec.deref τ) (fun c => dif c (fun j => (k.c.W k.c.sizes[i.val]! a.val j : Z64)) 0) X _
      h.n le_rfl (e1 ▸ idle_lt h.facts hi) ha (by rw [e1, Slice.length, dval, lτ]; omega) (fun j hj => by rw [Slice.length, dval, lτ] at hj; rw [dval]; exact hτ j hj) (by rw [e1, ez]; exact hu _ hi) ht as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hb, l], fun x hx => ?_⟩
    rw [hb, bang_set _ _ _ _ (by omega)]
    split
    · subst x; rw [e1] at hy; simpa using hy
    · simpa only [show x < i.val + 1 ↔ x < i.val by omega] using hu x hx
  · rintro it it' u e ⟨l, hu⟩
    simp only [rests.Tables.level_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact ⟨l, fun x hx => by simpa [hv.1, hx] using hu x hx⟩
include hw
theorem put_all (drawn : Slice Small) {P} (hp : 1 ≤ P ∧ P ≤ 2 ^ 20) (hd : Parts k P drawn.val F) (next : Slice Usize)
    (hn : Next k P next.val fun _ => a.val) (table : Slice Line) (ht : Is (k.c.N - 1) a.val table.val 0) :
    rests.Tables.level_loop0 ⟨0#usize, next.len⟩ t.at a drawn next table ⦃ x u => Next k P x.val (fun _ => a.val + 1) ∧
      Is (k.c.N - 1) a.val u.val fun A => if cnt A = a.val then F A else 0 ⦄ := by
  obtain ⟨v, ev, hv, lv⟩ := spots_at h a ha
  have lv' := (nats_map hv).1
  have ln : next.len.val = P := by simpa using hn.1
  unfold rests.Tables.level_loop0
  refine index_loop _ (fun j (s : Slice Usize × Slice Line) => Next k P s.1.val (fun w => if w < j then a.val + 1 else a.val) ∧
    Is (k.c.N - 1) a.val s.2.val fun A => if A ∈ (range j).flatMap (k.cut P · a.val) then F A else 0) _ _ _ _ (by simp)
    ⟨by simpa using hn, ht.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro w it it' ⟨x, u⟩ hi e ⟨⟨lx, hx⟩, hu⟩
    rw [ln] at hi
    simp only at lx hx hu
    have hl : w.val < x.val.length := by omega
    have lx' : x.len.val = P := by simpa using lx
    simp only [rests.Tables.level_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ev]
    step with part_spec hw v.len w x.len (by scalar_tac) (by omega) (by omega) as ⟨p, q, e1, e2, e3, e4⟩
    simp only [alloc.vec.Vec.len_val, lx', alloc.vec.Vec.length, lv'] at e1 e2 e4
    step as ⟨s, es, _⟩
    have hs : nats s.val = (k.cut P w.val a.val).map (spot (k.c.N - 1) a.val) := by
      rw [es, List.slice, nats, List.map_take, List.map_drop, ← nats, hv, Held.cut, ← e1, ← e2, List.map_take, List.map_drop]
    have lc : (k.cut P w.val a.val).length = q.val - p.val := by
      rw [Held.cut, ← e1, ← e2, List.length_take, List.length_drop]; omega
    step with sget x w hl as ⟨c, ec⟩
    have ec : c.val = ((range w.val).flatMap (fun w => k.upTo P w k.c.m) ++ k.upTo P w.val a.val).length := by
      rw [ec, hx _ hi, if_neg (by omega), List.length_append, List.length_flatMap, start]
    obtain ⟨r, er⟩ := upTo_split k P w.val (show a.val + 1 ≤ k.c.m from ha)
    obtain ⟨r', er'⟩ := flat_split (fun w => k.upTo P w k.c.m) hi
    have hz : drawn.val.map short = (((range w.val).flatMap (fun w => k.upTo P w k.c.m) ++ k.upTo P w.val a.val) ++ (k.cut P w.val a.val ++ (r ++ r'))).map F := by
      rw [hd, er', er, upTo_succ]; simp only [List.append_assoc]
    have lz : drawn.val.length = c.val + (q.val - p.val + (r ++ r').length) := by
      have := congrArg List.length hz
      rwa [List.length_map, List.length_map, List.length_append, ← ec, List.length_append, lc] at this
    have : drawn.val.length ≤ Usize.max := by scalar_tac
    step as ⟨d, ed, _⟩
    step with put_spec s d u _ (r ++ r') F _ hs (fun y hy => by
      have := (mem_level h.facts).1 (List.mem_of_mem_drop (List.mem_of_mem_take hy)); exact ⟨this.1, this.2.le⟩)
      (by rw [ed, List.map_drop, hz, List.map_append, List.drop_left' (by rw [List.length_map, ec])]) hu as ⟨u', hu'⟩
    step as ⟨g, eg⟩
    step with sget x w hl as ⟨c', ec'⟩
    have ec' : c'.val = c.val := by rw [ec', ec, hx _ hi, if_neg (by omega), List.length_append, List.length_flatMap, start]
    step as ⟨s', es'⟩
    step as ⟨x', ex'⟩
    refine ⟨_, rfl, ⟨by simp [ex', lx], fun y hy => ?_⟩, hu'.congr fun A _ => ?_⟩
    · rw [ex', Slice.set_val_eq, bang_set _ _ _ _ hl]
      beta_reduce
      split
      · subst y
        rw [List.length_append, List.length_flatMap] at ec
        rw [if_pos (by omega), upTo_succ, List.length_append, lc, start]; omega
      · rw [hx y hy]; simp only [show y < w.val + 1 ↔ y < w.val by omega]
    · simp only [List.range_succ, List.flatMap_append, List.mem_append, List.flatMap_singleton]
      by_cases c1 : A ∈ k.cut P w.val a.val <;> simp only [c1, or_true, or_false, if_true, if_false]
  · rintro it it' ⟨x, u⟩ e ⟨⟨lx, hx⟩, hu⟩
    simp only [rests.Tables.level_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    rw [ln] at hx hu
    refine ⟨⟨lx, fun y hy => by simpa [hy] using hx y hy⟩, hu.congr fun A hA => ?_⟩
    rw [cut_flat k hp.1]
    exact if_congr ((mem_level h.facts).trans (and_iff_right (mem_lay hA).1)) rfl rfl
theorem level_spec (drawn : Slice Small) {P} (hp : 1 ≤ P ∧ P ≤ 2 ^ 20) (hd : Parts k P drawn.val F) (next : Slice Usize)
    (hn : Next k P next.val fun _ => a.val) (y : rests.Memory) (hl : y.level.val.length = lines (k.c.N - 1) (k.c.m - 1))
    (hy : Sums k y.sums.val (added k F a.val)) : t.level a drawn next y ⦃ x y' => Next k P x.val (fun _ => a.val + 1) ∧
      y'.level.val.length = lines (k.c.N - 1) (k.c.m - 1) ∧ Sums k y'.sums.val (added k F (a.val + 1)) ⦄ := by
  obtain ⟨v, ev, hv⟩ := h.counts.get t.n h.n.le
  obtain ⟨c, ec, hc⟩ := hv a ha
  rw [h.n] at hc
  have := lines_mono (k.c.N - 1) (show a.val ≤ k.c.m - 1 by omega)
  unfold rests.Tables.level
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ev, ec]
  step with alloc.vec.Vec.index_mut_RangeTo_spec y.level.val ⟨c⟩ (by simp only; omega) as ⟨s, back, _, ls, hb⟩
  step with clear_is s (ls.trans hc) as ⟨s1, h1⟩
  step with put_all hw h a ha drawn hp hd next hn s1 h1 as ⟨x, s2, hx, h2⟩
  step with sum_spec h.counts _ t.n a s2 false _ h.n le_rfl ha h2 as ⟨s3, h3⟩
  step with weigh_all h a ha s3 h3 y.sums hy as ⟨u, hu⟩
  refine ⟨hx, by simpa [alloc.vec.Vec.length, hb] using hl, hu.1, fun x hx => (hu.2 x hx).congr fun J _ => ?_⟩
  simp [added, Finset.sum_range_succ]

end Tb
end Refine.GlazeKeygen
