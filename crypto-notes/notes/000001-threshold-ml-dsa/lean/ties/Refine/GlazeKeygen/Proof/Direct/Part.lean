import Refine.GlazeKeygen.Proof.Direct.Sums
/-! # One part of the first program -/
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
open Refine.Pingo.Sto (vget vmut sget aget bang_set)
open ControlFlow

namespace Blk
theorem batch_eq (S b : List U32) (n i j : ℕ) (hi : i = 16 * n) (hj : j = min S.length (16 * (n + 1))) (hb : b = List.slice i j S) :
    nats b = ((nats S).drop (16 * n)).take 16 ∧ (nats S).take (16 * (n + 1)) = (nats S).take (16 * n) ++ nats b := by
  have : nats b = ((nats S).drop (16 * n)).take 16 := by
    rw [hb, hi, hj, List.slice, nats, nats, ← List.map_drop, ← List.map_take]
    congr 1
    exact List.take_eq_take_iff.2 (by simp; omega)
  exact ⟨this, by rw [this, mul_add, List.take_add]⟩
theorem cut_sub (k : Held) (parts w a : ℕ) : (k.cut parts w a).Sublist (k.level a) := (List.take_sublist ..).trans (List.drop_sublist ..)
theorem fine_append {k : Held} {L L'} : k.Fine (L ++ L') ↔ k.Fine L ∧ k.Fine L' := List.forall_mem_append
theorem level_le {k : Held} (F : Facts k.c) {a} (ha : a < k.c.m) : (k.level a).length ≤ 2 ^ 20 := by rw [Held.level, lex_length]; exact F.counts.1 a ha
theorem upTo_succ (k : Held) (parts w a : ℕ) : k.upTo parts w (a + 1) = k.upTo parts w a ++ k.cut parts w a := by
  simp [Held.upTo, List.range_succ, List.flatMap_append]
theorem fine_upTo {k : Held} {parts w a n} (h : k.Fine (k.upTo parts w n)) (ha : a < n) : k.Fine (k.cut parts w a) := fun x hx =>
  h x (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, hx⟩)
theorem min_val (a b r : Usize) (h : r = core.cmp.impls.OrdUsize.min a b) : r.val = min a.val b.val := by
  rw [h, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
theorem deref_eq {T : Type} (v : Vec T) : v.deref = v.slice := Slice.ext _ _ (by simp [alloc.vec.Vec.deref]; rfl)
theorem put_val {T : Type} (v : Vec T) (i : ℕ) (s : List T) : (v.setSlice! i s).val = v.val.setSlice! i s := Slice.setSlice!_val ..
theorem clone_grid {T} (c : core.clone.Clone T) (a : Std.Array T 256#usize) (h : ∀ x, c.clone x = ok x) : (core.clone.CloneArray 256#usize c).clone a = ok a := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun x _ => h x); exact e
theorem batch16 : rests.BATCH = 16#usize := by simp [rests.BATCH]

structure IsAsked (y : rests.Asked) (k : Held) (sets : List (Finset ℕ)) : Prop where
  idle : nats y.idle.val = sets.map k.idle
  sized : y.sized.length = sets.length ∧ ∀ x < sets.length, ∃ t ∈ y.tables.val[(y.sized.val[x]!).val]?, t.val.map (ints ·.val) =
    (range k.c.m).map fun a => (range (min a (k.c.N - sets[x]!.card) + 1)).map (k.c.W sets[x]!.card a)
/-- For each set, v holds the sums for the share and for Y over the list F of the set. -/
def Outs (v : List Ints) (k : Held) (sets : List (Finset ℕ)) (F : ℕ → List ℕ) : Prop :=
  Blocks (fun t e (y : I64) => y.val ≡ tot k sets[t / 2]!.card (k.idle sets[t / 2]!) (t % 2) (F (t / 2)) e [ZMOD 2 ^ 64]) v k.c.polys (2 * sets.length)
theorem Outs.congr {v k sets F F'} (h : Outs v k sets F) (e : ∀ s < sets.length, (F s).Perm (F' s)) : Outs v k sets F' :=
  h.imp fun t ht _ _ _ g => by rwa [← tot_perm _ _ _ _ _ (e _ (by omega))]

variable [pingo.Keys] (hw : Words64) {s} {k : Held} (h : IsSource s k) {p} (hp : IsPlan p k) (seeds : Slice U8) (hd : Seeded seeds.val k)
include hw h
section
include hp hd
theorem gathered_spec (idle : Slice U32) (I : ℕ → ℕ) (hc : idle.length ≤ 2 ^ 31) (hI : ∀ s < idle.length, (idle.val[s]!).val = I s) (a w : Usize)
    (ha : a.val < k.c.m) (h1 : w.val < p.parts.val) {x L} (hx : IsWorker x k L) (sums : Slice Short) (hs : Sums sums.val k I idle.length fun _ => []) :
    rests.gathered s seeds p idle a w x sums ⦃ r y v => let C := k.cut p.parts.val w.val a.val
      if k.Fine C then r = .Ok () ∧ IsWorker y k (L ++ C) ∧ Sums v.val k I idle.length fun _ => C else r = .Err .Own ⦄ := by
  have F := h.cls.facts
  unfold rests.gathered rests.gathered_loop
  step with plan_sets hw h hp a w ha h1 as ⟨S, eS⟩
  have sub := eS ▸ cut_sub k p.parts.val w.val a.val
  have ls : S.val.length ≤ 2 ^ 20 := by simpa [nats] using sub.length_le.trans (level_le F ha)
  rw [← eS]
  simp only [batch16]
  step as ⟨n, en⟩
  refine span_loop stepsSize _ (fun j (y : rests.Worker × Slice Short) => k.Fine ((nats S.val).take (16 * j)) ∧ IsWorker y.1 k (L ++ (nats S.val).take (16 * j)) ∧
    Sums y.2.val k I idle.length fun _ => (nats S.val).take (16 * j)) _ _ _ _ ⟨by simp [Held.Fine], by simpa using hx, by simpa using hs⟩ ?_ ?_
  · rintro j it it' ⟨y, v⟩ - hj e ⟨g1, g2, g3⟩
    have hj : 16 * j.val < S.val.length := by simp at en; omega
    simp only [rests.gathered_loop.body, e, bind_tc_ok, uncurry_apply_pair, batch16, deref_eq]
    step with mul_ok hw 16#usize j (16 * j.val) rfl (by omega) as ⟨i, ei⟩
    step with add_ok hw j 1#usize (j.val + 1) rfl (by omega) as ⟨i2, e2⟩
    step with mul_ok hw 16#usize i2 (16 * (j.val + 1)) (by rw [e2]; rfl) (by omega) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4 := min_val _ _ _ e4
    simp only [Slice.len_val, Slice.length, e3] at e4
    step as ⟨b, eb, lb⟩
    obtain ⟨b1, b2⟩ := batch_eq S.val b.val j.val _ _ ei e4 eb
    have mem (w) (hw : w ∈ nats b.val) : w ∈ nats S.val := List.mem_of_mem_drop (List.mem_of_mem_take (b1 ▸ hw))
    have l16 : b.length ≤ 16 := by omega
    step with worker_make hw h g2 seeds hd a ha b (fun w hw => sub.subset (mem w hw)) l16 as ⟨r, y', hr⟩
    split at hr
    · rename_i c
      obtain ⟨rfl, r2, r3⟩ := hr
      simp only [Pingo.branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with gather_spec hw h.cls idle b y'.batch.val.slice v _ I hc hI l16
        (fun w hw => (Alg.mem_level F.sizes.2.2.1 (sub.subset (mem w hw))).2 ▸ ha) r2.room.1 r3 g3 as ⟨v', hv⟩
      step with worker_count hw h hp r2 p.factors.slice rfl a ha b (fun w hw => sub.subset (mem w hw)) l16 r3 as ⟨y'', r2, _⟩
      exact .inl ⟨_, rfl, by rw [b2]; exact fine_append.2 ⟨g1, c⟩, by rwa [b2, ← List.append_assoc], by rwa [b2]⟩
    · rename_i c
      subst hr
      simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, (if_neg fun g => c fun w hw => g w (mem w hw)).mpr rfl⟩
  · rintro it it' ⟨y, v⟩ e g
    simp only [rests.gathered_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [nats] at en ⊢; omega)] at g
    exact ⟨_, rfl, (if_pos g.1).mpr ⟨rfl, g.2⟩⟩
end
variable {y} {sets : List (Finset ℕ)} (hy : IsAsked y k sets) (hl : sets.length ≤ 2 ^ 31)
  (hs : ∀ S ∈ sets, S ⊆ Finset.range k.c.N ∧ k.i ∈ S ∧ S.card ∈ k.c.sizes)
include hy hl hs
theorem folds_spec (count m polys a : Usize) (ec : count.val = sets.length) (em : m.val = k.c.m) (ep : polys.val = k.c.polys) (ha : a.val < k.c.m) (L C : List ℕ)
    (hC : C.Sublist (k.level a.val)) (out : Z (Vec Ints)) (sums : Z (Vec Short)) (ho : Outs out.val.val k sets fun _ => L)
    (hu : Sums sums.val.val k (k.idle sets[·]!) sets.length fun _ => C) :
    rests.direct_part_loop0_loop0 ⟨0#usize, count⟩ y.sized y.tables s.class m polys out sums a ⦃ out' sums' =>
      Outs out'.val.val k sets (fun _ => L ++ C) ∧ Sums sums'.val.val k (k.idle sets[·]!) sets.length fun _ => [] ⦄ := by
  have F := h.cls.facts
  obtain ⟨p1, p2, m1, m2⟩ := polys_le F
  unfold rests.direct_part_loop0_loop0
  refine index_loop _ (fun n (z : Z (Vec Ints) × Z (Vec Short)) => Outs z.1.val.val k sets (fun t => if t < n then L ++ C else L) ∧
    Sums z.2.val.val k (k.idle sets[·]!) sets.length fun t => if t < n then [] else C) _ _ _ _ (by simp) ⟨by simpa using ho, by simpa using hu⟩ ?_ ?_
  · rintro x it it' ⟨o, v⟩ hx e ⟨h1, h2⟩
    rw [ec] at hx
    dsimp only at h1 h2
    simp only [rests.direct_part_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, deref_eq]
    have u1 : x.val * k.c.m + k.c.m ≤ sets.length * k.c.m := by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hx
    have u2 : sets.length * k.c.m ≤ 2 ^ 31 * 9 := Nat.mul_le_mul hl m2
    step with mul_ok hw x m (x.val * k.c.m) (by rw [em]) (by omega) as ⟨i, ei⟩
    step with mul_ok hw i polys (x.val * k.c.m * k.c.polys) (by rw [ei, ep]) (small (by omega) (by omega)) as ⟨i1, e1⟩
    step with add_ok hw x 1#usize (x.val + 1) rfl (by omega) as ⟨i2, e2⟩
    step with mul_ok hw i2 m (x.val * k.c.m + k.c.m) (by rw [em, e2, add_one_mul]) (by omega) as ⟨i3, e3⟩
    step with mul_ok hw i3 polys ((x.val * k.c.m + k.c.m) * k.c.polys) (by rw [e3, ep]) (small (by omega) (by omega)) as ⟨i4, e4⟩
    have f := h2.fits u1
    have ab : i1.val ≤ i4.val := by rw [e1, e4]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨own, back, a1, _, a3⟩
    have sub := h2.sub _ _ u1 e1 e4 a1
    step with Pingo.Sto.uget y.sized x (by rw [← hy.sized.1] at hx; exact hx) as ⟨n, en⟩
    obtain ⟨t, t1, t2⟩ := hy.sized.2 _ hx
    obtain ⟨lt, t1⟩ := List.getElem?_eq_some_iff.1 (en ▸ t1)
    step as ⟨t', et⟩
    obtain rfl : t' = t := et.trans t1
    have la : a.val < t'.val.length := by have := congrArg List.length t2; simp at this; omega
    step as ⟨ws, ew⟩
    have ew : ints ws.val = (range (min a.val (k.c.N - sets[x.val]!.card) + 1)).map (k.c.W sets[x.val]!.card a.val) := by
      have := congrArg (·[a.val]?) t2
      simp only [List.getElem?_map, List.getElem?_eq_getElem la, List.getElem?_range ha, Option.map_some, Option.some.injEq] at this
      rw [ew]; exact this
    step with mul_ok hw 2#usize x (2 * x.val) rfl (by omega) as ⟨i6, e6⟩
    step with mul_ok hw i6 polys (2 * x.val * k.c.polys) (by rw [e6, ep]) (small (by omega) (by omega)) as ⟨i7, e7⟩
    step with add_ok hw x 1#usize (x.val + 1) rfl (by omega) as ⟨i8, e8⟩
    step with mul_ok hw 2#usize i8 (2 * x.val + 2) (by rw [e8]; rfl) (by omega) as ⟨i9, e9⟩
    step with mul_ok hw i9 polys ((2 * x.val + 2) * k.c.polys) (by rw [e9, ep]) (small (by omega) (by omega)) as ⟨i10, e10⟩
    have u3 : 2 * x.val + 2 ≤ 2 * sets.length := by omega
    have f' := h1.fits u3
    have ab' : i7.val ≤ i10.val := by rw [e7, e10]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨two, back', c1, _, c3⟩
    have sub' := h1.sub _ _ u3 e7 e10 c1
    obtain ⟨s1, s2, s3⟩ := hs _ (Pingo.Sto.bang_mem hx)
    have few (w) (hw : w ∈ C) : pop w = a.val ∧ pop (w &&& k.idle sets[x.val]!) < min a.val (k.c.N - sets[x.val]!.card) + 1 := by
      have a1 := (Alg.mem_level F.sizes.2.2.1 (hC.subset hw)).2
      have a2 := pop_and_le w (k.idle sets[x.val]!)
      rw [(idle_facts F.sizes.2.2.1 h.i.2 s1 s2).2.1] at a2
      omega
    step with fold_spec hw h.cls a ha ws.slice sets[x.val]!.card _ (by omega) ew own two (fun j => gat k (k.idle sets[x.val]!) j C)
      (fun b => tot k sets[x.val]!.card (k.idle sets[x.val]!) b L)
      (sub.imp fun j hj e _ z g => exact32 (by simpa only [(split_at hj).1, (split_at hj).2, lt_irrefl, if_false] using g)
        ((gat_lt h.cls.listed h.i.2 ha hC ..).trans (by norm_num)))
      (sub'.imp fun b hb e _ z g => by
        simpa only [show (2 * x.val + b) / 2 = x.val by omega, show (2 * x.val + b) % 2 = b by omega, lt_irrefl, if_false] using g) as ⟨own', two', r1, r2⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [c3, put_val]
      refine h1.put _ 2 u3 r2 e7 (fun b hb e _ z g => ?_) fun t _ o e _ z g => ?_
      · rw [regroup k _ _ b _ _ e C few, ← tot_append] at g
        simpa only [show (2 * x.val + b) / 2 = x.val by omega, show (2 * x.val + b) % 2 = b by omega, Nat.lt_succ_self, if_true] using g
      · dsimp only
        rwa [if_congr (show t / 2 < x.val + 1 ↔ t / 2 < x.val by omega) rfl rfl]
    · dsimp only
      rw [a3, put_val]
      refine h2.put _ _ u1 r1 e1 (fun j hj e _ z g => ?_) fun t _ o e _ z g => ?_
      · simp only [(split_at hj).1, (split_at hj).2, Nat.lt_succ_self, if_true]
        split at g
        · rw [g]; rfl
        · rw [g, gat_zero fun w hw => by have := few w hw; omega]; rfl
      · have : t / k.c.m ≠ x.val := fun c => by
          have d := Nat.div_add_mod t k.c.m
          have := Nat.mod_lt t (show 0 < k.c.m by omega)
          rw [c, mul_comm] at d; omega
        dsimp only
        rwa [if_congr (show t / k.c.m < x.val + 1 ↔ t / k.c.m < x.val by omega) rfl rfl]
  · rintro it it' ⟨o, v⟩ e ⟨h1, h2⟩
    simp only [rests.direct_part_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1.congr fun t ht => by rw [if_pos (ec ▸ ht)], h2.congr fun t ht => if_pos (ec ▸ ht)⟩
include hp hd
theorem part_done (w : Usize) (h1 : w.val < p.parts.val) : rests.direct_part s seeds p y w ⦃ r => let U := k.upTo p.parts.val w.val k.c.m
    if ¬ k.Fine U then r = .Err .Own else ∃ z, r = .Ok z ∧ Outs z.1.val.val k sets (fun _ => U) ∧ Summed z.2 k U 1 ⦄ := by
  have F := h.cls.facts
  obtain ⟨p1, p2, m1, m2⟩ := polys_le F
  have li : y.idle.val.length = sets.length := by simpa [nats] using congrArg List.length hy.idle
  have lc : y.idle.len.val = sets.length := by simpa using li
  have u2 : sets.length * k.c.m ≤ 2 ^ 31 * 9 := Nat.mul_le_mul hl m2
  unfold rests.direct_part rests.direct_part_loop0
  step with IsClass.m h.cls as ⟨m, em⟩
  step with IsClass.polys h.cls as ⟨polys, ep⟩
  step with mul_ok hw 2#usize y.idle.len (2 * sets.length) (by rw [lc]; rfl) (by omega) as ⟨i, ei⟩
  step with mul_ok hw i polys (2 * sets.length * k.c.polys) (by rw [ei, ep]) (small (by omega) (by omega)) as ⟨i1, e1⟩
  step with room_spec _ _ i1 _ (clone_grid core.clone.CloneI64 _ fun _ => rfl) as ⟨r, o, er, eo⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  step with mul_ok hw y.idle.len m (sets.length * k.c.m) (by rw [lc, em]) (by omega) as ⟨i2, e2⟩
  step with mul_ok hw i2 polys (sets.length * k.c.m * k.c.polys) (by rw [e2, ep]) (small (by omega) (by omega)) as ⟨i3, e3⟩
  step with room_spec _ _ i3 _ (clone_grid core.clone.CloneI32 _ fun _ => rfl) as ⟨r, v, er, ev⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  step with worker_new hw h as ⟨r, x, er, hx⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  refine span_loop stepsSize _ (fun a (z : Z (Vec Ints) × Z (Vec Short) × rests.Worker) => let U := k.upTo p.parts.val w.val a
    k.Fine U ∧ Outs z.1.val.val k sets (fun _ => U) ∧ Sums z.2.1.val.val k (k.idle sets[·]!) sets.length (fun _ => []) ∧ IsWorker z.2.2 k U) _ _ _ _
    ⟨by simp [Held.Fine, Held.upTo], .fill _ (e1 ▸ eo) fun _ _ _ _ => by simp [tot, Held.upTo, Int.ModEq], .fill _ (e3 ▸ ev) fun _ _ _ _ => by simp [gat, Int.ModEq], hx⟩ ?_ ?_
  · rintro a it it' ⟨o, v, x⟩ - ha e ⟨g1, g2, g3, g4⟩
    rw [em] at ha
    simp only [rests.direct_part_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, deref_eq]
    have ld : y.idle.slice.length = sets.length := li
    step with gathered_spec hw h hp seeds hd y.idle.slice (k.idle sets[·]!) (by omega) (fun t ht => by
      have := Pingo.Sto.nats_at hy.idle t (by simp; omega)
      rw [List.getElem_map, ← getElem!_pos sets t (by omega)] at this
      exact this) a w ha h1 g4 v.val.slice (ld ▸ g3) as ⟨r, x', v', hr⟩
    split at hr
    · rename_i c
      obtain ⟨rfl, r2, r3⟩ := hr
      simp only [Pingo.branch_ok, bind_tc_ok]
      step with folds_spec hw h hy hl hs y.idle.len m polys a lc em ep ha _ _ (cut_sub ..) o ⟨⟨v'⟩⟩ g2 (ld ▸ r3) as ⟨o', v'', q1, q2⟩
      refine .inl ⟨_, rfl, ?_⟩
      simp only [upTo_succ]
      exact ⟨fine_append.2 ⟨g1, c⟩, q1, q2, r2⟩
    · rename_i c
      subst hr
      simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, (if_pos fun g => c (fine_upTo g ha)).mpr rfl⟩
  · rintro it it' ⟨o, v, x⟩ e g
    simp only [rests.direct_part_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [em, max_eq_right (by simp)] at g
    exact ⟨_, rfl, (if_neg (not_not.2 g.1)).mpr ⟨_, rfl, g.2.1, g.2.2.2.totals⟩⟩
end Blk

end Refine.GlazeKeygen
