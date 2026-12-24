import Refine.SeedEngine.Proof.Draw.Parts
/-! # Parts of a region -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {T : Type} [Inhabited T] {own : Bool} {len : ℕ} {G : ℕ → ℕ → T → Prop} {l : List (Usize × Usize × Usize)}

/-- A write of n items of r from place i on at place j of v. -/
theorem put_get (v r : List T) {i j n : ℕ} (hi : i + n ≤ r.length) (hj : j + n ≤ v.length) (x : ℕ) :
    (v.setSlice! j (List.slice 0 n (r.drop i)))[x]! = if j ≤ x ∧ x < j + n then r[i + (x - j)]! else v[x]! := by
  have e : (List.slice 0 n (r.drop i)).length = n := by simp [List.slice]; omega
  split_ifs with c
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by simp; omega)]
    simp [List.getElem!_eq_getElem?_getD]
  · by_cases c' : x < j
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c'
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
theorem plane_le {c planes n : ℕ} (h : c < planes) : c * n + n ≤ planes * n := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
/-- The units from first to last of the run go into each plane of a part that starts at unit p and holds n units. -/
theorem planes_spec (W : Words64) (inst : core.marker.Copy T) (run : Slice T) (planes room a p n first last : Usize) (v : alloc.vec.Vec T)
    (h1 : p.val ≤ first.val) (h2 : first.val ≤ last.val) (h3 : last.val ≤ p.val + n.val) (h4 : a.val ≤ first.val)
    (h5 : last.val ≤ a.val + room.val) (hv : v.val.length = planes.val * n.val) (hr : planes.val * room.val ≤ run.val.length)
    (hb : run.val.length < 2 ^ 60) (hl : last.val < 2 ^ 40) (hn : n.val < 2 ^ 40) (hp : planes.val ≤ 8) :
    draw.spread_loop0_loop0 inst ⟨0#usize, planes⟩ run room a p n v first last ⦃ r => r.val.length = planes.val * n.val ∧
      ∀ c < planes.val, ∀ t < n.val, r.val[c * n.val + t]! =
        if first.val ≤ p.val + t ∧ p.val + t < last.val then run.val[c * room.val + (p.val + t - a.val)]! else v.val[c * n.val + t]! ⦄ := by
  unfold draw.spread_loop0_loop0
  have um := umax W
  refine index_loop _ (fun k (r : alloc.vec.Vec T) => r.val.length = planes.val * n.val ∧ ∀ c < planes.val, ∀ t < n.val,
    r.val[c * n.val + t]! = if c < k ∧ first.val ≤ p.val + t ∧ p.val + t < last.val then run.val[c * room.val + (p.val + t - a.val)]!
      else v.val[c * n.val + t]!) _ _ _ _ (by simp) ⟨hv, by simp⟩ ?_ ?_
  · rintro c it it' x hc e ⟨hx, I⟩
    have b1 := plane_le (n := room.val) hc
    have b2 := plane_le (n := n.val) hc
    have b3 : planes.val * n.val ≤ 8 * n.val := Nat.mul_le_mul_right _ hp
    simp only [draw.spread_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have : i3.val ≤ run.length := by simp only [Slice.length]; omega
    step as ⟨s, hs, ls⟩
    step as ⟨i4, e4⟩
    have : i4.val ≤ s.length := by simp only [Slice.length] at *; omega
    step as ⟨src, hsrc, lsrc⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have : i7.val ≤ x.val.length := by omega
    step as ⟨s1, back, hs1, ls1, hback⟩
    step as ⟨i8, e8⟩
    have : i8.val ≤ s1.length := by simp only [Slice.length, alloc.vec.Vec.length] at *; omega
    step as ⟨s2, back1, hs2, ls2, hback1⟩
    step as ⟨s3, hs3⟩
    have lsrc : src.val.length = i4.val := lsrc
    have hy : (back (back1 s3)).val = x.val.setSlice! i7.val (List.slice 0 i4.val (run.val.drop i3.val)) := by
      rw [hback, hback1, hs1, hs3, Reader.put_twice _ _ _ (by omega), hsrc, hs]
    refine ⟨_, rfl, by rw [hy, List.length_setSlice!, hx], fun d hd t ht => ?_⟩
    rw [hy, put_get _ _ (by omega) (by omega), I d hd t ht]
    rcases Nat.lt_trichotomy d c.val with g | rfl | g
    · have := plane_le (n := n.val) g
      rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
    · by_cases g : first.val ≤ p.val + t ∧ p.val + t < last.val
      · rw [if_pos (by omega), if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · have := plane_le (n := n.val) g
      rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨hx, I⟩
    simp only [draw.spread_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx, fun c hc t ht => by rw [I c hc t ht]; exact if_congr (by omega) rfl rfl⟩
/-- The part has room, and holds items that meet G below the unit upto. -/
def Good (planes : ℕ) (own : Bool) (len : ℕ) (G : ℕ → ℕ → T → Prop) (p : draw.Part T) (upto : ℕ) : Prop :=
  (0 < p.len.val ∧ p.at.val + p.len.val ≤ len ∧ p.points.val.length = planes * p.len.val ∧
    p.values.val.length = if own then p.len.val else 0) ∧ ∀ t < p.len.val, p.at.val + t < upto →
    (∀ c < planes, G c (p.at.val + t) p.points.val[c * p.len.val + t]!) ∧ (own = true → G planes (p.at.val + t) p.values.val[t]!)
omit [Inhabited T] in
theorem order_get {parts : List (draw.Part T)} (hm : marks parts = l) (ho : l.Pairwise fun x y => x.2.1.val + x.2.2.val ≤ y.2.1.val)
    {i j : ℕ} (h : i < j) (hj : j < parts.length) : parts[i]!.at.val + parts[i]!.len.val ≤ parts[j]!.at.val := by
  subst hm
  rw [marks, List.pairwise_map, List.pairwise_iff_getElem] at ho
  rw [getElem!_pos parts i (by omega), getElem!_pos parts j hj]
  exact ho i j (by omega) hj h

/-- spread copies count units from unit a on. The run has planes of room items each, and the plane of values after them. -/
theorem spread_own (W : Words64) (inst : core.marker.Copy T) (parts : Slice (draw.Part T)) (next : Usize) (run : Slice T)
    (planes room a count : Usize) (h : Spread planes.val own len G l a.val next.val parts.val) (hl : len < 2 ^ 40)
    (ha : a.val + count.val < 2 ^ 40) (hr : (planes.val + own.toNat) * room.val ≤ run.val.length) (hb : run.val.length < 2 ^ 60)
    (hp : planes.val ≤ 8) (hc : count.val ≤ room.val)
    (hG : ∀ c ≤ planes.val, (c = planes.val → own = true) → ∀ t < count.val, a.val + t < len → G c (a.val + t) run.val[c * room.val + t]!) :
    draw.spread inst parts next run (planes, room) a count ⦃ next' parts' =>
      Spread planes.val own len G l (a.val + count.val) next'.val parts'.val ⦄ := by
  unfold draw.spread draw.spread_loop0
  have um := umax W
  rw [Nat.add_mul] at hr
  refine loop.spec_decr_nat (fun x => l.length - x.2.2.val) (fun x => marks x.1.val = l ∧ x.2.1.val ≤ x.2.2.val ∧
    x.2.2.val ≤ x.1.val.length ∧ ∀ j < x.1.val.length,
      Good planes.val own len G x.1.val[j]! (if j < x.2.2.val then a.val + count.val else a.val) ∧
      (j < x.2.2.val → (j < x.2.1.val ↔ x.1.val[j]!.at.val + x.1.val[j]!.len.val ≤ a.val + count.val)) ∧
      (x.2.2.val ≤ j → a.val < x.1.val[j]!.at.val + x.1.val[j]!.len.val)) _ _ _ ?_ ⟨h.marks, le_rfl, h.next.1, fun j hj => ?_⟩
  swap
  · dsimp only at hj ⊢
    have m := List.getElem_mem hj
    have n := h.next.2 j hj
    rw [getElem!_pos parts.val j hj]
    refine ⟨⟨h.room _ m, fun t ht hu => h.filled _ m t ht ?_⟩, fun c => by omega, fun c => by omega⟩
    split at hu <;> omega
  rintro ⟨x, n, i⟩ ⟨hm, h1, h2, I⟩
  dsimp only at hm h1 h2 I
  have hlen : l.length = x.val.length := by rw [← hm, marks, List.length_map]
  have fin : (∀ j < x.val.length, i.val ≤ j → a.val + count.val ≤ x.val[j]!.at.val) →
      Spread planes.val own len G l (a.val + count.val) n.val x.val := fun e => by
    refine ⟨hm, h.order, fun p m => ?_, fun p m t ht hu => ?_, by omega, fun j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
      exact getElem!_pos x.val j hj ▸ (I j hj).1.1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
      have e := e j hj
      have g := (I j hj).1.2
      rw [getElem!_pos x.val j hj] at e g
      exact g t ht (by split <;> omega)
    · have e := e j hj
      have ⟨⟨⟨g0, _⟩, _⟩, g, _⟩ := I j hj
      rw [getElem!_pos x.val j hj] at e g g0
      by_cases c : j < i.val
      · exact g c
      · omega
  simp only [draw.spread_loop0.body]
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (fin fun j hj hi => by simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq] at c; omega)
  rename_i c
  have hi : i.val < x.val.length := by simpa using c
  step as ⟨p, hp⟩
  step as ⟨i2, e2⟩
  rw [← getElem!_pos x.val i.val hi] at hp
  obtain ⟨⟨⟨r0, r1, r2, r3⟩, f⟩, -, r4⟩ := I i.val hi
  rw [← hp] at r0 r1 r2 r3 r4 f
  have r4 := r4 le_rfl
  rw [if_neg (Nat.lt_irrefl _)] at f
  split
  swap
  · rename_i c
    have c : ¬ p.at.val < i2.val := c
    refine (spec_ok _).2 (fin fun j hj hi' => ?_)
    rcases Nat.eq_or_lt_of_le hi' with rfl | g
    · rw [← hp]; omega
    · have := order_get hm h.order g hj
      rw [← hp] at this; omega
  rename_i c
  have c : p.at.val < i2.val := c
  step as ⟨p', back, hp', hback⟩
  rw [← getElem!_pos x.val i.val hi, ← hp] at hp'
  subst hp'
  refine spec_bind (show _ ⦃ (r : Usize) => r.val = max p'.at.val a.val ⦄ from ?_) fun first e3 => ?_
  · split <;> rename_i g <;> refine (spec_ok _).2 ?_
    · have : a.val < p'.at.val := g
      omega
    · have : ¬ a.val < p'.at.val := g
      omega
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  refine spec_bind (show _ ⦃ (r : Usize) => r.val = min (p'.at.val + p'.len.val) (a.val + count.val) ⦄ from ?_) fun last e6 => ?_
  · split <;> rename_i g
    · have : i3.val < i4.val := g
      step; omega
    · have : ¬ i3.val < i4.val := g
      step; omega
  refine spec_bind (planes_spec W inst run planes room a p'.at p'.len first last p'.points (by omega) (by omega) (by omega) (by omega)
    (by omega) r2 (by omega) hb (by omega) (by omega) ‹_›) fun v ⟨v1, v2⟩ => ?_
  step as ⟨b, eb⟩
  refine spec_bind (show _ ⦃ (r : alloc.vec.Vec T) => r.val.length = p'.values.val.length ∧ (own = true → ∀ t < p'.len.val, r.val[t]! =
    if first.val ≤ p'.at.val + t ∧ p'.at.val + t < last.val then run.val[planes.val * room.val + (p'.at.val + t - a.val)]!
    else p'.values.val[t]!) ⦄ from ?_) fun w ⟨w1, w2⟩ => ?_
  · split <;> rename_i g
    · refine (spec_ok _).2 ⟨rfl, fun o => ?_⟩
      rw [eb, List.isEmpty_iff] at g
      rw [g, if_pos o] at r3
      simp at r3; omega
    · have o : p'.values.val.length = p'.len.val := by
        rw [r3]; split
        · rfl
        · rename_i o; rw [if_neg o, List.length_eq_zero_iff] at r3; simp [eb, r3] at g
      have ow : own.toNat * room.val = room.val := by
        cases own
        · rw [if_neg (by simp), List.length_eq_zero_iff] at r3; simp [eb, r3] at g
        · simp
      step as ⟨i5, e7⟩
      have : i5.val + first.val ≤ Usize.max := by omega
      step as ⟨i6, e8⟩
      have : a.val ≤ i6.val := by omega
      step as ⟨i7, e9⟩
      have : i7.val ≤ run.length := by simp only [Slice.length]; omega
      step as ⟨s, hs, ls⟩
      have : first.val ≤ last.val := by omega
      step as ⟨i8, e10⟩
      have : i8.val ≤ s.length := by simp only [Slice.length] at *; omega
      step as ⟨src, hsrc, lsrc⟩
      have : p'.at.val ≤ first.val := by omega
      have : p'.at.val ≤ last.val := by omega
      step as ⟨i9, e11⟩
      step as ⟨i10, e12⟩
      have : i9 ≤ i10 := show i9.val ≤ i10.val by omega
      have : i10.val ≤ p'.values.length := by simp only [alloc.vec.Vec.length]; omega
      step as ⟨s1, back1, hs1, ls1, hback1⟩
      have : s1.length = src.length := by omega
      step as ⟨s2, hs2⟩
      have hy : (back1 s2).val = p'.values.val.setSlice! i9.val (List.slice 0 i8.val (run.val.drop i7.val)) := by
        rw [hback1, hs2, hsrc, hs]; simp [alloc.vec.Vec.setSlice!]; rfl
      refine ⟨by rw [hy, List.length_setSlice!], fun _ t ht => ?_⟩
      rw [hy, put_get _ _ (by omega) (by omega)]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  step as ⟨i5, e7⟩
  step as ⟨i6, e8⟩
  have next : ∀ n' : Usize, n'.val ≤ i5.val → (∀ j < i5.val, j < x.val.length →
      (j < n'.val ↔ x.val[j]!.at.val + x.val[j]!.len.val ≤ a.val + count.val)) →
      let y := back { p' with points := v, values := w }
      (marks y.val = l ∧ n'.val ≤ i5.val ∧ i5.val ≤ y.val.length ∧ ∀ j < y.val.length,
      Good planes.val own len G y.val[j]! (if j < i5.val then a.val + count.val else a.val) ∧
      (j < i5.val → (j < n'.val ↔ y.val[j]!.at.val + y.val[j]!.len.val ≤ a.val + count.val)) ∧
      (i5.val ≤ j → a.val < y.val[j]!.at.val + y.val[j]!.len.val)) ∧ l.length - i5.val < l.length - i.val := by
    intro n' hn e y
    have hy : y.val = x.val.set i.val { p' with points := v, values := w } := by simp [y, hback]
    refine ⟨⟨?_, hn, by rw [hy, List.length_set]; omega, fun j hj => ?_⟩, by omega⟩
    · rw [hy, ← hm, marks, marks, List.map_set]
      refine List.ext_getElem (by simp) fun j _ _ => ?_
      rw [List.getElem_set]
      split
      · subst j; rw [List.getElem_map, ← getElem!_pos x.val i.val hi, ← hp]
      · rfl
    rw [hy, List.length_set] at hj
    by_cases g : j = i.val
    · subst g
      have e := e _ (by omega) hi
      rw [← hp] at e
      rw [hy, getElem!_pos _ _ (by simpa), List.getElem_set_self, if_pos (by omega)]
      refine ⟨⟨⟨r0, r1, v1, w1.trans r3⟩, fun t ht hu => ?_⟩, fun _ => e, fun _ => by omega⟩
      dsimp only at ht hu ⊢
      by_cases g : p'.at.val + t < a.val
      · refine ⟨fun d hd => ?_, fun o => ?_⟩
        · rw [v2 d hd t ht, if_neg (by omega)]; exact (f t ht g).1 d hd
        · rw [w2 o t ht, if_neg (by omega)]; exact (f t ht g).2 o
      · have k : p'.at.val + t = a.val + (p'.at.val + t - a.val) := by omega
        refine ⟨fun d hd => ?_, fun o => ?_⟩
        · rw [v2 d hd t ht, if_pos (by omega)]
          have := hG d hd.le (by omega) (p'.at.val + t - a.val) (by omega) (by omega)
          rwa [← k] at this
        · rw [w2 o t ht, if_pos (by omega)]
          have := hG _ le_rfl (fun _ => o) (p'.at.val + t - a.val) (by omega) (by omega)
          rwa [← k] at this
    · have k : y.val[j]! = x.val[j]! := by
        rw [hy]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm g)]
      obtain ⟨g1, -, g3⟩ := I j hj
      rw [k, show (if j < i5.val then a.val + count.val else a.val) = _ from if_congr (show _ ↔ j < i.val by omega) rfl rfl]
      exact ⟨g1, fun c => e j c hj, fun c => g3 (by omega)⟩
  split <;> rename_i g <;> rw [UScalar.eq_equiv] at g
  · have := next i5 le_rfl fun j c hj => ⟨fun _ => ?_, fun _ => c⟩
    · exact (spec_ok _).2 ⟨this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2, this.2⟩
    rcases Nat.eq_or_lt_of_le (show j ≤ i.val by omega) with rfl | k
    · rw [← hp]; omega
    · have := order_get hm h.order k hi
      rw [← hp] at this; omega
  · have := next n (by omega) fun j c hj => ?_
    · exact (spec_ok _).2 ⟨this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2, this.2⟩
    rcases Nat.eq_or_lt_of_le (show j ≤ i.val by omega) with rfl | k
    · rw [← hp]; omega
    · exact (I j hj).2.1 k
/-- The same for a run that always has the plane of values. -/
theorem spread_spec (W : Words64) (inst : core.marker.Copy T) (parts : Slice (draw.Part T)) (next : Usize) (run : Slice T)
    (planes room a count : Usize) (h : Spread planes.val own len G l a.val next.val parts.val) (hl : len < 2 ^ 40)
    (ha : a.val + count.val < 2 ^ 40) (hr : (planes.val + 1) * room.val ≤ run.val.length) (hb : run.val.length < 2 ^ 60)
    (hp : planes.val ≤ 8) (hc : count.val ≤ room.val)
    (hG : ∀ c ≤ planes.val, (c = planes.val → own = true) → ∀ t < count.val, a.val + t < len → G c (a.val + t) run.val[c * room.val + t]!) :
    draw.spread inst parts next run (planes, room) a count ⦃ next' parts' =>
      Spread planes.val own len G l (a.val + count.val) next'.val parts'.val ⦄ :=
  spread_own W inst parts next run planes room a count h hl ha
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_left (Bool.toNat_le own) _)).trans hr) hb hp hc hG
theorem pieces_pos {n : Node} (h : 0 < n.count.val) : 0 < pieces n := by
  unfold pieces; split <;> omega
theorem parts_spec (W : Words64) {P : Plan} (hp : Drawable P) (inst : core.marker.Copy T) (dflt : core.default.Default T) {d : T}
    (hd : dflt.default = ok d) (hc : inst.cloneInst.clone d = ok d) (wires : Slice Usize) {r : ℕ} (hw : nats wires.val = wiresOf P r)
    (hu : PlainUnit (region P r).unit ∨ (region P r).unit = .Prime ∨ (region P r).unit = .Large) (planes : Usize) (h8 : planes.val ≤ 8) (own : Bool) (G : ℕ → ℕ → T → Prop) :
    draw.parts inst dflt P wires false planes own ⦃ v =>
      MarksOf P r (marks v.val) ∧ Spread planes.val own (region P r).len.val G (marks v.val) 0 0 v.val ⦄ := by
  refine spec_mono (parts_any W inst dflt hd hc wires false planes h8 own fun w m => ⟨(hp.piece (hw ▸ m)).1, (hp.piece (hw ▸ m)).2.2.1⟩)
    fun v ⟨I, J⟩ => ?_
  rw [hw, List.filter_eq_self.2 fun w m => by obtain ⟨r', a, e, -⟩ := hp.drawn hu m; simp [placeOf, e]] at I
  have mem : ∀ p ∈ v.val, p.wire.val ∈ wiresOf P r := fun p m => I ▸ List.mem_map_of_mem (f := fun p : draw.Part T => p.wire.val) m
  have F : ∀ p ∈ v.val, (∃ r', (node P p.wire.val).op = .Drawn r' p.at ∧ r'.val = r) ∧ p.len.val = pieces (node P p.wire.val) ∧
      0 < p.len.val ∧ p.at.val + p.len.val ≤ (region P r).len.val ∧ p.points.val.length = planes.val * p.len.val ∧
      p.values.val.length = if own then p.len.val else 0 := fun p m => by
    obtain ⟨r', a, e, er, le, -⟩ := hp.drawn hu (mem p m)
    obtain ⟨f1, f2, f3, f4⟩ := J p m
    obtain rfl : a = p.at := by simpa [placeOf, e] using f1
    rw [units_eq] at f2
    exact ⟨⟨r', e, er⟩, f2, f2 ▸ pieces_pos (hp.piece (mem p m)).2.1, f2 ▸ le, by simp [f3], by simp [f4]⟩
  refine ⟨⟨?_, fun y hy => ?_⟩, rfl, ?_, fun p m => (F p m).2.2, fun _ _ _ _ h => absurd h (by omega), by omega, fun i hi => ?_⟩
  · rw [← I, marks, List.map_map]; rfl
  · obtain ⟨p, m, rfl⟩ := List.mem_map.1 hy
    exact ⟨(F p m).1, (F p m).2.1⟩
  · have s : (wiresOf P r).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    rw [← I, List.pairwise_map] at s
    rw [marks, List.pairwise_map]
    refine s.imp_of_mem fun {p p'} m m' lt => ?_
    obtain ⟨⟨r1, o1, e1⟩, n1, -⟩ := F p m
    obtain ⟨⟨r2, o2, e2⟩, -⟩ := F p' m'
    obtain rfl : r1 = r2 := UScalar.eq_of_val_eq (e1.trans e2.symm)
    exact n1 ▸ hp.order _ _ _ _ _ lt (hp.piece (mem p' m')).1 o1 o2
  · have := (F _ (List.getElem_mem hi)).2.2.1
    omega

end Refine.SeedEngine.Batch.Proof.Draw
