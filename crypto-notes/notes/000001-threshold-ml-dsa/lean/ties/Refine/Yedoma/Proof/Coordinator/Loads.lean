import Refine.Yedoma.Proof.Coordinator.Numbers
/-! # The shares of the classes in the code -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical Planning
open Refine.SeedEngine (Matches Words64)

theorem known_leaders {f : ℕ} (h : (Code.leaders f).Known) : 0 < f := by
  obtain ⟨g, m, h⟩ | h := h
  swap
  · simp [Code.further] at h
  unfold Code.of at h
  split at h
  · cases h; omega
  · split at h <;> simp at h
theorem spare_le (load : List ℕ) (free : List (List ℕ)) (n : ℕ) (h : ∀ f ∈ free, f.length ≤ n) :
    (List.zipWith (fun l f => f.length - l) load free).sum ≤ load.length * n := by
  induction load generalizing free with
  | nil => simp
  | cons a l ih => cases free with
    | nil => simp
    | cons f r =>
      have := ih r fun g hg => h g (List.mem_cons_of_mem _ hg)
      have := h f (by simp)
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
variable [Engine]
/-- c' is c with the turn t. -/
def Turned (c' c : coordinator.Coordinator) (t : ℕ) : Prop := ∃ x : Usize, c' = { c with turn := x } ∧ x.val = t

theorem classes_spec (hw : Words64) (c : coordinator.Coordinator) (hp : (prof c).Valid) :
    coordinator.Coordinator.classes c ⦃ n l => n.val = classes (prof c) ∧ (l = true ↔ 0 < (prof c).leaders) ⦄ := by
  unfold coordinator.Coordinator.classes
  refine bind_with _ (((onProfiles hw).2.2 c.group.profile).2.2.2 hp).1 ?_
  rintro k ⟨h, hk⟩
  cases k with
  | Leaders f =>
    simp only [IsCode] at h
    have : 0 < (prof c).leaders := by rw [h] at hk; simp only [Profile.leaders, h, Code.leadersOf]; exact known_leaders hk
    simp [classes, this]; rfl
  | Circulant x =>
    have : (prof c).leaders = 0 := by simp only [Profile.leaders, h.2, Code.leadersOf]
    simp [classes, this]; rfl
theorem spread_spec (c : coordinator.Coordinator) (load : Slice Usize) (n : Usize) (h0 : 0 < load.val.length) (h1 : load.val.length ≤ 31)
    (ht : c.turn.val ≤ 32) (hs : (nats load.val).sum + n.val ≤ 64) :
    coordinator.Coordinator.spread c load n ⦃ c' s => nats s.val = (fill n.val (nats load.val) (nats load.val) c.turn.val).1 ∧
      Turned c' c (fill n.val (nats load.val) (nats load.val) c.turn.val).2 ⦄ := by
  unfold coordinator.Coordinator.spread coordinator.Coordinator.spread_loop
  have big := usize_big
  refine index_loop _ (fun k (x : coordinator.Coordinator × Slice Usize) => Turned x.1 c x.1.turn.val ∧ x.1.turn.val ≤ 32 ∧
    x.2.val.length = load.val.length ∧ (nats x.2.val).sum = (nats load.val).sum + k ∧
    fill (n.val - k) (nats x.2.val) (nats x.2.val) x.1.turn.val = fill n.val (nats load.val) (nats load.val) c.turn.val)
    _ _ _ _ (by simp) ⟨⟨_, rfl, rfl⟩, ht, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, s⟩ hi e ⟨⟨t, rfl, -⟩, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    simp only [coordinator.Coordinator.spread_loop.body, e, bind_tc_ok]
    step as ⟨k, hk, hk'⟩
    step as ⟨a, ha⟩
    have := get_le_sum (nats s.val) k.val
    rw [nats_get hk', ← ha] at this
    step as ⟨b, hb⟩
    step as ⟨s', hs'⟩
    step as ⟨d, hd⟩
    have es : nats s'.val = (nats s.val).modify k.val (· + 1) := by rw [hs', Slice.set_val_eq]; exact nats_bump hk' (by rw [hb, ha])
    refine ⟨_, rfl, ⟨_, rfl, rfl⟩, by dsimp only; omega, by simp [hs', h3], ?_, ?_⟩
    · rw [es, sum_modify _ _ (by rwa [nats_len])]; omega
    · rw [← h5, show n.val - i.val = n.val - (i.val + 1) + 1 by omega, fill, es, ← hk, hd]
  · rintro it it' ⟨x, s⟩ e ⟨h1, -, -, -, h5⟩
    simp only [coordinator.Coordinator.spread_loop.body, e, bind_tc_ok, spec_ok]
    rw [Nat.sub_self, fill] at h5
    exact ⟨_, rfl, by rw [← h5], by rw [← h5]; exact h1⟩
theorem loads_spec (hw : Words64) (c : coordinator.Coordinator) (size : Usize) (K F : alloc.vec.Vec (alloc.vec.Vec Usize)) (ahead : Bool)
    (hp : (prof c).Valid) (hk : K.val.length = classes (prof c)) (hf : F.val.length = classes (prof c)) (hs : size.val ≤ 64)
    (ht : c.turn.val ≤ 32) :
    coordinator.Coordinator.loads c size (Array.make 2#usize [K, F]) ahead ⦃ r c' =>
      let x := loads (prof c) size.val (placesIn K.val) (placesIn F.val) ahead c.turn.val
      nats r.val = x.1 ∧ Turned c' c x.2 ⦄ := by
  unfold coordinator.Coordinator.loads
  have big := usize_big
  have hc := classes_facts hp
  have hl := valid_slots hp
  refine bind_with _ (classes_spec hw c hp) ?_
  rintro ⟨n, lead⟩ ⟨hn, hlead⟩
  dsimp only at hn hlead ⊢
  refine bind_with (fun x : coordinator.Coordinator × Usize => x.1 = c ∧
    x.2.val = if 0 < (prof c).leaders then size.val else size.val / (prof c).slots) ?_ ?_
  · split
    · next h => simp [hlead.1 h]
    · next h =>
      have : ¬ 0 < (prof c).leaders := fun h' => h (hlead.2 h')
      have h0 : 0 < c.group.profile.slots.val := hl.1
      step as ⟨m, hm⟩
      rw [if_neg this]; exact hm
  rintro ⟨c1, most⟩ ⟨h1, hm⟩
  dsimp only at hm h1 ⊢
  subst c1
  refine bind_with _ (served_spec K F ahead most size (by omega)) fun load hload => ?_
  obtain ⟨a, b, -⟩ := servedTo_facts size.val (placesIn K.val) (placesIn F.val) ahead most.val (placesIn K.val).length
  rw [← served_eq, ← hload] at a b
  rw [nats_len, places_len] at a
  unfold loads
  rw [← hm, ← hload]
  cases ahead
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨i, hi⟩
    · simp only [deref_val]; omega
    simp only [deref_val] at hi
    step as ⟨more, hmore⟩
    refine bind_with _ (spread_spec _ load.slice more (by change 0 < load.val.length; omega) (by change load.val.length ≤ 31; omega) ht
      (by change (nats load.val).sum + _ ≤ 64; omega)) ?_
    rintro ⟨c2, s2⟩ ⟨h1, h2⟩
    rw [hmore, hi] at h1 h2
    exact (spec_ok _).2 ⟨h1, h2⟩
  · simp only [if_true]
    split
    · next h => simp only [hlead.1 h, if_true, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, _, rfl, rfl⟩
    · next h =>
      have : ¬ 0 < (prof c).leaders := fun h' => h (hlead.2 h')
      step as ⟨i, hi, hi'⟩
      · simp; omega
      · simp; omega
      simp only [deref_val] at hi hi'
      step as ⟨j, hj⟩
      step as ⟨v, hv⟩
      refine ⟨?_, _, rfl, by simp⟩
      have hi0 : least (nats load.val) 0 = i.val := by simpa using hi.symm
      simp only [this, if_false, hi0, nats_get hi', hv, ← hn, hj]
      simp [nats]
theorem parts_for_spec (hw : Words64) (c : coordinator.Coordinator) (size : Usize) (load : Slice Usize) (free : Slice (alloc.vec.Vec Usize))
    (ahead : Bool) (side : Usize) (hp : (prof c).Valid) (h0 : 0 < load.val.length) (h1 : load.val.length ≤ 31)
    (hf : free.val.length = load.val.length) (hb : ∀ f ∈ placesIn free.val, f.length ≤ 2 ^ 50) (hs : size.val ≤ 64) (hl : (nats load.val).sum ≤ 64)
    (ht : c.turn.val ≤ 32) (hside : side.val ≤ 1) :
    coordinator.Coordinator.parts_for c size load free ahead side ⦃ r c' =>
      let x := partsFor (prof c) size.val ahead (nats load.val) (placesIn free.val) (1 - side.val) c.turn.val
      nats r.val = x.1 ∧ Turned c' c x.2 ⦄ := by
  unfold coordinator.Coordinator.parts_for
  have big := max64 hw
  have hsl := valid_slots hp
  have e0 : (prof c).slots = c.group.profile.slots.val := rfl
  have a1 := lack_le (nats load.val) (placesIn free.val)
  have a2 := spare_le (nats load.val) (placesIn free.val) _ hb
  rw [nats_len] at a2
  have a3 : load.val.length * 2 ^ 50 ≤ 31 * 2 ^ 50 := Nat.mul_le_mul_right _ h1
  refine bind_with _ (gaps_spec load free hf) ?_
  rintro ⟨new, left⟩ ⟨hn, hle⟩
  dsimp only at hn hle ⊢
  have ln : new.val.length = load.val.length := by simpa [nats, placesIn, hf] using congrArg List.length hn
  have ll : left.val.length = load.val.length := by simpa [nats, placesIn, hf] using congrArg List.length hle
  rw [← hn] at a1
  rw [← hle] at a2
  step as ⟨count, hc⟩
  · simp only [deref_val]; omega
  step as ⟨i, hi⟩
  · simp only [deref_val]; omega
  simp only [deref_val] at hc hi
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2'⟩
  have m1 : i1.val * i2.val ≤ 1 * 64 := Nat.mul_le_mul (by omega) hi2'
  step as ⟨i3, hi3⟩
  step as ⟨hv, hhv⟩
  refine bind_with (fun g : Usize => g.val ≤ 95 ∧ g.val = if ahead then size.val + (1 - side.val) * load.val.length - hv.val else count.val) ?_ ?_
  · split
    · step as ⟨j4, hj4⟩
      have m2 : j4.val * load.val.length ≤ 1 * 31 := Nat.mul_le_mul (by omega) h1
      step as ⟨j6, hj6⟩
      step as ⟨j7, hj7⟩
      simp only [spec_ok, sat_val, hj7, hj6, hj4] at m2 ⊢
      simp at m2 ⊢; omega
    · simp; omega
  rintro goal ⟨g1, g2⟩
  step as ⟨i4, hi4⟩
  have most : profile.MOST.val = 64 := by simp [profile.MOST]
  step as ⟨i5, hi5⟩
  have := Nat.div_mul_le_self 64 c.group.profile.slots.val
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have ex : partsFor (prof c) size.val ahead (nats load.val) (placesIn free.val) (1 - side.val) c.turn.val =
      fill (i7.val - count.val) (nats left.val) (nats new.val) c.turn.val := by
    simp only [partsFor, ← hn, ← hle, hi7, hi6, hi5, hi4, most, g2, hhv, hi3, hi1, hi2, hi, hc, nats_len, e0]
  have b7 : i7.val ≤ 64 := by rw [hi7, hi6, hi5, most]; omega
  rw [ex]
  unfold coordinator.Coordinator.parts_for_loop
  refine bind_with (fun x : Usize × alloc.vec.Vec Usize =>
    (nats x.2.val, x.1.val) = fill (i7.val - count.val) (nats left.val) (nats new.val) c.turn.val) ?_ ?_
  · refine span_loop stepsSize _ (fun k (x : Usize × alloc.vec.Vec Usize × alloc.vec.Vec Usize) => x.1.val ≤ 32 ∧
      x.2.1.val.length = load.val.length ∧ x.2.2.val.length = load.val.length ∧ (nats x.2.1.val).sum = k ∧
      (nats x.2.2.val).sum ≤ 31 * 2 ^ 50 + k ∧
      fill (i7.val - k) (nats x.2.2.val) (nats x.2.1.val) x.1.val = fill (i7.val - count.val) (nats left.val) (nats new.val) c.turn.val)
      _ _ _ _ ⟨ht, ln, ll, hc.symm, (a2.trans a3).trans (Nat.le_add_right _ _), rfl⟩ ?_ ?_
    · rintro j it it' ⟨t, nw, lf⟩ _ hj e ⟨h2, h3, h4, h5, h6, h7⟩
      dsimp only at h2 h3 h4 h5 h6 h7
      simp only [coordinator.Coordinator.parts_for_loop.body, e, bind_tc_ok]
      step as ⟨k, hk, hk'⟩
      · simp; omega
      · simp; omega
      simp only [deref_val] at hk hk'
      have u1 := get_le_sum (nats lf.val) k.val
      have u2 := get_le_sum (nats nw.val) k.val
      rw [nats_get hk'] at u1
      rw [nats_get (by omega)] at u2
      step as ⟨x1, b1, hx1, hb1⟩
      step as ⟨x2, hx2⟩
      step as ⟨x3, b3, hx3, hb3⟩
      step as ⟨x4, hx4⟩
      step as ⟨x5, hx5⟩
      have es : nats (b1 x2).val = (nats lf.val).modify k.val (· + 1) := by
        rw [hb1, alloc.vec.Vec.set_val_eq]; exact nats_bump hk' (by rw [hx2, hx1])
      have en : nats (b3 x4).val = (nats nw.val).modify k.val (· + 1) := by
        rw [hb3, alloc.vec.Vec.set_val_eq]; exact nats_bump (by omega) (by rw [hx4, hx3])
      refine .inl ⟨_, rfl, by dsimp only; omega, by simp [hb3, h3], by simp [hb1, h4], ?_, ?_, ?_⟩
      · rw [en, sum_modify _ _ (by rw [nats_len]; omega)]; omega
      · rw [es, sum_modify _ _ (by rwa [nats_len])]; omega
      · rw [← h7, show i7.val - j.val = i7.val - (j.val + 1) + 1 by omega, fill, es, en, ← hk, hx5]
    · rintro it it' ⟨t, nw, lf⟩ e ⟨-, -, -, -, -, h7⟩
      simp only [coordinator.Coordinator.parts_for_loop.body, e, bind_tc_ok, spec_ok]
      rw [show i7.val - max count.val i7.val = 0 by omega, fill] at h7
      exact ⟨_, rfl, h7⟩
  rintro ⟨t, nw⟩ h
  exact (spec_ok _).2 ⟨by rw [← h], _, rfl, by rw [← h]⟩
theorem shares_spec (hw : Words64) (c : coordinator.Coordinator) (size : Usize) (K F : alloc.vec.Vec (alloc.vec.Vec Usize)) (ahead : Bool)
    (hp : (prof c).Valid) (hk : K.val.length = classes (prof c)) (hf : F.val.length = classes (prof c))
    (bk : ∀ f ∈ placesIn K.val, f.length ≤ 2 ^ 50) (bf : ∀ f ∈ placesIn F.val, f.length ≤ 2 ^ 50) (hs : size.val ≤ 64) (ht : c.turn.val ≤ 32) :
    coordinator.Coordinator.shares c size (Array.make 2#usize [K, F]) ahead ⦃ r c' =>
      let x := shares (prof c) size.val (placesIn K.val) (placesIn F.val) ahead c.turn.val
      nats r.1.val = x.load ∧ nats r.2.1.val = x.kept ∧ nats r.2.2.val = x.fresh ∧ Turned c' c x.turn ⦄ := by
  unfold coordinator.Coordinator.shares
  have hc := classes_facts hp
  obtain ⟨a, b, d, -⟩ := loads_facts_code (size := size.val) (fresh := placesIn F.val) (ahead := ahead) (turn := c.turn.val) hp
    ((places_len _).trans hk)
  refine bind_with _ (loads_spec hw c size K F ahead hp hk hf hs ht) ?_
  rintro ⟨load, _⟩ ⟨h1, t1, rfl, h2⟩
  dsimp only at h1 h2 ⊢
  have ll : load.val.length = classes (prof c) := by rw [← nats_len, h1, a]
  step as ⟨v, hv⟩
  obtain rfl : v = K := by simpa using hv
  obtain ⟨-, -, f, -⟩ := partsFor_facts_code (p := prof c) (size := size.val) (ahead := ahead) (free := placesIn v.val) (k := 1) (turn := t1.val)
    (load := nats load.val) (by rw [nats_len]; omega) (by rw [nats_len, places_len]; omega) (by rw [h1]; omega)
  refine bind_with _ (parts_for_spec hw { c with turn := t1 } size _ _ ahead 0#usize hp (by simp; omega) (by simp; omega) (by simp; omega)
    (by simpa using bk) hs (by simp [h1]; omega) (by dsimp only; omega) (by simp)) ?_
  rintro ⟨kept, _⟩ ⟨h3, t2, rfl, h4⟩
  simp only [deref_val] at h3 h4 ⊢
  step as ⟨w, hw'⟩
  obtain rfl : w = F := by simpa using hw'
  have h4' : t2.val = (partsFor (prof c) size.val ahead (nats load.val) (placesIn v.val) 1 t1.val).2 := h4
  rw [nats_len] at f
  refine bind_with _ (parts_for_spec hw { c with turn := t2 } size _ _ ahead 1#usize hp (by simp; omega) (by simp; omega) (by simp; omega)
    (by simpa using bf) hs (by simp [h1]; omega) (by dsimp only; omega) (by simp)) ?_
  rintro ⟨fresh, _⟩ ⟨h5, t3, rfl, h6⟩
  simp only [deref_val, spec_ok, shares, ← h1, ← h2, ← h4'] at h5 h6 ⊢
  exact ⟨rfl, h3, h5, _, rfl, h6⟩

end Refine.Yedoma.Proof.Coordinator
