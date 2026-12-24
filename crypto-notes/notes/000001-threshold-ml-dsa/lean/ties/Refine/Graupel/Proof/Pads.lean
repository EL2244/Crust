import Refine.Graupel.Proof.Signer
/-! # Pairwise pads and the values of the gate -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)

theorem names_at {l : List U8} {S : Finset Party} {j : Party} (h : bytes l = numbers S) (hj : j ∈ S) :
    l.length = #S ∧ Names l[place S j]! j := by
  have e : l.length = #S := by rw [← numbers_length, ← h, bytes_length]
  have hp := place_lt hj
  refine ⟨e, ?_⟩
  have := numbers_place hj
  rw [← h] at this
  simp only [bytes] at this
  rw [getElem!_pos _ _ (by simpa using by omega)] at this
  rw [getElem!_pos _ _ (by omega)]
  simpa using this

theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem place_inj {S : Finset Party} {i j : Party} (hi : i ∈ S) (hj : j ∈ S) (h : place S i = place S j) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · have := (place_lt_place hi hj).2 e; omega
  · exact e
  · have := (place_lt_place hj hi).2 e; omega

@[step] theorem pads_new_spec (all signers : Slice U8) (place : Usize) (S : Finset Party)
    (hl : all.length = 32 * C.p.N) (hN : ∀ j ∈ S, j.val < C.p.N)
    (hk : ∀ j : Party, j.val < C.p.N → j ≠ C.p.id → Are ((all.val.drop (32 * j)).take 32) (C.p.keys j))
    (hS : bytes signers.val = numbers S) (hp : place.val = #{j ∈ S | j < C.p.id}) :
    pads.Pads.new all signers place ⦃ x => C.HoldsPads x S ⦄ := by
  have e : signers.val.length = #S := by rw [← numbers_length, ← hS, bytes_length]
  have hc := card_le S
  have hb := usize_big
  have hN' := C.sizes
  unfold pads.Pads.new pads.PAIR_KEY
  step as ⟨i1, hi1⟩
  step as ⟨keys, hkeys⟩
  have loop : pads.Pads.new_loop ⟨0#usize, signers.len⟩ all signers keys ⦃ z => z.val.val.length = 32 * #S ∧
      ∀ j ∈ S, (z.val.val.drop (32 * Graupel.place S j)).take 32 = (all.val.drop (32 * j)).take 32 ⦄ := by
    unfold pads.Pads.new_loop
    refine index_loop _ (fun k z => z.val.val.length = 32 * k ∧ ∀ j ∈ S, Graupel.place S j < k →
      (z.val.val.drop (32 * Graupel.place S j)).take 32 = (all.val.drop (32 * j)).take 32) _ _ _ _ (by simp)
      (by simp [hkeys, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro k it it' z hk en ⟨h1, h2⟩
      obtain ⟨j, hj, hjk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
      have hn := (names_at hS hj).2
      have hjN := hN j hj
      rw [hjk, getElem!_pos _ _ (by scalar_tac)] at hn
      unfold pads.Pads.new_loop.body pads.PAIR_KEY
      simp only [en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step*
      have hs : s.val = (all.val.drop (32 * j)).take 32 := by
        rw [s_post, List.slice, show «at».val = 32 * j by scalar_tac, show i3.val - 32 * j = 32 by scalar_tac]
      have hsl : s.val.length = 32 := by scalar_tac
      refine ⟨_, rfl, by simp [v1_post, h1, hsl]; ring, fun j' hj' hlt => ?_⟩
      simp only [v1_post]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
      · rw [← h2 j' hj' hlt, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      · obtain rfl := place_inj hj' hj (heq.trans hjk.symm)
        rw [heq, List.drop_left' (by omega), hs, List.take_take, min_self]
    · rintro it it' z en ⟨h1, h2⟩
      unfold pads.Pads.new_loop.body
      simp only [en, bind_tc_ok]
      step*
      exact ⟨z, rfl, by scalar_tac, fun j hj => h2 j hj (by have := place_lt hj; scalar_tac)⟩
  step with loop as ⟨z, hz1, hz2⟩
  step as ⟨v, hv⟩
  refine ⟨by simpa [hv] using hS, hp, hz1, fun j hj hne => ?_⟩
  have := hz2 j hj
  simp only [Graupel.place] at this
  simp only [Are, this]
  exact hk j (hN j hj) hne

theorem pads_key_spec (x : pads.Pads) (other : Usize) (S : Finset Party) (j : Party) (hx : C.HoldsPads x S)
    (hj : j ∈ S.erase C.p.id) (ho : other.val = place S j) : pads.Pads.key x other ⦃ s => Are s.val (C.p.keys j) ⦄ := by
  obtain ⟨-, -, h3, h4⟩ := hx
  have hjS := mem_of_mem_erase hj
  have := place_lt hjS
  have hc := card_le S
  have hb := usize_big
  unfold pads.Pads.key pads.PAIR_KEY
  step*
  have := h4 j hjS (ne_of_mem_erase hj)
  rw [Are, s_post, List.slice, show i.val = 32 * place S j by scalar_tac, show i2.val - 32 * place S j = 32 by scalar_tac,
    v_post]
  exact this

theorem pads_pair_spec (x : pads.Pads) (other : Usize) (S : Finset Party) (j : Party) (hx : C.HoldsPads x S)
    (h : C.p.id ∈ S) (hj : j ∈ S) (ho : other.val = place S j) :
    pads.Pads.pair x other ⦃ y => Names y.1 (min C.p.id j) ∧ Names y.2 (max C.p.id j) ⦄ := by
  obtain ⟨h1, h2, -, -⟩ := hx
  have a := names_at h1 h
  have b := (names_at h1 hj).2
  have pa := place_lt h
  have pb := place_lt hj
  have hlt := place_lt_place h hj
  change x.place.val = place S C.p.id at h2
  rw [← h2, getElem!_pos _ _ (by omega)] at a
  rw [← ho, getElem!_pos _ _ (by omega)] at b
  unfold pads.Pads.pair
  split
  · have : C.p.id < j := hlt.1 (by scalar_tac)
    step*
    rw [min_eq_left this.le, max_eq_right this.le]
    exact ⟨i_post ▸ a.2, i1_post ▸ b⟩
  · have : j ≤ C.p.id := not_lt.1 fun e => by have := hlt.2 e; scalar_tac
    step*
    rw [min_eq_right this, max_eq_left this]
    exact ⟨i_post ▸ b, i1_post ▸ a.2⟩

@[step] theorem gate_spec (x : pads.Pads) (other target : Usize) (view : Str 64#usize) (S : Finset Party) (j l : Party)
    (hx : C.HoldsPads x S) (h : C.p.id ∈ S) (hj : j ∈ S.erase C.p.id) (ho : other.val = #{i ∈ S | i < j})
    (hl : l ∈ S) (ht : target.val = #{i ∈ S | i < l}) : @pads.Pads.gate C.X x other view target ⦃ r =>
      Are r.val (C.F.prf (C.p.keys j) (.gate (min C.p.id j) (max C.p.id j) (dig view) l)) ⦄ := by
  have a := names_at hx.1 hl
  have pl := place_lt hl
  change target.val = place S l at ht
  rw [← ht, getElem!_pos _ _ (by omega)] at a
  unfold pads.Pads.gate
  step with pads_pair_spec C x other S j hx h (mem_of_mem_erase hj) ho as ⟨low, high, h1, h2⟩
  step with pads_key_spec C x other S j hx hj ho as ⟨s, hs⟩
  step as ⟨i, hi⟩
  exact C.prfs.view_key _ _ _ _ _ _ _ _ _ hs h1 h2 (hi ▸ a.2)

theorem padValues_lt (m : Masked) (u : m.Pad) : ∀ x ∈ padValues m u, x < padModulus m := by
  have hv : ∀ {n M : ℕ} [NeZero M] (v : Fin n → ZMod M), ∀ x ∈ vals v, x < M := fun v x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
  cases m
  · exact hv u
  · intro x hx; rw [List.mem_singleton.1 hx]; exact ZMod.val_lt (n := 2 ^ 8 * P4) _
  · exact hv u
  · exact hv u
theorem padValues_length (m : Masked) (u v : m.Pad) : (padValues m u).length = (padValues m v).length := by
  cases m <;> simp only [padValues, vals, List.length_ofFn, List.length_singleton]
theorem padValues_add (m : Masked) (u v : m.Pad) (k : ℕ) : List.zipWith (fun x y => (x + y) % padModulus m)
    ((padValues m u).take k) ((padValues m v).take k) = (padValues m (u + v)).take k := by
  cases m
  · exact zipWith_add_vals u v k
  · exact zipWith_add_vals (n := 1) (fun _ => u) (fun _ => v) k
  · exact zipWith_add_vals u v k
  · exact zipWith_add_vals u v k
theorem padValues_sub (m : Masked) (u v : m.Pad) (k : ℕ) : List.zipWith (fun x y => (x + padModulus m - y) % padModulus m)
    ((padValues m u).take k) ((padValues m v).take k) = (padValues m (u - v)).take k := by
  cases m
  · exact zipWith_sub_vals u v k
  · exact zipWith_sub_vals (n := 1) (fun _ => u) (fun _ => v) k
  · exact zipWith_sub_vals u v k
  · exact zipWith_sub_vals u v k
theorem fit_padModulus (m : Masked) : Fit (padModulus m) := by cases m <;> exact ⟨by decide, by decide, by decide⟩

theorem lt_of_nats {ty : UScalarTy} {l : List (UScalar ty)} {v : List ℕ} {M k : ℕ} (h : nats l = v.take k)
    (hv : ∀ x ∈ v, x < M) : ∀ x ∈ l, x.val < M := fun x hx =>
  hv _ (List.mem_of_mem_take (h ▸ List.mem_map_of_mem hx : x.val ∈ v.take k))

/-- The part of the pad that the pair with j gives. -/
def Setting.padPart (m : Masked) (c : Context) (j : Party) : m.Pad :=
  if C.p.id < j then C.F.prf (C.p.keys j) (.pad C.p.id j m c) else -C.F.prf (C.p.keys j) (.pad j C.p.id m c)

theorem add_pair_spec (x : pads.Pads) (other : Usize) (word : Slice U8) (view : Str 64#usize) (n : Usize)
    (source : Option (Str 64#usize)) (values : Slice U64) (modulus : U64) (S : Finset Party) (m : Masked) (c : Context)
    (v : m.Pad) (j : Party) (hx : C.HoldsPads x S) (h : C.p.id ∈ S) (hj : j ∈ S.erase C.p.id) (ho : other.val = place S j)
    (hn : bytes word.val = ascii (padName m)) (hc : AtContext view n source c)
    (hm : modulus.val = padModulus m) (hv : nats values.val = (padValues m v).take values.length) :
    @pads.Pads.add_pair C.X x other word view n source values modulus ⦃ r => r.length = values.length ∧
      nats r.val = (padValues m (v + C.padPart m c j)).take values.length ⦄ := by
  have hjS := mem_of_mem_erase hj
  have hlt := place_lt_place h hjS
  have h2 : x.place.val = place S C.p.id := hx.2.1
  have hle : values.length ≤ (padValues m v).length := by
    have := congrArg List.length hv
    rw [nats_length, List.length_take] at this
    exact this.le.trans (min_le_right ..)
  have hvl := lt_of_nats hv (padValues_lt m v)
  unfold pads.Pads.add_pair hash.pad
  step with pads_pair_spec C x other S j hx h hjS ho as ⟨low, high, h3, h4⟩
  step with pads_key_spec C x other S j hx hj ho as ⟨s, hs⟩
  step with C.prfs.pad s word low high view n source values.len modulus _ _ _ m c hs hn h3 h4 hc hm
    (by rw [padValues_length m _ v]; exact hle) as ⟨pad, hp⟩
  have hpl := lt_of_nats hp (padValues_lt m _)
  have hlen : pad.val.val.length = values.length := by
    have := congrArg List.length hp
    simp only [nats_length, List.length_take, padValues_length m _ v] at this
    scalar_tac
  rw [← vec_deref_val pad.val] at hp hpl hlen
  have fit := hm ▸ fit_padModulus m
  have fin : ∀ (r : Slice U64) (w : m.Pad), nats r.val = (padValues m w).take values.length → r.length = values.length ∧
      nats r.val = (padValues m w).take values.length := fun r w e => ⟨by
    have := congrArg List.length e
    simp only [nats_length, List.length_take, padValues_length m _ v] at this
    scalar_tac, e⟩
  split
  · have hl : C.p.id < j := hlt.1 (by scalar_tac)
    step as ⟨w, hw⟩
    subst hw
    refine spec_mono (add_all_spec _ _ _ fit hlen.symm (hm ▸ hvl) (hm ▸ hpl)) fun r hr => fin r _ ?_
    rw [min_eq_left hl.le, max_eq_right hl.le] at hp
    rw [hr, hv, hm, Setting.padPart, if_pos hl, ← padValues_add]
    exact congrArg _ hp
  · have hl : ¬ C.p.id < j := fun e => by have := hlt.2 e; scalar_tac
    step as ⟨w, hw⟩
    subst hw
    refine spec_mono (sub_all_spec _ _ _ fit hlen.symm (hm ▸ hvl) (hm ▸ hpl)) fun r hr => fin r _ ?_
    rw [min_eq_right (not_lt.1 hl), max_eq_left (not_lt.1 hl)] at hp
    rw [hr, hv, hm, Setting.padPart, if_neg hl, ← sub_eq_add_neg, ← padValues_sub]
    exact congrArg _ hp

/-- The other signers at places below k. -/
def before (S : Finset Party) (i : Party) (k : ℕ) : Finset Party := {j ∈ S.erase i | place S j < k}
theorem before_own {S : Finset Party} {i : Party} (h : i ∈ S) : before S i (place S i + 1) = before S i (place S i) := by
  refine filter_congr fun j hj => ⟨fun e => ?_, fun e => by omega⟩
  have := mt (place_inj (mem_of_mem_erase hj) h) (ne_of_mem_erase hj)
  omega
theorem before_succ {S : Finset Party} {i j : Party} (hj : j ∈ S.erase i) :
    before S i (place S j + 1) = insert j (before S i (place S j)) := by
  ext l
  simp only [before, mem_filter, mem_insert]
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | b
    · exact .inr ⟨a, b⟩
    · exact .inl (place_inj (mem_of_mem_erase a) (mem_of_mem_erase hj) b)
  · rintro (rfl | ⟨a, b⟩)
    · exact ⟨hj, by omega⟩
    · exact ⟨a, by omega⟩
theorem before_all (S : Finset Party) (i : Party) : before S i #S = S.erase i :=
  filter_true_of_mem fun _ hj => place_lt (mem_of_mem_erase hj)

/-- The party's pad in the model. -/
def Setting.pad (S : Finset Party) (m : Masked) (c : Context) : m.Pad :=
  value (answers C.O C.F C.p.keys) 0 (_root_.Graupel.pad C.p S m c)
/-- The values may be the start of a vector alone, as for the lock. -/
@[step] theorem pads_add_spec (x : pads.Pads) (word : Slice U8) (view : Str 64#usize) (n : Usize) (source : Option (Str 64#usize))
    (values : Slice U64) (modulus : U64) (S : Finset Party) (m : Masked) (c : Context) (v : m.Pad)
    (hx : C.HoldsPads x S) (h : C.p.id ∈ S) (hn : bytes word.val = ascii (padName m)) (hc : AtContext view n source c)
    (hm : modulus.val = padModulus m) (hv : nats values.val = (padValues m v).take values.length) :
    @pads.Pads.add C.X x word view n source values modulus ⦃ r =>
      nats r.val = (padValues m (v + C.pad S m c)).take values.length ⦄ := by
  have e := (names_at hx.1 h).1
  have h2 : x.place.val = place S C.p.id := hx.2.1
  unfold pads.Pads.add pads.Pads.add_loop
  refine index_loop _ (fun k (z : Slice U64) => z.length = values.length ∧
    nats z.val = (padValues m (v + ∑ j ∈ before S C.p.id k, C.padPart m c j)).take values.length) _ _ _ _ (by simp)
    ⟨rfl, by simpa [before] using hv⟩ ?_ ?_
  · rintro k it it' z hk en ⟨h3, h4⟩
    obtain ⟨j, hj, hjk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    unfold pads.Pads.add_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have hne : j ∈ S.erase C.p.id := mem_erase.2 ⟨by rintro rfl; scalar_tac, hj⟩
      step with add_pair_spec C x k word view n source z modulus S m c _ j hx h hne hjk.symm hn hc hm (h3 ▸ h4) as ⟨r, h5, h6⟩
      refine ⟨_, rfl, h5.trans h3, ?_⟩
      rw [h6, h3, ← hjk, before_succ hne, sum_insert (by simp [before]), add_assoc, add_comm (C.padPart m c j)]
    · have : k.val = place S C.p.id := by scalar_tac
      step*
      exact ⟨_, rfl, h3, by rw [h4, this, before_own h]⟩
  · rintro it it' z en ⟨h3, h4⟩
    unfold pads.Pads.add_loop.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [h4, show x.signers.len.val = #S by scalar_tac, before_all, Setting.pad, value_pad]
    rfl

theorem xor_loop_spec (key value : zeroize.Zeroizing (Str 32#usize)) (a b : Key) (ha : Are key.val.val a)
    (hb : Are value.val.val b) : pads.Pads.gate_key_loop0_loop0 ⟨0#usize, pads.GATE⟩ key value ⦃ r =>
      Are r.val.val (_root_.Graupel.xor a b) ⦄ := by
  have get : ∀ (x : Str 32#usize) (u : Key), Are x.val u ↔ ∀ i : Fin 32, byte x.val[i.val]! = u i := fun x u => by
    have hl : x.val.length = 32 := x.property
    refine ⟨fun e i => ?_, fun e => List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
    · have := congrArg (·[i.val]?) e
      rw [getElem!_pos _ _ (by omega)]
      simpa [bytes, hl, -List.ofFn_succ] using this
    · have := e ⟨i, by simpa using h2⟩
      rw [getElem!_pos _ _ (by simpa using h1)] at this
      simpa [bytes, -List.ofFn_succ] using this
  rw [get] at ha hb
  unfold pads.Pads.gate_key_loop0_loop0 pads.GATE
  refine index_loop _ (fun k (z : zeroize.Zeroizing (Str 32#usize)) => ∀ i : Fin 32,
    byte z.val.val[i.val]! = if i.val < k then a i ^^^ b i else a i) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · rintro k it it' z hk en h3
    unfold pads.Pads.gate_key_loop0_loop0.body
    simp only [en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step*
    refine ⟨_, rfl, fun t => ?_⟩
    have hk' : k.val < 32 := by scalar_tac
    by_cases e : t.val = k.val
    · have e1 := h3 t
      have e2 := hb t
      rw [if_neg (by omega), e, getElem!_pos _ _ (by scalar_tac)] at e1
      rw [e, getElem!_pos _ _ (by scalar_tac)] at e2
      rw [if_pos (by omega), ← e1, ← e2, a2_post, e]
      apply Fin.ext
      simp_lists
      simp [i2_post, i1_post, i_post, a_post, Fin.xor_val_of_two_pow (w := 8)]
    · have := h3 t
      rw [a2_post]
      rw [getElem!_pos _ _ (by scalar_tac)] at this
      simp_lists
      simpa only [show t.val < k.val + 1 ↔ t.val < k.val by omega] using this
  · rintro it it' z en h3
    unfold pads.Pads.gate_key_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step*
    exact ⟨_, rfl, (get _ _).2 fun i => by simpa [_root_.Graupel.xor] using h3 i⟩

theorem entries_erase {β : Type} (S : Finset Party) (i : Party) (f : Party → β) :
    entries (fun j => if j ∈ S.erase i then some (f j) else none) = S.sort.filterMap fun j => if j ≠ i then some (f j) else none := by
  have h : On (· ∈ S) (fun j => if j ∈ S then some (if j ≠ i then some (f j) else none) else none) := fun k => by
    by_cases a : k ∈ S <;> simp [a]
  have e := entries_map_some h
  have e1 : entries (fun j => if j ∈ S then some (if j ≠ i then some (f j) else none) else none) =
      S.sort.map fun j => if j ≠ i then some (f j) else none := by
    apply List.map_injective_iff.2 (Option.some_injective _)
    rw [e, List.map_map]
    exact List.map_congr_left fun j hj => by simp [(mem_sort _).1 hj]
  have e2 := congrArg (List.filterMap id) e1
  rw [List.filterMap_map, entries, List.filterMap_filterMap] at e2
  rw [← Function.id_comp (fun j => if j ≠ i then some (f j) else none), ← e2, entries]
  refine List.filterMap_congr fun j _ => ?_
  by_cases b : j = i
  · subst b; by_cases a : j ∈ S <;> simp [a]
  · by_cases a : j ∈ S <;> simp [a, b]

@[step] theorem gate_key_spec (x : pads.Pads) (view : Str 64#usize) (S : Finset Party) (hx : C.HoldsPads x S) (h : C.p.id ∈ S) :
    @pads.Pads.gate_key C.X x view ⦃ r => Are r.val.val ((entries fun j => if j ∈ S.erase C.p.id then
      some (C.F.prf (C.p.keys j) (.gate (min C.p.id j) (max C.p.id j) (dig view) C.p.id)) else none).foldl _root_.Graupel.xor 0) ⦄ := by
  have e := (names_at hx.1 h).1
  have h2 : x.place.val = place S C.p.id := hx.2.1
  rw [entries_erase]
  set f : Party → Option Key := fun j => if j ≠ C.p.id then
    some (C.F.prf (C.p.keys j) (.gate (min C.p.id j) (max C.p.id j) (dig view) C.p.id)) else none with hf
  unfold pads.Pads.gate_key pads.Pads.gate_key_loop0
  step as ⟨key, hkey⟩
  refine index_loop _ (fun k (z : zeroize.Zeroizing (Str 32#usize)) =>
    Are z.val.val (((S.sort.take k).filterMap f).foldl _root_.Graupel.xor 0)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hkey]; show Are _ (0 : Key); decide
  · rintro k it it' z hk en h3
    obtain ⟨j, hj, hjk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have hs := sort_place hj
    rw [hjk] at hs
    rw [List.take_add_one, hs, Option.toList_some, List.filterMap_append, List.foldl_append]
    unfold pads.Pads.gate_key_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have hne : j ≠ C.p.id := by rintro rfl; scalar_tac
      step with gate_spec C x k x.place view S j C.p.id hx h (mem_erase.2 ⟨hne, hj⟩) hjk.symm h h2 as ⟨a, ha⟩
      step as ⟨value, hv⟩
      step with xor_loop_spec z value _ _ h3 (by rw [hv]; exact ha) as ⟨r, hr⟩
      exact ⟨_, rfl, by simpa [hf, hne] using hr⟩
    · have : j = C.p.id := place_inj hj h (by scalar_tac)
      step*
      exact ⟨_, rfl, by simpa [hf, this] using h3⟩
  · rintro it it' z en h3
    unfold pads.Pads.gate_key_loop0.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by rw [length_sort]; scalar_tac)] at h3
end Refine.Graupel
