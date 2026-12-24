import Refine.Frazil.Proof.Coordinator.Lists
/-! # Entries and sums -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

theorem append_spec (out : alloc.vec.Vec U8) (ps : Slice (Slice U8)) (k : Usize)
    (h : out.val.length + (((ps.val.drop k.val).map fun s => bytes s.val).flatten).length ≤ Usize.max) :
    coordinator.append out ps k ⦃ r => bytes r.val = bytes out.val ++ ((ps.val.drop k.val).map fun s => bytes s.val).flatten ⦄ := by
  generalize hn : ps.val.length - k.val = n
  induction n generalizing out k with
  | zero =>
    unfold coordinator.append
    have e : ¬ k < Slice.len ps := by scalar_tac
    simp only [e, if_false, spec_ok]
    have : ps.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    unfold coordinator.append
    have hk : k.val < ps.val.length := by omega
    have e : k < Slice.len ps := by scalar_tac
    have ed : ps.val.drop k.val = ps.val[k.val] :: ps.val.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    rw [ed] at h ⊢
    simp only [List.map_cons, List.flatten_cons, List.length_append] at h
    have lb : (bytes ps.val[k.val].val).length = ps.val[k.val].val.length := by simp [bytes]
    simp only [e, if_true]
    step as ⟨s, hs⟩
    step
    step as ⟨o1, ho1⟩
    step as ⟨k1, hk1⟩
    have hb : o1.val.length + ((ps.val.drop k1.val).map fun s => bytes s.val).flatten.length ≤ Usize.max := by
      rw [ho1, hk1, List.length_append, hs]; omega
    refine spec_mono (ih o1 k1 hb (by omega)) fun r hr => ?_
    rw [hr, ho1, hs, hk1]
    simp only [bytes, List.map_append, List.append_assoc, List.map_cons, List.flatten_cons]
    rfl
theorem entry_spec (W : Words64) (kind : U8) (x : view.Name) (rest : Slice (Slice U8)) (h : (joined rest).length < 2 ^ 59) :
    coordinator.entry kind x rest ⦃ r => sent r = entry kind.val (ident x) (joined rest) ⦄ := by
  have um := umax64 W
  unfold coordinator.entry
  step as ⟨o, ho⟩
  step with name_put_spec x 8#usize o W (by simp) (by rw [ho]; simp) as ⟨o1, ho1, hl1⟩
  refine spec_mono (append_spec o1 rest 0#usize ?_) fun r hr => ?_
  · have : o1.val.length = 11 := by rw [hl1, ho]; simp
    rw [show (0#usize).val = 0 from rfl, List.drop_zero]
    have : ((rest.val.map fun s => bytes s.val).flatten).length = (joined rest).length := by simp [joined, parts]
    omega
  · simp only [sent, entry, hr, ho1, ho, List.drop_zero, joined, parts]
    simp [bytes, le_one]
omit X in
theorem entry_length (kind : ℕ) (x : Ident) (rest : Bytes) : (entry kind x rest).length ≤ 11 + rest.length := by
  simp only [entry, nameBytes, List.length_append, le_length, List.length_take]; omega
/-- The coin, and then the items of each position. -/
def itemsOf (p : Profile) (coin : Ident) (l : List (Ident × Ident)) : List Ident :=
  coin :: l.flatMap fun x => if Three p then [x.1, x.2] else [x.1]
theorem items_spec (W : Words64) (p : Profile) (coin : view.Name) (l : Slice (view.Name × view.Name)) (h : l.val.length < 2 ^ 32) :
    coordinator.items p coin l ⦃ r => r.val.map ident = itemsOf p (ident coin) (pairs l.val) ∧ r.val.length ≤ 1 + 2 * l.val.length ⦄ := by
  have um := umax64 W
  unfold coordinator.items coordinator.items_loop
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity view.Name b) coin (by rw [with_capacity_val]; simp [um]) as ⟨o, ho⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec view.Name) => v.val.map ident = itemsOf p (ident coin) ((pairs l.val).take k) ∧
    v.val.length ≤ 1 + 2 * k) _ _ _ _ (by simp) ⟨by simp [ho, itemsOf], by simp [ho]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.items_loop.body, e, bind_tc_ok]
    step as ⟨n, n', hn⟩
    step with alloc.vec.Vec.push_spec v n (by omega) as ⟨v1, hv1⟩
    step with three_spec p as ⟨c, hc⟩
    have et : (pairs l.val).take (i.val + 1) = (pairs l.val).take i.val ++ [(ident l.val[i.val].1, ident l.val[i.val].2)] := by
      rw [List.take_add_one]; simp [pairs, hi]
    split
    · step as ⟨m, n1, hn1⟩
      step with alloc.vec.Vec.push_spec v1 n1 (by rw [hv1]; simp; omega) as ⟨v2, hv2⟩
      refine ⟨_, rfl, ?_, by rw [hv2, hv1]; simp; omega⟩
      have : Three p := hc.1 (by assumption)
      rw [hv2, hv1, List.map_append, List.map_append, h1, et, ← hn]
      have : n = m ∧ n' = n1 := by rw [← hn] at hn1; simpa using hn1.symm
      simp [itemsOf, this, *]
    · refine ⟨_, rfl, ?_, by rw [hv1]; simp; omega⟩
      have : ¬ Three p := fun t => by simp_all
      rw [hv1, List.map_append, h1, et, ← hn]
      simp [itemsOf, this]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [coordinator.items_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, h1.trans (by rw [List.take_of_length_le (by simp [pairs])]), by simpa using h2⟩
theorem number_loop_spec (batches : alloc.vec.Vec Digest) (γ : Digest) (k : Usize) (hk : k.val ≤ batches.val.length)
    (hb : ∀ j < k.val, batches.val[j]! ≠ γ) : coordinator.number_loop batches γ k ⦃ r => r.val = batches.val.idxOf γ ⦄ := by
  unfold coordinator.number_loop
  refine loop.spec_decr_nat (fun x : Usize => batches.val.length - x.val) (fun x => x.val ≤ batches.val.length ∧ ∀ j < x.val, batches.val[j]! ≠ γ)
    _ _ _ ?_ ⟨hk, hb⟩
  rintro a ⟨h0, h1⟩
  simp only [coordinator.number_loop.body]
  split
  · have ha : a.val < batches.val.length := by scalar_tac
    step as ⟨y, hy⟩
    rw [array_ne]
    simp only [bind_tc_ok]
    split
    · rename_i c
      have c : y ≠ γ := by simpa using c
      step as ⟨a1, ha1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      by_cases e : j = a.val
      · subst e; rw [getElem!_pos batches.val a.val ha, ← hy]; exact c
      · exact h1 j (by omega)
    · rename_i c
      have c : y = γ := by simpa using c
      simp only [spec_ok]
      exact (idxOf_eq (by omega) h1 (.inr (by rw [getElem!_pos batches.val a.val ha, ← hy, c]))).symm
  · have ha : a.val = batches.val.length := by scalar_tac
    simp only [spec_ok]
    exact (idxOf_eq (by omega) h1 (.inl ha)).symm
theorem number_spec (W : Words64) (batches : alloc.vec.Vec Digest) (γ : Digest) (h : batches.val.length < 2 ^ 40) :
    coordinator.number batches γ ⦃ at' b => at'.val = (batches.val.map (bytes ·.val)).idxOf (bytes γ.val) ∧
      b.val.map (bytes ·.val) = addNew (batches.val.map (bytes ·.val)) (bytes γ.val) ⦄ := by
  have um := umax64 W
  unfold coordinator.number
  step with number_loop_spec batches γ 0#usize (by simp) (by simp) as ⟨a, ha⟩
  simp only [idxOf_digests, ← ha]
  have mem : bytes γ.val ∈ batches.val.map (bytes ·.val) ↔ a.val ≠ batches.val.length := by
    have e1 : bytes γ.val ∈ batches.val.map (bytes ·.val) ↔ γ ∈ batches.val := by
      simp only [List.mem_map]; exact ⟨fun ⟨x, hx, e⟩ => digest_bytes_inj.1 e ▸ hx, fun h => ⟨γ, h, rfl⟩⟩
    rw [e1, ← List.idxOf_lt_length_iff, ← ha]
    have := List.idxOf_le_length (a := γ) (l := batches.val)
    omega
  split
  · rename_i c
    have c : a.val = batches.val.length := by scalar_tac
    step with alloc.vec.Vec.push_spec batches γ (by omega) as ⟨b, hb⟩
    rw [hb, addNew, if_neg (by rw [mem]; omega)]; simp
  · rename_i c
    have c : a.val ≠ batches.val.length := by scalar_tac
    simp only [spec_ok]
    exact ⟨rfl, by rw [addNew, if_pos (mem.2 c)]⟩
/-- The tail of List after k items: the count of positions, and the number of the batch and the index of each item. -/
def tailOf (n : ℕ) (all items : List Ident) : Bytes := le 1 n ++ items.flatMap fun x => le 1 ((firsts (all.map (·.1))).idxOf x.1) ++ le 2 x.2
theorem list_entry_loop0_spec (W : Words64) (items : alloc.vec.Vec view.Name) (tail : alloc.vec.Vec U8) (n : ℕ) (hl : items.val.length < 2 ^ 34)
    (ht : bytes tail.val = le 1 n) : coordinator.list_entry_loop0 ⟨0#usize, items.len⟩ items (alloc.vec.Vec.new Digest) tail ⦃ b t =>
      b.val.map (bytes ·.val) = firsts (items.val.map (ident · |>.1)) ∧ bytes t.val = tailOf n (items.val.map ident) (items.val.map ident) ⦄ := by
  have um := umax64 W
  have := usize_big
  unfold coordinator.list_entry_loop0
  set all := items.val.map ident
  refine index_loop _ (fun k (x : alloc.vec.Vec Digest × alloc.vec.Vec U8) => x.1.val.map (bytes ·.val) = firsts ((all.take k).map (·.1)) ∧
    bytes x.2.val = tailOf n all (all.take k) ∧ x.1.val.length ≤ k ∧ x.2.val.length = 1 + 3 * k) _ _ _ _ (by simp)
    ⟨by simp [firsts_eq], by simp [tailOf, ht], by simp, by rw [← List.length_map (f := byte), ← bytes.eq_def, ht]; simp⟩ ?_ ?_
  · rintro i it it' ⟨b, t⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < items.val.length := by simpa using hi
    simp only [coordinator.list_entry_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with number_spec W b x.batch (by omega) as ⟨a, b1, ha, hb1⟩
    step as ⟨c1, hc1⟩
    step as ⟨x1, hx1⟩
    step as ⟨c2, hc2⟩
    step as ⟨x2, hx2⟩
    step with Usize.ShiftRight_IScalar_spec x2.index 8#i32 (by simp) (by rw [show System.Platform.numBits = 64 from W]; decide) as ⟨y, hy⟩
    step as ⟨c4, hc4⟩
    step as ⟨sl, hsl⟩
    step with extend_spec t sl (by rw [hsl]; simp; omega) as ⟨t1, ht1⟩
    have ei : all[i.val]'(by simpa [all] using hi) = ident x := by simp [all, hx]
    have et : all.take (i.val + 1) = all.take i.val ++ [ident x] := by rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [all] using hi), ei]; rfl
    have pre : firsts ((all.take (i.val + 1)).map (·.1)) <+: firsts (all.map (·.1)) := by
      have := firsts_prefix ((all.take (i.val + 1)).map (·.1)) ((all.drop (i.val + 1)).map (·.1))
      rwa [← List.map_append, List.take_append_drop] at this
    have eF : firsts ((all.take i.val).map (·.1) ++ [(ident x).1]) = firsts ((all.take (i.val + 1)).map (·.1)) := by rw [et]; simp
    have hb' : b1.val.map (bytes ·.val) = firsts ((all.take (i.val + 1)).map (·.1)) := by
      rw [hb1, h1, ← eF, firsts_append]; rfl
    have mem : (ident x).1 ∈ firsts ((all.take (i.val + 1)).map (·.1)) := by rw [← eF, firsts_append]; exact mem_addNew _ _
    have hidx : a.val = (firsts (all.map (·.1))).idxOf (ident x).1 := by
      rw [ha, h1, show bytes x.batch.val = (ident x).1 from rfl, ← idxOf_addNew, ← firsts_append, eF, idxOf_of_prefix pre mem]
    have y8 : y.val = x.index.val / 256 := by rw [hy, Nat.shiftRight_eq_div_pow, hx2, ← hx]
    have htl : t1.val.length = 1 + 3 * (i.val + 1) := by rw [ht1, hsl]; simp; omega
    have hbl : b1.val.length ≤ i.val + 1 := by
      have l1 := congrArg List.length hb1
      have l2 : (addNew (b.val.map (bytes ·.val)) (bytes x.batch.val)).length ≤ b.val.length + 1 := by unfold addNew; split_ifs <;> simp
      simp only [List.length_map] at l1; omega
    have htail : bytes t1.val = tailOf n all (all.take (i.val + 1)) := by
      have e3 : bytes t1.val = bytes t.val ++ [byte c1, byte c2, byte c4] := by rw [ht1, hsl]; simp [bytes]
      rw [e3, h2, et, tailOf, tailOf, List.flatMap_append, List.flatMap_singleton, ← hidx]
      simp only [ident, le_one_cast a, le_two_cast x.index y y8, hc1, hc2, hc4, hx1, ← hx, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨(b1, t1), rfl, hb', htail, hbl, htl⟩
  · rintro it it' ⟨b, t⟩ e ⟨h1, h2, -, -⟩
    dsimp only at h1 h2
    simp only [coordinator.list_entry_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨(b, t), rfl, ?_, ?_⟩
    · rw [h1, List.take_of_length_le (by simp [all])]; simp only [all, List.map_map]; rfl
    · rw [h2, List.take_of_length_le (by simp [all])]
/-- The first eight bytes of each digest. -/
def heads (l : List Digest) : Bytes := (l.map (bytes ·.val)).flatMap (·.take 8)
omit X in
theorem heads_length (l : List Digest) : (heads l).length ≤ 8 * l.length := by
  simpa [heads] using flatMap_take_length (l.map (bytes ·.val)) 8
theorem list_entry_loop1_spec (batches : alloc.vec.Vec Digest) (out : alloc.vec.Vec U8) (hl : out.val.length + 8 * batches.val.length ≤ Usize.max) :
    coordinator.list_entry_loop1 ⟨0#usize, batches.len⟩ batches out ⦃ r =>
      bytes r.val = bytes out.val ++ heads batches.val ⦄ := by
  unfold coordinator.list_entry_loop1
  unfold heads
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = bytes out.val ++ ((batches.val.take k).map (bytes ·.val)).flatMap (·.take 8) ∧
    x.val.length = out.val.length + 8 * k) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < batches.val.length := by simpa using hi
    simp only [coordinator.list_entry_loop1.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    have l64 : y.val.length = 64 := y.property
    step with extend_spec x s (by rw [hs]; simp; omega) as ⟨x1, hx1⟩
    refine ⟨x1, rfl, ?_, by rw [hx1, hs]; simp; omega⟩
    rw [hx1, bytes, List.map_append, ← bytes, h1, hs, List.take_add_one, List.getElem?_eq_getElem hi, ← hy]
    simp [bytes]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [coordinator.list_entry_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨x, rfl, by rw [h1, List.take_of_length_le (by simp)]⟩
theorem list_entry_spec (W : Words64) (p : Profile) (S : U32) (coin : view.Name) (l : Slice (view.Name × view.Name)) (h : l.val.length < 2 ^ 32) :
    coordinator.list_entry p S coin l ⦃ r => sent r = listEntry p S.val (ident coin) (pairs l.val) ⦄ := by
  have um := umax64 W
  unfold coordinator.list_entry
  step with items_spec W p coin l h as ⟨its, hit, hitl⟩
  step as ⟨c, hc⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) c (by simp [um]) as ⟨tl, htl⟩
  step with list_entry_loop0_spec W its tl l.val.length (by omega) (by rw [htl, show l.val.length = l.len.val by simp, le_one_cast, hc]; simp [bytes]) as ⟨bs, t1, hbs, ht1⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) view.LIST (by simp [um]) as ⟨o, ho⟩
  have lb : bs.val.length ≤ its.val.length := by
    have := congrArg List.length hbs
    simp only [List.length_map] at this
    have := firsts_length_le (its.val.map (ident · |>.1))
    simp only [List.length_map] at this; omega
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with extend_spec o s (by rw [hs, ho]; simp; omega) as ⟨o1, ho1⟩
  step as ⟨c4, hc4⟩
  step with alloc.vec.Vec.push_spec o1 c4 (by rw [ho1, hs, ho]; simp; omega) as ⟨o2, ho2⟩
  step with list_entry_loop1_spec bs o2 (by rw [ho2, ho1, hs, ho]; simp; omega) as ⟨o3, ho3⟩
  have ht1' : bytes t1.val = tailOf l.val.length (itemsOf p (ident coin) (pairs l.val)) (itemsOf p (ident coin) (pairs l.val)) := by
    rw [ht1, hit]
  have lt : t1.val.length ≤ 4 + 3 * its.val.length := by
    have := congrArg List.length ht1
    simp only [bytes, List.length_map, tailOf, List.length_append, le_length, List.length_flatMap] at this
    simp only [List.map_map, List.map_const', List.sum_replicate, smul_eq_mul, List.length_map, Function.comp_def] at this
    omega
  step with extend_spec o3 (alloc.vec.Vec.deref t1) (by
    have l3 := congrArg List.length ho3
    rw [List.length_append, bytes_length, bytes_length] at l3
    have f8 := heads_length bs.val
    have l2 : o2.val.length = 6 := by
      rw [ho2, ho1, hs, ho, to_slice_val]; simp [show (alloc.vec.Vec.new U8).val = [] from rfl, a.property]
    simp only [deref_val]
    omega) as ⟨o4, ho4⟩
  have hbs' : bs.val.map (bytes ·.val) = firsts ((itemsOf p (ident coin) (pairs l.val)).map (·.1)) := by
    rw [hbs, ← hit, List.map_map]; rfl
  have eB : bs.val.length = (firsts ((itemsOf p (ident coin) (pairs l.val)).map (·.1))).length := by
    simpa using congrArg List.length hbs'
  have eL : bytes [view.LIST] = le 1 0 := by simp [view.LIST, bytes, le]; rfl
  have eS : bytes s.val = le 4 S.val := by
    rw [← u32_to_le S, hs, to_slice_val, ha]; simp [core.num.U32.to_le_bytes]
  have eC : bytes [c4] = le 1 bs.val.length := by rw [show bs.val.length = bs.len.val by simp, le_one_cast, hc4]; rfl
  have eO : bytes o.val = le 1 0 := by rw [ho, show (alloc.vec.Vec.new U8).val = [] from rfl, List.nil_append, eL]
  have key : listEntry p S.val (ident coin) (pairs l.val) = le 1 0 ++ le 4 S.val ++
      le 1 (firsts ((itemsOf p (ident coin) (pairs l.val)).map (·.1))).length ++
      (firsts ((itemsOf p (ident coin) (pairs l.val)).map (·.1))).flatMap (·.take 8) ++ le 1 l.val.length ++
      (itemsOf p (ident coin) (pairs l.val)).flatMap (fun x => le 1 ((firsts ((itemsOf p (ident coin) (pairs l.val)).map (·.1))).idxOf x.1) ++ le 2 x.2) := by
    simp only [listEntry, itemsOf, pairs, List.length_map]
  rw [sent, ho4, deref_val, bytes_app, ho3, ht1', ho2, bytes_app, ho1, bytes_app, eS, eO, eC, heads, hbs', eB, key]
  simp only [tailOf, List.append_assoc]
omit X in
theorem listEntry_length (p : Profile) (S : ℕ) (coin : Ident) (l : List (Ident × Ident)) : (listEntry p S coin l).length ≤ 18 + 22 * l.length := by
  have h1 := flatMap_length_le l (fun x : Ident × Ident => if Three p then [x.1, x.2] else [x.1]) 2 (fun x _ => by split_ifs <;> simp)
  unfold listEntry
  dsimp only
  generalize (l.flatMap fun x : Ident × Ident => if Three p then [x.1, x.2] else [x.1]) = rest at h1 ⊢
  generalize hB : firsts ((coin :: rest).map (·.1)) = B
  have hb : B.length ≤ rest.length + 1 := by rw [← hB]; simpa using firsts_length_le ((coin :: rest).map (·.1))
  have ht := flatMap_length_le B (·.take 8) 8 (fun x _ => by simp)
  have hz := flatMap_length_le (coin :: rest) (fun x : Ident => le 1 (B.idxOf x.1) ++ le 2 x.2) 3 (fun x _ => by simp)
  simp only [List.length_append, le_length, List.length_cons] at ht hz ⊢
  omega
theorem xor_at_spec (answers : Messages) (i len : Usize) (ha : ∀ x ∈ answers.val, i.val + len.val ≤ x.val.length) :
    coordinator.xor answers i len ⦃ r => sent r = xorAt (owned answers.val) i.val len.val ∧ r.val.length = len.val ⦄ := by
  unfold coordinator.xor coordinator.xor_loop0
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨v, hv, _⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length = len.val ∧
    bytes s.val = ((cutAt (owned answers.val) i.val len.val).take k).foldl xorBytes (List.replicate len.val 0))
    (fun r : alloc.vec.Vec U8 => sent r = xorAt (owned answers.val) i.val len.val ∧ r.val.length = len.val) _ _ _ (by simp)
    ⟨by simp [hv], by simp [hv, bytes, byte]⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj : j.val < answers.val.length := by simpa using hj
    have hl := ha _ (List.getElem_mem hj)
    have := answers.val[j.val].property
    simp only [coordinator.xor_loop0.body, e, bind_tc_ok]
    unfold coordinator.xor_loop0_loop0
    refine spec_bind (map_loop (·.val) _ (fun k (x : U8) => x.val = (s.val[k]!).val ^^^ (answers.val[j.val].val[i.val + k]!).val) _ s h1 ?_ ?_) ?_
    · intro k it it' x hk e' h0 h3
      simp only [coordinator.xor_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨a, ea⟩
      subst ea
      step as ⟨z, ez⟩
      step as ⟨c, ec⟩
      step as ⟨d, back, ed, eb⟩
      step as ⟨y, ey⟩
      refine ⟨_, y, rfl, by rw [eb]; simp, ?_⟩
      rw [ey, UScalar.val_xor, ← h3, ed, ec, getElem!_pos x.val _ (by omega), ← ez, getElem!_pos (answers.val[j.val]).val _ (by omega)]
    · intro it it' x e'; simp [coordinator.xor_loop0_loop0.body, e']
    · rintro s' ⟨h3, h4⟩
      refine (spec_ok _).2 ⟨_, rfl, h3, ?_⟩
      rw [List.take_add_one, List.foldl_append, ← h2, List.getElem?_eq_getElem (by simpa [cutAt, owned])]
      refine List.ext_getElem (by simp [xorBytes, cutAt, owned]; omega) fun k k1 k2 => Fin.ext ?_
      have k1 : k < len.val := by simpa [h3] using k1
      have := h4 k k1
      rw [getElem!_pos s'.val _ (by omega), getElem!_pos s.val _ (by omega), getElem!_pos (answers.val[j.val]).val _ (by omega)] at this
      have lt : (s'.val[k]'(by omega)).val < 256 := by scalar_tac
      simp only [xorBytes, cutAt, owned, bytes, Option.toList_some, List.foldl_cons, List.foldl_nil, List.getElem_zipWith, List.getElem_map,
        List.getElem_take, List.getElem_drop, byte_val, Fin.val_ofNat, ← this]
      exact (Nat.mod_eq_of_lt lt).symm
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.xor_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [cutAt, owned])] at h2, h1⟩
theorem sized_spec (m : Messages) (count len : Usize) : coordinator.sized m count len ⦃ r => (r = true ↔ Sizes (owned m.val) count.val len.val) ⦄ := by
  unfold coordinator.sized coordinator.sized_loop
  refine spec_mono (all_loop _ (fun i => ∀ x ∈ m.val[i]?, x.val.length = len.val) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < m.val.length := by simpa using hi
    simp only [coordinator.sized_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hi, hv, UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [coordinator.sized_loop.body, e]
  · intro r h
    rw [h]
    simp only [Sizes, owned, List.length_map, List.mem_map, decide_eq_true_eq, UScalar.eq_equiv]
    refine and_congr (by simp) ⟨?_, fun h j _ _ x hx => by simpa using h _ ⟨x, List.mem_of_getElem? hx, rfl⟩⟩
    rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa using h j (by simp) (by simpa using hj) _ (by simp [hj])
theorem cut_spec (m : Messages) (i len : Usize) (h : ∀ x ∈ m.val, i.val + len.val ≤ x.val.length) :
    coordinator.cut m i len ⦃ r => owned r.val = cutAt (owned m.val) i.val len.val ∧ r.val.length = m.val.length ∧
      ∀ x ∈ r.val, x.val.length = len.val ⦄ := by
  have := usize_big
  unfold coordinator.cut coordinator.cut_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (cutAt (owned m.val) i.val len.val).take k ∧
    o.val.length = k ∧ ∀ x ∈ o.val, x.val.length = len.val) _ _ _ _ (by simp) ⟨by simp [owned], by simp, by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2, h3⟩
    have hj : j.val < m.val.length := by simpa using hj
    have hl := h _ (List.getElem_mem hj)
    simp only [coordinator.cut_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨k, hk⟩
    step as ⟨s, hs, hsl⟩
    step as ⟨w, hw⟩
    step with alloc.vec.Vec.push_spec o w (by scalar_tac) as ⟨o1, ho1⟩
    refine ⟨o1, rfl, ?_, by rw [ho1]; simp [h2], ?_⟩
    · rw [ho1, owned, List.map_append, ← owned, h1, List.take_add_one, List.getElem?_eq_getElem (by simpa [cutAt, owned])]
      simp [cutAt, owned, hw, hs, hk, hv, bytes, List.slice, List.map_take, List.map_drop]
    · intro x hx
      rw [ho1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · simp at hx; rw [hx, hw]; have : s.length = s.val.length := by simp
        omega
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [coordinator.cut_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨o, rfl, by rw [h1, List.take_of_length_le (by simp [cutAt, owned])], by simpa using h2, h3⟩
theorem sums_of_spec (W : Words64) (m : Messages) (h : ∀ x ∈ m.val, 32 * m.val.length ≤ x.val.length) :
    coordinator.sums_of m ⦃ r => owned r.val = (List.range m.val.length).map (fun j => xorAt (owned m.val) (32 * j) 32) ∧
      ∀ x ∈ r.val, x.val.length = 32 ⦄ := by
  have um := umax64 W
  unfold coordinator.sums_of coordinator.sums_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range k).map (fun j => xorAt (owned m.val) (32 * j) 32) ∧
    o.val.length = k ∧ ∀ x ∈ o.val, x.val.length = 32) _ _ _ _ (by simp) ⟨by simp [owned], by simp, by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2, h3⟩
    have hj : j.val < m.val.length := by simpa using hj
    simp only [coordinator.sums_of_loop.body, e, bind_tc_ok]
    have hm : 32 * m.val.length ≤ Usize.max := (h _ (List.getElem_mem hj)).trans (by scalar_tac)
    step as ⟨a, ha⟩
    step with xor_at_spec m a 32#usize (fun x hx => by have := h x hx; simp; omega) as ⟨v, hv, hvl⟩
    step with alloc.vec.Vec.push_spec o v (by omega) as ⟨o1, ho1⟩
    refine ⟨o1, rfl, ?_, by rw [ho1]; simp [h2], ?_⟩
    · rw [ho1, owned, List.map_append, ← owned, h1, List.range_succ, List.map_append]
      simp [owned, hv, ha, sent]
    · intro x hx
      rw [ho1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · simp at hx; rw [hx, hvl]
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [coordinator.sums_of_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨o, rfl, by rw [h1]; simp, h3⟩
theorem of_signers_spec (keys : Slice Digest) (all : Slice Usize) (h : ∀ j ∈ all.val, j.val < keys.val.length) :
    coordinator.of_signers keys all ⦃ r => owned r.val = (nats all.val).map ((keys.val.map (bytes ·.val))[·]!) ∧
      ∀ x ∈ r.val, x.val.length = 64 ⦄ := by
  have := usize_big
  unfold coordinator.of_signers coordinator.of_signers_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = ((nats all.val).take k).map ((keys.val.map (bytes ·.val))[·]!) ∧
    o.val.length = k ∧ ∀ x ∈ o.val, x.val.length = 64) _ _ _ _ (by simp) ⟨by simp [owned], by simp, by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2, h3⟩
    have hj : j.val < all.val.length := by simpa using hj
    have hk := h _ (List.getElem_mem hj)
    simp only [coordinator.of_signers_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step with alloc.vec.Vec.push_spec o v (by scalar_tac) as ⟨o1, ho1⟩
    refine ⟨o1, rfl, ?_, by rw [ho1]; simp [h2], ?_⟩
    · rw [ho1, owned, List.map_append, ← owned, h1, List.take_add_one]
      simp [nats, hj, owned, hv, hs, hy, ha]
      rw [List.getElem?_eq_getElem (by exact hk)]; simp
    · intro x hx
      rw [ho1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · simp at hx; rw [hx, hv, hs]; simp [y.property]
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [coordinator.of_signers_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨o, rfl, by rw [h1, List.take_of_length_le (by simp [nats])], h3⟩

end Refine.Frazil.Desk.Proof
