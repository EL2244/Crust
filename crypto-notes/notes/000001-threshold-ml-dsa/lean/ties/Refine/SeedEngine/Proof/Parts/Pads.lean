import Refine.SeedEngine.Proof.Parts.Codes
import Refine.SeedEngine.Statement.PartCalls
/-! # Pads and byte forms of parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
namespace Parts
open Terms
variable {c : ℕ} {ring : Ring} {v pad : Vec} {t : Tape} {i j : ℕ}

theorem wipe_spec {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨l, h⟩ := Refine.Mldsa.each_returns inst.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, h]

theorem xor_loop (x b : alloc.vec.Vec U8) (h : b.val.length = x.val.length) :
    run.pad_loop0 ⟨0#usize, x.len⟩ x b ⦃ y => bytes y.val = xorBytes (bytes x.val) (bytes b.val) ⦄ := by
  unfold run.pad_loop0
  refine spec_mono (write_loop (·.val) _ (fun j z => z.val = (x.val[j]!).val ^^^ (b.val[j]!).val) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.pad_loop0.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    step as ⟨u, hu⟩
    step as ⟨w, back, hw, hb⟩
    step as ⟨z, hz⟩
    refine ⟨_, z, rfl, by simp [hb], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos b.val _ (by omega), ← hu, ← hw, hz, UScalar.val_xor]
  · rintro it it' s e
    simp [run.pad_loop0.body, e]
  · rintro r ⟨l, p, -⟩
    exact xor_of_cells l h fun j hj => p j (by simpa using hj)

theorem move_loop (x b : alloc.vec.Vec U32) (plus : Bool) (h : b.val.length = x.val.length) (rx : Red x.val) (rb : Red b.val) :
    run.pad_loop1 ⟨0#usize, x.len⟩ plus x b ⦃ y => nats y.val = moved q plus (nats x.val) (nats b.val) ⦄ := by
  unfold run.pad_loop1
  refine spec_mono (write_loop (·.val) _ (fun j z => IsQ z (res x.val[j]! + if plus then res b.val[j]! else -res b.val[j]!)) _ x
    (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.pad_loop1.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    have hx : IsQ s.val[i.val]! (res x.val[i.val]!) := by rw [p]; exact Residue.isQ_self (Residue.red_get rx _)
    have hb : IsQ b.val[i.val]! (res b.val[i.val]!) := Residue.isQ_self (Residue.red_get rb _)
    apply spec_bind (Pₘ := fun z => IsQ z (res x.val[i.val]! + if plus then res b.val[i.val]! else -res b.val[i.val]!))
    · split
      all_goals
        refine spec_bind (cell_spec s i (by omega)) fun u hu => spec_bind (cell_spec b i (by omega)) fun w hw => ?_
        subst hu hw
      · exact addQ_spec _ _ hx hb
      · exact sub_eq_add_neg (res x.val[i.val]!) _ ▸ subQ_spec _ _ hx hb
    · intro z hz
      step as ⟨w, back, hw, hb⟩
      exact ⟨_, z, rfl, by simp [hb], hz⟩
  · rintro it it' s e
    simp [run.pad_loop1.body, e]
  · rintro r ⟨l, p, -⟩
    exact moved_of_cells plus l h rb fun j hj => p j (by simpa using hj)

theorem short_loop (x b : alloc.vec.Vec U32) (plus : Bool) (h : b.val.length = x.val.length) (rx : RedS x.val) (rb : RedS b.val) :
    run.pad_loop3 ⟨0#usize, x.len⟩ plus x b ⦃ y => nats y.val = moved 1021 plus (nats x.val) (nats b.val) ⦄ := by
  unfold run.pad_loop3
  refine spec_mono (write_loop (·.val) _ (fun j z => IsS z (resS x.val[j]! + if plus then resS b.val[j]! else -resS b.val[j]!)) _ x
    (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.pad_loop3.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    have hx : IsS s.val[i.val]! (resS x.val[i.val]!) := by rw [p]; exact isS_self (redS_get rx _)
    have hb : IsS b.val[i.val]! (resS b.val[i.val]!) := isS_self (redS_get rb _)
    apply spec_bind (Pₘ := fun z => IsS z (resS x.val[i.val]! + if plus then resS b.val[i.val]! else -resS b.val[i.val]!))
    · split
      all_goals
        refine spec_bind (cell_spec s i (by omega)) fun u hu => spec_bind (cell_spec b i (by omega)) fun w hw => ?_
        subst hu hw
      · exact fp.add_spec _ _ hx hb
      · exact sub_eq_add_neg (resS x.val[i.val]!) _ ▸ fp.sub_spec _ _ hx hb
    · intro z hz
      step as ⟨w, back, hw, hb⟩
      exact ⟨_, z, rfl, by simp [hb], hz⟩
  · rintro it it' s e
    simp [run.pad_loop3.body, e]
  · rintro r ⟨l, p, -⟩
    exact moved_of_vals plus l (by simpa using h) (nats_lt' rb) fun j hj => by
      rw [Residue.nats_get]; exact p j (by simpa using hj)

theorem primes_loop (x : alloc.vec.Vec U64) (plus : Bool) {st l} (rx : RedP x.val) (G : Gives st t i)
    (e : manyBelowWide t x.val.length i = some (l, j)) :
    run.pad_loop2 ⟨0#usize, x.len⟩ st plus x ⦃ st' y => nats y.val = moved wideP plus (nats x.val) l ∧ Gives st' t j ⦄ := by
  have ll := (Pads.manyWide_far e).1
  have lt := manyWide_lt e
  unfold run.pad_loop2
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec U64) => z.2.val.length = x.val.length ∧
    (∀ a < k, IsP z.2.val[a]! (resP x.val[a]! + if plus then ((l[a]! : ℕ) : Fp) else -(l[a]! : ℕ))) ∧ (∀ a, k ≤ a → z.2.val[a]! = x.val[a]!) ∧
    ∃ p, Gives z.1 t p ∧ manyBelowWide t (x.val.length - k) p = some (l.drop k, j)) _ _ _ _ (by simp)
    ⟨rfl, by simp, fun _ _ => rfl, i, G, e⟩ ?_ ?_
  · rintro k it it' ⟨s, y⟩ hk nx ⟨g1, g2, g3, p, g4, g5⟩
    dsimp only at g1 g2 g3 g4
    have hk : k.val < x.val.length := by simpa using hk
    rw [show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega] at g5
    obtain ⟨a, p', l', e1, e2, e3⟩ := Pads.manyWide_cons g5
    rw [List.drop_eq_getElem_cons (by omega)] at e1
    obtain ⟨ea, rfl⟩ := List.cons.inj e1
    simp only [run.pad_loop2.body, nx, bind_tc_ok]
    refine spec_bind (drawP_spec s g4 e2) ?_
    rintro ⟨u, s'⟩ ⟨eu, g6⟩
    have hu : IsP u ((l[k.val]! : ℕ) : Fp) := isP_of_val (by rw [eu, ← ea, getElem!_pos]) (by
      rw [getElem!_pos l _ (by omega)]; exact lt _ (List.getElem_mem _))
    have hx : IsP y.val[k.val]! (resP x.val[k.val]!) := by rw [g3 _ le_rfl]; exact isP_self (redP_get rx _)
    refine spec_bind (Pₘ := fun z => IsP z (resP x.val[k.val]! + if plus then ((l[k.val]! : ℕ) : Fp) else -(l[k.val]! : ℕ))) ?_ fun z hz => ?_
    · split
      all_goals
        refine spec_bind (cell_spec y k (by omega)) ?_
        rintro _ rfl
      · exact addP _ _ hx hu
      · exact sub_eq_add_neg (resP x.val[k.val]!) _ ▸ subP _ _ hx hu
    step as ⟨w, back, hw, hb⟩
    have hl : k.val < y.val.length := by omega
    refine ⟨_, rfl, by simp [hb, g1], fun a ha => ?_, fun a ha => ?_, p', g6, e3⟩ <;> simp only [hb, alloc.vec.Vec.set_val_eq]
    · by_cases c : a = k.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hz
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using g2 a (by omega)
    · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ a by omega)] using g3 a (by omega)
  · rintro it it' ⟨s, y⟩ nx ⟨g1, g2, -, p, g4, g5⟩
    simp only [run.pad_loop2.body, nx, bind_tc_ok]
    rw [vec_len_val] at g2 g5
    rw [Nat.sub_self] at g5
    obtain rfl : p = j := (Prod.mk.inj (Option.some.inj g5)).2
    exact (spec_ok _).2 ⟨_, rfl, moved_of_vals plus g1 ll lt g2, g4⟩

theorem large_loop (x : alloc.vec.Vec U64) (plus : Bool) {st l} (rx : Large.RedP x.val) (G : Gives st t i)
    (e : Large.manyBelowP t x.val.length i = some (l, j)) :
    run.pad_loop4 ⟨0#usize, x.len⟩ st plus x ⦃ st' y => nats y.val = moved Large.P plus (nats x.val) l ∧ Gives st' t j ⦄ := by
  have ll := (Large.manyWide_far e).1
  have lt := Large.manyWide_lt e
  unfold run.pad_loop4
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec U64) => z.2.val.length = x.val.length ∧
    (∀ a < k, Large.IsP z.2.val[a]! (Large.resP x.val[a]! + if plus then ((l[a]! : ℕ) : Large.Fp) else -(l[a]! : ℕ))) ∧ (∀ a, k ≤ a → z.2.val[a]! = x.val[a]!) ∧
    ∃ p, Gives z.1 t p ∧ Large.manyBelowP t (x.val.length - k) p = some (l.drop k, j)) _ _ _ _ (by simp)
    ⟨rfl, by simp, fun _ _ => rfl, i, G, e⟩ ?_ ?_
  · rintro k it it' ⟨s, y⟩ hk nx ⟨g1, g2, g3, p, g4, g5⟩
    dsimp only at g1 g2 g3 g4
    have hk : k.val < x.val.length := by simpa using hk
    rw [show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega] at g5
    obtain ⟨a, p', l', e1, e2, e3⟩ := Large.manyWide_cons g5
    rw [List.drop_eq_getElem_cons (by omega)] at e1
    obtain ⟨ea, rfl⟩ := List.cons.inj e1
    simp only [run.pad_loop4.body, nx, bind_tc_ok]
    refine spec_bind (Large.drawP_spec s g4 e2) ?_
    rintro ⟨u, s'⟩ ⟨eu, g6⟩
    have hu : Large.IsP u ((l[k.val]! : ℕ) : Large.Fp) := Large.isP_of_val (by rw [eu, ← ea, getElem!_pos]) (by
      rw [getElem!_pos l _ (by omega)]; exact lt _ (List.getElem_mem _))
    have hx : Large.IsP y.val[k.val]! (Large.resP x.val[k.val]!) := by rw [g3 _ le_rfl]; exact Large.isP_self (Large.redP_get rx _)
    refine spec_bind (Pₘ := fun z => Large.IsP z (Large.resP x.val[k.val]! + if plus then ((l[k.val]! : ℕ) : Large.Fp) else -(l[k.val]! : ℕ))) ?_ fun z hz => ?_
    · split
      all_goals
        refine spec_bind (cell_spec y k (by omega)) ?_
        rintro _ rfl
      · exact Large.addP _ _ hx hu
      · exact sub_eq_add_neg (Large.resP x.val[k.val]!) _ ▸ Large.subP _ _ hx hu
    step as ⟨w, back, hw, hb⟩
    have hl : k.val < y.val.length := by omega
    refine ⟨_, rfl, by simp [hb, g1], fun a ha => ?_, fun a ha => ?_, p', g6, e3⟩ <;> simp only [hb, alloc.vec.Vec.set_val_eq]
    · by_cases c : a = k.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hz
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using g2 a (by omega)
    · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ a by omega)] using g3 a (by omega)
  · rintro it it' ⟨s, y⟩ nx ⟨g1, g2, -, p, g4, g5⟩
    simp only [run.pad_loop4.body, nx, bind_tc_ok]
    rw [vec_len_val] at g2 g5
    rw [Nat.sub_self] at g5
    obtain rfl : p = j := (Prod.mk.inj (Option.some.inj g5)).2
    exact (spec_ok _).2 ⟨_, rfl, moved_of_vals plus g1 ll lt g2, g4⟩

theorem pad_spec (W : Words64) {part st} (plus : Bool) (hc : c < cap) (h : IsPart ring c part v) (G : Gives st t i) (e : nextVec t i ring c = some (pad, j)) :
    run.pad part st plus ⦃ r st' => IsPart ring c r (v.move plus pad) ∧ Gives st' t j ⦄ := by
  rcases part_cases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, n, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨rfl, hy⟩ := move_bytes plus h e
    simp only [run.pad]
    refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
    have lz : z.val.length = x.val.length := by simp [hz]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (Refine.Mldsa.squeeze_spec st _ G) ?_
    rintro ⟨st', b⟩ ⟨h1, h2, h3⟩
    refine spec_bind (xor_loop x ⟨b⟩ (h1.trans lz)) fun y e => spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
    exact (spec_ok _).2 ⟨hy y (by rw [e, ← lz]; exact congrArg _ h2), lz ▸ h3⟩
  · obtain ⟨rx, l, hl, hy⟩ := move_values plus h e
    simp only [run.pad]
    refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
    have lz : z.val.length = x.val.length := by simp [hz]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (Refine.SeedEngine.Proof.residues_spec st _ G (lz ▸ hl)) ?_
    rintro ⟨st', b⟩ ⟨h1, h2⟩
    obtain ⟨l1, l2, -⟩ := manyBelowQ_facts hl
    have h1 : nats b.val = l := h1
    refine spec_bind (move_loop x ⟨b⟩ plus (by rw [← l1, ← h1]; simp) rx fun a ha => l2 _ (h1 ▸ List.mem_map_of_mem ha)) fun y e =>
      spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
    exact (spec_ok _).2 ⟨hy y (h1 ▸ e), h2⟩
  · obtain ⟨n41, lx, rfl, hy⟩ := move_wide plus h e
    rw [cap_eq] at hc
    simp only [run.pad]
    refine spec_bind (Wide.bytes_spec W x.len n (by rw [vec_len_val]; omega) (by omega)) fun k hk => spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
    have lz : z.val.length = (x.val.length * n.val + 7) / 8 := by rw [hz, List.length_replicate, hk, vec_len_val]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (Refine.Mldsa.squeeze_spec st _ G) ?_
    rintro ⟨st', b⟩ ⟨h1, h2, h3⟩
    refine spec_bind ((wides_holds W n (by omega)).2.2 x.slice (alloc.vec.Vec.deref ⟨b⟩) plus (by rw [deref_val]; exact h1.trans lz)) fun y e =>
      spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
    exact (spec_ok _).2 ⟨hy ⟨y⟩ (by rw [← lz]; exact e.trans (by rw [deref_val]; exact congrArg (moved _ _ _ <| split _ _ <| number ·) h2)), lz ▸ h3⟩
  · obtain ⟨rx, l, hl, hy⟩ := move_primes plus h e
    simp only [run.pad]
    refine spec_bind (primes_loop x plus rx G hl) ?_
    rintro ⟨st', y⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨hy y h1, h2⟩
  · obtain ⟨rx, l, hl, hy⟩ := move_short plus h e
    simp only [run.pad]
    refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
    have lz : z.val.length = x.val.length := by simp [hz]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (fp.residues_spec st _ G (lz ▸ hl)) ?_
    rintro ⟨st', b⟩ ⟨h1, h2⟩
    obtain ⟨l1, l2, -⟩ := manyBelowP_facts hl
    have h1 : nats b.val = l := h1
    refine spec_bind (short_loop x ⟨b⟩ plus (by rw [← l1, ← h1]; simp) rx fun a ha => l2 _ (h1 ▸ List.mem_map_of_mem ha)) fun y e =>
      spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
    exact (spec_ok _).2 ⟨hy y (h1 ▸ e), h2⟩
  · obtain ⟨rx, l, hl, hy⟩ := move_large plus h e
    simp only [run.pad]
    refine spec_bind (large_loop x plus rx G hl) ?_
    rintro ⟨st', y⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨hy y h1, h2⟩

theorem put_spec (W : Words64) {m part} (out : alloc.vec.Vec U8) (n : Usize) (hn : n.val < cap) (h : IsPart ring n.val part v) (hm : Degree m)
    (h0 : 0 < n.val) (ho : out.val.length < 2 ^ 59) : run.put out part ring n ⦃ r => bytes r.val = bytes out.val ++ encode m ring v ⦄ := by
  have := cap_eq
  have := umax W
  cases part <;> cases ring <;> try exact h.elim
  all_goals simp only [run.put, ringEq_eq, bind_tc_ok, reduceCtorEq, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
  · rename_i x
    obtain ⟨hx, rfl⟩ := h
    refine spec_bind (extend_spec out _ (by rw [deref_val]; omega)) fun o ho' => ?_
    rw [deref_val] at ho'
    rw [encode_bitsOf hm]
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
    split
    · rw [le_whole (by simpa using hx) (by simpa using ‹(n.val % _ == 0) = true›), spec_ok, ho', bytes_append]
    · have h8 : n.val % 8 ≠ 0 := by simpa using ‹¬ (n.val % _ == 0) = true›
      obtain ⟨b, a, ex⟩ : ∃ b a, x.val = b ++ [a] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
      have lb : b.length = n.val / 8 := by rw [ex] at hx; simp at hx; omega
      have lo : o.val.length = (out.val ++ b).length + 1 := by rw [ho', ex]; simp; omega
      step as ⟨last, hl⟩
      step as ⟨k, hk⟩
      step as ⟨p, hp⟩
      have p8 : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have ep : p.val = 2 ^ k.val := by rw [hp, Nat.shiftLeft_eq, U8.size_eq]; simp; omega
      have := Nat.one_le_two_pow (n := k.val)
      step as ⟨mask, hmask⟩
      step as ⟨w, back, hw, hb⟩
      step as ⟨z, hz⟩
      have el : last.val = (out.val ++ b).length := by simp at hl; omega
      have eo : o.val = (out.val ++ b) ++ [a] := by rw [ho', ex, List.append_assoc]
      have ew : w = a := by rw [hw]; simp [eo, el]
      rw [hb, alloc.vec.Vec.set_val_eq, eo, el, List.set_append_right _ _ le_rfl, ex, bytes_append b, bytes_cons, bytes_nil,
        le_cut (y := byte z) (by simpa using lb) h8 (by rw [byte_val, byte_val, hz, UScalar.val_and, ew, hmask, ep, Nat.and_two_pow_sub_one_eq_mod, hk])]
      simp
  · rename_i x
    obtain ⟨hx, rfl⟩ := h
    refine spec_bind (extend_spec out _ (by rw [deref_val]; omega)) fun o ho' => ?_
    rw [encode_wholeK (by simpa using hx), spec_ok, ho', deref_val, bytes_append]
  · rename_i x
    obtain ⟨hx, rx, rfl⟩ := h
    rw [encode_residuesOf (Rings.nats_lt rx), ← deref_val x]
    exact put_ring_spec W out _ false (by omega) (by rw [deref_val]; omega) (by rwa [deref_val])
  · rename_i x
    obtain ⟨hx, rx, rfl⟩ := h
    rw [encode_wholeF (by simpa using hx) (Rings.nats_lt rx), ← deref_val x]
    exact put_ring_spec W out _ true (by omega) (by rw [deref_val]; omega) (by rwa [deref_val])
  · obtain ⟨hx, ⟨rfl, h1, h2⟩, rfl⟩ := h
    rw [Codes.encode_numbers hm _ h1]
    exact spec_mono (put_wide_spec W out _ _ (by omega) (by rw [deref_val]; omega) (by omega)) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, ⟨rfl, h1, h2⟩, rfl⟩ := h
    rw [Codes.encode_wholeL _ h1 ((nats_length _).trans hx)]
    exact spec_mono (put_wide_spec W out _ _ (by omega) (by rw [deref_val]; omega) (by omega)) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [map_resP, Codes.encode_big (natsP_lt rx)]
    exact spec_mono (put_ringP_spec W out _ false ho (by rw [deref_val]; omega) (by rwa [deref_val])) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [Codes.encode_six ((nats_length _).trans hx) (natsP_lt rx)]
    exact spec_mono (put_ringP_spec W out _ true ho (by rw [deref_val]; omega) (by rwa [deref_val])) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [map_resS, Codes.encode_ten (nats_lt' rx)]
    exact spec_mono (put_values_spec W out _ 10#usize (by omega) (by rw [deref_val]; omega) (by simp)
      fun y hy => (rx y (by simpa using hy)).trans (by simp)) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [Codes.encode_p26 ((nats_length _).trans hx) (nats_lt' rx)]
    exact spec_mono (put_values_spec W out _ 10#usize (by omega) (by rw [deref_val]; omega) (by simp)
      fun y hy => (rx y (by simpa using hy)).trans (by simp)) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [map_resLarge, Codes.encode_large (Large.natsP_lt rx)]
    exact spec_mono (Large.putP_spec W out _ (by omega) (by rw [deref_val]; omega) (by rwa [deref_val])) fun _ e => by rwa [deref_val] at e
  · obtain ⟨hx, rx, rfl⟩ := h
    rw [Codes.encode_large6 ((nats_length _).trans hx) (Large.natsP_lt rx)]
    exact spec_mono (Large.putP_spec W out _ (by omega) (by rw [deref_val]; omega) (by rwa [deref_val])) fun _ e => by rwa [deref_val] at e

/-- One stream pads all parts in turn. -/
theorem cover_one (W : Words64) (k : keys.Keys) {rings : List Ring} (parts : Slice terms.Part) (ends : Slice Usize) (a : Usize) (ha : a.val < ends.val.length)
    {v l : List Vec} {st} (h : AreParts rings parts.val v) (G : Gives st t 0) (e : nextVecs t 0 rings = some l) :
    run.cover_loop0_loop0 ⟨0#usize, parts.len⟩ k parts ends a st ⦃ k' r =>
      k' = k ∧ AreParts rings r.val (List.zipWith (Vec.move (k.me.val < (ends.val[a.val]).val)) v l) ⦄ := by
  unfold run.cover_loop0_loop0
  have ll := nextVecs_length e
  obtain ⟨h1, h2, h3⟩ := h
  refine index_loop _ (fun n (s : Slice terms.Part × mldsa.keccak.Stream) => s.1.val.length = rings.length ∧
    (∃ j, Gives s.2 t j ∧ nextVecs t j (rings.drop n) = some (l.drop n)) ∧ ∀ i (h : i < s.1.val.length), IsPart rings[i]! 1 s.1.val[i]
      (if i < n then Vec.move (k.me.val < (ends.val[a.val]).val) v[i]! l[i]! else v[i]!)) _ _ _ (parts, st) (by simp)
    ⟨h1, ⟨0, G, e⟩, by simpa using h3⟩ ?_ ?_
  · rintro n it it' ⟨s, st'⟩ hn nx ⟨s1, ⟨j, G', e'⟩, s3⟩
    dsimp only at s1 G' s3
    have hn : n.val < rings.length := by simpa [h1] using hn
    obtain ⟨pad, j', l', e1, e2, e3⟩ := nextVecs_drop hn e'
    rw [List.drop_eq_getElem_cons (by omega), ← getElem!_pos l n.val (by omega)] at e2
    obtain ⟨rfl, rfl⟩ := List.cons.inj e2
    simp only [run.cover_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨p, back, hp, hb⟩
    step as ⟨u, hu⟩
    have := s3 n.val (by omega)
    rw [if_neg (lt_irrefl _), ← hp] at this
    refine spec_bind (pad_spec W _ (by rw [cap_eq]; omega) this G' e1) ?_
    rintro ⟨p', st''⟩ ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, s1], ⟨j', g2, e3⟩, fun i hi => ?_⟩
    simp only [hb, Slice.set_val_eq, List.getElem_set]
    split
    · rename_i c; subst c
      rw [if_pos (by omega)]
      simpa [hu] using g1
    · have := s3 i (by simpa [hb] using hi)
      rwa [if_congr (show i < n.val ↔ i < n.val + 1 by omega) rfl rfl] at this
  · rintro it it' ⟨s, st'⟩ nx ⟨s1, -, s3⟩
    simp only [run.cover_loop0_loop0.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, s1, by simp [h2, ll], fun i hi => ?_⟩
    have hi' : i < rings.length := s1 ▸ hi
    have := s3 i hi
    rw [if_pos (by simpa [h1] using hi')] at this
    rwa [getElem!_pos (List.zipWith _ v l) i (by simp; omega), List.getElem_zipWith, ← getElem!_pos v i, ← getElem!_pos l i]

theorem cover_spec (W : Words64) (k : keys.Keys) (rings : List Ring) (parts : Slice terms.Part) (v : List Vec) (ends : Slice Usize) (u : U8)
    (g : Array U8 64#usize) (v' : List Vec) (hm : k.me.val < 256) (hk : Marked k)
    (he : ∀ l ∈ ends.val, l.val < 256 ∧ l.val < k.pairs.val.length ∧ l ≠ k.me) (h : AreParts rings parts.val v)
    (e : covered k rings u.val (bytes g.val) (nats ends.val) v = some v') : run.cover k parts ends u g ⦃ r => AreParts rings r.val v' ⦄ := by
  unfold run.cover run.cover_loop0
  refine index_loop _ (fun n (s : keys.Keys × Slice terms.Part) => s.1 = k ∧ ∃ x, AreParts rings s.2.val x ∧
    covered k rings u.val (bytes g.val) ((nats ends.val).drop n) x = some v') _ _ _ (k, parts) (by simp) ⟨rfl, v, h, e⟩ ?_ ?_
  · rintro n it it' ⟨k', s⟩ hn nx ⟨rfl, x, hx, e'⟩
    have hn : n.val < ends.val.length := by simpa using hn
    rw [List.drop_eq_getElem_cons (by simpa using hn), covered, List.foldlM_cons] at e'
    obtain ⟨x', e1, e2⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨l, e0, rfl⟩ := Option.map_eq_some_iff.1 e1
    simp only [nats, List.getElem_map] at e0 e2
    simp only [run.cover_loop0.body, nx, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    obtain ⟨a1, a2, a3⟩ := he a (ha ▸ List.getElem_mem _)
    refine spec_bind (stream_spec k' a _ _ (by unfold Label text; decide) hm a1 a2 a3 hk) fun st G => ?_
    have : joined (Array.make 2#usize [(Array.make 1#usize [u]).to_slice, g.to_slice]).to_slice = le 1 u.val ++ bytes g.val := by
      simp [joined, Rust.parts, le, Array.make, byte, Fin.ofNat, Nat.mod_eq_of_lt (show u.val < 256 from UScalar.hBounds u)]
    rw [this, ha] at G
    refine spec_bind (cover_one W k' s ends n hn hx G e0) ?_
    rintro ⟨k'', r⟩ ⟨rfl, hr⟩
    exact (spec_ok _).2 ⟨_, rfl, rfl, _, hr, e2⟩
  · rintro it it' ⟨k', s⟩ nx ⟨-, x, hx, e'⟩
    simp only [run.cover_loop0.body, nx, bind_tc_ok]
    rw [List.drop_of_length_le (by simp)] at e'
    obtain rfl := Option.some.inj e'
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

end Parts

theorem putsParts_holds : PutsParts := fun W _ c _ _ hc h =>
  ⟨fun _ _ _ plus _ _ G e => Parts.pad_spec W plus hc h G e, fun _ out hm h0 ho => Parts.put_spec W out c hc h hm h0 ho⟩

end Refine.SeedEngine.Batch.Proof
