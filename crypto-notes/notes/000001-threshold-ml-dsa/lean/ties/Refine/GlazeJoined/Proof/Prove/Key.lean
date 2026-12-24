import Refine.GlazeJoined.Proof.Prove.Write
/-! # The prover of the key block, and the lengths of what the provers give -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

attribute [local irreducible] leafPlaces laterPlaces combinations finish laws keyLaws masks trials witness sealing testChallenge grown
open Fips204 (integerToBits bytesToBits bitsToBytes)
theorem tie_spec (κ : Std.Array I32 128#usize) (ν : Fours) (hν : Words ν.val) (U : Upsilon) (hU : RowWords U) :
    keyblock.tie κ ν U ⦃ t => Words t.val ∧ fourOf t = tie (ints κ.val) (fourOf ν) (rowsOf U) ⦄ := by
  unfold keyblock.tie keyblock.tie_loop
  step with kappa_hat_spec κ as ⟨z, z1, z2, z3⟩
  refine spec_mono (fill_loop _ (fun j x => ∀ h : j < 4, Canon x ∧ fp x = tie (ints κ.val) (fourOf ν) (rowsOf U) ⟨j, h⟩) _ _ ν (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ h2
    have hj : j.val < 4 := hj
    simp only [keyblock.tie_loop.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, bk, eu, eb⟩
    have e0 : u = ν.val[j.val]'(by simpa using hj) := by rw [eu, ← getElem!_pos, h2 _ (.inr le_rfl), getElem!_pos]
    have cu : Canon u := hν u (e0 ▸ List.getElem_mem _)
    step as ⟨row, er⟩
    have cr : ∀ w ∈ row.to_slice.val, Canon w := fun w m => hU w (List.mem_flatMap.2 ⟨row, by rw [er]; simp, by simpa using m⟩)
    step with Glaze.Argument.dot_spec row.to_slice (alloc.vec.Vec.deref z.val) 128#usize _ _ (Holds.of cr) (Holds.of (by rw [deref_val]; exact z2))
      (by simp) (by simp [show z.val.val.length = 256 from z1]) as ⟨d, d1, d2⟩
    step with Glaze.add_assign_spec u d cu d1 as ⟨y, y1, y2⟩
    refine ⟨y, fun _ => ⟨y1, ?_⟩, by rw [eb]⟩
    rw [y2, d2, tie, fourOf_get, ← e0, ← z3]
    refine congrArg _ (sum_congr rfl fun n hn => ?_)
    have hn : n < 128 := mem_range.1 hn
    simp only [rowsOf]
    rw [getElem!_pos _ _ (by simpa using hj), List.getElem_map, ← er, to_slice_val, deref_val, List.map_take]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hn]
  · intro it it' x e; simp [keyblock.tie_loop.body, e]
  · rintro r ⟨h, -⟩
    have g (j : ℕ) (hj : j < 4) := (getElem!_pos r.val j (by simpa using hj)) ▸ h j (Nat.zero_le _) hj hj
    refine ⟨fun w m => ?_, funext fun j => by rw [fourOf_get]; exact (g j j.2).2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (g i (by simpa using hi)).1

theorem put_at {v : Fps} {A r : List F} (h : Holds v.val (A ++ r)) (i : Usize) (hi : A.length = i.val ∧ i.val < v.val.length) {x : Fp} {a : F}
    (c1 : Canon x) (c2 : fp x = a) : ∃ r, Holds (v.set i x).val (A ++ [a] ++ r) := by
  have lr := h.length
  rw [List.length_append] at lr
  obtain ⟨y, r, rfl⟩ := List.exists_cons_of_length_pos (l := r) (by omega)
  exact ⟨r, by simpa [← hi.1] using h.set i.val c1 c2⟩
def keyFront (b : Block) (k : ℕ) : List F := List.ofFn b.nu ++ (((keyBits b.kappa).take k).flatMap (·.1)).map Nat.cast
theorem keyBits_get (κ : List ℤ) (t : ℕ) (h : t < 128) : (keyBits κ).take (t + 1) =
    (keyBits κ).take t ++ [split (2 * (reach t).2.2) (reach t).2.1 (κ[t]! + (reach t).2.2)] := by
  rw [take_succ' _ _ (by simpa [keyBits] using h)]; simp [keyBits]
theorem keyFront_len (b : Block) : ∀ k ≤ 128, (keyFront b k).length = (reach k).1 := by
  intro k hk
  induction k with
  | zero => simp [keyFront, reach]
  | succ k ih =>
    have := ih (by omega)
    simp only [keyFront, List.length_append, List.length_map] at this
    simp only [keyFront, keyBits_get _ k (by omega), List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_map, (split_length ..).1,
      ← add_assoc, this]
    unfold reach; split <;> simp <;> omega
theorem values_runs {b L} (h : BlockOk b L) {f} (s) (g : Gives s f 0) : Runs (keyblock.values b s) (Glaze.Argument.many 2 (Glaze.Argument.sample f) 0) fun r y =>
    Holds r.1.1.val.val (keyFront (blockOf b) 128 ++ y.1) ∧ r.1.1.val.val.length = 1292 ∧ (r.1.2.val = 0 ↔ ∀ p ∈ keyBits (blockOf b).kappa, p.2 = 0) ∧
    Gives r.2 f y.2 := by
  have big := usize_big
  have F4 : keyblock.FIRST.val = 4 := by simp [keyblock.FIRST]
  unfold keyblock.values keyblock.BITS
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
  refine Runs.step ?_
  step with key_end_spec h.1 as ⟨n, en⟩
  refine Runs.step ?_
  step with alloc.vec.from_elem_spec _ _ n (clone_fp _) as ⟨v, ev, lv⟩
  refine step₂ ?_
  step as ⟨u, bk, u1, u2, u3⟩
  refine Runs.step ?_
  step as ⟨u', eu⟩
  have lv' : v.val.length = 1292 := lv.trans en
  have h0 : (bk u').val.length = 1292 ∧ ∃ r, Holds (bk u').val (keyFront (blockOf b) 0 ++ r) := by
    rw [u3, List.length_setSlice!, eu, to_slice_val, Glaze.Argument.setSlice_zero _ _ (by rw [lv']; simp)]
    exact ⟨lv', _, Holds.append (by simpa [keyFront, blockOf] using four_holds _ h.2)
      (Holds.drop (show Holds v.val (.replicate n.val 0) from ev ▸ Holds.replicate _ Glaze.zero_canon Glaze.zero_fp) _)⟩
  generalize bk u' = v0 at h0
  have loop (a) : keyblock.values_loop0 ⟨0#usize, 128#usize⟩ b.kappa ⟨v0⟩ ⟨a⟩ 0#u64 ⦃ w o => w.val.val.length = 1292 ∧
      (∃ r, Holds w.val.val (keyFront (blockOf b) 128 ++ r)) ∧ (o.val = 0 ↔ ∀ p ∈ keyBits (blockOf b).kappa, p.2 = 0) ⦄ := by
    unfold keyblock.values_loop0
    refine index_loop _ (fun k (x : zeroize.Zeroizing Fps × zeroize.Zeroizing (Std.Array U8 16#usize) × U64) => x.1.val.val.length = 1292 ∧
      (∃ r, Holds x.1.val.val (keyFront (blockOf b) k ++ r)) ∧ (x.2.2.val = 0 ↔ ∀ p ∈ (keyBits (blockOf b).kappa).take k, p.2 = 0)) _ _ _ _ (by simp)
      ⟨h0.1, h0.2, by simp⟩ ?_ ?_
    · rintro t it it' ⟨⟨w⟩, ⟨a⟩, o⟩ ht e ⟨l, ⟨r, hw⟩, ho⟩
      have ht : t.val < 128 := ht
      dsimp only at l hw ho
      simp only [keyblock.values_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (places_spec t ht) ?_
      rintro ⟨p, m, B⟩ eq
      obtain ⟨ep, em, eB⟩ : p.val = (reach t.val).1 ∧ m.val = (reach t.val).2.1 ∧ B.val = (reach t.val).2.2 := by simpa using eq
      have rb : (reach t.val).1 + (reach t.val).2.1 ≤ 1290 ∧ (reach t.val).2.1 ≤ 16 ∧ (reach t.val).2.2 ≤ 29524 := by unfold reach; split <;> simp <;> omega
      simp only [uncurry_apply_pair]
      step as ⟨x, ex⟩
      have := bnd32 x; have c64 := cast64 x
      step as ⟨y, ey⟩
      have cB := hcastU B (by omega)
      generalize IScalar.hcast .U64 B = B' at cB
      step as ⟨R, eR⟩
      step as ⟨q, bk, q1, q2, q3⟩
      step with split_spec y R q (by omega) (by omega) as ⟨z, c, c1, _, c3, c4⟩
      have lc : c.val.length = m.val := c1.trans q2
      have vy : y.val = (blockOf b).kappa[t.val]! + (reach t.val).2.2 := by
        rw [ey, c64, eB, ex]; simp only [blockOf]; rw [ints_get]
      replace c4 := c4 (by rw [abs_lt]; omega)
      rw [q2, em, show R.val = 2 * (reach t.val).2.2 by omega, vy] at c3 c4
      have inner : keyblock.values_loop0_loop0 ⟨0#usize, m⟩ ⟨w⟩ ⟨bk c⟩ p ⦃ w' => w'.val.val.length = 1292 ∧
          ∃ r, Holds w'.val.val (keyFront (blockOf b) t.val ++ (nats c.val).map Nat.cast ++ r) ⦄ := by
        unfold keyblock.values_loop0_loop0
        refine index_loop _ (fun i (w' : zeroize.Zeroizing Fps) => w'.val.val.length = 1292 ∧
          ∃ r, Holds w'.val.val (keyFront (blockOf b) t.val ++ ((nats c.val).take i).map Nat.cast ++ r)) _ _ _ _ (by simp) ⟨l, r, by simpa using hw⟩ ?_ ?_
        · rintro i it it' ⟨w'⟩ hi e ⟨l', r', a'⟩
          dsimp only at l' a'
          simp only [keyblock.values_loop0_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
          step as ⟨β, eβ⟩
          step as ⟨φ, φ1, φ2⟩
          step as ⟨j, ej⟩
          step as ⟨_, bk', _, eb⟩
          have vβ : β.val = (nats c.val)[i.val]'(by simp [nats]; omega) := by
            rw [eβ]; simp only [q3, Glaze.Argument.setSlice_zero a.val c.val (by rw [a.property]; show _ ≤ 16; omega), nats, List.getElem_map]
            rw [List.getElem_append_left]
          obtain ⟨r'', k⟩ := put_at a' j ⟨by simp [keyFront_len _ _ ht.le, nats]; omega, by omega⟩ φ1 φ2
          refine ⟨_, rfl, by rw [eb]; simpa using l', r'', ?_⟩
          rw [take_succ' _ _ (by simp [nats]; omega), List.map_append, ← List.append_assoc, ← vβ, eb]
          simpa using k
        · rintro it it' w' e ⟨l', a'⟩
          simp only [keyblock.values_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, l', by rwa [List.take_of_length_le (by simp [nats, lc])] at a'⟩
      step with inner as ⟨w', l', r', a'⟩
      refine ⟨_, rfl, l', ⟨r', ?_⟩, ?_⟩
      · rwa [keyFront, keyBits_get _ _ ht, List.flatMap_append, List.flatMap_singleton, List.map_append, ← List.append_assoc, ← c4]
      · dsimp only
        rw [or_zero, ho, c3, keyBits_get _ _ ht]
        simp [or_imp, forall_and]
    · rintro it it' ⟨w, a, o⟩ e ⟨l, hw, ho⟩
      simp only [keyblock.values_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, hw, by rwa [List.take_of_length_le (by simp [keyBits])] at ho⟩
  refine step₂ (spec_mono (loop _) ?_)
  rintro ⟨⟨w⟩, o⟩ ⟨l, ⟨r, hw⟩, ho⟩
  simp only [uncurry'_pair, uncurry_apply_pair]
  dsimp only at l hw ho
  refine Runs.step ?_
  step as ⟨i0, e0⟩
  refine Runs.step ?_
  step as ⟨i1, e1⟩
  refine Runs.step ?_
  step as ⟨i2, e2⟩
  have lw : w.len.val = 1292 := (vec_len_val w).trans l
  have lk : (keyFront (blockOf b) 128).length = 1290 := keyFront_len _ _ le_rfl
  have run := Runs.index_loop (fun (x : Span × mldsa.keccak.Stream × zeroize.Zeroizing Fps) => keyblock.values_loop1.body x.1 x.2.1 x.2.2)
    (fun (p : List F × ℕ) _ => (Glaze.Argument.sample f p.2).map fun q => (p.1 ++ [q.1], q.2))
    (fun n s p => p.1.length + 1290 = n ∧ s.2.val.val.length = 1292 ∧ (∃ r, Holds s.2.val.val (keyFront (blockOf b) 128 ++ p.1 ++ r)) ∧ Gives s.1 f p.2)
    (fun r y => Holds r.2.val.val (keyFront (blockOf b) 128 ++ y.1) ∧ r.2.val.val.length = 1292 ∧ Gives r.1 f y.2) i2 w.len (s, ⟨w⟩) ([], 0) (by omega)
    ⟨by simp; omega, l, ⟨r, by simpa using hw⟩, g⟩ ?_ ?_
  · rw [lw, show i2.val = 1290 by omega] at run
    rw [Glaze.Argument.many, Glaze.draws_eq_foldlM, ← Option.map_id' (x := List.foldlM _ _ _)]
    refine Runs.map run ?_
    rintro ⟨c, v⟩ y - ⟨p, q, t⟩
    exact (spec_ok _).2 ⟨p, q, ho, t⟩
  · rintro i it it' ⟨c, ⟨v⟩⟩ ⟨V, j⟩ - hi e ⟨h1, h2, ⟨r, h3⟩, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    simp only [keyblock.values_loop1.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine Runs.map (Glaze.Argument.sample_fp_runs c h4) ?_
    rintro ⟨x, c1⟩ ⟨a, j1⟩ - ⟨p1, p2, p3⟩
    step as ⟨_, bk, _, eb⟩
    obtain ⟨r', k⟩ := put_at h3 i ⟨by rw [List.length_append]; omega, by omega⟩ p1 p2
    exact ⟨_, rfl, by simp; omega, by rw [eb]; simpa using h2, ⟨r', by rw [eb]; simpa using k⟩, p3⟩
  · rintro it it' ⟨c, v⟩ ⟨V, j⟩ e ⟨h1, h2, ⟨r, h3⟩, h4⟩
    simp only [keyblock.values_loop1.body, e, bind_tc_ok]
    have lr := h3.length
    rw [List.length_append, List.length_append] at lr
    obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by dsimp only at *; omega)
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3, h2, h4⟩
theorem keyHeld_eq (H L b) : keyHeld H L b = Glaze.Argument.many 2 (Glaze.Argument.sample (coins H b.context b.seed)) 0 >>= fun y =>
    commit H L.key b.context (keyFront b 128 ++ y.1) (coins H b.context b.seed) y.2 := by
  rw [keyFront, List.take_of_length_le (by simp [keyBits])]; rfl

end Refine.GlazeJoined.Prover
