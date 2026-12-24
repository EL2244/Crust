import Refine.SeedEngine.Proof.Check.Slots
/-! # The calls on claims by slot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Slots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Polys.Ring (RingFit seen_eq vec_L)
variable {P : Plan} {f : Folds} {s : store.Store} {x : Mem}

theorem slots_spec (W : Words64) (ok : SpreadOk P f) (hs : Stands P s x) (ht : ∀ a ∈ f.by_slot.val, RowsThere P (ofSlot f a) x) {st t i all j}
    (g : Gives st t i) (e : batch P f x t f.by_slot.val i = some (all, j)) (without : U64) :
    check.slots P f s st without ⦃ v st' => Holds P f 0 (.BySlot v) all ∧ Gives st' t j ⦄ := by
  have few := ok.slots.2
  unfold check.slots check.slots_loop
  refine index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec check.One) => r.2.val.length = k ∧ k ≤ all.length ∧
    (∃ p, Gives r.1 t p ∧ batch P f x t (f.by_slot.val.drop k) p = some (all.drop k, j)) ∧
    ∀ (n : ℕ) a o σ, f.by_slot.val[n]? = some a → r.2.val[n]? = some o → all[n]? = some σ → Claims P (held P f a) 0 (asClaim o) σ) _ _ _ _ (by simp)
    ⟨by simp, by simp, ⟨i, g, by simpa using e⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨st, v⟩ hk ek ⟨lv, -, ⟨p, gp, ep⟩, hv⟩
    have hk : k.val < f.by_slot.val.length := by simpa using hk
    dsimp only at lv gp hv
    rw [List.drop_eq_getElem_cons hk, batch] at ep
    obtain ⟨⟨σ, p'⟩, e1, ep⟩ := Option.bind_eq_some_iff.1 ep
    obtain ⟨⟨rest, j'⟩, e2, ep⟩ := Option.map_eq_some_iff.1 ep
    obtain ⟨e3, rfl⟩ := Prod.mk.inj ep
    have lt : k.val < all.length := by
      have := congrArg List.length e3
      simp at this; omega
    rw [List.drop_eq_getElem_cons lt] at e3
    obtain ⟨e4, e5⟩ := List.cons.inj e3
    simp only [check.slots_loop.body, ek, bind_tc_ok, uncurry_apply_pair]
    rw [show spread.Folds.of_slot _ k = .ok (ofSlot f f.by_slot.val[k.val]) from of_slot_eq k (List.getElem?_eq_getElem hk), bind_tc_ok]
    refine spec_bind (one_batch W ok (List.getElem_mem hk) hs (ht _ (List.getElem_mem hk)) gp e1 without) ?_
    rintro ⟨o, st'⟩ ⟨ho, g'⟩
    refine spec_bind (Polys.Ring.push_ok W v o (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, by simp [ev, lv], lt, ⟨p', g', e5 ▸ e2⟩, fun n a o' σ' ea eo es => ?_⟩
    dsimp only at eo
    rw [ev] at eo
    by_cases c : n < v.val.length
    · exact hv n a o' σ' ea (by rwa [List.getElem?_append_left c] at eo) es
    · obtain rfl : n = k.val := by
        have := (List.getElem?_eq_some_iff.1 eo).1
        simp at this; omega
      rw [← lv, List.getElem?_concat_length] at eo
      rw [List.getElem?_eq_getElem hk] at ea
      rw [List.getElem?_eq_getElem lt, ← e4] at es
      cases ea; cases eo; cases es
      exact ho
  · rintro it it' ⟨st, v⟩ ek ⟨lv, le, ⟨p, gp, ep⟩, hv⟩
    simp only [vec_len_val, List.drop_length, batch] at lv le ep
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj ep)
    have := congrArg List.length e1
    simp only [check.slots_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨v, rfl, lv, by simp at this; omega, hv⟩, gp⟩

theorem fold_loop (claims : Slice check.One) (wait : Bool) (shown none' : store.Data) (c : k.K × fq.F × lam.Lam) (node : Prop)
    (After : ℕ → check.One → Prop) (ne : claims.val ≠ [])
    (one : ∀ n o, claims.val[n]? = some o → check.One.fold o P s wait (if n = 0 then shown else none') c ⦃ b o' =>
      if node then b = false ∧ o' = o else b = true ∧ After n o' ⦄) :
    check.fold_slots_loop ⟨0#usize, claims.len⟩ claims P s wait shown c.1 c.2.1 c.2.2 true none' ⦃ r b => if node then b = false ∧ r = claims else
      b = true ∧ r.val.length = claims.val.length ∧ ∀ n o, r.val[n]? = some o → After n o ⦄ := by
  unfold check.fold_slots_loop
  refine index_loop _ (fun j (r : Slice check.One × Bool) => r.1.val.length = claims.val.length ∧ (∀ n, j ≤ n → r.1.val[n]? = claims.val[n]?) ∧
    if node then r.2 = decide (j = 0) ∧ r.1.val = claims.val else r.2 = true ∧ ∀ n < j, ∀ o, r.1.val[n]? = some o → After n o) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by split <;> simp⟩ ?_ ?_
  · rintro j it it' ⟨r, b⟩ hj ej ⟨lr, same, h⟩
    have hj : j.val < claims.val.length := by simpa using hj
    dsimp only at lr same h
    simp only [check.fold_slots_loop.body, ej, bind_tc_ok]
    refine spec_bind (Pₘ := fun y : Slice check.One × Bool => ∃ o o', claims.val[j.val]? = some o ∧ y.1.val = r.val.set j.val o' ∧
      if node then y.2 = false ∧ o' = o else y.2 = true ∧ After j.val o') ?_ ?_
    · split <;> rename_i z <;> refine spec_bind (Polys.Ring.slice_lend r j (lr ▸ hj)) ?_ <;> rintro ⟨o, back⟩ ⟨ho, hb⟩ <;>
        have eo : claims.val[j.val]? = some o := (same _ le_rfl).symm.trans ho
      · have := one _ _ eo
        rw [if_pos (by rw [z]; rfl)] at this
        exact spec_bind this fun ⟨_, o'⟩ k => (spec_ok _).2 ⟨o, o', eo, hb o', k⟩
      · have := one _ _ eo
        rw [if_neg (show ¬ j.val = 0 from fun c => z (UScalar.eq_of_val_eq c))] at this
        exact spec_bind this fun ⟨_, o'⟩ k => (spec_ok _).2 ⟨o, o', eo, hb o', k⟩
    rintro ⟨r', b'⟩ ⟨o, o', eo, er, k⟩
    dsimp only at er k
    refine (spec_ok _).2 ⟨_, rfl, by simp [er, lr], fun n hn => by
      dsimp only; rw [er, List.getElem?_set_ne (by omega)]; exact same n (by omega), ?_⟩
    dsimp only
    by_cases m : node <;> simp only [m, if_true, if_false] at h k ⊢
    · refine ⟨by simp [k.1], ?_⟩
      rw [er, h.2, k.2]
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 eo
      exact List.set_getElem_self _
    · refine ⟨by simp [h.1, k.1], fun n hn y ey => ?_⟩
      rw [er] at ey
      by_cases c : n = j.val
      · subst c
        rw [List.getElem?_set_self (by omega)] at ey
        cases ey; exact k.2
      · rw [List.getElem?_set_ne (Ne.symm c)] at ey
        exact h.2 n (by omega) y ey
  · rintro it it' ⟨r, b⟩ ej ⟨lr, -, h⟩
    simp only [check.fold_slots_loop.body, ej, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := List.length_pos_iff.2 ne
    by_cases m : node <;> simp only [m, if_true, if_false] at h ⊢
    · exact ⟨by simpa [ne] using h.1, Slice.ext _ _ h.2⟩
    · exact ⟨h.1, lr, fun n o e => h.2 n (by have := (List.getElem?_eq_some_iff.1 e).1; dsimp only at lr this; simp; omega) o e⟩

/-- Claim number n after a map over all claims. -/
theorem each_at {g : ℕ → Alone → Claimed → Claimed} {all : List Claimed} {n : ℕ} {a σ'}
    (ea : f.by_slot.val[n]? = some a) (e : ((f.by_slot.val.zip all).mapIdx fun k c => g k c.1 c.2)[n]? = some σ') :
    ∃ σ, all[n]? = some σ ∧ σ' = g n a σ := by
  rw [List.getElem?_mapIdx] at e
  obtain ⟨⟨a', σ⟩, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e1, e2⟩ := List.getElem?_zip_eq_some.1 e0
  rw [ea] at e1; cases e1
  exact ⟨σ, e2, rfl⟩
theorem holds_after {l} {v : alloc.vec.Vec check.One} {all} (la : all.length = f.by_slot.val.length) (lv : v.val.length = f.by_slot.val.length)
    {g : ℕ → Alone → Claimed → Claimed} (h : ∀ (n : ℕ) o, v.val[n]? = some o → ∀ a σ, f.by_slot.val[n]? = some a → all[n]? = some σ →
      Claims P (held P f a) l (asClaim o) (g n a σ)) :
    Holds P f l (.BySlot v) ((f.by_slot.val.zip all).mapIdx fun k c => g k c.1 c.2) :=
  ⟨v, rfl, lv, by simp [la], fun n a o σ' ea eo es => by obtain ⟨σ, e, rfl⟩ := each_at ea es; exact h n o eo a σ ea e⟩
theorem parts_at {v : List check.One} {all : List Claimed} (lv : v.length = f.by_slot.val.length) (la : all.length = f.by_slot.val.length) {n : ℕ} {o}
    (e : v[n]? = some o) : ∃ a σ, f.by_slot.val[n]? = some a ∧ all[n]? = some σ :=
  have := (List.getElem?_eq_some_iff.1 e).1
  ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩
theorem kept_for {R : Type} [Zero R] (n : ℕ) (y : List R) : keptFor n y = if n = 0 then y else List.replicate y.length 0 := by
  unfold keptFor; split <;> simp

theorem fold_slots_spec (W : Words64) (ok : SpreadOk P f) (hs : Stands P s x) {l} (hl : l < f.blocks.val.length) {v : alloc.vec.Vec check.One} {all}
    (hc : Holds P f l (.BySlot v) all) (hg : ∀ a ∈ f.by_slot.val, GroupsThere P (held P f a) x l) {st t i r j} (hk : KeptThere P f x l)
    (g : Gives st t i) (e : fold P f x l t i all = some (r, j)) {d} (hd : IsVec (deg P) (deg P) f.ring (2 * blocks f l - 2) d (keptAt P x (nats f.levels.val)[l]!))
    (claims : Slice check.One) (ec : claims.val = v.val) :
    check.fold_slots claims P s (f.split && l == 0, f.ring) d st ⦃ b c' st' => Gives st' t j ∧ match (generalizing := false) r with
      | some all' => b = true ∧ ∀ v' : alloc.vec.Vec check.One, v'.val = c'.val → Holds P f (l + 1) (.BySlot v') all'
      | none => b = false ∧ c' = claims ⦄ := by
  obtain ⟨_, ⟨⟩, lv, la, hv⟩ := hc
  rw [← ec] at lv hv
  have ne : claims.val ≠ [] := fun z => ok.slots.1 (List.eq_nil_of_length_eq_zero (by rw [← lv, z]; rfl))
  obtain ⟨a0, m0⟩ := List.exists_mem_of_ne_nil _ ok.slots.1
  unfold check.fold_slots
  rcases ring_cases ok m0 with ⟨q, -⟩ | ⟨q, -⟩ | ⟨N, q, h1, h41, -⟩ <;> simp only [fold, q, uncurry_apply_pair, bind_assoc, bind_tc_ok] at e hd ⊢
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind (drawK_spec st g) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine spec_bind ((lawsK W).whole.of _ _ _ _ _ hd hk) fun u hu => spec_bind (fromElem_spec _ k.K.ZERO rfl _) fun zs ez => ?_
    refine spec_bind (fold_loop claims _ d (.K zs) (z, fq.F.ZERO, lam.Lam.ZERO) (Meets nodeK (elK z)) (fun n o => ∀ a σ, f.by_slot.val[n]? = some a →
      all[n]? = some σ → Claims P (held P f a) (l + 1) (asClaim o) (match σ with
        | .k σ => .k (after P f x checkK a l (keptFor n (keptAt P x (nats f.levels.val)[l]!).ks) (elK z) σ) | c => c)) ne fun n o eo => ?_) ?_
    · obtain ⟨a, σ, ea, es⟩ := parts_at lv la eo
      have m := List.mem_of_getElem? ea
      match o, σ, hv n a o σ ea eo es with
      | .K c, .k σ, ⟨_, hc⟩ =>
        unfold check.One.fold
        refine spec_bind (Pₘ := fun y : Slice k.K => Are (fun _ => True) elK y.val (keptFor n (keptAt P x (nats f.levels.val)[l]!).ks) ∧
          y.val.length = 2 * blocks f l - 2) ?_ fun y hy => spec_bind (after_spec W (lawsK W).toLevelLaws ok (blocksK ok (overK ok m q)) (fun _ => rfl) hs hc hl
            (hg a m) hy.1 hy.2 ⟨trivial, rfl⟩) ?_
        · rw [kept_for]
          split
          · exact (lawsK W).whole.of _ _ _ _ _ hd hk
          · refine spec_mono (dataK_spec _) fun y ey => ?_
            have := hu.1.length
            rw [ey, ksOf, ez]
            exact ⟨⟨fun _ _ => trivial, by simp [checkK] at this; simp [this]⟩, by simp [hu.2]⟩
        · rintro ⟨b, c'⟩ k
          refine (spec_ok _).2 ?_
          split <;> rename_i m' <;> simp only [checkK, m', if_true, if_false] at k
          · exact ⟨k.1, congrArg _ k.2⟩
          · refine ⟨k.1, fun a' σ' ea' es' => ?_⟩
            rw [ea] at ea'; rw [es] at es'; cases ea'; cases es'
            exact ⟨q, k.2⟩
      | .F c, .f σ, ⟨q', _⟩ => cases q.symm.trans q'
      | .Narrow c, .two σ, ⟨⟨_, q', _⟩, _⟩ => cases q.symm.trans q'
      | .Wide c, .two σ, ⟨⟨_, q', _⟩, _⟩ => cases q.symm.trans q'
    · rintro ⟨c', b⟩ k
      refine (spec_ok _).2 ⟨g', ?_⟩
      simp only [checkK, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, ← hz]
      split at k <;> rename_i m' <;> simp only [m', if_true, if_false]
      · exact k
      · exact ⟨k.1, fun v' ev => holds_after la (by rw [ev, k.2.1, lv]) fun n o eo => k.2.2 n o (ev ▸ eo)⟩
  · obtain ⟨⟨y, j'⟩, e0⟩ : ∃ a, manyBelowQ t 11 i = some a := by
      refine Option.ne_none_iff_exists'.1 fun n => ?_
      simp [checkF, n] at e
    simp only [checkF, Nat.mul_one, e0, Option.map_some, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, List.drop_zero] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind (drawF_spec st g e0) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    have facts := manyBelowQ_facts e0
    have hz' : Is (fun a : fq.F => Red a.val) elF z (fOf (y.take 11)) :=
      ⟨fun u hu => facts.2.1 _ (hz ▸ List.mem_map_of_mem hu), by rw [elF, hz, List.take_of_length_le facts.1.le]⟩
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine spec_bind ((lawsF W).whole.of _ _ _ _ _ hd hk) fun u hu => spec_bind (fromElem_spec _ fq.F.ZERO rfl _) fun zs ez => ?_
    refine spec_bind (fold_loop claims _ d (.F zs) (k.K.ZERO, z, lam.Lam.ZERO) (Meets nodeF (fOf (y.take 11))) (fun n o => ∀ a σ,
      f.by_slot.val[n]? = some a → all[n]? = some σ → Claims P (held P f a) (l + 1) (asClaim o) (match σ with
        | .f σ => .f (after P f x checkF a l (keptFor n (keptAt P x (nats f.levels.val)[l]!).fs) (fOf (y.take 11)) σ) | c => c)) ne fun n o eo => ?_) ?_
    · obtain ⟨a, σ, ea, es⟩ := parts_at lv la eo
      have m := List.mem_of_getElem? ea
      match o, σ, hv n a o σ ea eo es with
      | .F c, .f σ, ⟨_, hc⟩ =>
        unfold check.One.fold
        refine spec_bind (Pₘ := fun y : Slice fq.F => Are (fun a : fq.F => Red a.val) elF y.val (keptFor n (keptAt P x (nats f.levels.val)[l]!).fs) ∧
          y.val.length = 2 * blocks f l - 2) ?_ fun y hy => spec_bind (after_spec W (lawsF W).toLevelLaws ok (blocksF ok q (overF ok m q))
            (fun sp => by rw [no_split ok (by simp [q])] at sp; cases sp) hs hc hl (hg a m) hy.1 hy.2 hz') ?_
        · rw [kept_for]
          split
          · exact (lawsF W).whole.of _ _ _ _ _ hd hk
          · refine spec_mono (dataF_spec _) fun y ey => ?_
            have := hu.1.length
            rw [ey, fsOf, ez]
            exact ⟨⟨fun a ha => List.eq_of_mem_replicate ha ▸ isF_zero.1, by simp [checkF] at this; simp [this, isF_zero.2]⟩, by simp [hu.2]⟩
        · rintro ⟨b, c'⟩ k
          refine (spec_ok _).2 ?_
          split <;> rename_i m' <;> simp only [show checkF.nodes = nodeF from rfl, m', if_true, if_false] at k
          · exact ⟨k.1, congrArg _ k.2⟩
          · refine ⟨k.1, fun a' σ' ea' es' => ?_⟩
            rw [ea] at ea'; rw [es] at es'; cases ea'; cases es'
            exact ⟨q, k.2⟩
      | .K c, .k σ, ⟨q', _⟩ => cases q.symm.trans q'
      | .Narrow c, .two σ, ⟨⟨_, q', _⟩, _⟩ => cases q.symm.trans q'
      | .Wide c, .two σ, ⟨⟨_, q', _⟩, _⟩ => cases q.symm.trans q'
    · rintro ⟨c', b⟩ k
      refine (spec_ok _).2 ⟨g', ?_⟩
      split at k <;> rename_i m' <;> simp only [m', if_true, if_false]
      · exact k
      · exact ⟨k.1, fun v' ev => holds_after la (by rw [ev, k.2.1, lv]) fun n o eo => k.2.2 n o (ev ▸ eo)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind (Polys.lam_draw W N (by omega) g) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    have ez' : (Wide.drawL N.val t 1 i).getD 0 0 = elL N.val z := by simp [Wide.drawL, hz.2]
    obtain ⟨u, rfl, lu, eu⟩ := vec_L (n := N.val) hd hk
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine spec_bind (dataL_spec _) fun u' eu' => spec_bind (fromElem_spec _ lam.Lam.ZERO rfl _) fun zs ez => ?_
    have z0 : elL N.val lam.Lam.ZERO = 0 := by
      simp only [elL, along, lam.Lam.ZERO]
      refine Finset.sum_eq_zero fun c hc => ?_
      have e : (nats (Array.repeat 256#usize 0#u64).val)[c]! = 0 := by
        rw [show (Array.repeat 256#usize 0#u64).val = List.replicate 256 0#u64 from Array.repeat_val .., nats, List.map_replicate,
          getElem!_pos _ _ (by rw [List.length_replicate]; exact Finset.mem_range.1 hc), List.getElem_replicate]; rfl
      rw [e]; simp
    have kept : ∀ n, (if n = 0 then store.Data.L u else .L zs).l ⦃ y => y.val.length = 2 * blocks f l - 2 ∧
        y.val.map (elL N.val) = keptFor n ((keptAt P x (nats f.levels.val)[l]!).ls N.val) ⦄ := fun n => spec_mono (dataL_spec _) fun y ey => by
      rw [ey, kept_for, eu]
      split
      · exact ⟨lu, rfl⟩
      · simp [lsOf, ez, eu', lu, z0]
    refine spec_bind (fold_loop claims _ (.L u) (.L zs) (k.K.ZERO, fq.F.ZERO, z) (Meets (nodeL N.val) (elL N.val z)) (fun n o => ∀ a σ,
      f.by_slot.val[n]? = some a → all[n]? = some σ → Claims P (held P f a) (l + 1) (asClaim o) (match σ with
        | .two ⟨m, σ⟩ => .two ⟨m, σ.fold (seenOf P x m) (blocks f l) (keptFor n ((keptAt P x (nats f.levels.val)[l]!).ls m)) ((Wide.drawL m t 1 i).getD 0 0)⟩
        | c => c)) ne fun n o eo => ?_) ?_
    · obtain ⟨a, σ, ea, es⟩ := parts_at lv la eo
      have m := List.mem_of_getElem? ea
      obtain ⟨-, -, fit⟩ := overL ok m q
      match o, σ, hv n a o σ ea eo es with
      | .Narrow c, .two ⟨n', σ⟩, ⟨⟨N', q', en, k⟩, hc⟩ =>
        obtain rfl : N = N' := by cases q.symm.trans q'; rfl
        obtain rfl : N.val = n' := en
        unfold check.One.fold
        refine spec_bind (kept n) fun y hy => spec_bind (Polys.Ring.fold_spec W Polys.plain32 (by norm_num) h1 k (by omega) fit hc hl
          (groups_there fit hs hl (hg a m)) y z hy.1) ?_
        rintro ⟨b, c'⟩ r
        refine (spec_ok _).2 ?_
        split <;> rename_i m' <;> simp only [m', if_true, if_false] at r
        · exact ⟨r.1, congrArg _ r.2⟩
        · refine ⟨r.1, fun a' σ' ea' es' => ?_⟩
          rw [ea] at ea'; rw [es] at es'; cases ea'; cases es'
          rw [hy.2, seen_eq h1 hs, ← ez'] at r
          exact ⟨⟨N, q, rfl, k⟩, r.2⟩
      | .Wide c, .two ⟨n', σ⟩, ⟨⟨N', q', en, k⟩, hc⟩ =>
        obtain rfl : N = N' := by cases q.symm.trans q'; rfl
        obtain rfl : N.val = n' := en
        unfold check.One.fold
        refine spec_bind (kept n) fun y hy => spec_bind (Polys.Ring.fold_spec W Polys.plain64 le_rfl h1 (by omega) (by omega) fit hc hl
          (groups_there fit hs hl (hg a m)) y z hy.1) ?_
        rintro ⟨b, c'⟩ r
        refine (spec_ok _).2 ?_
        split <;> rename_i m' <;> simp only [m', if_true, if_false] at r
        · exact ⟨r.1, congrArg _ r.2⟩
        · refine ⟨r.1, fun a' σ' ea' es' => ?_⟩
          rw [ea] at ea'; rw [es] at es'; cases ea'; cases es'
          rw [hy.2, seen_eq h1 hs, ← ez'] at r
          exact ⟨⟨N, q, rfl, k⟩, r.2⟩
      | .K c, .k σ, ⟨q', _⟩ => cases q.symm.trans q'
      | .F c, .f σ, ⟨q', _⟩ => cases q.symm.trans q'
    · rintro ⟨c', b⟩ k
      refine (spec_ok _).2 ⟨g', ?_⟩
      rw [ez']
      split at k <;> rename_i m' <;> simp only [m', if_true, if_false]
      · exact k
      · exact ⟨k.1, fun v' ev => holds_after la (by rw [ev, k.2.1, lv]) fun n o eo => k.2.2 n o (ev ▸ eo)⟩

/-- What the three lists hold after j parts of two values. -/
def Gathered (ring : Ring) (j : ℕ) (ys : List Vec) (a : List k.K) (b : List fq.F) (c : List lam.Lam) : Prop :=
  a.length ≤ 2 * j ∧ b.length ≤ 2 * j ∧ c.length ≤ 2 * j ∧ (ring = .K → a.length = 2 * j ∧ elsK a = ys.flatMap (·.ks)) ∧
  (ring = .F → b.length = 2 * j ∧ RedF b ∧ elsF b = ys.flatMap (·.fs)) ∧
  ∀ n, ring = .L n → c.length = 2 * j ∧ (∀ y ∈ c, Under n.val y.val) ∧ c.map (elL n.val) = ys.flatMap (·.ls n.val)
theorem gathered_one {m ring d y} (h : IsVec m 1 ring 2 d y) (t : y.There) : Gathered ring 1 [y] (ksOf d) (fsOf d) (lsOf d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun n r => ?_⟩
  iterate 3 cases d <;> cases y <;> simp_all [IsVec, ksOf, fsOf, lsOf]
  iterate 2 rintro rfl; cases d <;> cases y <;> simp_all [IsVec, ksOf, fsOf, Vec.ks, Vec.fs, Vec.There]
  subst r
  obtain ⟨l, rfl, ll, e⟩ := vec_L (n := n.val) h t
  refine ⟨ll, ?_, by simp [lsOf, e]⟩
  cases y <;> simp only [IsVec] at h
  obtain ⟨⟨_, ⟨⟩, e', -⟩, -, u, -⟩ := h
  rw [← e'] at u
  exact u
theorem Gathered.append {ring j ys a b c y a' b' c'} (h : Gathered ring j ys a b c) (k : Gathered ring 1 [y] a' b' c') :
    Gathered ring (j + 1) (ys ++ [y]) (a ++ a') (b ++ b') (c ++ c') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  simp only [Gathered, List.length_append, List.flatMap_append, elsK, elsF, RedF, List.map_append, List.mem_append] at *
  refine ⟨by omega, by omega, by omega, fun r => ⟨by have := h4 r; have := k4 r; omega, by rw [(h4 r).2, (k4 r).2]⟩,
    fun r => ⟨by have := h5 r; have := k5 r; omega, fun a m => m.elim ((h5 r).2.1 a) ((k5 r).2.1 a), by rw [(h5 r).2.2, (k5 r).2.2]⟩,
    fun n r => ⟨by have := h6 n r; have := k6 n r; omega, fun a m => m.elim ((h6 n r).2.1 a) ((k6 n r).2.1 a), by rw [(h6 n r).2.2, (k6 n r).2.2]⟩⟩
theorem tested_slots_spec (W : Words64) (ok : SpreadOk P f) (hs : Stands P s x) {v : alloc.vec.Vec check.One} {all}
    (hc : Holds P f f.blocks.val.length (.BySlot v) all) (ho : ∀ a ∈ f.by_slot.val, OpenThere P (ofSlot f a) x) :
    check.tested_slots v.deref P f s ⦃ d => IsVec (deg P) 1 f.ring (2 * f.by_slot.val.length) d (tested P f x all) ⦄ := by
  obtain ⟨_, ⟨⟩, lv, la, hv⟩ := hc
  have few := ok.slots.2
  have big := umax W
  let each := (f.by_slot.val.zip all).map fun c => Check.tested P (ofSlot f c.1) x c.2
  unfold check.tested_slots check.tested_slots_loop
  refine spec_bind (mul_ok W _ _ (by simp; omega)) fun _ _ => ?_
  refine spec_bind (index_loop _ (fun j (r : alloc.vec.Vec k.K × alloc.vec.Vec fq.F × alloc.vec.Vec lam.Lam) =>
    Gathered f.ring j (each.take j) r.1.val r.2.1.val r.2.2.val) (fun r => Gathered f.ring f.by_slot.val.length each r.1.val r.2.1.val r.2.2.val)
    _ _ _ (by simp) (by simp [Gathered, elsK, elsF, RedF]) ?_ ?_) ?_
  · rintro j it it' ⟨a, b, c⟩ hj ej h
    have hj : j.val < f.by_slot.val.length := by simpa [lv] using hj
    have m := List.getElem_mem hj
    simp only [check.tested_slots_loop.body, ej, bind_tc_ok]
    refine spec_bind (Polys.Ring.slice_at v.deref j (by simpa [lv] using hj)) fun o eo => ?_
    rw [of_slot_eq j (List.getElem?_eq_getElem hj), bind_tc_ok]
    refine spec_bind (one_tested W ok m hs (hv _ _ o _ (List.getElem?_eq_getElem hj) (by simpa [Polys.Ring.At] using eo) (List.getElem?_eq_getElem (la ▸ hj))) (ho _ m)) fun d hd => ?_
    have k := gathered_one hd.1 hd.2
    have h' := h
    obtain ⟨h1, h2, h3, -⟩ := h'
    have ⟨k1, k2, k3, _⟩ := k
    dsimp only at h h1 h2 h3
    refine spec_bind (dataK_spec d) fun a' ea => spec_bind (extend_spec' _ (fun _ => rfl) a a' (by rw [ea]; omega)) fun a2 e1 => ?_
    refine spec_bind (dataF_spec d) fun b' eb => spec_bind (extend_spec' _ (fun _ => rfl) b b' (by rw [eb]; omega)) fun b2 e2 => ?_
    refine spec_bind (dataL_spec d) fun c' ec => spec_bind (extend_spec' _ (fun _ => rfl) c c' (by rw [ec]; omega)) fun c2 e3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only
    rw [e1, e2, e3, ea, eb, ec, List.take_succ_eq_append_getElem (by simp [each, la, hj])]
    simpa [each] using h.append k
  · rintro it it' ⟨a, b, c⟩ ej h
    simp only [check.tested_slots_loop.body, ej, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show (Slice.len v.deref).val = f.by_slot.val.length by simp [lv], List.take_of_length_le (by simp [each, la])] at h
  rintro ⟨a, b, c⟩ ⟨-, -, -, h4, h5, h6⟩
  obtain ⟨a0, m0⟩ := List.exists_mem_of_ne_nil _ ok.slots.1
  rcases ring_cases ok m0 with ⟨q, -⟩ | ⟨q, -⟩ | ⟨N, q, h1, h41, -⟩ <;> simp only [tested, q, uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨rfl, h4 q⟩
  · exact (spec_ok _).2 ⟨rfl, h5 q⟩
  · exact (spec_ok _).2 ⟨⟨N, rfl, rfl, h1, h41⟩, h6 N q⟩

theorem spread_holds : Spread := fun W => by
  refine ⟨fun f k a h => of_slot_eq k h, fun c k P f s l h => ?_, fun P f ok s x hs => ⟨fun st t i without all j ht g e => ?_,
    fun l c all hl hc hg => ?_, fun c all hc => ?_⟩⟩
  · cases c <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (h _)
  · unfold check.Claim.batch
    have : ¬ f.by_slot.val.isEmpty = true := by simpa using ok.slots.1
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, if_neg this]
    exact spec_bind (slots_spec W ok hs ht g e without) fun ⟨_, _⟩ h => (spec_ok _).2 h
  · have ⟨v, ev, lv, la, hv⟩ := hc
    subst ev
    refine ⟨rfl, fun k σ es => ?_, fun st t i r j hk g e => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.1 es).1
      unfold check.Claim.values_in
      refine spec_bind (Polys.Ring.vec_at v k (by omega)) fun o eo => spec_bind (blocks_at l hl) fun b eb => ?_
      have m := List.getElem_mem (show k.val < f.by_slot.val.length by omega)
      exact one_values W ok m hs hl (hv _ _ o σ (List.getElem?_eq_getElem _) eo es) (hg _ m) b eb
    · obtain ⟨hp, o, eo, ho, ro, co⟩ := ok.levels.2 l.val hl
      unfold check.Claim.fold
      simp only [alloc.vec.Vec.index_slice_index]
      refine spec_bind (cell_spec _ l (ok.levels.1 ▸ hl)) fun p ep => ?_
      have ep : (nats f.levels.val)[l.val]! = p.val := by rw [ep, Residue.nats_get]
      rw [ep] at hp eo
      refine spec_bind (step_at p hp) fun y ey => ?_
      subst ey
      simp only [show (step P p.val).out = some o from eo]
      refine spec_bind (Pₘ := fun w => w = (f.split && l.val == 0)) ?_ fun w ew => spec_bind (point_is hs o ho) fun d hd => ?_
      · cases f.split
        · simp
        · simp only [if_true, spec_ok, Bool.true_and]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv]; simp
      subst ew
      rw [ro, co, show x.points o.val = keptAt P x (nats f.levels.val)[l.val]! by rw [keptAt, ep, show (step P p.val).out = some o from eo]; rfl] at hd
      refine spec_bind (Pₘ := fun y : Ring × Usize => y.1 = f.ring) (by cases f.ring <;> exact (spec_ok _).2 rfl) ?_
      rintro ⟨_, n⟩ rfl
      refine spec_bind (Polys.lend_vec v) ?_
      rintro ⟨u, back⟩ ⟨eu, hb⟩
      refine spec_bind (fold_slots_spec W ok hs hl hc hg hk g e hd u eu) ?_
      rintro ⟨b, c', st'⟩ ⟨g', k⟩
      refine (spec_ok _).2 ⟨g', ?_⟩
      cases r with
      | none => exact ⟨k.1, congrArg _ (alloc.vec.Vec.ext _ _ (by rw [hb, k.2, eu]))⟩
      | some all' => exact ⟨k.1, k.2 _ (hb c')⟩
  · have ⟨v, ev, lv, la, hv⟩ := hc
    subst ev
    refine ⟨rfl, fun k σ es => ?_, fun ho => tested_slots_spec W ok hs hc ho⟩
    have lt := (List.getElem?_eq_some_iff.1 es).1
    unfold check.Claim.left_in
    refine spec_bind (Polys.Ring.vec_at v k (by omega)) fun o eo => ?_
    exact one_left W ok (List.getElem_mem (show k.val < f.by_slot.val.length by omega)) hs (hv _ _ o σ (List.getElem?_eq_getElem _) eo es)

theorem weighs_holds : Weighs := fun P f ok a m s x hs ht => by
  have p := (ok.each a m).1
  rcases ring_cases ok m with ⟨q, o⟩ | ⟨q, o⟩ | ⟨N, q, h1, -, o⟩ <;> simp only [q]
  · exact weighs_of (by decide) ringsK lanesK (fits ringsK ok q p o) hs ht
  · exact weighs_of (by decide) ringsF lanesF (fits ringsF ok q p o) hs ht
  · have fit : RingFit N.val P (ofSlot f a) := ringFit ok q h1 p o f.split
    have t := rows_there fit hs (by rintro _ ⟨⟩; exact p.last.1) ht
    rw [← seen_eq h1 hs]
    exact Polys.Ring.weighs_fit fit fun i hi => ⟨fun p hp => Polys.Ring.HasPoints.length ((t.1 i hi).1 _ (Polys.Ring.mem_wires hp).1),
      fun a ha => Polys.Ring.HasPoints.length ((t.1 i hi).2.2.2.1 a ha).2⟩

end Refine.SeedEngine.Batch.Check.Slots.Proof
