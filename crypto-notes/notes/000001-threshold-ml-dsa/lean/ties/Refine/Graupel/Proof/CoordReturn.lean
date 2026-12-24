import Refine.Graupel.Proof.CoordRequest
/-! # The coordinator returns v -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
set_option maxRecDepth 20000
variable (C : Setting) {β : Type}
/-- A list by attempt, with c bytes for each entry, holds each entry at its place. -/
theorem parts_of_fits {A : Finset Attempt} {u : ByAttempt β} (hu : On (· ∈ A) u) (enc : β → Bytes) (c : ℕ)
    (hc : ∀ v, (enc v).length = c) (d : β) : ((entries u).flatMap enc).length = c * #A ∧
    ∀ a ∈ A, enc ((u a).getD d) = part ((entries u).flatMap enc) (c * place A a) c := by
  refine ⟨by rw [flatMap_length_const _ _ c fun v _ => hc v, entries_length hu], fun a ha => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hu a).2 ha)
  rw [hv]
  exact (flatMap_piece _ _ c (fun v _ => hc v) _ v ((entries_place hu ha).trans hv)).symm
theorem exists_fits {x : Replies} {S : Finset Party} {A : Finset Attempt} (enc : β → Bytes) (c : ℕ) (d : β)
    (hs : Sized x S (c * #A)) (h : ∀ a ∈ A, ∀ j ∈ S, ∃ v, enc v = part (msg x S j) (c * place A a) c) :
    ∃ y : Party → ByAttempt β, (∀ j, On (· ∈ A) (y j)) ∧ ∀ j ∈ S, (entries (y j)).flatMap enc = msg x S j := by
  haveI : Nonempty β := ⟨d⟩
  choose! v hv using h
  have on (j : Party) : On (· ∈ A) fun a => if a ∈ A then some (v a j) else none := fun a => by
    dsimp only; split <;> simp [*]
  refine ⟨_, on, fun j hj => ?_⟩
  rw [entries_flatMap (on j)]
  conv_rhs => rw [← flatMap_pieces A.sort (msg x S j) c (place A) (by simpa using (sized_iff.1 hs).2 j hj)
    fun _ _ => place_of_sort]
  refine List.flatMap_congr fun a ha => ?_
  have ha := (Finset.mem_sort _).1 ha
  rw [if_pos ha]; exact hv a ha j hj
theorem on_live {γ : Type} {live : ByAttempt γ} {u : ByAttempt β} :
    On (fun a => (live a).isSome) u ↔ On (· ∈ support live) u := by simp [On, support]
theorem step_all {n : ℕ} {S : Finset (Fin n)} {p : Fin n → Prop} {j : Fin n} {k : ℕ} {b c : Bool} (hj : j ∈ S)
    (hk : place S j = k) (hb : b ↔ ∀ i ∈ S, place S i < k → p i) (hc : c ↔ p j) :
    (b && c) ↔ ∀ i ∈ S, place S i < k + 1 → p i := by
  rw [Bool.and_eq_true, hb, hc]
  refine ⟨fun ⟨p, q⟩ i hi h => ?_, fun h => ⟨fun i hi h' => h i hi (by omega), h j hj (by omega)⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  exacts [p i hi h, place_inj hi hj (h.trans hk.symm) ▸ q]
theorem on_pairs (live : ByAttempt β) : On (· ∈ support live) fun a => (live a).map (a, ·) := fun a => by simp [support]
theorem live_length {st : coordinator.Picked} {t : Task} {bodies : Bodies} {U : Finset Attempt} {live : Setting.Picks}
    (h : C.Picked st t bodies U live) : st.live.val.length = #(support live) := by
  rw [h.2.2.length_eq, entries_length (on_pairs live)]
theorem live_at {st : coordinator.Picked} {t : Task} {bodies : Bodies} {U : Finset Attempt} {live : Setting.Picks}
    (h : C.Picked st t bodies U live) {k : ℕ} (hk : k < st.live.val.length) : ∃ a ∈ support live, place (support live) a = k ∧
    ∃ w j, live a = some (w, j) ∧ st.live.val[k].number.val = a.val ∧ C.HoldsPick st.live.val[k].pick (bytes st.mu.val) w j := by
  obtain ⟨a, ha, rfl⟩ := exists_place (live_length C h ▸ hk)
  obtain ⟨⟨w, j⟩, hv⟩ := Option.isSome_iff_exists.1 ((on_support live a).2 ha)
  have e := entries_place (on_pairs live) ha
  rw [hv, Option.map_some, List.getElem?_eq_some_iff] at e
  obtain ⟨h2, e⟩ := e
  have := h.2.2.get hk h2
  simp only [List.get_eq_getElem, e] at this
  exact ⟨a, ha, rfl, w, j, hv, this⟩

/-- The bytes of a share of v. -/
abbrev encV (v : ValueShare) : Bytes := pack (2 ^ 8 * P4) [v.val]
theorem sizeV : (2 ^ 8 * P4 - 1).size = 47 := by decide +kernel
theorem encV_length (v : ValueShare) : (encV v).length = 6 := by rw [pack_length, sizeV, List.length_singleton]
instance : NeZero (2 ^ 8 * P4) := ⟨by decide⟩
theorem vals_one {m : ℕ} (v : Fin 1 → ZMod m) : (vals v).take 1 = [(v 0).val] := by simp [vals]

theorem return_loop0_spec (x : Replies) (n : Usize) (base : alloc.vec.Vec U64) (t : Task) (A : Finset Attempt)
    (hb : base.val = []) (hn : n.val = #A) (hs : Sized x t.signers (6 * #A)) :
    coordinator.Picked.return_v_loop0 ⟨0#usize, n⟩ x base true ⦃ r => r.1.val.length ≤ 56 ∧ (∀ v ∈ r.1.val, v.val < P4) ∧
      (r.2 ↔ ∀ a ∈ A, ∀ j ∈ t.signers, ∃ v, encV v = part (msg x t.signers j) (6 * place A a) 6) ∧
      ∀ y : Party → ByAttempt ValueShare, (∀ a ∈ A, ∀ j ∈ t.signers,
        encV ((y j a).getD 0) = part (msg x t.signers j) (6 * place A a) 6) →
        nats r.1.val = A.sort.map fun a => (returned t y a).val ⦄ := by
  have := usize_big; have := card_attempts A
  have e8 : session.GUARD.val = 8 := by simp [session.GUARD]
  unfold coordinator.Picked.return_v_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × Bool) => r.1.val.length ≤ k ∧ (∀ v ∈ r.1.val, v.val < P4) ∧
      (r.2 ↔ ∀ a ∈ A, place A a < k → ∀ j ∈ t.signers, ∃ v, encV v = part (msg x t.signers j) (6 * place A a) 6) ∧
      ∀ y : Party → ByAttempt ValueShare, (∀ a ∈ A, ∀ j ∈ t.signers,
        encV ((y j a).getD 0) = part (msg x t.signers j) (6 * place A a) 6) →
        nats r.1.val = (A.sort.take k).map fun a => (returned t y a).val) _ _ _ _ (by simp) (by simp [hb, nats]) ?_ ?_
  · rintro k it it' ⟨vs, read⟩ hi hn' ⟨el, e0, e1, e2⟩
    dsimp only at el e0 e1 e2
    obtain ⟨a, ha, hk⟩ := exists_place (S := A) (k := k.val) (by omega)
    simp only [coordinator.Picked.return_v_loop0.body, hn', bind_tc_ok]
    step with v_share_bytes_spec as ⟨i, hi'⟩
    step as ⟨i1, hi1⟩
    step with v_share_spec as ⟨i2, hi2⟩
    refine spec_bind (sum_spec x i1 1#usize i2 t.signers 1 (2 ^ 8 * P4) _ hi2 (by unfold Fit; decide) (by decide) (by simp) (by simp)
      hs (by rw [sizeV]; scalar_tac)) fun total ht => ?_
    simp only [show (1#usize).val = 1 from rfl, sizeV, show (1 * 47 + 7) / 8 = 6 by norm_num,
      show i1.val = 6 * place A a by scalar_tac] at ht
    simp only [show ∀ v : Fin 1 → ZMod (2 ^ 8 * P4), (vals v).take 1 = [(v 0).val] from vals_one] at ht
    by_cases hg : ∀ j ∈ t.signers, ∃ v, encV v = part (msg x t.signers j) (6 * place A a) 6
    · have en := step_all ha hk e1 (iff_of_true rfl hg)
      choose! u hu using hg
      obtain ⟨s, rfl, es⟩ := ht.1 (fun j _ => u j) hu
      refine spec_bind (Pₘ := fun b => b = (read && true)) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      have l1 : s.val.length = 1 := by rw [← Rust.nats_length, es]; rfl
      step as ⟨i3, hi3⟩
      have b3 : nats s.val = [i3.val] := by
        rw [hi3, nats]; exact List.ext_getElem (by simp [l1]) fun n _ h => by simp at h; subst h; simp
      have : i3.val < 2 ^ 8 * P4 := by rw [List.cons.inj (b3.symm.trans es) |>.1]; exact ZMod.val_lt _
      have : P4 = 349707832321 := by decide
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, _⟩
      have e5 : i5.val = 128 := by rw [hi5, hi4, e8]; simp [U64.size, U64.numBits]
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7, _⟩
      step with p4_spec as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by dsimp only; rw [ho]; simp; omega, fun v hv => ?_, en, fun y hy => ?_⟩
      · dsimp only at hv; rw [ho] at hv
        rcases List.mem_append.1 hv with hv | hv
        exacts [e0 v hv, by rw [List.mem_singleton.1 hv, hi9, hi8]; exact Nat.mod_lt _ (by omega)]
      · obtain ⟨s', e3, es'⟩ := ht.1 (fun j _ => (y j a).getD 0) (hy a ha)
        cases e3
        dsimp only
        rw [ho, nats_append, e2 y hy, ← hk, take_succ ha, List.map_append]
        congr 1
        have e4 := (List.cons.inj (b3.symm.trans es')).1
        rw [Finset.sum_apply] at e4
        simp only [nats, List.map_cons, List.map_nil, returned, Fin.val_ofNat, ← e4]
        rw [hi9, hi8, hi7, hi6, e5, e8, Nat.shiftRight_eq_div_pow]
    · have en := step_all (c := false) ha hk e1 (iff_of_false (by simp) hg)
      obtain rfl := ht.2 fun h => hg fun j hj => (h j hj).elim fun v hv => ⟨v 0, hv⟩
      refine spec_bind (Pₘ := fun b => b = (read && false)) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, e0, en, fun y hy => absurd (fun j hj => ⟨_, hy a ha j hj⟩) hg⟩
  · rintro it it' ⟨vs, read⟩ hn' ⟨el, e0, e1, e2⟩
    simp only [coordinator.Picked.return_v_loop0.body, hn', bind_tc_ok]
    rw [hn] at el e1 e2
    exact ⟨_, rfl, el.trans (by omega), e0, e1.trans ⟨fun h a ha => h a ha (place_lt ha), fun h a ha _ => h a ha⟩,
      fun y hy => by rw [e2 y hy, take_all]⟩

theorem return_loop1_spec (vs : alloc.vec.Vec U64) (base : alloc.vec.Vec U8) (hb : base.val = []) (hl : vs.val.length ≤ 56)
    (hv : ∀ v ∈ vs.val, v.val < P4) : coordinator.Picked.return_v_loop1 ⟨0#usize, vs.len⟩ vs base ⦃ r =>
      bytes r.val = (nats vs.val).flatMap fun v => pack P4 [v] ⦄ := by
  have := usize_big
  unfold coordinator.Picked.return_v_loop1
  refine index_loop _ (fun k r => r.val.length ≤ 5 * k ∧ bytes r.val = (nats (vs.val.take k)).flatMap fun v => pack P4 [v])
    _ _ _ _ (by simp) (by simp [hb, nats]) ?_ ?_
  · rintro k it it' out hi hn ⟨el, e⟩
    have h1 : k.val < vs.val.length := by scalar_tac
    simp only [coordinator.Picked.return_v_loop1.body, hn, bind_tc_ok]
    step as ⟨i, hi'⟩
    step as ⟨s, hs, _⟩
    have es : s.val = [vs.val[k.val]] := by
      rw [hs, List.slice, hi', Nat.add_sub_cancel_left, List.take_one, List.head?_drop, List.getElem?_eq_getElem h1]; rfl
    step with p4_spec as ⟨i1, hi1⟩
    refine spec_bind (write_spec _ _ _ (by rw [hi1]; decide) (fun y hy => ?_) (by scalar_tac))
      fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [es, List.mem_singleton] at hy; rw [hy, hi1]; exact hv _ (List.getElem_mem _)
    · rw [← bytes_length, ho, List.length_append, bytes_length, pack_length, es, hi1,
        show (P4 - 1).size = 39 by decide +kernel]; simp; omega
    · rw [ho, e, es, hi1, List.take_add_one, List.getElem?_eq_getElem h1, nats_append, List.flatMap_append]; simp [nats]
  · rintro it it' out hn ⟨-, e⟩
    simp only [coordinator.Picked.return_v_loop1.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by rw [e, List.take_of_length_le (by scalar_tac)]⟩

theorem return_v_spec (st : coordinator.Picked) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (live : Setting.Picks)
    (x : Replies) (h : C.Picked st t bodies unused live) : coordinator.Picked.return_v st x ⦃ out =>
    let Fits (y : Party → ByAttempt ValueShare) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply 0 (.valueShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y →
      ∃ m, out = .Ok (⟨st⟩, m) ∧ bytes m.val = valuesBytes fun a => (live a).map fun _ => returned t y a ⦄ := by
  have ll := live_length C h
  have := usize_big; have := card_attempts (support live)
  have fits (y : Party → ByAttempt ValueShare) (hy : ∀ j, On (fun a => (live a).isSome) (y j))
      (hx : Sent x t.signers fun j => reply 0 (.valueShares (y j))) : Sized x t.signers (6 * #(support live)) ∧
      ∀ a ∈ support live, ∀ j ∈ t.signers,
        encV ((y j a).getD 0) = part (msg x t.signers j) (6 * place (support live) a) 6 := by
    have p j hj := Option.some.inj ((sent_iff.1 hx).2 j hj) ▸ parts_of_fits (on_live.1 (hy j)) encV 6 encV_length 0
    exact ⟨sized_iff.2 ⟨(sent_iff.1 hx).1, fun j hj => (p j hj).1⟩, fun a ha j hj => (p j hj).2 a ha⟩
  unfold coordinator.Picked.return_v
  step with v_share_bytes_spec as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using h.1.1.length)) ?_
  rintro _ rfl
  rw [show i3.val = 6 * #(support live) by scalar_tac]
  by_cases hs : Sized x t.signers (6 * #(support live))
  swap
  · simp only [hs, if_false, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun y hy hx => absurd (fits y hy hx).1 hs⟩
  simp only [hs, if_true, branch_ok, bind_tc_ok]
  refine spec_bind (return_loop0_spec x _ _ t (support live) rfl (by simpa using ll) hs) ?_
  rintro ⟨vs, read⟩ ⟨e0, e1, e2, e3⟩
  cases read
  · exact (spec_ok _).2 ⟨fun _ => rfl, fun y hy hx => absurd (e2.2 fun a ha j hj => ⟨_, (fits y hy hx).2 a ha j hj⟩) (by simp)⟩
  simp only [Std.uncurry, if_true]
  step with v_bytes_spec as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  refine spec_bind (return_loop1_spec vs _ rfl e0 e1) fun m hm => (spec_ok _).2 ⟨fun hn => ?_, fun y hy hx => ⟨_, rfl, ?_⟩⟩
  · obtain ⟨y, hy, ey⟩ := exists_fits encV 6 0 hs (e2.1 rfl)
    exact absurd ⟨fun j => on_live.2 (hy j), sent_iff.2 ⟨hs.1, fun j hj => congrArg some (ey j hj)⟩⟩ (hn y)
  · rw [hm, show nats vs.val = _ from e3 y (fits y hy hx).2, valuesBytes,
      entries_flatMap (S := support live) fun a => by simp [support], List.flatMap_map]
    refine List.flatMap_congr fun a ha => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((on_support live a).2 ((Finset.mem_sort _).1 ha))
    rw [hv]; rfl
end Refine.Graupel.Coord
