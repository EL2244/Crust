import Refine.Graupel.Proof.CoordRequest
/-! # The coordinator unmasks the openers -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
set_option maxRecDepth 20000
variable (C : Setting) {m : ℕ}
theorem byte_xor {a b c : U8} (h : c.bv = a.bv ^^^ b.bv) : byte c = byte a ^^^ byte b := by
  refine Fin.ext ?_
  have : c.val = a.val ^^^ b.val := by show c.bv.toNat = _; rw [h, BitVec.toNat_xor]; rfl
  show c.val = (a.val ^^^ b.val) % 256
  rw [← this, Nat.mod_eq_of_lt (by scalar_tac)]
/-- A byte within a part of a string. -/
theorem part_get {l : List U8} {a : ℕ} {g : Fin m → Fin 256} (h : part (bytes l) a m = List.ofFn g) (b : Fin m) :
    ∃ hb : a + b.val < l.length, byte l[a + b.val] = g b := by
  have e := congrArg (·[b.val]?) h
  simp only [List.getElem?_take, b.2, if_true, List.getElem?_drop, List.getElem?_ofFn, dif_pos, bytes, List.getElem?_map] at e
  cases hl : l[a + b.val]? with
  | none => rw [hl] at e; exact absurd e (by simp)
  | some v =>
    rw [hl] at e
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hl
    exact ⟨h1, h2 ▸ Option.some.inj e⟩
theorem fixed_get (l : List U8) (b : Fin m) (h : l.length = m) : Rust.fixed m l b = byte l[b.val]! := by
  have : b.val < l.length := h ▸ b.2
  simp [Rust.fixed, fix, bytes, this]

theorem gate_xor_spec (x : Replies) (key : Str 32#usize) (i a : Usize) (g : Key) (h : i.val < x.val.length)
    (hg : part (bytes x.val[i.val].val) a.val 32 = List.ofFn g) :
    coordinator.gate_key_loop0_loop0 ⟨0#usize, pads.GATE⟩ x key i a ⦃ r =>
      Rust.fixed 32 r.val = _root_.Graupel.xor (Rust.fixed 32 key.val) g ⦄ := by
  have e32 : pads.GATE.val = 32 := by simp [pads.GATE]
  unfold coordinator.gate_key_loop0_loop0
  refine spec_mono (fill_loop _ (fun b v => ∀ hb : b < 32, byte v = byte key.val[b]! ^^^ g ⟨b, hb⟩) _ _ _ (by simp)
    (by simp [e32]) ?_ ?_) fun r hr => funext fun b => ?_
  · intro b it it' k _ hb e _ hk
    obtain ⟨h1, h2⟩ := part_get hg ⟨b.val, by omega⟩
    have : x.val[i.val].val.length ≤ Usize.max := x.val[i.val].property
    simp only [coordinator.gate_key_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    dsimp only at h1 h2
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, _, hi4⟩
    step as ⟨k', hk'⟩
    refine ⟨_, fun _ => ?_, by rw [hk']⟩
    rw [byte_xor hi4, ← h2, ← hk b (.inr le_rfl), getElem!_pos k.val _ (by scalar_tac), hi3, hi2]; simp only [hi1]
  · intro it it' k e
    simp [coordinator.gate_key_loop0_loop0.body, e]
  · exact (fixed_get _ b r.property).trans ((hr.1 b (by simp) (by omega) b.2).trans (by rw [_root_.Graupel.xor, fixed_get _ b key.property]))

theorem place_erase {S : Finset Party} {i j : Party} (hi : i ∈ S) :
    place (S.erase i) j = if i < j then place S j - 1 else place S j := by
  rw [place, filter_erase, card_erase_eq_ite]; simp [hi]
/-- The two parts of a reply to W1. -/
theorem opened_parts {I : Finset Attempt} {T : Finset Party} {view : Digest} {u : ByAttempt Opener} {g : ByParty Key}
    (hu : On (· ∈ I) u) (hg : On (· ∈ T) g) {z : Bytes} (h : reply 0 (.openers view u g) = some z) :
    z.length = 48 * #I + 32 * #T ∧ (∀ a, ∀ v ∈ u a, part z (48 * place I a) 48 = List.ofFn v) ∧
    ∀ j, ∀ v ∈ g j, part z (48 * #I + 32 * place T j) 32 = List.ofFn v := by
  obtain rfl := Option.some.inj h
  have l1 : (row (entries u)).length = 48 * #I := by rw [row_length, entries_length hu]
  refine ⟨by rw [List.length_append, l1, row_length, entries_length hg], fun a v hv => ?_, fun j v hv => ?_⟩
  · have ha : a ∈ I := (hu a).1 (by rw [hv]; rfl)
    have := place_lt ha
    rw [part, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact row_piece _ _ v ((entries_place hu ha).trans hv)
  · rw [part_append _ _ _ _ _ l1]
    exact row_piece _ _ v ((entries_place hg ((hg j).1 (by rw [hv]; rfl))).trans hv)

section
variable {x : Replies} {S : Finset Party} {I : Finset Attempt} {view : Digest} {y : Party → ByAttempt Opener × ByParty Key}
  (hy : ∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ S.erase j) (y j).2)
  (hx : Sent x S fun j => reply 0 (.openers view (y j).1 (y j).2))
include hy hx
theorem gate_key_spec (pl hidden : Usize) (j : Party) (hj : j ∈ S) (hp : pl.val = place S j) (hh : hidden.val = 48 * #I) :
    coordinator.gate_key x pl hidden ⦃ r =>
      Rust.fixed 32 r.val = (entries fun i => if i ∈ S then (y i).2 j else none).foldl _root_.Graupel.xor 0 ⦄ := by
  obtain ⟨hl, hm⟩ := sent_iff.1 hx
  have := card_le S; have := usize_big; have := card_attempts I; have := place_lt hj
  have e32 : pads.GATE.val = 32 := by simp [pads.GATE]
  unfold coordinator.gate_key coordinator.gate_key_loop0
  refine index_loop _ (fun k r => Rust.fixed 32 r.val =
    ((S.sort.take k).filterMap fun i => (y i).2 j).foldl _root_.Graupel.xor 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · funext b; rw [fixed_get _ b (by simp), getElem!_pos _ _ (by simp)]
    simp only [Array.repeat_val, List.getElem_replicate]; rfl
  · intro k it it' key hi hn e
    have h1 : k.val < x.val.length := by scalar_tac
    obtain ⟨i, hi', hk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    simp only [coordinator.gate_key_loop0.body, hn, bind_tc_ok, Std.uncurry]
    by_cases hij : i = j
    · subst hij
      rw [if_neg (by scalar_tac)]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [e, ← hk, take_succ hi', List.filterMap_append]
      simp [Option.not_isSome_iff_eq_none.1 (((hy i).2 i).not.2 (by simp))]
    · have hne : k.val ≠ pl.val := fun h => hij (place_inj hi' hj (by omega))
      rw [if_pos (by scalar_tac)]
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (((hy i).2 j).2 (mem_erase.2 ⟨Ne.symm hij, hj⟩))
      have hpart := (opened_parts (hy i).1 (hy i).2 (hm i hi')).2.2 j g hg
      have hlt := place_lt_place hi' hj
      refine spec_bind (Pₘ := fun s => s.val = place (S.erase i) j) ?_ fun slot hs => ?_
      · rw [place_erase hi']
        split <;> rename_i h
        · rw [if_neg (hlt.not.1 (by scalar_tac))]; exact (spec_ok _).2 hp
        · rw [if_pos (hlt.1 (by scalar_tac))]; step*
      have : slot.val ≤ 128 := by rw [hs, place_erase hi']; split <;> omega
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      refine spec_bind (gate_xor_spec x key k a g h1 (by rw [msg_eq hk h1, ← hpart]; congr 1; rw [ha, hi1, hh, e32, hs]))
        fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr, e, ← hk, take_succ hi', List.filterMap_append]; simp [hg]
  · intro it it' key hn e
    simp only [coordinator.gate_key_loop0.body, hn, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [e, show x.len.val = #S by scalar_tac, take_all, sort_eq_filter, List.filterMap_filter, entries]
    simp only [decide_eq_true_eq]
end

theorem unmask_spec (x : Replies) (out : alloc.vec.Vec U8) (pl k : Usize) (mask : Str 48#usize) (u : Opener)
    (h : pl.val < x.val.length) (hu : part (bytes x.val[pl.val].val) (48 * k.val) 48 = List.ofFn u)
    (ho : out.length + 48 ≤ Usize.max) :
    coordinator.Requested.list_openers_loop0_loop0_loop0 ⟨0#usize, commit.OPENER⟩ x out pl k mask ⦃ r =>
      bytes r.val = bytes out.val ++ List.ofFn (_root_.Graupel.xor u (Rust.fixed 48 mask.val)) ⦄ := by
  have e48 : commit.OPENER.val = 48 := by simp [commit.OPENER]
  unfold coordinator.Requested.list_openers_loop0_loop0_loop0
  refine index_loop _ (fun b r => bytes r.val = bytes out.val ++
    (List.ofFn (_root_.Graupel.xor u (Rust.fixed 48 mask.val))).take b) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro b it it' w hb hn e
    obtain ⟨h1, h2⟩ := part_get hu ⟨b.val, by omega⟩
    have : x.val[pl.val].val.length ≤ Usize.max := x.val[pl.val].property
    have : w.val.length = out.val.length + b.val := by
      rw [← bytes_length, e, List.length_append, bytes_length, List.length_take, List.length_ofFn]; omega
    simp only [coordinator.Requested.list_openers_loop0_loop0_loop0.body, hn, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    dsimp only at h1 h2
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, _, hi4⟩
    step as ⟨o, ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', bytes_append, e, List.take_add_one, List.getElem?_ofFn, dif_pos (by omega), List.append_assoc]
    congr 2
    rw [_root_.Graupel.xor, fixed_get (m := 48) _ _ mask.property, ← h2, getElem!_pos mask.val _ (by scalar_tac), ← hi3]
    show [byte i4] = [_]
    rw [byte_xor hi4, hi2]; simp only [hi1, hi, e48]
  · intro it it' w hn e
    simp only [coordinator.Requested.list_openers_loop0_loop0_loop0.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by rw [e, List.take_of_length_le (by rw [List.length_ofFn]; omega)]⟩

section
variable {x : Replies} {t : Task} {I : Finset Attempt} {view : Str 64#usize} {y : Party → ByAttempt Opener × ByParty Key}
  (hy : ∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ t.signers.erase j) (y j).2)
theorem unmasked_on (O : (z : Oracle) → z.Ans) (view : Digest) (hy : ∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ t.signers.erase j) (y j).2)
    (a : Attempt) : On (fun j => j ∈ t.signers ∧ a ∈ I) (unmasked O t view y a) := fun j => by
  by_cases hj : j ∈ t.signers
  · simp only [unmasked, hj, if_true, Option.isSome_map, true_and]; exact (hy j).1 a
  · simp [unmasked, hj]
variable (hx : Sent x t.signers fun j => reply 0 (.openers (dig view) (y j).1 (y j).2))
  {signers attempts : alloc.vec.Vec U8} (hs : bytes signers.val = numbers t.signers) (ha : bytes attempts.val = attemptBytes I)
theorem names_at {l : List U8} {S : Finset Party} (h : bytes l = numbers S) {j : Party} (hj : j ∈ S) {k : ℕ}
    (hk : place S j = k) (hl : k < l.length) : Names l[k] j := by
  subst hk
  have := numbers_place hj
  rw [← h, getElem!_pos _ _ (by rwa [bytes_length])] at this
  simpa [bytes] using this
include hy hx hs ha
theorem unmask_party_spec (count pl : Usize) (out : alloc.vec.Vec U8) (key : Str 32#usize) (j : Party) (hj : j ∈ t.signers)
    (hp : pl.val = place t.signers j) (hc : count.val = #I) (ho : out.length ≤ 2 ^ 20)
    (hk : Rust.fixed 32 key.val = (entries fun i => if i ∈ t.signers then (y i).2 j else none).foldl _root_.Graupel.xor 0) :
    @coordinator.Requested.list_openers_loop0_loop0 C.X ⟨0#usize, count⟩ signers attempts x view out pl key ⦃ r =>
      bytes r.val = bytes out.val ++ row (entries fun a => unmasked C.O t (dig view) y a j) ⦄ := by
  obtain ⟨hl, hm⟩ := sent_iff.1 hx
  have := usize_big; have := card_attempts I; have := place_lt hj; have := attempts_length ha
  have ls : signers.val.length = #t.signers := by rw [← bytes_length, hs, numbers_length]
  have h1 : pl.val < x.val.length := by scalar_tac
  unfold coordinator.Requested.list_openers_loop0_loop0
  refine index_loop _ (fun k r => r.val.length = out.val.length + 48 * k ∧ bytes r.val = bytes out.val ++
    (I.sort.take k).flatMap fun a => (unmasked C.O t (dig view) y a j).elim [] List.ofFn) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' w hi hn ⟨el, e⟩
    obtain ⟨a, haI, hka, ea⟩ := attempt_at ha (k := k.val) (by omega)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (((hy j).1 a).2 haI)
    simp only [coordinator.Requested.list_openers_loop0_loop0.body, hn, bind_tc_ok]
    step as ⟨i, hi'⟩
    step as ⟨s, hs'⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_bind (hash_view_mask_spec C view i s i2 j (Rust.fixed 32 key.val) a (hi' ▸ names_at hs hj hp.symm _)
      (by rw [hs', to_slice_val]; exact (ofFn_fixed _ _ key.property).symm)
      (by rw [hi2, U8.cast_Usize_val_eq, hi1, ea])) fun mask hmask => ?_
    refine spec_bind (unmask_spec x w pl k mask u h1 (by
      rw [msg_eq hp.symm h1, ← hka]; exact (opened_parts (hy j).1 (hy j).2 (hm j hj)).2.1 a u hu) (by scalar_tac))
      fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [← bytes_length, hr, List.length_append, bytes_length, List.length_ofFn]; omega
    · rw [hr, e, ← hka, take_succ haI, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      congr 2
      simp only [unmasked, hj, if_true, hu, Option.map_some, Option.elim_some]
      rw [Rust.fixed, hmask, fix_ofFn, hk]
  · rintro it it' w hn ⟨-, e⟩
    simp only [coordinator.Requested.list_openers_loop0_loop0.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by rw [e, hc, take_all, row, entries_flatMap (on_party (unmasked_on _ _ hy) hj)]⟩

theorem unmask_all_spec (n count hidden : Usize) (out : alloc.vec.Vec U8) (hn : n.val = #t.signers) (hc : count.val = #I)
    (hh : hidden.val = 48 * #I) (ho : out.val = []) :
    @coordinator.Requested.list_openers_loop0 C.X ⟨0#usize, n⟩ signers attempts x count hidden view out ⦃ r =>
      bytes r.val = byParty (unmasked C.O t (dig view) y) ⦄ := by
  have := card_attempts I; have := card_le t.signers
  have on := unmasked_on C.O (dig view) hy
  unfold coordinator.Requested.list_openers_loop0
  refine index_loop _ (fun k r => r.val.length ≤ 2688 * k ∧ bytes r.val =
    (t.signers.sort.take k).flatMap fun j => row (entries fun a => unmasked C.O t (dig view) y a j))
    _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro k it it' w hi hn' ⟨el, e⟩
    obtain ⟨j, hj, hk⟩ := exists_place (S := t.signers) (k := k.val) (by omega)
    simp only [coordinator.Requested.list_openers_loop0.body, hn', bind_tc_ok]
    refine spec_bind (gate_key_spec hy hx k hidden j hj hk.symm hh) fun key hkey => ?_
    refine spec_bind (unmask_party_spec C hy hx hs ha count k w key j hj hk.symm hc (by scalar_tac) hkey)
      fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [← bytes_length, hr, List.length_append, bytes_length, party_length on j ((Finset.mem_sort _).2 hj)]; omega
    · rw [hr, e, ← hk, take_succ hj, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' w hn' ⟨-, e⟩
    simp only [coordinator.Requested.list_openers_loop0.body, hn', bind_tc_ok]
    exact ⟨_, rfl, by rw [e, hn, take_all, byParty_eq on]⟩
end

theorem entries_eq_sort {n : ℕ} {β : Type} {S : Finset (Fin n)} {L : Fin n → Option β} (h : ∀ k ∉ S, L k = none) :
    entries L = S.sort.filterMap L := by
  rw [sort_eq_filter, List.filterMap_filter, entries]
  exact List.filterMap_congr fun k _ => by by_cases hk : k ∈ S <;> simp [hk, h]

theorem pick_all_spec (st : coordinator.Requested) (t : Task) (bodies : Bodies) (U I : Finset Attempt)
    (o : Attempt → ByParty Opener) (count : Usize) (openers : alloc.vec.Vec U8) (h : C.Collected st.batch t bodies U)
    (hI : ∀ a ∈ I, t.Has a) (ha : bytes st.attempts.val = attemptBytes I) (hc : count.val = #I)
    (ho : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) (hx : bytes openers.val = byParty o) :
    @coordinator.Requested.list_openers_loop1 C.X ⟨0#usize, count⟩ st.batch.task.id st.batch.task.blocks st.batch.task.signers
      st.batch.id st.batch.offsets st.batch.reply st.mu st.attempts count openers (alloc.vec.Vec.new _) true ⦃ r =>
      (r.2 ↔ ∀ a j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig st.batch.id) a j v)).1) ∧
      (r.2 → List.Forall₂ (fun y (v : Attempt × Rounded × Fin 16) => y.number.val = v.1.val ∧
        C.HoldsPick y.pick (bytes st.mu.val) v.2.1 v.2.2) r.1.val (I.sort.filterMap fun a =>
          let w := openedW C.O t (dig st.batch.id) bodies o a
          (chosen C.O C.p.table.A (bytes st.mu.val) w).map fun j => (a, w, j))) ⦄ := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := h
  have := usize_big; have := card_attempts I; have := attempts_length ha
  unfold coordinator.Requested.list_openers_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec coordinator.Live × Bool) => r.1.val.length ≤ k ∧
      (r.2 ↔ ∀ a ∈ I, place I a < k → ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig st.batch.id) a j v)).1) ∧
      (r.2 → List.Forall₂ (fun y (v : Attempt × Rounded × Fin 16) => y.number.val = v.1.val ∧
        C.HoldsPick y.pick (bytes st.mu.val) v.2.1 v.2.2) r.1.val ((I.sort.take k).filterMap fun a =>
          let w := openedW C.O t (dig st.batch.id) bodies o a
          (chosen C.O C.p.table.A (bytes st.mu.val) w).map fun j => (a, w, j)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨live, opened⟩ hi hn ⟨el, e1, e2⟩
    dsimp only at el e1 e2
    obtain ⟨a, haI, hka, ea⟩ := attempt_at ha (k := k.val) (by omega)
    have next (b : Bool) (hb : b ↔ ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig st.batch.id) a j v)).1) :
        (opened && b) ↔ ∀ a ∈ I, place I a < k.val + 1 →
          ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig st.batch.id) a j v)).1 := by
      rw [Bool.and_eq_true, e1, hb]
      refine ⟨fun ⟨p, q⟩ i hi h => ?_, fun h => ⟨fun i hi h' => h i hi (by omega), h a haI (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      exacts [p i hi h, place_inj hi haI (h.trans hka.symm) ▸ q]
    simp only [coordinator.Requested.list_openers_loop1.body, hn, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e3 : i2.val = a.val := by rw [hi2, U8.cast_Usize_val_eq, hi1, ea]
    refine spec_bind (Pₘ := fun out => if ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig st.batch.id) a j v)).1 then
        ∃ w, out = .Ok w ∧ (nats w.val).map (· % 2 ^ 14) = vals (openedW C.O t (dig st.batch.id) bodies o a)
      else out = .Err .BadOpening) ?_ fun w hw => ?_
    · unfold coordinator.open_one
      refine spec_bind (prepared_read_spec C _ _ i2 t bodies a h1 h4 (by rwa [deref_val]) (hI a haI) e3) ?_
      rintro _ ⟨p, rfl, hp⟩
      simp only [branch_ok, bind_tc_ok]
      exact prepared_open_w_spec C p _ _ _ count k t bodies I o a hp h1 h4 (hI a haI) haI ho (by rwa [deref_val]) hc hka.symm
    split at hw <;> rename_i hopen
    · obtain ⟨w, rfl, hw⟩ := hw
      refine spec_bind (Pₘ := fun b => b = (opened && true)) (by cases opened <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      refine spec_bind (pick_spec C _ _ _ _ h3 (by rwa [deref_val])) fun p hp => ?_
      have en := next true (iff_of_true rfl hopen)
      cases p <;> cases hch : chosen C.O C.p.table.A (bytes st.mu.val) (openedW C.O t (dig st.batch.id) bodies o a) <;>
        rw [hch] at hp
      · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, en, fun h => ?_⟩
        rw [← hka, take_succ haI, List.filterMap_append, hka]
        simpa [hch] using e2 (by simpa using h)
      · exact hp.elim
      · exact hp.elim
      · step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨l, hl⟩
        refine ⟨_, rfl, by dsimp only; rw [hl]; simp; omega, en, fun h => ?_⟩
        dsimp only
        rw [← hka, take_succ haI, List.filterMap_append, hka, hl]
        refine List.rel_append (e2 (by simpa using h)) ?_
        simp only [List.filterMap_cons, hch, Option.map_some, List.filterMap_nil]
        exact .cons ⟨by dsimp only; rw [hi4, U8.cast_Usize_val_eq, hi3, ea], hp⟩ .nil
    · subst hw
      refine spec_bind (Pₘ := fun b => b = (opened && false)) (by cases opened <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, next false (iff_of_false (by simp) hopen), fun h => absurd h (by simp)⟩
  · rintro it it' ⟨live, opened⟩ hn ⟨-, e1, e2⟩
    simp only [coordinator.Requested.list_openers_loop1.body, hn, bind_tc_ok]
    rw [hc] at e1 e2
    refine ⟨_, rfl, e1.trans ⟨fun h a j v hv => ?_, fun h a _ _ => h a⟩, by rwa [take_all] at e2⟩
    have ha := ((ho a j).1 (by rw [hv]; rfl)).2
    exact h a ha (place_lt ha) j v hv

theorem exists_opened {x : Replies} {S : Finset Party} {I : Finset Attempt} (view : Digest)
    (h : Sized x S (48 * #I + 32 * (#S - 1))) : ∃ y : Party → ByAttempt Opener × ByParty Key,
    (∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ S.erase j) (y j).2) ∧ Sent x S fun j => reply 0 (.openers view (y j).1 (y j).2) := by
  have : ∀ j : Party, ∃ v : ByAttempt Opener × ByParty Key, (On (· ∈ I) v.1 ∧ On (· ∈ S.erase j) v.2) ∧
      (j ∈ S → reply 0 (.openers view v.1 v.2) = some (msg x S j)) := fun j => by
    by_cases hj : j ∈ S
    · have hl := (sized_iff.1 h).2 j hj
      obtain ⟨l, h1, e1⟩ := exists_row (m := 48) ((msg x S j).take (48 * #I)) #I (by rw [List.length_take]; omega)
      obtain ⟨l', h2, e2⟩ := exists_row (m := 32) ((msg x S j).drop (48 * #I)) #(S.erase j)
        (by rw [List.length_drop, card_erase_of_mem hj]; omega)
      obtain ⟨u, hu, rfl⟩ := exists_entries I l h1
      obtain ⟨g, hg, rfl⟩ := exists_entries _ l' h2
      exact ⟨(u, g), ⟨hu, hg⟩, fun _ => congrArg some (by rw [e1, e2, List.take_append_drop])⟩
    · exact ⟨(fun a => if a ∈ I then some 0 else none, fun i => if i ∈ S.erase j then some 0 else none),
        ⟨fun a => by dsimp only; split <;> simp [*], fun a => by dsimp only; split <;> simp only [*, Option.isSome_some, Option.isSome_none, Bool.false_eq_true]⟩,
        fun h => absurd h hj⟩
  choose y hy using this
  exact ⟨y, fun j => (hy j).1, sent_iff.2 ⟨h.1, fun j hj => (hy j).2 hj⟩⟩

theorem list_openers_spec (st : coordinator.Requested) (t : Task) (bodies : Bodies) (unused I : Finset Attempt) (x : Replies)
    (h : C.Collected st.batch t bodies unused) (hne : I.Nonempty) (hI : ∀ a ∈ I, t.Has a)
    (ha : bytes st.attempts.val = attemptBytes I) :
    let rid := dig st.batch.id; let view := C.F.hash (.request (C.F.hash (.bodies rid bodies)) I (bytes st.mu.val))
    @coordinator.Requested.list_openers C.X st x ⦃ out =>
    (¬ Sized x t.signers (48 * #I + 32 * (#t.signers - 1)) → out = .Err .Malformed) ∧
    ∀ y : Party → ByAttempt Opener × ByParty Key, (∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ t.signers.erase j) (y j).2) →
      Sent x t.signers (fun j => reply 0 (.openers view (y j).1 (y j).2)) → let o := unmasked C.O t view y
      if ∀ a j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit rid a j v)).1 then
        ∃ st' m, out = .Ok (st', m) ∧ bytes m.val = byParty o ∧ st'.batch = st.batch ∧ st'.mu = st.mu ∧
          C.Picked st' t bodies unused fun a => if a ∈ I then let w := openedW C.O t rid bodies o a
            (chosen C.O C.p.table.A (bytes st.mu.val) w).map (w, ·) else none
      else out = .Err .BadOpening ⦄ := by
  intro rid view
  have := usize_big; have := card_attempts I; have la := attempts_length ha; have := card_le t.signers
  have ls := h.1.length
  have := card_pos.2 h.1.nonempty
  have e48 : commit.OPENER.val = 48 := by simp [commit.OPENER]
  have e32 : pads.GATE.val = 32 := by simp [pads.GATE]
  unfold coordinator.Requested.list_openers
  step as ⟨hidden, hh⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using ls)) ?_
  rintro _ rfl
  rw [show i2.val = 48 * #I + 32 * (#t.signers - 1) by scalar_tac]
  by_cases hs : Sized x t.signers (48 * #I + 32 * (#t.signers - 1))
  swap
  · simp only [hs, if_false, branch_err, bind_tc_ok, residual_err]
    refine (spec_ok _).2 ⟨fun _ => rfl, fun y hy hx => absurd (sized_iff.2 ⟨(sent_iff.1 hx).1, fun j hj => ?_⟩) hs⟩
    rw [(opened_parts (hy j).1 (hy j).2 ((sent_iff.1 hx).2 j hj)).1, card_erase_of_mem hj]
  simp only [hs, if_true, branch_ok, bind_tc_ok]
  refine spec_bind (hash_view_bodies_spec C _ _ _ t bodies h.1.nonempty h.2.2.2.1 (by rw [deref_val]; exact h.1.2.1)
    (by rw [deref_val]; exact h.2.2.2.2.1)) fun start hstart => ?_
  refine spec_bind (hash_opening_view_spec C _ _ _ I (by rwa [deref_val])) fun vw hvw => ?_
  rw [hstart] at hvw
  rw [show view = dig vw from hvw.symm]
  have : hidden.val * st.batch.task.signers.len.val ≤ 2688 * 128 := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨i3, hi3⟩
  refine spec_mono (spec_forall (P := fun (y : Party → ByAttempt Opener × ByParty Key) out =>
      let o := unmasked C.O t (dig vw) y
      let c := ∀ a j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit rid a j v)).1
      (c → ∃ st' m, out = .Ok (st', m) ∧ bytes m.val = byParty o ∧ st'.batch = st.batch ∧ st'.mu = st.mu ∧
          C.Picked st' t bodies unused fun a => if a ∈ I then let w := openedW C.O t rid bodies o a
            (chosen C.O C.p.table.A (bytes st.mu.val) w).map (w, ·) else none) ∧ (¬ c → out = .Err .BadOpening))
      (exists_opened (dig vw) hs) fun y ⟨hy, hx⟩ => ?_) fun out h => ⟨fun h => absurd trivial h, fun y hy hx => by
        split <;> rename_i hc
        exacts [(h y ⟨hy, hx⟩).1 hc, (h y ⟨hy, hx⟩).2 hc]⟩
  refine spec_bind (unmask_all_spec C hy hx h.1.2.1 ha _ _ hidden _ (by simpa using ls) (by simpa using la) (by scalar_tac) rfl)
    fun openers ho => ?_
  refine spec_bind (pick_all_spec C st t bodies unused I _ _ openers h hI ha (by simpa using la) (unmasked_on _ _ hy) ho) ?_
  rintro ⟨live, opened⟩ ⟨e1, e2⟩
  cases opened
  · exact (spec_ok _).2 ⟨fun h => absurd (e1.2 h) (by simp), fun _ => rfl⟩
  · refine (spec_ok _).2 ⟨fun _ => ⟨_, _, rfl, ho, rfl, rfl, h, rfl, ?_⟩, fun h => absurd (e1.1 rfl) h⟩
    rw [entries_eq_sort (S := I) fun a ha => by simp [ha]]
    convert e2 rfl using 1
    exact List.filterMap_congr fun a ha => by
      simp only [(Finset.mem_sort _).1 ha, if_true, Option.map_map]; rfl
end Refine.Graupel.Coord
