import Refine.GraupelReshare.Proof.Relay
import Refine.GraupelReshare.Proof.Task
/-! # The numbers and the first keys of a run -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
theorem held_eq {N : Usize} (a : Str N) : graupel.key.held N a.to_slice = .ok ⟨a⟩ := by
  have h : graupel.key.held N a.to_slice ⦃ z => z = ⟨a⟩ ⦄ := by
    unfold graupel.key.held
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Array.to_slice_mut, lift, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [hs]; congr 1
    exact Aeneas.Std.Array.ext _ _ (by rw [Array.from_slice_val _ _ (by simp)]; simp)
  obtain ⟨z, e, rfl⟩ := spec_imp_exists h
  exact e
namespace NewRun
open RunProof Decode
variable {L : Line} {q : Request L}
theorem sort_members (h : L.n q.new ≤ 128) : (members q).sort.map (·.val + 1) =
    q.signers.sort.map (·.val + 1) ++ (List.range (L.n q.new)).map (128 + · + 1) := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < #(members q)
  · obtain ⟨k, hk, rfl⟩ := exists_place hi
    rw [List.getElem?_map, sort_place hk]
    rcases number_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj := old_mem.1 hk
      rw [place_old hj, List.getElem?_append_left (by simpa using place_lt hj), List.getElem?_map, sort_place hj]; rfl
    · have hj := new_mem.1 hk
      rw [place_new hj, List.getElem?_append_right (by simp), List.getElem?_map]
      simp only [List.length_map, Finset.length_sort, Nat.add_sub_cancel_left, List.getElem?_range hj, Option.map_some, new_val]
  · rw [card_members h] at hi
    rw [List.getElem?_eq_none (by simp [card_members h]; omega), List.getElem?_eq_none (by simp; omega)]
theorem signer_at {l : List U8} {S : Finset Party} (hs : bytes l = numbers S) {j : Party} (hj : j ∈ S) :
    ∃ h : place S j < l.length, l[place S j].val = j.val + 1 := by
  have hl : l.length = #S := by rw [← bytes_length, hs, numbers_length]
  have h2 := place_lt hj
  have := numbers_place hj
  rw [← hs] at this
  exact ⟨by omega, by simpa [bytes, hl, h2] using this⟩

/-- A block of 32 entries is written at place i. -/
theorem block_set {α : Type} (l s : List α) (i j : ℕ) (hs : s.length = 32) (hl : 32 * (i + 1) ≤ l.length) :
    (l.setSlice! (32 * i) s).length = l.length ∧
    ((l.setSlice! (32 * i) s).drop (32 * j)).take 32 = if j = i then s else (l.drop (32 * j)).take 32 := by
  have e : l.setSlice! (32 * i) s = l.take (32 * i) ++ (s ++ l.drop (32 * i + 32)) := by
    rw [List.setSlice!]
    simp only [hs, show min 32 (l.length - 32 * i) = 32 by omega, List.append_assoc]
    rw [List.take_of_length_le (l := s) (by omega)]
  have h1 : (l.take (32 * i)).length = 32 * i := by rw [List.length_take]; omega
  rw [e]
  refine ⟨by simp only [List.length_append, h1, hs, List.length_drop]; omega, ?_⟩
  split
  · subst j; rw [List.drop_left' h1, List.take_left' hs]
  · refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, h1, hs]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

variable (C : Setting)
theorem numbers_spec (y : graupel_reshare.Task) (q : Request C.L) (hn : Seats C.ek y.new q.new)
    (hs : bytes y.signers.val = numbers q.signers) :
    graupel_reshare.Task.numbers y ⦃ v => nats v.val = (members q).sort.map (·.val + 1) ⦄ := by
  have := usize_big
  have hN := (C.sizes q.new).2.2
  have hl : y.signers.val.length = #q.signers := by rw [← bytes_length, hs, numbers_length]
  have hkl : y.new.keys.val.length = C.L.n q.new := (seats_keys C hn).1
  have hc := card_le q.signers
  have e0 : nats y.signers.val = q.signers.sort.map (·.val + 1) := by
    have := Tasks.numbers_val q.signers
    rw [← hs, List.map_map] at this
    simpa [nats, bytes, Function.comp_def] using this
  unfold graupel_reshare.Task.numbers
  step as ⟨all, hall⟩
  have l0 : graupel_reshare.Task.numbers_loop0 ⟨0#usize, y.signers.len⟩ y.signers (alloc.vec.Vec.with_capacity Usize all) ⦃ v =>
      nats v.val = nats y.signers.val ⦄ := by
    unfold graupel_reshare.Task.numbers_loop0
    refine index_loop _ (fun m (v : alloc.vec.Vec Usize) => nats v.val = (nats y.signers.val).take m) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
    · intro m it it' v hm hit hv
      have hm' : m.val < y.signers.val.length := by scalar_tac
      have hvl : v.val.length ≤ m.val := by rw [← nats_length, hv, List.length_take]; omega
      simp only [graupel_reshare.Task.numbers_loop0.body, hit, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_⟩
      have : b.val = y.signers.val[m.val].val := by rw [hb, ha]; scalar_tac
      rw [hv', nats_append, hv, List.take_add_one]
      simp [nats, hm', this]
    · intro it it' v hit hv
      simp only [graupel_reshare.Task.numbers_loop0.body, hit, bind_tc_ok]
      exact ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with l0 as ⟨v₀, h0⟩
  have hv0 : v₀.val.length = #q.signers := by rw [← nats_length, h0, nats_length, hl]
  unfold graupel_reshare.Task.numbers_loop1
  refine index_loop _ (fun m (v : alloc.vec.Vec Usize) => nats v.val = nats v₀.val ++ (List.range m).map (128 + · + 1))
    _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · intro m it it' v hm hit hv
    have hm' : m.val < 128 := by scalar_tac
    have hvl : v.val.length ≤ 256 := by rw [← nats_length, hv]; simp; omega
    have hnew : graupel_reshare.NEW = 128#usize := by unfold graupel_reshare.NEW; rfl
    simp only [graupel_reshare.Task.numbers_loop1.body, hit, bind_tc_ok, hnew]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', nats_append, hv, List.range_succ, List.map_append, List.append_assoc]
    simp [nats, hb, ha]
  · intro it it' v hit hv
    simp only [graupel_reshare.Task.numbers_loop1.body, hit, bind_tc_ok]
    exact ⟨_, rfl, by rw [hv, h0, e0, sort_members hN]; simp [hkl]⟩

/-- The keys that an old signer keeps, and none at a new party. -/
theorem new_run_spec (y : graupel_reshare.Task) (p : Usize) (lasting old : Slice U8) (fresh : Str 48#usize) (q : Request C.L)
    (hn : Seats C.ek y.new q.new) (hs : bytes y.signers.val = numbers q.signers)
    (ho : old.val ≠ [] → ∀ j ∈ q.signers, 32 * (j.val + 1) ≤ old.val.length) :
    graupel_reshare.new_run y p lasting fresh old ⦃ x => x.task = y ∧ x.place = p ∧
      nats x.numbers.val = (members q).sort.map (·.val + 1) ∧ x.lasting.val.val = lasting.val ∧ x.fresh.val = fresh ∧
      x.keys.val.val.length = 32 * #(members q) ∧ (old.val ≠ [] → ∀ j ∈ q.signers,
        (x.keys.val.val.drop (32 * place q.signers j)).take 32 = (old.val.drop (32 * j.val)).take 32) ⦄ := by
  have := usize_big
  have hN := (C.sizes q.new).2.2
  have hl : y.signers.val.length = #q.signers := by rw [← bytes_length, hs, numbers_length]
  have hc := card_le q.signers
  have hcm := card_members (q := q) hN
  have loop (n : Usize) (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (hz : z.val.val.length = 32 * #(members q))
      (h : n.val = 0 ∨ n.val = #q.signers ∧ old.val ≠ []) : graupel_reshare.new_run_loop ⟨0#usize, n⟩ y old z ⦃ y' w =>
      y' = y ∧ w.val.val.length = 32 * #(members q) ∧ ∀ j ∈ q.signers, place q.signers j < n.val →
        (w.val.val.drop (32 * place q.signers j)).take 32 = (old.val.drop (32 * j.val)).take 32 ⦄ := by
    unfold graupel_reshare.new_run_loop
    refine index_loop _ (fun m (w : zeroize.Zeroizing (alloc.vec.Vec U8)) => w.val.val.length = 32 * #(members q) ∧
      ∀ j ∈ q.signers, place q.signers j < m →
        (w.val.val.drop (32 * place q.signers j)).take 32 = (old.val.drop (32 * j.val)).take 32) _ _ _ _ (Nat.zero_le _)
      ⟨hz, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro m it it' w hm hit ⟨hw, hk⟩
      obtain ⟨hn', hne⟩ := h.resolve_left (by omega)
      obtain ⟨j, hj, ej⟩ := exists_place (S := q.signers) (k := m.val) (by omega)
      obtain ⟨h1, h2⟩ := signer_at hs hj
      have h3 := ho hne j hj
      simp only [ej] at h1 h2
      simp only [graupel_reshare.new_run_loop.body, hit, bind_tc_ok, graupel.pads.PAIR_KEY, Residues.zz_mut]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hb' : b.val = j.val + 1 := by rw [hb, ha]; scalar_tac
      step as ⟨i2, e2⟩
      step as ⟨at', eat⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨s, back, hs1, hs2, hs3⟩
      step as ⟨i6, e6⟩
      step as ⟨s1, hs1', hs1l⟩
      have hsl : s.length = s1.length := by omega
      step as ⟨s2, hs2'⟩
      have e7 : s1.val = (old.val.drop (32 * j.val)).take 32 := by
        rw [hs1', List.slice, e6, eat, e2, hb']; simp
      have e8 : (back s2).val = w.val.val.setSlice! (32 * m.val) s1.val := by
        rw [hs3, hs2', e3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!]; rfl
      have h4 : 32 * (m.val + 1) ≤ w.val.val.length := by omega
      have h5 : s1.val.length = 32 := by have : s1.val.length = s1.length := rfl; omega
      refine ⟨_, rfl, by rw [e8, (block_set _ _ _ 0 h5 h4).1, hw], fun j' hj' hlt => ?_⟩
      rw [e8, (block_set _ _ _ _ h5 h4).2]
      split
      · rename_i h6
        obtain rfl : j' = j := Coord.place_inj hj' hj (h6.trans ej.symm)
        exact e7
      · exact hk j' hj' (by omega)
    · rintro it it' w hit ⟨hw, hk⟩
      simp only [graupel_reshare.new_run_loop.body, hit, bind_tc_ok]
      exact ⟨_, rfl, rfl, hw, hk⟩
  unfold graupel_reshare.new_run
  step with numbers_spec C y q hn hs as ⟨v, hv⟩
  have hvl : v.val.length = #(members q) := by rw [← nats_length, hv]; simp
  simp only [graupel.pads.PAIR_KEY, Residues.zz_new, bind_tc_ok]
  step as ⟨n, hn'⟩
  step as ⟨z, hz⟩
  step as ⟨b, hb⟩
  have hzl : z.val.length = 32 * #(members q) := by rw [hz]; simp; scalar_tac
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    have hne : old.val ≠ [] := by simpa using hb
    step with loop y.signers.len ⟨z⟩ hzl (.inr ⟨by simp [hl], hne⟩) as ⟨y', w, e1, e2, e3⟩
    step as ⟨l, hl'⟩
    simp only [lift, bind_tc_ok, held_eq]
    exact Relay.ok_of ⟨e1, rfl, hv, hl', rfl, e2, fun _ j hj => e3 j hj (by have := place_lt hj; scalar_tac)⟩
  · simp only [if_true, bind_tc_ok]
    have hne : old.val = [] := by simpa using hb
    step with loop 0#usize ⟨z⟩ hzl (.inl rfl) as ⟨y', w, e1, e2, e3⟩
    step as ⟨l, hl'⟩
    simp only [lift, bind_tc_ok, held_eq]
    exact Relay.ok_of ⟨e1, rfl, hv, hl', rfl, e2, fun h => absurd hne h⟩
end NewRun
end Refine.GraupelReshare
