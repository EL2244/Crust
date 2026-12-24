import Refine.Serac.Proof.Coordinator.Messages
/-! # Failed batches and rounds of a batch -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
namespace Hosting

theorem sweep_past (hit : Known → Prop) (act) (n i : ℕ) (m : List Known × List Ident) (h : m.1.length ≤ i) :
    sweep (fun m i => ∃ h ∈ m.1[i]?, hit h) act n i m = m := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [sweep, if_neg (by simp [List.getElem?_eq_none h]), ih (i + 1) (by omega)]

@[step] theorem remove_locked_spec (l : Items) (list : Names) (h : l.val.length + list.val.length < Usize.max) :
    coordinator.remove_locked l list ⦃ l' list' =>
      (l'.val.map known, list'.val.map nameId) = pull (·.state = .locked) (l.val.map known) (list.val.map nameId) ∧
      (∀ h ∈ l'.val, h ∈ l.val) ∧ list.val.length ≤ list'.val.length ⦄ := by
  unfold coordinator.remove_locked coordinator.remove_locked_loop pull
  set act : List Known × List Ident → ℕ → List Known × List Ident := fun m i => (out m.1 i, m.2 ++ (m.1[i]?.map (·.id)).toList) with hact
  refine loop.spec_decr_nat (fun x : Items × Names × Usize => x.1.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.1.val.length ∧ x.1.val.length + x.2.1.val.length = l.val.length + list.val.length ∧
      (∀ h ∈ x.1.val, h ∈ l.val) ∧ list.val.length ≤ x.2.1.val.length ∧
      sweep (fun m i => ∃ h ∈ m.1[i]?, h.state = .locked) act (l.val.map known).length 0 (l.val.map known, list.val.map nameId) =
        sweep (fun m i => ∃ h ∈ m.1[i]?, h.state = .locked) act (x.1.val.length - x.2.2.val) x.2.2.val (x.1.val.map known, x.2.1.val.map nameId))
    _ _ _ ?_ ⟨by simp, rfl, fun _ h => h, le_rfl, by simp⟩
  rintro ⟨a, d, i⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  simp only [coordinator.remove_locked_loop.body]
  split
  · rename_i c
    have hi : i.val < a.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step with state_eq as ⟨f, hf⟩
    obtain ⟨n, hn⟩ : ∃ n, a.val.length - i.val = n + 1 := ⟨a.val.length - i.val - 1, by omega⟩
    split
    · rename_i c'
      step with cswap_spec as ⟨k1, a', hk1, ha'⟩
      step as ⟨d', hd'⟩
      have la : a'.val.length = a.val.length - 1 := by rw [ha', cout_length]
      have s : stand a.val[i.val].state = .locked := hk ▸ hf.1 c'
      refine ⟨by omega, by simp [hd']; omega, fun x m => h2 x (cout_mem (ha' ▸ m)), by simp [hd']; omega, ?_, by omega⟩
      rw [h4, hn, show a'.val.length - i.val = n by omega]
      simp [sweep, hi, known, s, ha', hd', hk1, cout_map, hact]
    · rename_i c'
      step as ⟨j, hj⟩
      have s : ¬ stand a.val[i.val].state = .locked := fun e => c' (hf.2 (hk ▸ e))
      refine ⟨by omega, h1, h2, h3, ?_, by omega⟩
      rw [h4, hn, show a.val.length - j.val = n by omega, hj]
      simp [sweep, hi, known, s]
  · rename_i c
    have hi : a.val.length ≤ i.val := by scalar_tac
    simp only [spec_ok]
    exact ⟨by rw [h4, sweep_past _ _ _ _ _ (by simpa using hi)], h2, h3⟩

@[step] theorem list_made_spec (list : Names) (g : Array U8 64#usize) (n : Usize) (h : list.val.length + n.val + 1 < Usize.max) :
    coordinator.list_made list g n ⦃ r => r.val.map nameId = list.val.map nameId ++ (List.range n.val ++ [65535]).map (bytes g.val, ·) ⦄ := by
  unfold coordinator.list_made coordinator.list_made_loop
  refine spec_bind (index_loop _ (fun k (v : Names) => v.val.map nameId = list.val.map nameId ++ (List.range k).map (bytes g.val, ·))
    (fun v => v.val.map nameId = list.val.map nameId ++ (List.range n.val).map (bytes g.val, ·)) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e h1
    have := congrArg List.length h1
    simp only [List.length_map, List.length_append, List.length_range] at this
    simp only [coordinator.list_made_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp [hw, h1, List.range_succ, nameId]⟩
  · intro it it' v e h1
    simp only [coordinator.list_made_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · have := congrArg List.length hv
    simp only [List.length_map, List.length_append, List.length_range] at this
    step as ⟨w, hw⟩
    simp [hw, hv, nameId, pool.WHOLE]

theorem made_spec (t : order.Task) (s : Usize) (hs : s.val ≤ 3) (h : countOf t ≤ 1024) :
    coordinator.made t s ⦃ r => r.val = [s.val, 1, 0][kindOf t]! * countOf t ⦄ := by
  have := @usize_big
  rcases t with ⟨τ, names⟩ | ⟨n, p⟩ | n <;> simp only [coordinator.made, countOf] at h ⊢
  · have : s.val * names.val.length ≤ 3 * 1024 := Nat.mul_le_mul hs h
    step as ⟨r, hr⟩
    simp [hr, kindOf]
  · simp [kindOf]
  · simp [kindOf]

theorem fail_spec (c : Coordinator) (ended : Bool) (hc : FitCoordinator c) (h : c.items.val.length + c.dropped.val.length < 2 ^ 30)
    (he : Ended (board c) ended) : Coordinator.fail c ⦃ c' => Becomes c c' ((board c).fail c ended) ⦄ := by
  have big := @usize_big
  have st := hc.group.row.stages
  have last (v : Names) (hv : v.val.length < 2 ^ 30 + 2 ^ 13) (hl : c.dropped.val.length ≤ v.val.length)
      (e : v.val.map nameId = (board c).dropped ++ ((board c).work.filter fun _ => ended).elim [] fun w =>
        (List.range ([stages c.group.profile, 1, 0][kindOf w.order.task]! * countOf w.order.task) ++ [65535]).map (bytes w.relay.g.val, ·)) :
      (do let (v1, v2) ← coordinator.remove_locked c.items v
          ok { c with items := v1, dropped := v2, work := none } : Result Coordinator) ⦃ c' => Becomes c c' ((board c).fail c ended) ⦄ := by
    step as ⟨v1, v2, h1, h2, h3⟩
    refine ⟨same_refl c, { hc with items := fun x m => hc.items x (h2 x m), asked := ⟨hc.asked.1, by have := hc.asked.2; dsimp only; omega⟩, work := by simp }, ?_⟩
    unfold Board.fail
    dsimp only
    rw [← e, show (board c).items = c.items.val.map known from rfl, ← h1]
    rfl
  unfold Coordinator.fail
  simp only [core.option.Option.take]
  rcases ew : c.work with _ | w
  · simp only [uncurry_apply_pair, bind_tc_ok]
    exact last c.dropped (by omega) le_rfl (by simp [board, ew])
  have e1 : seed_engine.relay.Relay.ended w.relay = ok ended := he w ew
  have fw := hc.work w ew
  rcases ended with _ | _
  · simp only [uncurry_apply_pair, e1, Bool.false_eq_true, if_false, bind_tc_ok]
    exact last c.dropped (by omega) le_rfl (by simp [board, ew])
  obtain ⟨n, en, hn⟩ := spec_imp_exists (made_spec w.order.task c.group.profile.cores.stages st.2 fw.count)
  have small : n.val ≤ 3 * 1024 := by
    rw [hn]; refine Nat.mul_le_mul ?_ fw.count
    rcases w.order.task with _ | _ | _ <;> simp [kindOf]; exact st.2
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (list_made_spec c.dropped w.relay.g n (by omega))
  have := congrArg List.length hv
  simp only [List.length_map, List.length_append, List.length_range, List.length_singleton] at this
  simp only [uncurry_apply_pair, e1, if_true, seed_engine.relay.Relay.digest, en, ev, bind_tc_ok]
  exact last v (by omega) (by omega) (by simp [board, ew, hv, hn, Option.filter])

theorem discard_spec (c : Coordinator) (hc : FitCoordinator c) : Coordinator.discard c ⦃ c' => Becomes c c' (board c).discard ⦄ := by
  unfold Coordinator.discard
  exact (spec_ok _).2 ⟨same_refl c, { hc with items := by simp, pools := by simp, asked := by simp, ready := by simp [board], current := by simp, ahead := by simp, work := by simp }, rfl⟩

/-- A loop that says whether an entry has this digest. -/
theorem any_loop {α : Type} (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (f : α → Array U8 64#usize) (l : Slice α)
    (g : Array U8 64#usize) (hs : ∀ (i : Usize) it it' o (hi : i.val < l.val.length), nextOf it = ok (some i, it') →
      body (it, o) ⦃ r => r = .cont (it', o || decide (f l.val[i.val] = g)) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, l.len⟩, false) ⦃ r => (r = true ↔ bytes g.val ∈ l.val.map fun x => bytes (f x).val) ⦄ := by
  refine index_loop _ (fun k (o : Bool) => o = true ↔ bytes g.val ∈ (l.val.take k).map fun x => bytes (f x).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < l.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi e) fun _ r => ⟨_, r, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.mem_append, ← h, Bool.or_eq_true, decide_eq_true_eq]
    exact or_congr_right ⟨fun e => by simp [e], fun e => Aeneas.Std.Array.ext _ _ (bytes_injective (List.mem_singleton.1 e)).symm⟩
  · intro it it' o e h
    exact spec_mono (hd it it' o e) fun _ r => ⟨_, r, by simpa using h⟩

theorem flies_in_spec (o : Option coordinator.Live) (g : Array U8 64#usize) :
    coordinator.flies_in o g ⦃ r => (r = true ↔ bytes g.val ∈ (o.map live).toList.map (·.of.key.1)) ⦄ := by
  cases o <;> simp [coordinator.flies_in, array_eq, live, due, array_iff, eq_comm]

theorem knows_spec (c : Coordinator) (g : Array U8 64#usize) : Coordinator.knows c g ⦃ r => (r = true ↔ (board c).Knows (bytes g.val)) ⦄ := by
  unfold Coordinator.knows coordinator.made_in coordinator.made_in_loop coordinator.ready_in coordinator.ready_in_loop
  refine spec_bind (flies_in_spec _ g) fun b hb => spec_bind (flies_in_spec _ g) fun b1 h1 => ?_
  refine spec_bind (any_loop _ (·.«name».batch) c.items.deref g (fun i it it' o hi e => ?_) fun it it' o e => ?_) fun b2 h2 => ?_
  · simp only [coordinator.made_in_loop.body, e, bind_tc_ok, array_eq]
    step as ⟨k, hk⟩
    rw [hk]
  · simp [coordinator.made_in_loop.body, e]
  step as ⟨o, h3, _⟩
  refine spec_bind (any_loop _ (·.batch) c.ready.deref g (fun i it it' o hi e => ?_) fun it it' o e => ?_) fun b4 h4 => (spec_ok _).2 ?_
  · simp only [coordinator.ready_in_loop.body, e, bind_tc_ok, array_eq]
    step as ⟨k, hk⟩
    rw [hk]
  · simp [coordinator.ready_in_loop.body, e]
  have h3 : o.isSome = true ↔ bytes g.val ∈ (c.pools.val.map stock).map (·.id) := by
    rw [← Option.isSome_map (f := fun x : Usize => x.val), h3, deref_val, lastOf, List.getLast?_isSome, ne_eq, List.filter_eq_nil_iff]
    simp only [List.mem_range, decide_eq_true_eq, not_forall, not_not, List.mem_map (l := List.map _ _), List.mem_iff_getElem?, Option.mem_def]
    exact ⟨fun ⟨i, _, x, a, b⟩ => ⟨x, ⟨i, a⟩, b⟩, fun ⟨x, ⟨i, a⟩, b⟩ => ⟨i, List.mem_iff_getElem?.1 (List.mem_range.2 (List.getElem?_eq_some_iff.1 a).1), x, a, b⟩⟩
  simp only [Bool.or_eq_true, core.option.Option.is_some, hb, h1, h2, h3, h4, deref_val, Board.Knows, board, List.map_append, List.mem_append,
    List.map_map, or_assoc]
  rfl

theorem batch_spec (c : Coordinator) (hc : FitCoordinator c) (h : c.items.val.length + c.dropped.val.length < 2 ^ 30) (messages : Messages)
    (w) (ew : c.work = some w) (answer relay ended) (e1 : seed_engine.relay.Relay.round w.relay messages = .ok (answer, relay))
    (e2 : seed_engine.relay.Relay.ended relay = .ok ended) :
    Coordinator.batch c messages ⦃ r c' => match answer with
      | .Ok replies => if ended ∧ Board.Knows { board c with work := some { w with relay } } (bytes relay.g.val) then
          r = .Err .Used ∧ Becomes c c' (Board.fail c { board c with work := some { w with relay } } false)
        else r = .Ok (replies, ended) ∧ Becomes c c' { board c with work := some { w with relay } }
      | .Err e => r = .Err e ∧ Becomes c c' (Board.fail c { board c with work := some { w with relay } } ended) ⦄ := by
  have fw := hc.work w ew
  have fd : FitCoordinator { c with work := some { w with relay } } := { hc with work := by rintro _ ⟨⟩; exact { fw with } }
  unfold Coordinator.batch
  rcases answer with replies | why
  · simp only [ew, e1, e2, bind_tc_ok, uncurry_apply_pair, seed_engine.relay.Relay.digest]
    refine spec_bind (knows_spec _ relay.g) fun b hb => ?_
    change _ ↔ Board.Knows { board c with work := some { w with relay } } _ at hb
    simp only [← hb, Bool.and_eq_true]
    split
    · exact spec_bind (fail_spec { c with work := none } false { hc with work := by simp } h (by rintro _ ⟨⟩)) fun d ⟨a, b, k⟩ =>
        (spec_ok _).mpr ⟨rfl, a, b, k⟩
    · exact (spec_ok _).2 ⟨rfl, same_refl c, fd, rfl⟩
  · simp only [ew, e1, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (fail_spec _ ended fd h (by rintro _ ⟨⟩; exact e2)) fun d ⟨a, b, k⟩ => (spec_ok _).mpr ⟨rfl, a, b, k⟩

end Hosting
end Refine.Serac.Proof.Coord
