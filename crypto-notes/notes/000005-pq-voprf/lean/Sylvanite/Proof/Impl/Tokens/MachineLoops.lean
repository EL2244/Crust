import Sylvanite.Proof.Impl.Tokens.Accept
/-! The loops of machine.rs. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

/-- A loop over the indices below `n` whose state has the property `P i` before index `i`. -/
theorem for_spec {σ β} (n : ℕ) (idx : σ → Usize) (P : ℕ → σ → Prop) (Q : β → Prop)
    (body : σ → Result (ControlFlow σ β)) (s₀ : σ) (h0 : P (idx s₀).val s₀)
    (h : ∀ s, P (idx s).val s → body s ⦃ r => match r with
      | .cont s' => (idx s).val < n ∧ (idx s').val = (idx s).val + 1 ∧ P (idx s').val s'
      | .done b => Q b ⦄) : loop body s₀ ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun s => n - (idx s).val) (fun s => P (idx s).val s) _ _ _ _ h0
  intro s hs
  apply WP.spec_mono (h s hs)
  rintro (s' | b) hr
  · exact ⟨hr.2.2, by have := hr.1; have := hr.2.1; omega⟩
  · exact hr

theorem take_succ' {α} {l : List α} {i j : ℕ} (h : i < l.length) (e : j = i + 1) : l.take j = l.take i ++ [l[i]] := by
  rw [e, List.take_succ_eq_append_getElem h]

@[step] theorem marked_spec (d : Slice U64) (n i : Usize) (x : U64) :
    machine.marked d n i x ⦃ r => r.val.map (·.val) = marked (d.val.map (·.val)) n.val i.val x.val ⦄ := by
  apply for_spec n.val Prod.snd (fun j s => j ≤ n.val ∧ s.1.length = j ∧
    s.1.val.map (·.val) = marked (d.val.map (·.val)) j i.val x.val) _ _ _ (by simp [marked])
  rintro ⟨o, j⟩ ⟨h0, h1, h2⟩
  unfold machine.marked_loop.body
  dsimp only at *
  have e : marked (d.val.map (·.val)) (j.val + 1) i.val x.val =
      o.val.map (·.val) ++ [if j.val = i.val then x.val else (d.val.map (·.val)).getD j.val 0] := by
    simp only [h2, marked, List.range_succ, List.map_append, List.map_singleton]
  split
  · split
    · step*
      refine ⟨by scalar_tac, i1_post, by scalar_tac, by scalar_tac, ?_⟩
      rw [i1_post, e, if_pos (by scalar_tac), out1_post]; simp
    · split <;> step* <;> refine ⟨by scalar_tac, i2_post, by scalar_tac, by scalar_tac, ?_⟩ <;>
        rw [i2_post, e, if_neg (by scalar_tac), out1_post]
      · have : j.val < d.val.length := by scalar_tac
        simp [*]
      · have : d.val.length ≤ j.val := by scalar_tac
        simp [*]
  · simp only [WP.spec_ok]; rwa [show j.val = n.val by scalar_tac] at h2

theorem pick_snoc {N A} (k p) (l : List (Cred N A)) (x) : pick k p (l ++ [x]) =
    if ¬ p.Live k x then pick k p l else
    if (pick k p l).1 = none ∧ p.Takes x then (some x, (pick k p l).2) else ((pick k p l).1, (pick k p l).2 ++ [x]) := by
  induction l with
  | nil => by_cases a : p.Live k x <;> by_cases b : p.Takes x <;> simp [pick, a, b]
  | cons y ys ih =>
    simp only [List.cons_append, pick, ih]
    by_cases a : p.Live k x <;> by_cases b : p.Live k y <;> by_cases c : p.Takes y <;> simp [a, b, c, List.filter_append]
    split <;> rfl

theorem pick_mem {N A} (k p) (l : List (Cred N A)) :
    (∀ x ∈ (pick k p l).1, x ∈ l) ∧ (pick k p l).2.Sublist l := by
  induction l with
  | nil => simp [pick]
  | cons y ys ih =>
    simp only [pick]
    split_ifs
    · exact ⟨by simp, List.filter_sublist.cons _⟩
    · exact ⟨fun x h => .tail _ (ih.1 x h), ih.2.cons_cons _⟩
    · exact ⟨fun x h => .tail _ (ih.1 x h), ih.2.cons _⟩

theorem live_spec (c p x) : machine.live c p x ⦃ r => r = true ↔ (planV p).Live c.kind.value.val (credV x) ⦄ := by
  unfold machine.live
  simp only [Plan.Live, credV, credOf, tokenV, planV]
  split
  · simp_all
  · simp only [WP.spec_ok]; constructor; nofun; intro h; scalar_tac

theorem fit_spec (p x) : machine.fit p x ⦃ r => r = true ↔ (planV p).Fit (credV x) ⦄ := by
  unfold machine.fit
  simp only [Plan.Fit, credV, credOf, tokenV, planV]
  step*
  all_goals simp_all

theorem takes_spec (p x) : machine.takes p x ⦃ r => r = true ↔ (planV p).Takes (credV x) ⦄ := by
  have e : x.ends < p.till ↔ (credV x).ends < (planV p).till := by simp only [credV, credOf, planV]; scalar_tac
  unfold machine.takes Plan.Takes
  rw [← e]
  split
  · exact WP.spec_mono (fit_spec p x) fun r h => by simp [h, ‹x.ends < p.till›]
  · simp [‹¬ x.ends < p.till›]

theorem pick_spec (c : accept.Config) (p : machine.Plan) (l : Slice record.Held) :
    machine.pick c p l ⦃ q => (q.1.map credV, q.2.val.map credV) = pick c.kind.value.val (planV p) (l.val.map credV) ⦄ := by
  have h1 := live_spec c p
  have h2 := takes_spec p
  apply for_spec (σ := Option record.Held × alloc.vec.Vec record.Held × Usize) l.length (fun s => s.2.2)
    (fun i s => s.2.1.length ≤ i ∧
      (s.1.map credV, s.2.1.val.map credV) = pick c.kind.value.val (planV p) ((l.val.take i).map credV))
      _ _ _ (by simp [pick])
  rintro ⟨f, o, i⟩ ⟨a, b⟩
  unfold machine.pick_loop.body
  dsimp only at *
  split
  · step as ⟨x, hx⟩
    have hi : i.val < l.val.length := by scalar_tac
    have e := fun j hj => (congrArg (fun t => pick c.kind.value.val (planV p) (t.map credV)) (take_succ' (j := j) hi hj)).trans
      (by rw [List.map_append, List.map_singleton, pick_snoc, ← b, ← hx])
    step with h1 as ⟨v, hv⟩
    clear hx b h1
    simp only [clone_cred, bind_tc_ok]
    have push : ¬ (f = none ∧ (planV p).Takes (credV x)) → v = true → ∀ (z : alloc.vec.Vec record.Held) (j : Usize),
        z.val = o.val ++ [x] → j.val = i.val + 1 → i.val < l.length ∧ j.val = i.val + 1 ∧ z.length ≤ j.val ∧
          (f.map credV, z.val.map credV) = pick c.kind.value.val (planV p) ((l.val.take j.val).map credV) := by
      intro n t z j hz hj
      refine ⟨hi, hj, by scalar_tac, ?_⟩
      rw [e _ hj, if_neg (not_not.2 (hv.1 t)), if_neg (by simpa using n), hz]; simp
    split
    · by_cases hf : f.isNone = true
      · obtain rfl : f = none := by simpa using hf
        simp only [core.option.Option.is_none, Option.isNone_none, if_true, bind_assoc]
        step with h2 as ⟨w, hw⟩
        split
        · step as ⟨j, hj⟩
          refine ⟨hi, hj, by scalar_tac, ?_⟩
          rw [e _ hj, if_neg (not_not.2 (hv.1 ‹_›)), if_pos ⟨rfl, hw.1 ‹_›⟩]; rfl
        · simp only [bind_assoc]
          step as ⟨z, hz⟩
          step as ⟨j, hj⟩
          exact push (fun h => ‹¬ w = true› (hw.2 h.2)) ‹_› z j hz hj
      · rw [if_neg hf]
        simp only [bind_assoc]
        step as ⟨z, hz⟩
        step as ⟨j, hj⟩
        exact push (fun h => hf (h.1 ▸ rfl)) ‹_› z j hz hj
    · step as ⟨j, hj⟩
      refine ⟨hi, hj, by scalar_tac, ?_⟩
      rw [e _ hj, if_pos (mt hv.2 ‹_›)]
  · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by scalar_tac)] at b

theorem others_spec (c : accept.Config) (p : machine.Plan) (l : Slice record.Held) :
    machine.others c p l ⦃ r => r.val.map credV = others c.kind.value.val (planV p) (l.val.map credV) ⦄ := by
  have st : ∀ x, machine.stays c p x ⦃ r => r = true ↔
      (planV p).Live c.kind.value.val (credV x) ∧ ((credV x).ends < (planV p).till ∨ ¬ (planV p).Fit (credV x)) ⦄ := fun x => by
    have e : x.ends < p.till ↔ (credV x).ends < (planV p).till := by simp only [credV, credOf, planV]; scalar_tac
    unfold machine.stays
    step with live_spec as ⟨b, hb⟩
    split
    · rw [← hb, ← e]
      split
      · simp [‹b = true›, ‹x.ends < p.till›]
      · step with fit_spec as ⟨b1, h1⟩; rw [← h1]; simp [‹b = true›, ‹¬ x.ends < p.till›]
    · rw [← hb]; simp [*]
  apply for_spec l.length Prod.snd (fun i s => s.1.length ≤ i ∧
    s.1.val.map credV = others c.kind.value.val (planV p) ((l.val.take i).map credV)) _ _ _ (by simp [others])
  rintro ⟨o, i⟩ ⟨h1, h2⟩
  unfold machine.others_loop.body
  dsimp only at *
  split
  · step as ⟨x, hx⟩
    have hi : i.val < l.val.length := by scalar_tac
    obtain rfl : x = l.val[i.val] := by simp [hx]
    step with st as ⟨b, hb⟩
    simp only [clone_cred, bind_tc_ok]
    split <;> step* <;> refine ⟨hi, i2_post, by scalar_tac, ?_⟩ <;>
      simp only [take_succ' hi i2_post, others, List.map_append, List.map_singleton, List.filter_append] at h2 ⊢
    · rw [List.filter_cons_of_pos (by exact decide_eq_true (hb.1 ‹_›)), ← h2]; simp [*]
    · rw [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact mt hb.2 ‹_›), ← h2]; simp
  · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by scalar_tac)] at h2

@[step] theorem key_text_spec (e : directory.Entry) (h : e.key.length ≤ 128) :
    machine.key_text e ⦃ r => vV r = keyText L (entryV e) ⦄ := by
  unfold machine.key_text
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  step as ⟨o1, ho1⟩
  have hl : machine.key_text_loop a o1 0#usize ⦃ r => r.length = num(digestBytes + 2) ∧ vV r = vV o1 ++ a.val.flatMap fun w => be 8 w.val ⦄ := by
    apply for_spec num(digestWords) Prod.snd (fun i s => i ≤ num(digestWords) ∧ s.1.length = 2 + 8 * i ∧
      vV s.1 = vV o1 ++ (a.val.take i).flatMap fun w => be 8 w.val) _ _ _ (by simp [*])
    rintro ⟨v, i⟩ ⟨h0, h1, h2⟩
    unfold machine.key_text_loop.body sylvanite_core.params.HW
    dsimp only at *
    rw [bind_tc_ok]
    split
    · step*
      have := congrArg List.length out1_post
      simp only [vV_eq, len_bytesV, List.length_append, be, List.length_map, List.length_reverse, List.length_range] at this
      refine ⟨by scalar_tac, i3_post, by scalar_tac, by scalar_tac, ?_⟩
      rw [take_succ' (by scalar_tac) i3_post, out1_post, h2, ← i2_post]; simp
    · simp only [WP.spec_ok]; rw [List.take_of_length_le (by scalar_tac)] at h2; exact ⟨by scalar_tac, h2⟩
  step with hl as ⟨o2, l2, ho2⟩
  step as ⟨o3, ho3⟩
  have := congrArg List.length ho3
  simp only [vV_eq, len_bytesV, List.length_append, be, List.length_map, List.length_reverse, List.length_range] at this
  apply WP.spec_mono (extend_spec _ o3 _ (fun _ _ => rfl) (by simp only [Slice.length, deref_val']; scalar_tac))
  intro r hr
  simp only [vV_eq] at *
  rw [hr, bytesV_app, ho3, ho2, ha, ho1, ho]
  simp [keyText, entryV, lib, bytesV, machine.KEY]

abbrev nV (l : List U64) : List ℕ := l.map (·.val)

@[step] theorem recent_spec (l : Slice U64) (now : U64) :
    machine.recent l now ⦃ r => nV r.val = recent (nV l.val) now.val ⦄ := by
  apply for_spec l.length Prod.snd (fun i s => s.1.length ≤ i ∧
    nV s.1.val = recent (nV (l.val.take i)) now.val) _ _ _ (by simp [recent])
  rintro ⟨o, i⟩ ⟨h1, h2⟩
  unfold machine.recent_loop.body
  dsimp only at *
  split
  · step as ⟨x, hx⟩
    have hi : i.val < l.val.length := by scalar_tac
    have e : ∀ j, j = i.val + 1 → recent (nV (l.val.take j)) now.val = nV o.val ++ recent [x.val] now.val := by
      intro j hj
      rw [take_succ' hi hj, h2, hx]
      simp only [recent, nV, List.map_append, List.filter_append, List.map_singleton]
    have s : ∀ a b : U64, (core.num.U64.saturating_sub a b).val = a.val - b.val := sat_sub
    simp only [lift, bind_tc_ok]
    have s1 := s x now
    split <;> simp only [bind_tc_ok] <;> split <;> step* <;>
      (refine ⟨by scalar_tac, i5_post, by scalar_tac, ?_⟩; rw [e _ i5_post])
    · have := s now x; simp only [recent, List.map_singleton]; rw [if_pos (by scalar_tac)]
      rw [List.filter_cons_of_pos (by simp; scalar_tac)]; simp [*]
    · have := s now x; simp only [recent, List.map_singleton]; rw [if_pos (by scalar_tac)]
      rw [List.filter_cons_of_neg (by simp; scalar_tac)]; simp
    · simp only [recent, List.map_singleton]; rw [if_neg (by scalar_tac)]; simp [*]
  · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by scalar_tac)] at h2

@[step] theorem without_spec (l : Slice U64) (t : U64) :
    machine.without l t ⦃ r => nV r.val = (nV l.val).erase t.val ⦄ := by
  apply for_spec l.length (fun s => s.2.2) (fun i s => s.1.length ≤ i ∧ (s.2.1 = true ↔ t.val ∈ nV (l.val.take i)) ∧
    nV s.1.val = (nV (l.val.take i)).erase t.val) _ _ _ (by simp)
  rintro ⟨o, f, i⟩ ⟨h1, h2, h3⟩
  unfold machine.without_loop.body
  dsimp only at *
  split
  · have hi : i.val < l.val.length := by scalar_tac
    have e : ∀ j, j = i.val + 1 → nV (l.val.take j) = nV (l.val.take i.val) ++ [l.val[i.val].val] := by
      intro j hj; rw [take_succ' hi hj]; simp only [List.map_append, List.map_singleton]
    generalize nV (l.val.take i.val) = z at *
    split <;> simp only [bind_assoc] <;> step as ⟨y, hx⟩
    · step*
      refine ⟨by scalar_tac, by assumption, by scalar_tac, ?_⟩
      rw [e _ (by assumption), List.erase_append, if_pos (h2.1 ‹_›), ← h3]
      exact ⟨by simp [h2.1 ‹_›], by simp [*]⟩
    · have hn : t.val ∉ z := fun h => ‹¬ f = true› (h2.2 h)
      rw [List.erase_of_not_mem hn] at h3
      split <;> step* <;> refine ⟨by scalar_tac, by assumption, by scalar_tac, ?_⟩ <;>
        rw [e _ (by assumption), List.erase_append, if_neg hn, ← hx]
      · rw [‹y = t›]; exact ⟨by simp, by simp [h3]⟩
      · have : y.val ≠ t.val := by scalar_tac
        exact ⟨by simp [hn, this.symm], by rw [← h3, x_post]; simp [this]⟩
  · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by scalar_tac)] at h3

@[step] theorem chunks_spec (b : S) : machine.chunks b ⦃ r => asV r.val = chunks (bytesV b.val) ⦄ := by
  apply for_spec (b.length / 32) Prod.snd (fun i s => i ≤ b.length / 32 ∧ s.1.length = i ∧
    asV s.1.val = (List.range i).map fun i => ((bytesV b.val).drop (32 * i)).take 32) _ _ _ (by simp [asV])
  rintro ⟨o, i⟩ ⟨h0, h1, h2⟩
  unfold machine.chunks_loop.body
  dsimp only at *
  step as ⟨n, hn⟩
  split
  · step*
    refine ⟨by scalar_tac, i5_post, by scalar_tac, by scalar_tac, ?_⟩
    rw [i5_post, List.range_succ, List.map_append, ← h2, out1_post]
    simp only [asV, List.map_append, List.map_singleton, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by scalar_tac), s1_post, List.slice, i4_post, i3_post]
    simp [bytesV, List.map_take, List.map_drop]
  · simp only [WP.spec_ok]; rw [h2, chunks, len_bytesV]; congr 2; scalar_tac

@[step] theorem token_spec (c p id n a) : machine.token c p id n a ⦃ r => r = ⟨c.kind.value, n, p.digest, id, a⟩ ⦄ := by
  simp [machine.token]

@[step] theorem inputs_spec (c : accept.Config) (p : machine.Plan) (e : directory.Entry) (ns : Slice (Array U8 32#usize))
    (i : Usize) (he : e.key.length ≤ 128) (h : (i.val + 1) * c.kind.outputs.val ≤ ns.length) :
    machine.inputs c p e ns i ⦃ r =>
      vsV r.val = (inputs (cfgV c) (planV p) (entryV e) (asV ns.val) i.val).map Inp.bytes ⦄ := by
  unfold machine.inputs
  step as ⟨id, hid⟩
  have h' : i.val * c.kind.outputs.val + c.kind.outputs.val ≤ ns.length := by rwa [add_mul, one_mul] at h
  apply for_spec c.kind.outputs.val Prod.snd (fun j s => j ≤ c.kind.outputs.val ∧ s.1.length = j ∧ vsV s.1.val =
    ((((asV ns.val).drop (i.val * c.kind.outputs.val)).take j).map (inp (cfgV c) (planV p) (entryV e))).map Inp.bytes)
    _ _ _ (by simp [vsV])
  rintro ⟨o, j⟩ ⟨h0, h1, h2⟩
  unfold machine.inputs_loop.body
  dsimp only at *
  split
  · step*
    refine ⟨by scalar_tac, j1_post, by scalar_tac, by scalar_tac, ?_⟩
    rw [take_succ' (by simp [asV]; scalar_tac) j1_post, List.map_append, List.map_append, ← h2, out1_post]
    simp only [vsV, List.map_append, List.map_singleton, v_post, t_post]
    simp [tokenV, Token.input, Inp.bytes, Inp.token, inp, cfgV, kindV, planV, L_sha, asV, *]
  · simp only [WP.spec_ok]; rw [h2, inputs]; congr 3; simp only [cfgV, kindV]; scalar_tac

theorem allParts_append (a b : List (Option Bytes)) :
    allParts (a ++ b) = (allParts a).bind fun x => (allParts b).map (x ++ ·) := by
  induction a with
  | nil => cases h : allParts b <;> simp [allParts, Except.bind, Except.map, h]
  | cons y ys ih =>
    cases y with
    | none => rfl
    | some t => simp only [List.cons_append, allParts, ih]; cases allParts ys <;> cases allParts b <;> rfl

@[step] theorem all_parts_spec (l : Slice (Option V)) :
    machine.all_parts l ⦃ r => resV (fun v => vsV v.val) r = allParts (l.val.map (Option.map vV)) ⦄ := by
  have hl : machine.all_parts_loop l (alloc.vec.Vec.new _) true 0#usize ⦃ p =>
      allParts (l.val.map (Option.map vV)) = if p.2 then .ok (vsV p.1.val) else .error .refused ⦄ := by
    apply for_spec (σ := alloc.vec.Vec V × Bool × Usize) l.length (fun s => s.2.2) (fun i s => s.1.length ≤ i ∧
      allParts ((l.val.take i).map (Option.map vV)) = if s.2.1 then .ok (vsV s.1.val) else .error .refused)
      _ _ _ (by simp [allParts, vsV])
    rintro ⟨o, ok, i⟩ ⟨h1, h2⟩
    unfold machine.all_parts_loop.body
    dsimp only at *
    split
    · rw [if_pos ‹_›] at h2
      split
      · step as ⟨x, hx⟩
        have hi : i.val < l.val.length := by scalar_tac
        cases x <;> simp only [clone_vec, bind_tc_ok] <;> step* <;> refine ⟨by scalar_tac, i2_post, by scalar_tac, ?_⟩ <;>
          rw [take_succ' hi i2_post, List.map_append, ← hx, allParts_append, h2]
        · rfl
        · simp [allParts, Except.bind, Except.map, vsV, x_post]
      · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by scalar_tac)] at h2
    · rw [if_neg ‹_›] at h2
      simp only [WP.spec_ok]
      rw [← List.take_append_drop i.val l.val, List.map_append, allParts_append, h2]; rfl
  unfold machine.all_parts
  apply WP.spec_bind hl
  rintro ⟨o, ok⟩ h
  dsimp only at h ⊢
  rw [h]; split <;> simp [resV, errV, *]

@[step] theorem signed_spec (c : accept.Config) (p : machine.Plan) (e : directory.Entry) (ns : Slice (Array U8 32#usize))
    (ys : Slice (Array U8 num(digestBytes)#usize)) (he : e.key.length ≤ 128) :
    machine.signed c p e ns ys ⦃ r => r.val.map credV = signed (cfgV c) (planV p) (entryV e) (asV ns.val) (asV ys.val) ⦄ := by
  unfold machine.signed
  step as ⟨id, hid⟩
  apply for_spec ns.length Prod.snd (fun j s => s.1.length = j ∧ j ≤ ns.length ∧ j ≤ ys.length ∧ s.1.val.map credV =
    (signed (cfgV c) (planV p) (entryV e) (asV ns.val) (asV ys.val)).take j) _ _ _ (by simp)
  rintro ⟨o, j⟩ ⟨h1, ha, hb, h2⟩
  unfold machine.signed_loop.body
  dsimp only at *
  split
  · split
    · step*
      refine ⟨by scalar_tac, j1_post, by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
      rw [take_succ' (by simp [signed, asV]; scalar_tac) j1_post, ← h2, out1_post]
      simp [signed, credV, credOf, tokenV, inp, cfgV, kindV, planV, L_sha, asV, show (entryV e).na = e.not_after.val from rfl, *]
    · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by simp [signed, asV]; scalar_tac)] at h2
  · simp only [WP.spec_ok]; rwa [List.take_of_length_le (by simp [signed, asV]; scalar_tac)] at h2

@[step] theorem append_spec (out : alloc.vec.Vec record.Held) (l : Slice record.Held) (k : Usize)
    (h : out.length + l.length ≤ 2 ^ 20) : machine.append out l k ⦃ r => r.val = out.val ++ l.val.drop k.val ⦄ := by
  apply for_spec l.length Prod.snd (fun j s => k.val ≤ j ∧ s.1.length = out.length + (j - k.val) ∧
    s.1.val = out.val ++ (l.val.drop k.val).take (j - k.val)) _ _ _ (by simp)
  rintro ⟨o, j⟩ ⟨h0, h1, h3⟩
  unfold machine.append_loop.body
  dsimp only at *
  split
  · simp only [clone_cred, bind_tc_ok]
    step*
    refine ⟨by scalar_tac, i2_post, by scalar_tac, by scalar_tac, ?_⟩
    rw [take_succ' (i := j.val - k.val) (by simp; scalar_tac) (by scalar_tac), out1_post, h3]
    simp [*]
  · simp only [WP.spec_ok]
    rw [h3, List.take_of_length_le (by simp; scalar_tac)]

@[step] theorem add_spec (held : alloc.vec.Vec record.Held) (got : Slice record.Held)
    (h : held.length ≤ 1024) (hg : got.length ≤ 1024) : machine.add held got ⦃ r =>
      r.val = (held.val ++ got.val).drop ((held.val ++ got.val).length - 1024) ⦄ := by
  unfold machine.add
  step as ⟨all, ha⟩
  have s : (core.num.Usize.saturating_sub all.len record.MAX_HELD).val = all.length - 1024 := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    have : all.len.bv.toNat = all.length := by scalar_tac
    have e : record.MAX_HELD.bv.toNat = 1024 := k_held
    rw [this, e, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) (this ▸ all.len.bv.isLt))]; omega
  have : all.length ≤ 2048 := by simp [ha]; scalar_tac
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (append_spec _ _ _ (by simp; scalar_tac))
  intro r hr
  rw [hr, s, deref_val']; simp [ha]

end Sylvanite.Impl.Tok.Cl
