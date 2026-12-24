import Caller.Relay
/-! What the tests give when they pass, and that their public replies do not depend on the bytes of secrets. -/
namespace Threshold.Caller
open Lang CCode Classical

/-- The parts of a task. -/
structure Parts (x : Args) (k : Task) : Prop where
  entry : x.entry ∈ [1, 2, 3, 4]
  secret : ∃ s, secret (mark x) x.priv = some s ∧ k.ek = s.ek ∧ k.sk = s.sk ∧ s.index = x.byte fMe ∧ s.text = x.at fText
  own : if x.entry ∈ [1, 4] then ∃ n t r, k.own = some (n, t, r) ∧ x.text = some t ∧ x.desc = some r ∧ described x.number t r = some n else k.own = none
  other : if x.entry ∈ [3, 4] then ∃ n t r, k.other = some (n, t, r) ∧ x.text' = some t ∧ x.desc' = some r ∧ described x.other t r = some n else k.other = none
theorem mine_some {x : Args} {ek y} (h : mine x ek = some y) : ∃ n t r, y = (n, t, r) ∧ x.text = some t ∧ x.desc = some r ∧ described x.number t r = some n := by
  simp only [mine, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, h1, r, h2, n, h3, _, _, rfl⟩ := h
  exact ⟨n, t, r, rfl, h1, h2, h3⟩
theorem theirs_some {x : Args} {ek m y} (h : theirs x ek m = some y) : ∃ n t r, y = (n, t, r) ∧ x.text' = some t ∧ x.desc' = some r ∧ described x.other t r = some n := by
  simp only [theirs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, h1, r, h2, n, h3, _, _, rfl⟩ := h
  exact ⟨n, t, r, rfl, h1, h2, h3⟩
theorem task_parts {x : Args} {k : Task} (h : task x = some k) : Parts x k := by
  simp only [task, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨-, he, -⟩, s, hs, _, ⟨h1, h2⟩, y, h, rfl⟩ := h
  by_cases e2 : x.entry = 2
  · rw [if_pos e2] at h; cases h
    exact ⟨he, ⟨s, hs, rfl, rfl, h1, h2⟩, by simp [e2], by simp [e2]⟩
  rw [if_neg e2] at h
  simp only [sides, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, -, n, -, _, -, a, ha, b, hb, rfl⟩ := h
  refine ⟨he, ⟨s, hs, rfl, rfl, h1, h2⟩, ?_, ?_⟩
  · split at ha
    · next e => cases ha; simp [e]
    · next e =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨n, t, r, rfl, k⟩ := mine_some hy
      rw [if_pos (by simp at he ⊢; omega)]; exact ⟨n, t, r, rfl, k⟩
  · split at hb
    · next e => cases hb; simp [e]
    · next e =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨n, t, r, rfl, k⟩ := theirs_some hy
      rw [if_pos (by simp at he ⊢; omega)]; exact ⟨n, t, r, rfl, k⟩
theorem Parts.line {x : Args} {k : Task} (h : Parts x k) (e : x.entry ≠ 2) : line x k = lineAt x := by
  have a := h.own; have b := h.other; have c := h.entry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at c
  unfold Caller.line lineAt namedAt Named.line
  rcases c with c | c | c | c <;> simp only [c, List.mem_cons, List.not_mem_nil] at a b e ⊢ <;> simp only [Nat.reduceEqDiff, or_false, false_or, if_true, if_false, reduceIte, or_self, true_or, or_true] at a b ⊢
  · obtain ⟨n, t, r, a, a1, a2, -⟩ := a; simp [a, b, a1, a2, markedOf, hashOf]
  · exact absurd rfl e
  · obtain ⟨n, t, r, b, a1, a2, -⟩ := b; simp [a, b, a1, a2, markedOf, hashOf]
  · obtain ⟨n, t, r, a, a1, a2, -⟩ := a; obtain ⟨n, t, r, b, b1, b2, -⟩ := b; simp [a, b, a1, a2, b1, b2, markedOf, hashOf]
theorem length_markedOf (x : Args) (o : Side) : (markedOf x o).length = 64 := by cases o <;> simp [markedOf, marked, length_sha3]
theorem length_shape {x : Args} {k c h} (e : shape x k c = some h) : h.length = 9 := by
  simp only [shape] at e; split at e
  · cases e; rfl
  all_goals split at e <;> cases e; rfl
/-- A start that orders a call: after the approval of the line, on the strings of secret file, key file and descriptions. -/
theorem start_calls {x : Args} {r : Bytes × Bytes} (h : start x = some r) (h1 : r.1.head? = some 1) : ∃ k s, task x = some k ∧
    (x.entry ≠ 2 → x.at fYes = sha3 (lineAt x)) ∧ (if x.entry ∈ [2, 3] then stored x (x.inp.take 64) x.msg x.coins else some ([x.byte fMe], [])) = some s ∧
    r.1.drop 138 = k.ek ++ s.1 ++ descOf k.own ++ descOf k.other ∧ r.2 = k.sk ++ s.2 := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  split at h
  · cases h; cases h1
  · next c =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, s, hs, y, hy, _, -, rfl⟩ := h
    refine ⟨k, s, hk, fun e => (task_parts hk).line e ▸ Classical.not_not.1 fun n => c ⟨e, n⟩, hs, ?_, rfl⟩
    exact List.drop_left' (by simp [length_markedOf, length_shape hy])

/-- x and y differ in the bytes of secrets only. -/
structure Alike (x y : Args) : Prop where
  same : y.pub = x.pub ∧ y.inp = x.inp ∧ y.msg = x.msg
  secret : (secret (mark x) y.priv).map (fun s => (s.ek, s.index, s.text)) = (secret (mark x) x.priv).map fun s => (s.ek, s.index, s.text)
  share : (stored x (x.inp.take 64) x.msg y.coins).map (·.1) = (stored x (x.inp.take 64) x.msg x.coins).map (·.1)
theorem Alike.start {x y : Args} (h : Alike x y) : (start y).map (·.1) = (start x).map (·.1) := by
  obtain ⟨p, i, m, a, b⟩ := x
  obtain ⟨_, _, _, c, d⟩ := y
  obtain ⟨⟨rfl, rfl, rfl⟩, h1, h2⟩ := h
  generalize hx : (⟨_, _, _, a, b⟩ : Args) = x at *
  generalize hy : (⟨_, _, _, c, d⟩ : Args) = y at *
  have e1 : y.pub = x.pub ∧ y.inp = x.inp ∧ y.msg = x.msg ∧ y.entry = x.entry ∧ mark y = mark x ∧ y.at = x.at ∧ y.byte = x.byte ∧ sides y = sides x ∧
      markedOf y = markedOf x ∧ stored y = stored x := by subst hx hy; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e2 : ∀ k z, line y { k with sk := z } = line x k := by subst hx hy; exact fun _ _ => rfl
  have e3 : ∀ k z, shape y { k with sk := z } = shape x k := by subst hx hy; exact fun _ _ => rfl
  clear hx hy
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := e1
  have t : ∃ z, task y = (task x).map fun k => { k with sk := z } := by
    simp only [task, f1, f2, f4, f5, f6, f7, f8]
    cases u : Caller.secret (mark x) x.priv <;> cases v : Caller.secret (mark x) y.priv <;> rw [u, v] at h1
    · exact ⟨[], by simp⟩
    · cases h1
    · cases h1
    · next s s' =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      refine ⟨s'.sk, ?_⟩
      simp only [Option.bind_eq_bind, Option.bind_some, h1, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some]
  obtain ⟨z, t⟩ := t
  simp only [Caller.start, t]
  cases task x with
  | none => rfl
  | some k =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, e2 k z, e3 k z, f1, f2, f3, f4, f6, f7, f9, f10]
    split
    · rfl
    · rw [Option.map_bind, Option.map_bind]
      refine congrArg _ (funext fun _ => ?_)
      simp only [Function.comp_def]
      split
      · cases u : stored x (x.inp.take 64) x.msg x.coins <;> cases v : stored x (x.inp.take 64) x.msg y.coins <;> rw [u, v] at h2
        · rfl
        · cases h2
        · cases h2
        · simp only [Option.map_some, Option.some.injEq] at h2
          simp only [Option.bind_some, h2, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some]
      · simp only [Option.bind_some, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some]

theorem stored_sealed {x : Args} {name want p s : Bytes} (hp : p.length = FP) : stored x name want (sealed (some (mark x)) (p ++ s)) =
    if s.length = FS then (stored x name want (sealed (some (mark x)) (p ++ List.replicate FS 0))).map fun _ => (p, s) else none := by
  simp only [stored, opened_sealed, List.length_append, hp, List.length_replicate, if_true]
  by_cases h : s.length = FS
  · simp only [h, if_true, Option.bind_eq_bind, Option.bind_some, List.take_left' hp, List.drop_left' hp, Option.map_bind, Function.comp_def,
      Option.pure_def, Option.map_some]
  · rw [if_neg (by omega), if_neg h]; rfl
theorem stored_none {x : Args} {name want f : Bytes} (h : opened (some (mark x)) (FP + FS) f = none) : stored x name want f = none := by
  simp only [stored, h]; rfl

theorem mem_members {A : Bytes} {i : Nat} : i ∈ members A ↔ i < 128 ∧ (A.getD (i / 8) 0).testBit (i % 8) := by simp [members]
/-- A request that orders a call: begin only with the own bit set and the values for the operator; else the own bit is clear. -/
theorem request_calls {x : Args} {r : Bytes × Bytes} (h : request x = some r) (e : x.entry = 7) :
    let A := members (cut x.msg 16 16)
    x.byte fLive = 1 ∧ 32 ≤ x.n ∧ 65 ≤ x.m ∧ if x.byte fMe ∈ A then r.1 = 2 :: sha3 (x.msg.drop (x.n + 64)) ++ sha3 (x.at fPk) ++ indices A
      else r.1.head? = some 1 ∨ r.1.head? = some 3 := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, e, if_true, Nat.reduceEqDiff, if_false, true_and, false_and, or_false] at h
  obtain ⟨_, ⟨-, -, h1, -, h2, h3, -⟩, h⟩ := h
  refine ⟨h3, h2, h1, ?_⟩
  have k : r.1 = [1] ∧ x.byte fMe ∉ members (cut x.msg 16 16) ∨ r.1 = (if x.byte fMe ∈ members (cut x.msg 16 16) then 2 else 3) ::
      sha3 (x.msg.drop (x.n + 64)) ++ sha3 (x.at fPk) ++ if members (cut x.msg 16 16) = [] then str "-" else indices (members (cut x.msg 16 16)) := by
    split at h
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h; exact .inr rfl
    · cases h; split
      · exact .inr rfl
      · next c => exact .inl ⟨rfl, c⟩
  split
  · next m =>
    rcases k with k | k
    · exact absurd m k.2
    · rw [k, if_pos m, if_neg (List.ne_nil_of_mem m)]
  · next m =>
    rcases k with k | k
    · exact .inl (by rw [k.1]; rfl)
    · exact .inr (by rw [k, if_neg m]; rfl)
theorem frame_order {x : Args} {r : Bytes × Bytes} (h : frame x = some r) : r.1.head? = some (order x) := by
  simp only [frame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h; rfl
theorem order_five {x : Args} (h : order x = 5) : x.entry = 7 := by
  simp only [order] at h; repeat' split at h
  all_goals first | assumption | cases h
theorem order_six {x : Args} (h : order x = 6) : x.byte fLive = 1 ∧ x.entry ∈ [5, 6, 8, 9, 10, 11] := by
  simp only [order] at h; repeat' split at h
  all_goals first | cases h | skip
  next a _ b => exact ⟨Classical.not_not.1 fun n => a (.inl n), b.2⟩
end Threshold.Caller
