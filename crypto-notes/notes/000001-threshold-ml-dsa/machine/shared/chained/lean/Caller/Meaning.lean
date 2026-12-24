import Caller.Relay
/-! What the tests give when they pass, and that their public replies do not depend on the bytes of secrets. -/
namespace Threshold.Caller
open Lang CCode Classical

/-- The parts of a task. -/
structure Parts (x : Args) (k : Task) : Prop where
  entry : x.entry ∈ [1, 2, 3, 4]
  task : x.entry ≠ 1 → 68 + x.inp.getD 67 0 ≤ x.inp.length
  secret : secret (mark x) x.priv = some k.s
  own : if x.entry ∈ [1, 4] then ∃ t r, k.own = some (t, r) ∧ x.text = some t ∧ x.desc = some r ∧ Described x.own r else k.own = none
  other : if x.entry ∈ [3, 4] then ∃ t r, k.other = some (t, r) ∧ x.text' = some t ∧ x.desc' = some r ∧ Described x.other r else k.other = none
theorem task_parts {x : Args} {k : Task} (h : task x = some k) : Parts x k := by
  simp only [task, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨-, he, hl⟩, s, hs, y, h, rfl⟩ := h
  have hl := fun e => (hl e).2
  by_cases e2 : x.entry = 2
  · rw [if_pos e2] at h; cases h
    exact ⟨he, hl, hs, by simp [e2], by simp [e2]⟩
  rw [if_neg e2] at h
  simp only [sides, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, ht, n, -, _, -, a, ha, b, hb, _, -, rfl⟩ := h
  refine ⟨he, hl, hs, ?_, ?_⟩
  · split at ha
    · next e => cases ha; simp [e]
    · next e =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
      simp only [mine, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at hy
      obtain ⟨r, h1, _, h2, rfl⟩ := hy
      rw [if_pos (by simp at he ⊢; omega)]; exact ⟨t, r, rfl, ht, h1, h2.1⟩
  · split at hb
    · next e => cases hb; simp [e]
    · next e =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb
      simp only [theirs, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at hy
      obtain ⟨t, h1, r, h2, _, -, _, h3, rfl⟩ := hy
      rw [if_pos (by simp at he ⊢; omega)]; exact ⟨t, r, rfl, h1, h2, h3.1⟩
theorem Parts.line {x : Args} {k : Task} (h : Parts x k) (e : x.entry ≠ 2) : line x k = lineAt x := by
  have a := h.own; have b := h.other; have c := h.entry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at c
  unfold Caller.line lineAt namedAt Named.line
  rcases c with c | c | c | c <;> simp only [c, List.mem_cons, List.not_mem_nil] at a b e ⊢ <;> simp only [Nat.reduceEqDiff, or_false, false_or, if_true, if_false, reduceIte, or_self, true_or, or_true] at a b ⊢
  · obtain ⟨t, r, a, a1, a2, -⟩ := a; simp [a, b, a1, a2, markedOf, hashOf]
  · exact absurd rfl e
  · obtain ⟨t, r, b, a1, a2, -⟩ := b; simp [a, b, a1, a2, markedOf, hashOf]
  · obtain ⟨t, r, a, a1, a2, -⟩ := a; obtain ⟨t, r, b, b1, b2, -⟩ := b; simp [a, b, a1, a2, b1, b2, markedOf, hashOf]
theorem length_markedOf (x : Args) (o : Side) : (markedOf x o).length = 64 := by cases o <;> simp [markedOf, marked, length_sha3]
theorem shape_some {x : Args} {k c h} (e : shape x k c = some h) : h.length = 9 ∧
    (x.entry = 2 → h.getD 7 0 = if x.inp.getD 65 0 = 0 then x.inp.getD 67 0 else x.inp.getD 66 0) ∧ (x.entry = 2 → h.getD 7 0 ≤ x.inp.getD 67 0) := by
  simp only [shape, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨g, e, _, -, rfl⟩ := e
  split at e
  · next c => cases e; simp [c]
  · split at e <;> cases e
    next d => exact ⟨rfl, fun _ => (if_neg (by have := d.2.2.1; omega)).symm, fun _ => d.2.2.2.1⟩
  · next c => split at e <;> cases e; simp [c]
  · next c _ => cases e; exact ⟨rfl, fun y => absurd y c, fun y => absurd y c⟩
theorem length_indices {l : List Nat} (h : ∀ v ∈ l, v < 256) : (indices l).length ≤ 4 * l.length := by
  have d : ∀ v < 256, (dec v).length ≤ 3 := by decide +kernel
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := ih fun v m => h v (List.mem_cons_of_mem _ m)
    have := d a (h a List.mem_cons_self)
    cases l with
    | nil => simp [indices, join, List.intercalate]; omega
    | cons b l => simp [indices, join, List.intercalate, str] at *; omega
/-- A start that orders a call: after the approval of the line, on the strings of secret file, key file and descriptions. -/
theorem start_calls {x : Args} {r : Bytes × Bytes} (ok : x.Ok) (h : start x = some r) (h1 : r.1.head? = some 1) : ∃ k s, task x = some k ∧
    (x.entry ≠ 2 → x.at fYes = sha3 (lineAt x)) ∧ (if x.entry ∈ [2, 3] then stored x k else some ([k.s.index], [])) = some s ∧
    message r.1 = k.s.ek ++ s.1 ++ descOf k.own ++ descOf k.other ∧ r.2 = k.s.sk ++ s.2 ∧ (x.entry = 2 → listed r.1 = indices (Moulin.signers x.inp)) := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  split at h
  · cases h; cases h1
  · next c =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, s, hs, y, hy, _, -, rfl⟩ := h
    have p := task_parts hk
    have t : k.s.text.length = 64 := by
      have := p.secret
      simp only [secret, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, opened] at this
      obtain ⟨b, e, _, -, z⟩ := this
      split at e <;> cases e
      next e => rw [← z]; exact length_cut (by rw [List.length_take]; have := e.1; omega)
    obtain ⟨s1, s2, s3⟩ := shape_some hy
    generalize hw : (if x.entry = 2 then indices (cut x.inp 68 (y.getD 7 0)) else []) = who
    have bi := (ok x.inp (by simp)).2
    have lw : who.length < 256 ^ 2 := by
      subst hw; split
      · next e =>
        have := length_indices (l := cut x.inp 68 (y.getD 7 0)) fun v m => bi v (List.mem_of_mem_drop (List.mem_of_mem_take m))
        have : (cut x.inp 68 (y.getD 7 0)).length ≤ y.getD 7 0 := List.length_take_le ..
        have := s3 e
        have : x.inp.getD 67 0 < 256 := by
          rw [List.getD_eq_getElem?_getD]; cases z : x.inp[67]? with
          | none => decide
          | some v => exact bi v (List.mem_of_getElem? z)
        omega
      · decide
    generalize hu : 1 :: k.s.index :: k.s.text ++ y ++ markedOf x k.own ++ markedOf x k.other = u
    have lu : u.length = 203 := by subst hu; simp [length_markedOf, s1, t]
    have n : ∀ v, num (cut (u ++ le 2 who.length ++ who ++ v) 203 2) = who.length := fun v => by
      rw [cut, List.append_assoc, List.append_assoc, List.drop_left' lu, List.take_left' length_le, num_le lw]
    refine ⟨k, s, hk, fun e => p.line e ▸ Classical.not_not.1 fun n => c ⟨e, n⟩, hs, ?_, rfl, fun e => ?_⟩
    · rw [message, n]; exact List.drop_left' (by simp [lu, length_le]; omega)
    · rw [listed, n, cut, List.append_assoc, List.drop_left' (by simp [lu, length_le]), List.take_left' rfl, ← hw, if_pos e, s2 e, Moulin.signers, Moulin.setOf]
      have := s3 e; rw [s2 e] at this
      split
      · rfl
      · next z => rw [if_neg z] at this; rw [List.take_take, Nat.min_eq_left this]; rfl

/-- x and y differ in the bytes of secrets only. -/
structure Alike (x y : Args) : Prop where
  same : y.pub = x.pub ∧ y.inp = x.inp ∧ y.msg = x.msg
  secret : (secret (mark x) y.priv).map (fun s => (s.ek, s.index, s.text)) = (secret (mark x) x.priv).map fun s => (s.ek, s.index, s.text)
  share : (opened none (FP + FS) y.coins).map (·.take FP) = (opened none (FP + FS) x.coins).map (·.take FP)
theorem Alike.start {x y : Args} (h : Alike x y) : (start y).map (·.1) = (start x).map (·.1) := by
  obtain ⟨p, i, m, a, b⟩ := x
  obtain ⟨_, _, _, c, d⟩ := y
  obtain ⟨⟨rfl, rfl, rfl⟩, h1, h2⟩ := h
  generalize hx : (⟨_, _, _, a, b⟩ : Args) = x at *
  generalize hy : (⟨_, _, _, c, d⟩ : Args) = y at *
  have e1 : y.pub = x.pub ∧ y.inp = x.inp ∧ y.entry = x.entry ∧ mark y = mark x ∧ y.at = x.at ∧ markedOf y = markedOf x := by
    subst hx hy; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e2 : ∀ (k : Task) z, line y { k with s := { k.s with sk := z } } = line x k := by subst hx hy; exact fun _ _ => rfl
  have e3 : ∀ (k : Task) z, shape y { k with s := { k.s with sk := z } } = shape x k := by subst hx hy; exact fun _ _ => rfl
  have e4 : ∀ (s : Secret) z, sides y { s with sk := z } = sides x s := by subst hx hy; exact fun _ _ => rfl
  clear hx hy
  obtain ⟨f1, f2, f4, f5, f6, f9⟩ := e1
  have t : ∃ z, task y = (task x).map fun k => { k with s := { k.s with sk := z } } := by
    simp only [task, f1, f2, f4, f5]
    cases u : Caller.secret (mark x) x.priv <;> cases v : Caller.secret (mark x) y.priv <;> rw [u, v] at h1
    · exact ⟨[], by simp⟩
    · cases h1
    · cases h1
    · next s s' =>
      obtain ⟨_, z, _, _⟩ := s'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      refine ⟨z, ?_⟩
      simp only [Option.bind_eq_bind, Option.bind_some, e4 s z, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some]
  obtain ⟨z, t⟩ := t
  simp only [Caller.start, t]
  cases task x with
  | none => rfl
  | some k =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, e2 k z, e3 k z, f1, f2, f4, f6, f9]
    split
    · rfl
    · rw [Option.map_bind, Option.map_bind]
      refine congrArg _ (funext fun _ => ?_)
      simp only [Function.comp_def]
      split
      · simp only [stored, f2, f6]
        cases u : opened none (FP + FS) x.coins <;> cases v : opened none (FP + FS) y.coins <;> rw [u, v] at h2
        · rfl
        · cases h2
        · cases h2
        · simp only [Option.map_some, Option.some.injEq] at h2
          simp only [Option.bind_eq_bind, Option.bind_some, h2, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some, Option.bind_assoc]
      · simp only [Option.bind_some, Option.map_bind, Option.pure_def, Function.comp_def, Option.map_some]
theorem stored_some {x : Args} {k s} (h : stored x k = some s) : ∃ b, opened none (FP + FS) x.coins = some b ∧ s = (b.take FP, b.drop FP) ∧
    (b.take FP).take 64 = x.inp.take 64 ∧ cut (b.take FP) (FP - 12) 8 = cut (x.at fHead) 2 8 ∧ (b.take FP).getD (FP - 1) 0 = k.s.index := by
  simp only [stored, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨b, h, _, c, rfl⟩ := h; exact ⟨b, h, rfl, c⟩
theorem request_calls {x : Args} {r : Bytes × Bytes} (h : request x = some r) : x.byte fLive = 1 ∧ r.1 = 2 :: sha3 x.msg ++ sha3 (x.at fPk) := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, h, rfl⟩ := h; exact ⟨h.2.2.1, rfl⟩
theorem frame_order {x : Args} {r : Bytes × Bytes} (h : frame x = some r) : r.1.head? = some (order x) := by
  simp only [frame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h; rfl
theorem order_six {x : Args} (h : order x = 6) : x.entry ∈ [5, 6, 8, 9, 10, 11] := by
  simp only [order] at h; repeat' split at h
  all_goals first | assumption | cases h
end Threshold.Caller
