import Caller.Witness
/-! The frames of the cases are within the rules, and the tests pass on them. -/
namespace Threshold.Caller.Witness
open Lang Moulin CCode Classical
variable {c : Case} {f : Frame} {x : Args}

theorem files_small (c : Case) : Small (secretFile c.d) ∧ Small (keyFile c) := by
  refine ⟨sealed_ok rfl (append_bytes (append_bytes (append_bytes (key_bytes (by rcases firsts c.d with e | e <;> omega)) (zeros_bytes _))
    (List.forall_mem_cons.2 ⟨by decide, sha3_bytes _⟩)) (zeros_bytes _)) ?_, ?_⟩
  · simp only [sealed, key, blank, List.length_append, List.length_replicate, List.length_cons, length_sha3, length_closing]; decide
  · unfold keyFile; split
    · refine sealed_ok rfl (append_bytes held_facts.2.1 (zeros_bytes _)) ?_
      simp only [sealed, held_facts.1, List.length_append, List.length_replicate, length_closing]; decide
    · exact ⟨by decide, nofun⟩
theorem named_at (s : Sees c x) (i : x.inp = c.inp) : namedAt x =
    ⟨c.e, c.d, c.o, c.inp, (text c.d, descr c.d), (text (3 - c.d), descr (3 - c.d)), if c.e = 1 then List.replicate 64 0 else keyHash x⟩ := by
  simp only [namedAt, s.head, s.party, s.files, i, Option.getD_some]
theorem kept (h : c.Ok) (s : Strings c f) : f.Kept W world := by
  obtain ⟨w1, w2, w3, -, w5, w6⟩ := s.who
  obtain ⟨f1, f2, f3, f4, f5⟩ := s.framed
  obtain ⟨t1, t2, t3, t4, t5⟩ := s.started
  obtain ⟨-, d, -, -, n, m⟩ := h.range
  have i : Small c.inp := ⟨by omega, h.bytes.1⟩
  have g : Small c.msg := ⟨by omega, h.bytes.2⟩
  have j : Small (c.inp ++ c.msg) := ⟨by rw [List.length_append]; omega, append_bytes i.2 g.2⟩
  have z : Small [] := ⟨by decide, nofun⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨s.asked.1.party.2.1.trans w2.symm, by rw [s.asked.1.party.2.2.2.1, w1]⟩, fun l => ⟨_, by rw [w3]; rfl, ?_, fun _ => ?_⟩,
    ⟨fun k q => by cases q; exact List.length_replicate, fun y q => ?_⟩, ⟨by rw [w5]; nofun, by rw [w6]; nofun⟩, fun e y => ?_⟩
  · simp only [Args.Ok, List.forall_mem_cons, f3, f4, f5]
    refine ⟨f1.size.2, ?_, j, ⟨by decide, zeros_bytes _⟩, z, nofun⟩
    rw [f2]; unfold frameTag; exact ⟨by rw [length_hmac]; decide, hmac_bytes _ _⟩
  · simp only [Args.Ok, List.forall_mem_cons, s.asked.2]; exact ⟨s.asked.1.size.2, z, j, z, z, nofun⟩
  · simp only [Args.Ok, List.forall_mem_cons, t2, t3, t4, t5]; exact ⟨t1.size.2, i, g, (files_small c).1, (files_small c).2, nofun⟩
  · rw [s.asked.1.head.2.2.1, ← s.inp]; exact (List.length_map ..).symm
  · rw [w1, h.rules.1 (s.asked.1.slot.1.symm.trans l)]; rfl
  · rw [s.asked.1.slot.2.2.2.1, task, cut, List.drop_replicate, List.take_replicate]; congr 1
  · rw [input_eq] at q; split at q <;> cases q; exact held_facts.1
  · generalize f.started W world = x at *
    have a := named_at t1 t2
    refine ⟨namedAt x, ?_, ?_, y, apart_self⟩ <;> rw [a]
    · refine ⟨t1.head.1 ▸ e, h.bytes.1, ?_⟩
      show ∀ v ∈ (if c.e = 1 then List.replicate 64 0 else keyHash x), v < 256
      split
      · exact zeros_bytes _
      · exact sha3_bytes _
    · exact ⟨fun _ => descr_world d, fun k => by rw [show Named.other _ = 3 - c.d from (h.rules.2 k).1]; exact descr_world (other_mem d),
        fun k => ⟨_, List.mem_cons_self, held_facts.2.2.1.trans (h.rules.2 (by rw [show c.e = 4 from k]; decide)).2.symm⟩⟩
theorem framed (h : c.Ok) (s : Strings c f) : ∃ r, frame f.framed = some r ∧ r.1.head? = some (order f.framed) := by
  obtain ⟨f1, f2, f3, f4, -⟩ := s.framed
  obtain ⟨-, -, -, -, n, m⟩ := h.range
  generalize f.framed = x at *
  refine ⟨_, by
    rw [frame, guard_pos ⟨⟨f1.size.1, by rw [f4]; rfl, by rw [f2]; exact length_hmac, by rw [f1.head.2.2.2.2]; decide,
      by rw [f3, f1.head.2.2.1, f1.head.2.2.2.1]; exact List.length_append, by rw [f1.head.2.2.1]; omega, by rw [f1.head.2.2.2.1]; omega,
      fun k => by rw [f1.clock.2.1] at k; cases k⟩, f2⟩]; rfl, rfl⟩

def side (d : Nat) : Side := some (naming d, text d, descr d)
def taskOf (c : Case) : Task := ⟨key (first c.d), List.replicate SK 0, if c.e ∈ [1, 4] then side c.d else none, if c.e ∈ [3, 4] then side (3 - c.d) else none⟩
/-- The task of a resharing: the name, three parties and the public key. -/
def moving : Bytes := nought ++ [0, 0, 0, 3, 0, 1, 2] ++ List.replicate PK 0
theorem moving_facts : moving.getD 67 0 = 3 ∧ moving.length = 71 + PK ∧ moving.take 64 = nought ∧ cut moving 71 PK = List.replicate PK 0 ∧ ∀ v ∈ moving, v < 256 :=
  ⟨by rw [moving, List.getD_eq_getElem?_getD, List.getElem?_append_left (by decide)]; decide, by simp only [moving, List.length_append, List.length_replicate]; rfl,
    by rw [moving, List.append_assoc]; exact List.take_left' rfl, by rw [moving, cut, List.drop_left' (by decide), List.take_replicate, Nat.min_self],
    append_bytes (by decide) (zeros_bytes _)⟩
theorem key_moving (i : x.inp = moving) : keyHash x = keyHashed := by rw [keyHash, i, moving_facts.1, moving_facts.2.2.2.1, keyHashed]
theorem mine_ok (d : c.d ∈ [1, 2]) (s : Sees c x) : mine x (key (first c.d)) = side c.d := by
  simp only [mine, s.files, s.party, described_ok d, Option.bind_eq_bind, Option.bind_some, own_naming, keys_descr]
  rw [guard_pos ⟨rfl, trivial⟩]; rfl
theorem theirs_ok (e : c.e = 3 ∧ c.d = 1 ∨ c.e = 4 ∧ c.d = 2) (o : c.o = 3 - c.d) (s : Sees c x) (i : x.inp = moving) :
    theirs x (key (first c.d)) (naming c.d) = side (3 - c.d) := by
  have d : 3 - c.d ∈ [1, 2] := by simp; omega
  have apart : ∀ a b, a ≠ b → key a ≠ key b := fun a b n k => n ((List.replicate_inj.1 k).2.resolve_left (by decide))
  simp only [theirs, s.files, s.head, o, described_ok d, Option.bind_eq_bind, Option.bind_some, own_naming, keys_descr, key_moving i, i, moving_facts, s.clock]
  rw [guard_pos]; · rfl
  rcases e with ⟨e, k⟩ | ⟨e, k⟩ <;> rw [e, k] <;>
    refine ⟨fun m => by obtain ⟨v, a, b⟩ := List.mem_map.1 m; exact apart _ _ (by simp [first] at a ⊢; omega) b, Nat.le_refl _, by decide, rfl, List.mem_cons_self, rfl⟩
theorem task_ok (d : c.d ∈ [1, 2]) (e : c.e = 1 ∧ c.d = 1 ∨ c.e = 2 ∧ x.inp.getD 67 0 = 3 ∧ x.inp.length = 71 ∨
    (c.e = 3 ∧ c.d = 1 ∨ c.e = 4 ∧ c.d = 2) ∧ c.o = 3 - c.d ∧ x.inp = moving) (s : Sees c x) (p : x.priv = secretFile c.d) : Caller.task x = some (taskOf c) := by
  have z : secret (mark x) x.priv = some ⟨key (first c.d), List.replicate SK 0, 0, sha3 (text c.d)⟩ := by
    rw [s.party.1, p, secretFile, secret_sealed (ek := key _) (mk := blank) List.length_replicate length_sha3 List.length_replicate, if_pos List.length_replicate]
  have y : c.e ≠ 2 → sides x (key (first c.d)) = some ((taskOf c).own, (taskOf c).other) := fun n => by
    simp only [sides, s.files, s.party, named_ok d, mine_ok d s, Option.bind_eq_bind, Option.bind_some, s.head, s.clock, taskOf]
    rcases e with ⟨e, k⟩ | ⟨e, -⟩ | ⟨e, o, i⟩
    · rw [guard_pos ⟨trivial, fun _ => by rw [k]; exact ⟨by decide, rfl⟩⟩, e]; rfl
    · exact absurd e n
    · rw [theirs_ok e o s i, guard_pos ⟨trivial, fun k => by omega⟩]
      rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
  have u : c.e ≠ 1 → x.inp.getD 67 0 ≤ 128 ∧ 68 + x.inp.getD 67 0 ≤ x.inp.length := fun n => by
    rcases e with e | e | ⟨-, -, i⟩
    · exact absurd e.1 n
    · omega
    · rw [i, moving_facts.1, moving_facts.2.1]; omega
  rw [s.party.1] at z
  simp only [Caller.task, z, Option.bind_eq_bind, Option.bind_some, s.head, s.party, s.size]
  rw [guard_pos ⟨trivial, by simp; omega, u⟩, Option.bind_some, guard_pos ⟨trivial, trivial⟩, Option.bind_some]
  split
  · next k => simp only [taskOf, k]; rfl
  · next k => rw [y k]; rfl
theorem stored_ok (s : Sees c x) (d : c.d = 1) (i : c.inp.take 64 = nought) : stored x nought (sha3 (held.take (FP - 1))) (keyFile c) = some (held, List.replicate FS 0) := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := held_facts
  simp only [stored, keyFile, i, d, and_self, if_true, s.party, opened_sealed, List.length_append, h1, List.length_replicate, Option.bind_eq_bind, Option.bind_some,
    List.take_left' h1, List.drop_left' h1, h3, h4, h5, h6]
  rw [guard_pos ⟨trivial, trivial, by simp [Sizes.read, Sizes.Fit, Sizes.least], trivial⟩]; rfl
/-- The test of a start passes once task, line, stored share and shape do. -/
theorem starts {y h} (s : Sees c x) (k : Caller.task x = some (taskOf c)) (l : c.e ≠ 2 → line x (taskOf c) = c.line)
    (a : (if x.entry ∈ [2, 3] then stored x (x.inp.take 64) x.msg x.coins else some ([x.byte fMe], [])) = some y)
    (b : shape x (taskOf c) (Sizes.read (y.1.drop (FP - 5))) = some h) : ∃ r, start x = some r ∧ r.1.head? = some 1 := by
  have bound : ∀ d, Bound (some (sealed none (word (text d) (descr d)))) (hashOf (side d)) := fun d => by
    rw [Bound, Option.bind_some, opened_sealed, if_pos (show (word _ _).length = 64 from length_sha3), side, hashOf, Option.elim_some]
  have u : ∀ (p : Prop) [Decidable p] d, (if p then side d else none).isSome → Bound (some (sealed none (word (text d) (descr d)))) (hashOf (if p then side d else none)) :=
    fun p _ d q => by by_cases m : p <;> simp only [m, if_true, if_false] at q ⊢ <;> first | exact bound d | cases q
  simp only [start, k, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg fun q => q.2 (by rw [l (s.head.1 ▸ q.1)]; exact s.yes), guard_pos ⟨s.bound.1 ▸ u _ _, s.bound.2 ▸ u _ _⟩, Option.bind_some, a, Option.bind_some, b,
    Option.bind_some, guard_pos (by rw [s.clock.2.2]; nofun)]
  exact ⟨_, rfl, rfl⟩
theorem line_ok (s : Sees c x) (i : x.inp = c.inp) (e : c.e = 1 ∨ c.e ∈ [3, 4] ∧ x.inp = moving) : line x (taskOf c) = c.line := by
  simp only [line, Case.line, Named.line, s.head, s.party, taskOf]
  rcases e with e | ⟨e, m⟩
  · simp [e, i, markedOf, hashOf, side, s.party]
  · rw [key_moving m]; simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;> simp [e, i, markedOf, hashOf, side, s.party]
theorem asks (s : Sees c x) (m : x.msg = c.inp ++ c.msg) (e : c.e = 7 ∧ c.live = 1 ∧ c.inp.length = 32 ∧ c.msg = sha3 [0, 0, 7] ++ [7]) :
    ∃ r, request x = some r ∧ r.1.head? = some (if 0 ∈ asked c.inp then 2 else 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have a : (c.inp ++ c.msg).drop (c.inp.length + 64) = [7] := by rw [← List.drop_drop, List.drop_left, e4]; exact List.drop_left' length_sha3
  have b : cut (c.inp ++ c.msg) c.inp.length 64 = sha3 [0, 0, 7] := by rw [cut, List.drop_left, e4]; exact List.take_left' length_sha3
  have l : c.msg.length = 65 := by rw [e4, List.length_append, length_sha3]; rfl
  simp only [request, m, s.size, s.head, s.slot, s.party, e1, e2, a, b, l, if_true, Option.bind_eq_bind, List.length_append, asked_eq (Nat.le_of_eq e3.symm)]
  rw [guard_pos ⟨trivial, trivial, by decide, trivial, .inl ⟨trivial, by omega, trivial, trivial, trivial⟩⟩, Option.bind_some, if_neg (by unfold IsTest; decide)]
  by_cases k : 0 ∈ asked c.inp <;> simp only [k, if_true, if_false, Nat.reduceEqDiff] <;> exact ⟨_, rfl, rfl⟩

def want : Bytes := sha3 (held.take (FP - 1))
def message : Bytes := sha3 [0, 0, 7] ++ [7]
def keygen : Case := ⟨1, 1, 0, 0, [], []⟩
def batch : Case := ⟨2, 1, 0, 0, nought ++ [32, 1, 3, 3, 0, 1, 2], want⟩
def leave : Case := ⟨3, 1, 2, 0, moving, want⟩
def join : Case := ⟨4, 2, 1, 0, moving, []⟩
def step : Case := ⟨6, 1, 0, 1, [], []⟩
def begin : Case := ⟨7, 1, 0, 1, List.replicate 16 0 ++ 1 :: List.replicate 15 0, message⟩
def assist : Case := ⟨7, 1, 0, 1, List.replicate 32 0, message⟩
theorem cases_ok : ∀ c ∈ [keygen, batch, leave, join, step, begin, assist], c.Ok := by
  have w : want.length ≤ 2 ^ 20 ∧ ∀ v ∈ want, v < 256 := ⟨by rw [want, length_sha3]; decide, sha3_bytes _⟩
  have m : message.length ≤ 2 ^ 20 ∧ ∀ v ∈ message, v < 256 := ⟨by rw [message, List.length_append, length_sha3]; decide, append_bytes (sha3_bytes _) (by decide)⟩
  obtain ⟨-, l, n, -, b⟩ := moving_facts
  have l : moving.length ≤ 2 ^ 20 := by rw [l]; decide
  simp only [List.forall_mem_cons]
  exact ⟨⟨by decide, by decide, by decide⟩, ⟨⟨by decide, by decide, by decide, by decide, by decide, w.1⟩, ⟨by decide, w.2⟩, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, l, w.1⟩, ⟨b, w.2⟩, by decide, fun _ => ⟨rfl, n⟩⟩,
    ⟨⟨by decide, by decide, by decide, by decide, l, by decide⟩, ⟨b, nofun⟩, by decide, fun _ => ⟨rfl, n⟩⟩, ⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, m.1⟩, ⟨by decide, m.2⟩, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, m.1⟩, ⟨by decide, m.2⟩, by decide, by decide⟩, nofun⟩
theorem started {c : Case} (h : c ∈ [keygen, batch, leave, join]) (s : Sees c x) (i : x.inp = c.inp) (m : x.msg = c.msg) (p : x.priv = secretFile c.d)
    (k : x.coins = keyFile c) : ∃ r, start x = some r ∧ r.1.head? = some 1 := by
  have e := s.head.1
  have g := held_facts.2.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact starts s (task_ok (by decide) (.inl ⟨rfl, rfl⟩) s p) (fun _ => line_ok s i (.inl rfl)) (if_neg (by rw [e]; decide)) (by simp only [shape, e, keygen]; rfl)
  · refine starts s (task_ok (by decide) (.inr (.inl ⟨rfl, by rw [i]; decide, by rw [i]; decide⟩)) s p) (fun n => absurd rfl n)
      (by rw [if_pos (by rw [e]; decide), i, m, k]; exact stored_ok s rfl (by decide)) (by simp only [shape, e, i, g, batch]; exact if_pos (by decide))
  · refine starts s (task_ok (by decide) (.inr (.inr ⟨.inl ⟨rfl, rfl⟩, rfl, i⟩)) s p) (fun _ => line_ok s i (.inr ⟨by decide, i⟩))
      (by rw [if_pos (by rw [e]; decide), i, m, k, show leave.inp.take 64 = nought from moving_facts.2.2.1]; exact stored_ok s rfl moving_facts.2.2.1)
      (by simp only [shape, e, i, g, leave, moving_facts.1]; exact if_pos (by decide))
  · refine starts s (task_ok (by decide) (.inr (.inr ⟨.inr ⟨rfl, rfl⟩, rfl, i⟩)) s p) (fun _ => line_ok s i (.inr ⟨by decide, i⟩)) (if_neg (by rw [e]; decide))
      (by simp only [shape, e, i, join, moving_facts.1]; exact if_pos (by decide))
variable {tests : Test → Lang.Proc}
theorem ordered (D : Decides tests) (h : c.Ok) (s : Strings c f) {n : Nat} (hn : n < 16) (o : ∀ x, Sees c x → order x = n) :
    (says tests .frame f.framed).1.head? = some n := (says_head D (e := .frame) (kept h s).bytes.1 hn).1.2 (o _ s.framed.1 ▸ framed h s)
theorem honest (h : c.Ok) (s : Strings c f) : Honest W f.who := by rw [s.who.1]; exact ⟨Nat.zero_lt_succ 2, nofun⟩
theorem starting (D : Decides tests) (m : c ∈ [keygen, batch, leave, join]) :
    ∃ f : Frame, f.Kept W world ∧ Honest W f.who ∧ ∃ o msg priv, f.order tests W world = .start (entryOf c.e) o msg priv := by
  have h := cases_ok c (by simp only [List.mem_cons] at m ⊢; rcases m with m | m | m | m | m <;> simp [m])
  have s := strings h
  generalize c.frame = f at s
  have e : c.e ∈ [1, 2, 3, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> decide
  have a := ordered D h s (n := 1) (by decide) fun x v => by rw [order, v.head.1]; exact if_pos e
  obtain ⟨t1, t2, t3, t4, t5⟩ := s.started
  have b := (says_head D (e := .start) (kept h s).bytes.2.2.1 (by decide)).1.2 (started m t1 t2 t3 t4 t5)
  exact ⟨f, kept h s, honest h s, by simp only [Frame.order, a, b, if_true, s.asked.1.head.1]; exact ⟨_, _, _, rfl⟩⟩
theorem five (e : c.e = 7 ∧ c.live = 1 ∧ c.o = 0) (x : Args) (v : Sees c x) : order x = 5 := by simp [order, v.head.1, v.slot.1, v.slot.2.2.2.2 e.2.2, e]
theorem reached (D : Decides tests) : Reached tests [.begin, .assist, .step] := by
  refine ⟨W, world, fun _ => by simp [W, Com.Fit, Com.least], ?_, ?_⟩ <;> simp only [List.forall_mem_cons]
  · exact ⟨starting D (c := keygen) (by simp), starting D (c := batch) (by simp), starting D (c := leave) (by simp), starting D (c := join) (by simp), nofun⟩
  refine ⟨?_, ?_, ?_, nofun⟩
  · have h := cases_ok begin (by simp)
    have s := strings h
    generalize begin.frame = f at s
    have a := ordered D h s (by decide) (five ⟨rfl, rfl, rfl⟩)
    have b := (says_head D (e := .request) (kept h s).bytes.2.1 (c := 2) (by decide)).1.2 (asks s.asked.1 s.asked.2 ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨f, kept h s, honest h s, by rw [s.who.2.2.1]; rfl, ?_⟩
    simp only [Frame.order, a, b, Nat.reduceEqDiff, if_false, Option.some.injEq, true_and, s.who.2.2.2.1, if_true]; exact ⟨_, _, rfl⟩
  · have h := cases_ok assist (by simp)
    have s := strings h
    generalize assist.frame = f at s
    have a := ordered D h s (by decide) (five ⟨rfl, rfl, rfl⟩)
    have b := (says_head D (e := .request) (kept h s).bytes.2.1 (c := 1) (by decide)).1.2 (asks s.asked.1 s.asked.2 ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨f, kept h s, honest h s, by rw [s.who.2.2.1]; rfl, ?_⟩
    simp only [Frame.order, a, b, if_true]; exact ⟨_, _, rfl⟩
  · have h := cases_ok step (by simp)
    have s := strings h
    generalize step.frame = f at s
    have a := ordered D h s (n := 6) (by decide) fun x v => by simp [order, v.head, v.slot.1, v.slot.2.2.2.2 rfl, step]
    refine ⟨f, kept h s, honest h s, by rw [s.who.2.2.1]; rfl, ?_⟩
    simp only [Frame.order, a, s.asked.1.head.1]; exact ⟨_, _, rfl⟩
end Threshold.Caller.Witness
