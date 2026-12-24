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
    ⟨c.e, c.d, c.o, c.inp, (text c.d, descr c.d), (text (3 - c.d), descr (3 - c.d)), keyHash x⟩ := by
  simp only [namedAt, s.head, s.files, i, Option.getD_some]
theorem kept (h : c.Ok) (s : Strings c f) : f.Kept W world := by
  obtain ⟨w1, w2, w3, -, w5, w6, w7, w8⟩ := s.who
  obtain ⟨t1, t2, t3, t4, t5⟩ := s.started
  obtain ⟨-, d, -, -, n, m⟩ := h.range
  have i : Small c.inp := ⟨by omega, h.bytes.1⟩
  have g : Small c.msg := ⟨by omega, h.bytes.2⟩
  have z : Small [] := ⟨by decide, nofun⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun _ => s.asked.1.head.2.1.trans w2.symm, w8⟩, fun l => ⟨_, by rw [w3]; rfl, ?_, fun _ => ⟨?_, by rw [w7]; rfl⟩⟩,
    ⟨fun k q => by cases q; exact List.length_replicate, fun y q => ?_⟩, ⟨by rw [w5]; nofun, by rw [w6]; nofun⟩, fun e y => ?_⟩
  · simp only [Args.Ok, List.forall_mem_cons]; exact ⟨s.framed.size.2, z, z, z, z, nofun⟩
  · simp only [Args.Ok, List.forall_mem_cons, s.asked.2]; exact ⟨s.asked.1.size.2, z, g, z, z, nofun⟩
  · simp only [Args.Ok, List.forall_mem_cons, t2, t3, t4, t5]; exact ⟨t1.size.2, i, z, (files_small c).1, (files_small c).2, nofun⟩
  · rw [w1, h.rules.1 (s.asked.1.slot.1.symm.trans l)]; rfl
  · rw [s.asked.1.slot.2.2.2, task, cut, List.drop_replicate, List.take_replicate]; congr 1
  · rw [input_eq] at q; split at q <;> cases q; exact held_facts.1
  · generalize f.started W world = x at *
    have a := named_at t1 t2
    refine ⟨namedAt x, ?_, ?_, y, apart_self⟩ <;> rw [a]
    · refine ⟨t1.head.1 ▸ e, h.bytes.1, ?_⟩
      show ∀ v ∈ keyHash x, v < 256
      unfold keyHash; split
      · exact sha3_bytes _
      · exact zeros_bytes _
    · exact ⟨fun _ => descr_world d, fun k => by rw [show Named.other _ = 3 - c.d from (h.rules.2 k).1]; exact descr_world (other_mem d),
        fun k => ⟨_, List.mem_cons_self, held_facts.2.2.1.trans (h.rules.2 (by rw [show c.e = 4 from k]; decide)).2.symm⟩⟩
theorem framed (s : Strings c f) : ∃ r, frame f.framed = some r ∧ r.1.head? = some (order f.framed) :=
  ⟨_, by rw [frame, guard_pos s.framed.size.1]; rfl, rfl⟩

def side (d : Nat) : Side := some (text d, descr d)
def own (d : Nat) : Secret := ⟨key (first d), List.replicate SK 0, 0, sha3 (text d)⟩
def taskOf (c : Case) : Task := ⟨own c.d, if c.e ∈ [1, 4] then side c.d else none, if c.e ∈ [3, 4] then side (3 - c.d) else none⟩
theorem sizes_side (d : Nat) : sizesOf (side d) = ⟨3, 1, 5⟩ := by rw [sizesOf, side, descOf, Option.elim_some, sizes_descr]
/-- The task of a resharing: the name, three parties and the public key. -/
def moving : Bytes := nought ++ [0, 0, 0, 3, 0, 1, 2] ++ List.replicate PK 0
theorem moving_facts : moving.getD 67 0 = 3 ∧ moving.length = 71 + PK ∧ moving.take 64 = nought ∧ cut moving 71 PK = List.replicate PK 0 ∧ ∀ v ∈ moving, v < 256 :=
  ⟨by rw [moving, List.getD_eq_getElem?_getD, List.getElem?_append_left (by decide)]; decide, by simp only [moving, List.length_append, List.length_replicate]; rfl,
    by rw [moving, List.append_assoc]; exact List.take_left' rfl, by rw [moving, cut, List.drop_left' (by decide), List.take_replicate, Nat.min_self],
    append_bytes (by decide) (zeros_bytes _)⟩
theorem key_moving (e : x.entry ≠ 1) (i : x.inp = moving) : keyHash x = keyHashed := by
  rw [keyHash, i, moving_facts.1, if_pos ⟨e, Nat.le_of_eq moving_facts.2.1.symm⟩, moving_facts.2.2.2.1, keyHashed]
theorem mine_ok (s : Sees c x) : mine x (own c.d) (text c.d) = side c.d := by
  simp only [mine, s.files, s.head, Option.bind_eq_bind, Option.bind_some, count_descr, keys_descr]
  rw [guard_pos ⟨described_ok, rfl⟩]; rfl
theorem theirs_ok (d : c.d ∈ [1, 2]) (o : c.o = 3 - c.d) (s : Sees c x) : theirs x (own c.d) (naming c.d) = side (3 - c.d) := by
  have apart : ∀ a b, a ≠ b → key a ≠ key b := fun a b n k => n ((List.replicate_inj.1 k).2.resolve_left (by decide))
  have n : (own c.d).ek ∉ (five (3 - c.d)).map key := fun m => by
    obtain ⟨v, a, b⟩ := List.mem_map.1 m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    exact apart _ _ (by rcases d with k | k <;> rw [k] at a ⊢ <;> simp [five, first] at a ⊢ <;> omega) b
  simp only [theirs, s.files, s.head, o, named_ok (other_mem d), Option.bind_eq_bind, Option.bind_some, count_descr, keys_descr]
  rw [guard_pos ⟨described_ok, rfl, n⟩]; rfl
theorem task_ok (d : c.d ∈ [1, 2]) (e : c.e = 1 ∨ c.e = 2 ∧ x.inp.getD 67 0 = 5 ∧ x.inp.length = 73 ∨ (c.e = 3 ∨ c.e = 4) ∧ c.o = 3 - c.d ∧ x.inp = moving)
    (s : Sees c x) (p : x.priv = secretFile c.d) : Caller.task x = some (taskOf c) := by
  have z : secret blank x.priv = some (own c.d) := by
    rw [p, secretFile, secret_sealed (ek := key _) (mk := blank) List.length_replicate length_sha3 List.length_replicate, if_pos List.length_replicate, own]
  have y : c.e ≠ 2 → sides x (own c.d) = some ((taskOf c).own, (taskOf c).other) := fun n => by
    simp only [sides, s.files, named_ok d, mine_ok s, Option.bind_eq_bind, Option.bind_some, s.head, taskOf]
    rw [guard_pos (show sha3 (text c.d) = (own c.d).text by rw [own]), Option.bind_some]
    rcases e with e | ⟨e, -⟩ | ⟨e, o, i⟩
    · simp [e, side, guard_pos, sizesOf, descOf, sizes_descr]
    · exact absurd e n
    · rw [theirs_ok d o s]
      rcases e with e | e <;> simp [e, side, guard_pos, sizesOf, descOf, sizes_descr]
  have u : c.e ≠ 1 → x.inp.getD 67 0 ≤ 128 ∧ 68 + x.inp.getD 67 0 ≤ x.inp.length := fun n => by
    rcases e with e | e | ⟨-, -, i⟩
    · exact absurd e n
    · omega
    · rw [i, moving_facts.1, moving_facts.2.1]; omega
  simp only [Caller.task, z, Option.bind_eq_bind, Option.bind_some, s.head, s.party, s.size]
  rw [guard_pos ⟨trivial, by simp; omega, u⟩, Option.bind_some]
  split
  · next k => simp only [taskOf, k]; rfl
  · next k => rw [y k]; rfl
theorem stored_ok (s : Sees c x) (d : c.d = 1) (j : x.inp = c.inp) (i : c.inp.take 64 = nought) (k : x.coins = keyFile c) :
    stored x (taskOf c) = some (held, List.replicate FS 0) := by
  obtain ⟨h1, -, h3, h4, -, h6⟩ := held_facts
  simp only [stored, k, j, keyFile, i, d, and_self, if_true, s.head, opened_sealed, List.length_append, h1, List.length_replicate, Option.bind_eq_bind, Option.bind_some,
    List.take_left' h1, List.drop_left' h1, h3, h4, h6, taskOf, own]
  rfl
/-- The test of a start passes once task, line, stored share and shape do. -/
theorem starts {y h} (s : Sees c x) (k : Caller.task x = some (taskOf c)) (l : c.e ≠ 2 → line x (taskOf c) = c.line)
    (a : (if x.entry ∈ [2, 3] then stored x (taskOf c) else some ([(taskOf c).s.index], [])) = some y)
    (b : shape x (taskOf c) (Sizes.read (y.1.drop (FP - 4))) = some h) : ∃ r, start x = some r ∧ r.1.head? = some 1 := by
  have bound : ∀ d, Bound (some (sealed none (word (text d) (descr d)))) (hashOf (side d)) := fun d => by
    rw [Bound, Option.bind_some, opened_sealed, if_pos (show (word _ _).length = 64 from length_sha3), side, hashOf, Option.elim_some]
  have u : ∀ (p : Prop) [Decidable p] d, (if p then side d else none).isSome → Bound (some (sealed none (word (text d) (descr d)))) (hashOf (if p then side d else none)) :=
    fun p _ d q => by by_cases m : p <;> simp only [m, if_true, if_false] at q ⊢ <;> first | exact bound d | cases q
  simp only [start, k, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg fun q => q.2 (by rw [l (s.head.1 ▸ q.1)]; exact s.yes), guard_pos ⟨s.bound.1 ▸ u _ _, s.bound.2 ▸ u _ _⟩, Option.bind_some, a, Option.bind_some, b,
    Option.bind_some, guard_pos (by rw [s.period]; nofun)]
  exact ⟨_, rfl, rfl⟩
theorem line_ok (s : Sees c x) (i : x.inp = c.inp) (e : c.e = 1 ∨ c.e ∈ [3, 4] ∧ x.inp = moving) : line x (taskOf c) = c.line := by
  simp only [line, Case.line, Named.line, s.head, s.party, taskOf]
  rcases e with e | ⟨e, m⟩
  · simp [e, i, markedOf, hashOf, side, s.party, keyHash, s.head]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rw [key_moving (by rw [s.head.1]; omega) m]
    rcases e with e | e <;> simp [e, i, markedOf, hashOf, side, s.party]
theorem asks (s : Sees c x) (m : x.msg = [7]) (e : c.e = 7 ∧ c.live = 1) : ∃ r, request x = some r ∧ r.1.head? = some 2 := by
  simp only [request, Option.bind_eq_bind]
  have yes : ∀ {p : Prop} {i : Decidable p}, p → @guard Option _ p i = some () := fun h => guard_pos h
  rw [yes ⟨s.size.1, s.head.1.trans e.1, s.slot.1.trans e.2, s.slot.2.1, s.slot.2.2.1, by rw [m]; nofun,
    fun k => absurd (show str "test of sharing" <+: [7] from m ▸ k) (by decide)⟩]
  exact ⟨_, rfl, rfl⟩

def keygen : Case := ⟨1, 1, 0, 0, [], []⟩
def batch : Case := ⟨2, 1, 0, 0, nought ++ [32, 2, 3, 5, 0, 1, 2, 3, 4], []⟩
def leave : Case := ⟨3, 1, 2, 0, moving, []⟩
def join : Case := ⟨4, 2, 1, 0, moving, []⟩
def step : Case := ⟨6, 1, 0, 1, [], []⟩
def begin : Case := ⟨7, 1, 0, 1, [], [7]⟩
theorem cases_ok : ∀ c ∈ [keygen, batch, leave, join, step, begin], c.Ok := by
  obtain ⟨-, l, n, -, b⟩ := moving_facts
  have l : moving.length ≤ 2 ^ 20 := by rw [l]; decide
  simp only [List.forall_mem_cons]
  exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, l, by decide⟩, ⟨b, nofun⟩, by decide, fun _ => ⟨rfl, n⟩⟩,
    ⟨⟨by decide, by decide, by decide, by decide, l, by decide⟩, ⟨b, nofun⟩, by decide, fun _ => ⟨rfl, n⟩⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, nofun⟩
theorem started {c : Case} (h : c ∈ [keygen, batch, leave, join]) (s : Sees c x) (i : x.inp = c.inp) (p : x.priv = secretFile c.d)
    (k : x.coins = keyFile c) : ∃ r, start x = some r ∧ r.1.head? = some 1 := by
  have e := s.head.1
  have g := held_facts.2.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact starts (h := [0, 1, 0, 1, 0, 0, 0, 5, 0]) s (task_ok (by decide) (.inl rfl) s p) (fun _ => line_ok s i (.inl rfl)) (if_neg (by rw [e]; decide))
      (by simp [shape, e, keygen, taskOf, sizes_side, guard_pos])
  · exact starts (h := [0, 4, 0, 1, 0, 32, 2, 3, 2]) s (task_ok (by decide) (.inr (.inl ⟨rfl, by rw [i]; decide, by rw [i]; decide⟩)) s p) (fun n => absurd rfl n)
      (by rw [if_pos (by rw [e]; decide)]; exact stored_ok s rfl i (by decide) k) (by simp only [shape, e, i, g, batch]; decide)
  · exact starts (h := [0, 3, 0, 1, 1, 0, 0, 3, 5]) s (task_ok (by decide) (.inr (.inr ⟨.inl rfl, rfl, i⟩)) s p) (fun _ => line_ok s i (.inr ⟨by decide, i⟩))
      (by rw [if_pos (by rw [e]; decide)]; exact stored_ok s rfl i moving_facts.2.2.1 k)
      (by simp only [shape, e, i, g, leave, moving_facts.1]; simp [taskOf, sizes_side, guard_pos, Sizes.read])
  · exact starts (h := [0, 3, 0, 1, 1, 0, 0, 3, 5]) s (task_ok (by decide) (.inr (.inr ⟨.inr rfl, rfl, i⟩)) s p) (fun _ => line_ok s i (.inr ⟨by decide, i⟩))
      (if_neg (by rw [e]; decide)) (by simp only [shape, e, i, join, moving_facts.1]; simp [taskOf, sizes_side, guard_pos])
variable {tests : Test → Lang.Proc}
theorem ordered (D : Decides tests) (h : c.Ok) (s : Strings c f) {n : Nat} (hn : n < 16) (o : ∀ x, Sees c x → order x = n) :
    (says tests .frame f.framed).1.head? = some n := (says_head D (e := .frame) (kept h s).bytes.1 hn).1.2 (o _ s.framed ▸ framed s)
theorem honest (h : c.Ok) (s : Strings c f) : Honest W f.who := by rw [s.who.1]; exact ⟨Nat.zero_lt_succ 4, nofun⟩
theorem starting (D : Decides tests) (m : c ∈ [keygen, batch, leave, join]) :
    ∃ f : Frame, f.Kept W world ∧ Honest W f.who ∧ ∃ o msg priv, f.order tests W world = .start (entryOf c.e) o msg priv := by
  have h := cases_ok c (by simp only [List.mem_cons] at m ⊢; rcases m with m | m | m | m | m <;> simp [m])
  have s := strings h
  generalize c.frame = f at s
  have e : c.e ∈ [1, 2, 3, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> decide
  have a := ordered D h s (n := 1) (by decide) fun x v => by rw [order, v.head.1]; exact if_pos e
  obtain ⟨t1, t2, t3, t4, t5⟩ := s.started
  have b := (says_head D (e := .start) (kept h s).bytes.2.2 (by decide)).1.2 (started m t1 t2 t4 t5)
  exact ⟨f, kept h s, honest h s, by simp only [Frame.order, a, b, if_true, s.asked.1.head.1]; exact ⟨_, _, _, rfl⟩⟩
theorem asking (e : c.e = 7 ∧ c.live = 1) (x : Args) (v : Sees c x) : order x = 5 := by simp [order, v.head.1, v.slot.1, e]
theorem reached (D : Decides tests) : Reached tests [.begin, .step] := by
  refine ⟨W, world, fun _ => by simp [W, Com.Fit], ?_, ?_⟩ <;> simp only [List.forall_mem_cons]
  · exact ⟨starting D (c := keygen) (by simp), starting D (c := batch) (by simp), starting D (c := leave) (by simp), starting D (c := join) (by simp), nofun⟩
  refine ⟨?_, ?_, nofun⟩
  · have h := cases_ok begin (by simp)
    have s := strings h
    generalize begin.frame = f at s
    have a := ordered D h s (by decide) (asking ⟨rfl, rfl⟩)
    have b := (says_head D (e := .request) (kept h s).bytes.2.1 (c := 2) (by decide)).1.2 (asks s.asked.1 s.asked.2 ⟨rfl, rfl⟩)
    refine ⟨f, kept h s, honest h s, by rw [s.who.2.2.1]; rfl, ?_⟩
    simp only [Frame.order, a, b, true_and, s.who.2.2.2.1, if_true]; exact ⟨_, _, rfl⟩
  · have h := cases_ok step (by simp)
    have s := strings h
    generalize step.frame = f at s
    have a := ordered D h s (n := 6) (by decide) fun x v => by simp [order, v.head, v.slot.1, step]
    refine ⟨f, kept h s, honest h s, by rw [s.who.2.2.1]; rfl, ?_⟩
    simp only [Frame.order, a, s.asked.1.head.1]; exact ⟨_, _, rfl⟩
end Threshold.Caller.Witness
