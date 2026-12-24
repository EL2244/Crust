import Refine.MoulinMajority.Witness.Claim
open MoulinMajority
/-! # A run of the code's world on wider caps, and the sessions of its online phases -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority Aeneas.Std
variable {G : Setup} {k : Kit G} {X : Tables} {β : Type} {w : World G} {u : Fin 2 → Fin 64 → Fin 256}

theorem after_cases {P : Option Bytes × World G → Prop} {r : Result β} {f} (h₀ : P (none, { w with broke := true })) (h : ∀ x, P (f x)) :
    P (w.after r f) := by unfold World.after; split; exacts [h _, h₀]

/-! ## The session of an online phase -/
/-- Session i is an online phase on the batch of session b. -/
def Phasing (w : World G) (i b : ℕ) : Prop := ∃ e ∈ w.sessions[i]?, ∃ s, e.stands = .signs b s
theorem Phasing.put {i b c e s} (h : Phasing w i b) (he : w.sessions[c]? = some e) (hs : ∀ b x, e.stands = .signs b x → ∃ x', s = .signs b x')
    {w' : World G} (hw : w'.sessions = w.sessions.set c { e with stands := s }) : Phasing w' i b := by
  obtain ⟨e', he', x, hx⟩ := h
  by_cases c' : c = i
  · subst c'; cases he.symm.trans he'
    exact ⟨_, hw ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1, hs _ _ hx⟩
  · exact ⟨e', hw ▸ (List.getElem?_set_ne c').trans he', x, hx⟩
theorem Phasing.round {i b c e id y u} (h : Phasing w i b) (he : w.sessions[c]? = some e) : Phasing (w.round X c e id y u).2 i b := by
  have put {s} {w' : World G} (hs : ∀ b x, e.stands = .signs b x → ∃ x', s = .signs b x') (hw : w'.sessions = w.sessions.set c { e with stands := s }) := h.put he hs hw
  unfold World.round
  split <;> rename_i v
  iterate 3
    refine after_cases (P := fun r => Phasing r.2 i b) h ?_
    rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact put (by simp [v]) rfl
  iterate 2
    refine after_cases (P := fun r => Phasing r.2 i b) h ?_
    rintro (_ | _) <;> exact put (by simp [v]) rfl
  · split
    · refine after_cases (P := fun r => Phasing r.2 i b) h ?_
      rintro ⟨(_ | _) | _, _⟩ <;> exact put (by simp [v]) rfl
    · exact h
  · exact h
theorem Phasing.reply {i b c y} (h : Phasing w i b) (hid : ∀ e ∈ w.sessions[c]?, e.id ≠ none) : Phasing (World.move k X u (.reply c y) w).2 i b := by
  simp only [World.move]
  split
  swap; · exact h
  unfold World.reply
  split
  · exact h
  rename_i e he
  rw [if_neg fun a => hid e he a.1]
  obtain ⟨e', he', x, hx⟩ := h.round (X := X) (id := e.id.getD _) (y := y) (u := Rust.arr _ (u 0)) he
  dsimp only
  split
  · by_cases c' : c = i
    · subst c'; exact ⟨{ e' with id := some _ }, by rw [Option.mem_def, List.getElem?_modify_eq, he']; rfl, x, hx⟩
    · exact ⟨e', by rw [Option.mem_def, List.getElem?_modify_ne _ _ c']; exact he', x, hx⟩
  · exact ⟨e', he', x, hx⟩
theorem signed_reply {c y} : (World.move k X u (.reply c y) w).2.signed = w.signed := by
  have round {e id y u} : (w.round X c e id y u).2.signed = w.signed := by
    unfold World.round
    split
    iterate 3
      refine after_cases (P := fun r => r.2.signed = w.signed) rfl ?_
      rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> rfl
    iterate 2
      refine after_cases (P := fun r => r.2.signed = w.signed) rfl ?_
      rintro (_ | _) <;> rfl
    · split
      · refine after_cases (P := fun r => r.2.signed = w.signed) rfl ?_
        rintro ⟨(_ | _) | _, _⟩ <;> rfl
      · rfl
    · rfl
  simp only [World.move]
  split
  swap; · rfl
  unfold World.reply
  split
  · rfl
  dsimp only
  split
  · rfl
  · dsimp only; split <;> exact round
theorem sign_cases {c r} : let w' := (World.move k X u (.sign c r) w).2
    ((∀ i b, Phasing w i b → Phasing w' i b) ∧ w.signed ⊆ w'.signed) ∧
      (w'.sessions.length = w.sessions.length ∨ Phasing w' w.sessions.length c ∧ ∃ e ∈ w.sessions[c]?, (e, r) ∈ w'.signed) := by
  simp only [World.move]
  split
  swap; · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩
  unfold World.sign
  split
  swap; · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩
  rename_i he
  refine after_cases (P := fun z => ((∀ i b, Phasing w i b → Phasing z.2 i b) ∧ w.signed ⊆ z.2.signed) ∧ (z.2.sessions.length = w.sessions.length ∨
    Phasing z.2 w.sessions.length c ∧ ∃ e ∈ w.sessions[c]?, (e, r) ∈ z.2.signed)) ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩ ?_
  rintro ⟨⟨s, m⟩ | _, b'⟩
  · refine ⟨⟨fun i b h => ?_, List.subset_cons_self ..⟩, .inr ⟨⟨⟨_, _, _, .signs c s, _⟩, by simp [World.put]; exact ⟨rfl, rfl, rfl, rfl⟩, s, rfl⟩, _, he, List.mem_cons_self⟩⟩
    obtain ⟨e', he', hx⟩ := h.put (s := .ready b') (w' := w.put c _ (.ready b')) he nofun rfl
    exact ⟨e', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 he').1).trans he', hx⟩
  · exact ⟨⟨fun i b h => h.put he nofun rfl, fun _ h => h⟩, .inl (by simp [World.put])⟩

/-! ## A batch stands on a share of its own party -/
def Session.Own (e : Session G) : Prop := ∀ z ∈ e.base, part e.task 1 ≠ [3] → z.party = e.party
theorem own_put (h : ∀ e ∈ w.sessions, e.Own) {c s} {e : Session G} (he : e.Own) : ∀ x ∈ w.sessions.set c { e with stands := s }, x.Own :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (h x) fun v => v ▸ he
theorem own_add {l : List (Session G)} (h : ∀ e ∈ l, e.Own) {e : Session G} (he : e.Own) : ∀ x ∈ l ++ [e], x.Own :=
  fun x m => (List.mem_append.1 m).elim (h x) fun v => List.mem_singleton.1 v ▸ he
theorem Plays.own {log} (h : Plays k X log w) : ∀ e ∈ w.sessions, e.Own := by
  induction h with
  | first => exact fun _ m => absurd m List.not_mem_nil
  | @step log w x u _ ih =>
    let P (r : Option Bytes × World G) : Prop := ∀ e ∈ r.2.sessions, e.Own
    cases x <;> simp only [World.move]
    case ora | fn => exact ih
    case committee => unfold World.register; split; exacts [after_cases (P := P) ih (by rintro (_ | _) <;> exact ih), ih]
    case start j task =>
      split
      swap; · exact ih
      unfold World.start
      split
      · exact ih
      dsimp only
      split
      · split; exacts [after_cases (P := P) ih (by rintro (⟨_, _⟩ | _); exacts [own_add ih nofun, ih]), ih]
      split
      · exact ih
      rename_i x _ hx
      split
      · split
        · rename_i c
          refine after_cases (P := P) ih ?_
          rintro (⟨_, _⟩ | _)
          exacts [own_add ih fun z m _ => by cases hx.symm.trans m; have := List.find?_some hx; exact (of_decide_eq_true this).2.2 c, ih]
        · exact ih
      · rename_i n3
        have go {σ : Type} {f : σ → Stands} {b} (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) {v : World G} (e : v.sessions = w.sessions) : P (v.after r fun
            | .Ok (s, m) => (some (Rust.bytes m.val), { v with sessions := v.sessions ++ [⟨j, task, b, f s, none⟩] }) | .Err a => (heard a, v)) :=
          have iv : ∀ x ∈ v.sessions, x.Own := e ▸ ih
          after_cases (P := P) iv (by rintro (⟨_, _⟩ | _); exacts [own_add iv fun _ _ c => absurd c n3, iv])
        split
        · exact ih
        · split_ifs; exacts [ih, go _ rfl, go _ rfl, ih]
    case reply c y =>
      split
      swap; · exact ih
      unfold World.reply
      split
      · exact ih
      rename_i e he
      have put {s} := own_put (c := c) (s := s) ih (ih e (List.mem_of_getElem? he))
      have round {id v} : P (w.round X c e id y v) := by
        unfold World.round
        split
        iterate 3
          refine after_cases (P := P) ih ?_
          rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact put
        iterate 2
          refine after_cases (P := P) ih ?_
          rintro (_ | _) <;> exact put
        · split
          · refine after_cases (P := P) ih ?_
            rintro ⟨(_ | _) | _, _⟩ <;> exact put
          · exact ih
        · exact ih
      dsimp only
      split
      · exact put
      · dsimp only
        split
        · intro x m
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
          rw [List.getElem?_modify] at hi
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hi
          have := round x' (List.mem_of_getElem? hx')
          split <;> exact this
        · exact round
    case stop c =>
      unfold World.stop
      split
      · exact ih
      rename_i e he
      have put {s} := own_put (c := c) (s := s) ih (ih e (List.mem_of_getElem? he))
      split
      exacts [after_cases (P := P) ih fun _ => put, ih, put]
    case sign c r =>
      split
      swap; · exact ih
      unfold World.sign
      split
      swap; · exact ih
      rename_i he
      have own := ih _ (List.mem_of_getElem? he)
      refine after_cases (P := P) ih ?_
      rintro ⟨⟨_, _⟩ | _, _⟩
      exacts [own_add (own_put ih own) own, own_put ih own]

/-! ## Wider caps -/
/-- The setup G with room for 2^20 moves. -/
abbrev roomy (G : Setup) : Setup := { G with maxRuns := 2 ^ 20, maxBatches := 2 ^ 20, maxReshares := 2 ^ 20, maxAttempts := 2 ^ 28 }
def kitUp (k : Kit G) : Kit (roomy G) := ⟨k.K, k.host, k.m⟩
def Owned.up (x : Owned G) : Owned (roomy G) := ⟨x.party, x.share, x.origin, x.root, x.made⟩
def Session.up (e : Session G) : Session (roomy G) := ⟨e.party, e.task, e.base.map Owned.up, e.stands, e.id⟩
def World.up (w : World G) : World (roomy G) :=
  ⟨w.seeds, w.committees, w.sessions.map Session.up, w.shares.map Owned.up, w.signed.map (Prod.map Session.up id), w.reported, w.count, w.broke⟩
def entryUp : (Σ x : Call G, x.Reply) → Σ x : Call (roomy G), x.Reply
  | ⟨.ora z, y⟩ => ⟨.ora z, y⟩ | ⟨.fn f, y⟩ => ⟨.fn f, y⟩ | ⟨.committee ρ b, y⟩ => ⟨.committee ρ b, y⟩ | ⟨.start j t, y⟩ => ⟨.start j t, y⟩
  | ⟨.reply c b, y⟩ => ⟨.reply c b, y⟩ | ⟨.stop c, y⟩ => ⟨.stop c, y⟩ | ⟨.sign c r, y⟩ => ⟨.sign c r, y⟩
abbrev pairUp (r : Option Bytes × World G) : Option Bytes × World (roomy G) := (r.1, r.2.up)
theorem after_up {r : Result β} {f f'} (h : ∀ x, f' x = pairUp (f x)) : w.up.after r f' = pairUp (w.after r f) := by
  unfold World.after; split; exacts [h _, rfl]
theorem ite_up {p p' : Prop} {i : Decidable p} {i' : Decidable p'} {a b a' b'} (h : p' ↔ p) (ha : a' = pairUp a) (hb : b' = pairUp b) :
    @ite _ p' i' a' b' = pairUp (G := G) (@ite _ p i a b) := by
  by_cases c : p
  exacts [by rw [if_pos c, if_pos (h.2 c), ha], by rw [if_neg c, if_neg (mt h.1 c), hb]]
theorem put_up (c e s) : w.up.put c e.up s = (w.put c e s).up := by simp only [World.put, World.up, List.map_set]; rfl
theorem at_up (c : ℕ) : w.up.sessions[c]? = (w.sessions[c]?).map Session.up := List.getElem?_map
theorem store_up (e id s) : w.up.store e.up id s = (w.store e id s).up := by
  rcases e with ⟨_, _, _ | _, _, _⟩ <;> simp [World.store, World.up, Session.up, Owned.up]
theorem enrol_up (ρ y) : w.up.register (kitUp k) ρ y = pairUp (w.register k ρ y) := by
  unfold World.register
  exact ite_up Iff.rfl (after_up (by rintro (_ | _) <;> rfl)) rfl
theorem start_up (j task u) : w.up.start (kitUp k) X j task u = pairUp (w.start k X j task u) := by
  have find (p : Owned (roomy G) → Bool) : w.up.shares.find? p = (w.shares.find? (p ∘ Owned.up)).map Owned.up := List.find?_map
  have opens {σ : Type} (b : Option (Owned G)) (f : σ → Stands) (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) :
      w.up.after r (fun | .Ok (s, m) => (some (Rust.bytes m.val), { w.up with sessions := w.up.sessions ++ [⟨j, task, b.map Owned.up, f s, none⟩] }) | .Err a => (heard a, w.up)) =
      pairUp (w.after r fun | .Ok (s, m) => (some (Rust.bytes m.val), { w with sessions := w.sessions ++ [⟨j, task, b, f s, none⟩] }) | .Err a => (heard a, w)) :=
    after_up (by rintro (⟨_, _⟩ | _) <;> simp [World.up, Session.up])
  unfold World.start
  rw [show w.up.named X (part task 3) = w.named X (part task 3) from rfl, show w.up.named X (part task 6) = w.named X (part task 6) from rfl]
  rcases w.named X (part task 3) with _ | ⟨ρ, _, c⟩
  · rfl
  dsimp only
  refine ite_up Iff.rfl (ite_up Iff.rfl (opens none ..) rfl) ?_
  generalize hh : w.shares.find? _ = held
  generalize hh' : w.up.shares.find? _ = held'
  obtain rfl : held' = held.map Owned.up := by rw [← hh', find, ← hh]; rfl
  rcases held with _ | x
  · rfl
  refine ite_up Iff.rfl (ite_up Iff.rfl (opens (some x) ..) rfl) ?_
  rcases w.named X (part task 6) with _ | ⟨ρ', _, c'⟩
  · rfl
  exact ite_up Iff.rfl rfl (ite_up Iff.rfl (opens (some x) ..) (ite_up Iff.rfl (opens (some x) ..) rfl))
theorem round_up (c e id y u) : w.up.round X c e.up id y u = pairUp (w.round X c e id y u) := by
  rcases e with ⟨j, t, base, st, i⟩
  have put (s) := put_up (w := w) c ⟨j, t, base, st, i⟩ s
  cases st <;> simp only [World.round, Session.up] at put ⊢
  case key => exact after_up (by rintro ⟨(_ | _) | _, _⟩ <;> simp only [put] <;> exact congrArg _ ((congrArg (World.put · c _ _) (store_up ⟨j, t, base, _, i⟩ ..)).trans (by rw [show w.up.shares.length = w.shares.length from List.length_map _]; exact put_up _ ⟨j, t, base, _, i⟩ _)))
  case move => exact after_up (by rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> simp only [put, Option.elim] <;> exact congrArg _ ((congrArg (World.put · c _ _) (store_up ⟨j, t, base, _, i⟩ ..)).trans (by rw [show w.up.shares.length = w.shares.length from List.length_map _]; exact put_up _ ⟨j, t, base, _, i⟩ _)))
  case batch => exact after_up (by rintro ⟨(_ | _) | _, _⟩ <;> simp only [put])
  case confirmKey | confirmMove => exact after_up (by rintro (_ | _) <;> simp only [put] <;> rfl)
  case signs b s =>
    rw [at_up]
    rcases w.sessions[b]? with _ | ⟨_, _, _, st', _⟩
    · rfl
    cases st' <;> first | rfl | exact after_up (by rintro ⟨(_ | _) | _, _⟩ <;> simp only [put])
theorem reply_up (c y u) : w.up.reply X c y u = pairUp (w.reply X c y u) := by
  unfold World.reply
  rw [at_up]
  rcases w.sessions[c]? with _ | e
  · rfl
  have : (∃ e' ∈ w.up.sessions, e'.party = e.party ∧ e'.id = some (e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y)))))) ↔
      ∃ e' ∈ w.sessions, e'.party = e.party ∧ e'.id = some (e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y))))) := by
    simp [World.up, Session.up]
  refine ite_up (and_congr (by simp [Session.up]) this) (congrArg _ (put_up ..)) ?_
  rw [round_up, show e.up.id = e.id from rfl, show e.up.task = e.task from rfl]
  generalize w.round X c e _ y u = r
  have m (l : List (Session G)) (d) : (l.map Session.up).modify c ({ · with id := d }) = (l.modify c ({ · with id := d })).map Session.up :=
    List.ext_getElem? fun i => by
      simp only [List.getElem?_modify, List.getElem?_map]
      cases l[i]? <;> simp [Session.up]; split <;> rfl
  rcases r with ⟨_ | _, r⟩
  exacts [rfl, congrArg (fun l => (_, ({ r.up with sessions := l } : World (roomy G)))) (m ..)]
theorem stop_up (c) : w.up.stop X c = pairUp (w.stop X c) := by
  unfold World.stop
  rw [at_up]
  rcases w.sessions[c]? with _ | ⟨j, t, base, st, i⟩
  · rfl
  have put (s) := put_up (w := w) c ⟨j, t, base, st, i⟩ s
  cases st <;> first | rfl | exact congrArg _ (put _) | exact after_up fun _ => congrArg _ (put _)
theorem sign_up (c r) : w.up.sign X c r = pairUp (w.sign X c r) := by
  unfold World.sign
  rw [at_up]
  rcases w.sessions[c]? with _ | ⟨j, t, base, st, i⟩
  · rfl
  cases st <;> first | rfl | skip
  refine after_up ?_
  rintro ⟨⟨_, _⟩ | _, _⟩ <;> simp [World.put, World.up, Session.up, List.map_set]
/-- The world reads no cap but those on keys, so a move is also a move on wider caps. -/
theorem move_up (x : Call G) : ∃ x', entryUp ⟨x, (World.move k X u x w).1⟩ = ⟨x', (World.move (kitUp k) X u x' w.up).1⟩ ∧
    (World.move k X u x w).2.up = (World.move (kitUp k) X u x' w.up).2 := by
  have go {x' : Call (roomy G)} {y w'} (e : World.move (kitUp k) X u x' w.up = (y, w')) :
      ∃ x'', (⟨x', y⟩ : Σ x : Call (roomy G), x.Reply) = ⟨x'', (World.move (kitUp k) X u x'' w.up).1⟩ ∧ w' = (World.move (kitUp k) X u x'' w.up).2 :=
    ⟨x', by rw [e], by rw [e]⟩
  cases x with
  | ora z => exact go (x' := .ora z) rfl
  | fn f => exact go (x' := .fn f) rfl
  | committee ρ y => exact go (x' := .committee ρ y) (enrol_up ρ y)
  | start j t => exact go (x' := .start j t) (ite_up Iff.rfl (start_up (w := { w with count := w.count.after j t }) ..) rfl)
  | reply c y => exact go (x' := .reply c y) (ite_up Iff.rfl (reply_up ..) rfl)
  | stop c => exact go (x' := .stop c) (stop_up c)
  | sign c r => exact go (x' := .sign c r) (ite_up Iff.rfl (sign_up ..) rfl)
theorem Plays.up {log} (h : Plays k X log w) : Plays (kitUp k) X (log.map entryUp) w.up := by
  induction h with
  | first seeds => exact Plays.first (k := kitUp k) (X := X) seeds
  | step x u _ ih => obtain ⟨x', a, b⟩ := move_up (k := k) (X := X) (u := u) x; rw [List.map_cons, a, b]; exact ih.step x' u
theorem PlaysOn.up {w₀ log} (h : PlaysOn k X w₀ log w) : PlaysOn (kitUp k) X w₀.up (log.map entryUp) w.up := by
  induction h with
  | none => exact .none
  | step x u _ ih => obtain ⟨x', a, b⟩ := move_up (k := k) (X := X) (u := u) x; rw [List.map_cons, a, b]; exact ih.step x' u
theorem repliesTo_up (log : Log G) (c : ℕ) : Log.repliesTo (log.map entryUp) c = log.repliesTo c := by
  rw [Log.repliesTo, List.filterMap_map]
  exact congrArg (fun f => (List.filterMap f log).reverse) (funext fun ⟨x, _⟩ => by cases x <;> rfl)
theorem reads_up {x : Owned G} {key v} : World.Reads X x.up key v ↔ World.Reads X x key v :=
  exists₂_congr fun _ _ => and_congr_left' ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩
end Refine.Moulin
