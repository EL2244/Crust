import Refine.MoulinHelped.Witness.Plays
open MoulinMajority MoulinHelped
/-! # A run of the code's world on wider caps, and the sessions of its online phases -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority Aeneas.Std
variable {G : MoulinHelped.Setup} {k : MoulinHelped.Kit G} {X : Tables} {β : Type} {w : World G} {u : Fin 2 → Fin 64 → Fin 256}

theorem after_cases {P : Option Bytes × World G → Prop} {r : Result β} {f} (h₀ : P (none, { w with broke := true })) (h : ∀ x, P (f x)) :
    P (w.after r f) := by unfold World.after; split; exacts [h _, h₀]

/-! ## What a reply keeps -/
/-- Sessions keep their identifiers and their shares, and requests stay. -/
def Lasts (w w' : World G) : Prop :=
  (∀ (i : ℕ) e, w.sessions[i]? = some e → e.id ≠ none → ∃ e' ∈ w'.sessions[i]?, e'.id = e.id ∧ e'.base = e.base) ∧ w.signed ⊆ w'.signed
theorem Lasts.same {w' : World G} (a : w'.sessions = w.sessions) (b : w'.signed = w.signed) : Lasts w w' :=
  ⟨fun _ e h _ => ⟨e, a ▸ h, rfl, rfl⟩, b ▸ List.Subset.refl _⟩
theorem Lasts.trans {a b c : World G} (h : Lasts a b) (h' : Lasts b c) : Lasts a c := ⟨fun i e u v =>
  let ⟨e', u', p, q⟩ := h.1 i e u v; let ⟨e'', u'', p', q'⟩ := h'.1 i e' u' (p ▸ v); ⟨e'', u'', p'.trans p, q'.trans q⟩, List.Subset.trans h.2 h'.2⟩
theorem Lasts.set {c : ℕ} {e e₁ : Session G} (he : ∀ x ∈ w.sessions[c]?, x.id = e.id ∧ x.base = e.base) {w' : World G} (a : w'.sessions = w.sessions.set c e₁) (b : w'.signed = w.signed)
    (p : e₁.id = e.id ∧ e₁.base = e.base := by exact ⟨rfl, rfl⟩) : Lasts w w' := by
  refine ⟨fun i x h _ => ?_, b ▸ List.Subset.refl _⟩
  by_cases c' : c = i
  · subst c'; exact ⟨e₁, a ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, p.1.trans (he x h).1.symm, p.2.trans (he x h).2.symm⟩
  · exact ⟨x, a ▸ (List.getElem?_set_ne c').trans h, rfl, rfl⟩
theorem round_lasts {c e id y u} (he : w.sessions[c]? = some e) : Lasts w (w.round X c e id y u).2 := by
  have at' {c : ℕ} {e : Session G} (he : w.sessions[c]? = some e) : ∀ x ∈ w.sessions[c]?, x.id = e.id ∧ x.base = e.base := fun x h => by cases he.symm.trans h; exact ⟨rfl, rfl⟩
  have two {b : ℕ} {e' : Session G} {b' s} (hb : w.sessions[b]? = some e') (ne : e'.stands ≠ e.stands) :
      Lasts w (World.put { w with sessions := w.sessions.set b { e' with stands := b' } } c e s) :=
    Lasts.trans (b := { w with sessions := w.sessions.set b { e' with stands := b' } }) (Lasts.set (at' hb) rfl rfl) (Lasts.set (c := c) (e := e)
      (fun x h => at' he x ((List.getElem?_set_ne fun v => ne (by subst v; cases hb.symm.trans he; rfl)).symm.trans h)) rfl rfl)
  rcases e with ⟨j, t, base, st, i⟩
  cases st <;> simp only [World.round]
  case key | move | batch =>
    refine after_cases (P := fun r => Lasts w r.2) (.same rfl rfl) ?_
    rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact .set (at' he) rfl rfl
  case confirmKey | confirmMove =>
    refine after_cases (P := fun r => Lasts w r.2) (.same rfl rfl) ?_
    rintro (_ | _) <;> exact .set (at' he) rfl rfl
  case signs | briefs =>
    split
    · rename_i hb
      refine after_cases (P := fun r => Lasts w r.2) (.same rfl rfl) ?_
      rintro ⟨(_ | _) | _, _, _⟩ <;> exact two hb (by simp)
    · exact .same rfl rfl
  all_goals exact .same rfl rfl
theorem reply_lasts {c y} : Lasts w (World.move k X u (.reply c y) w).2 := by
  simp only [World.move]
  split
  swap; · exact .same rfl rfl
  unfold World.reply
  split
  · exact .same rfl rfl
  rename_i e he
  dsimp only
  split
  · exact .set (e := e) (fun x h => by cases he.symm.trans h; exact ⟨rfl, rfl⟩) rfl rfl
  have r := round_lasts (X := X) (id := e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y))))) (y := y) (u := Rust.arr _ (u 0)) he
  dsimp only
  split
  swap; · exact r
  refine ⟨fun i x h n => ?_, r.2⟩
  obtain ⟨x', h', p, q⟩ := r.1 i x h n
  by_cases c' : c = i
  · subst c'; cases he.symm.trans h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 n
    exact ⟨{ x' with id := some _ }, by rw [Option.mem_def, List.getElem?_modify_eq, h']; rfl, by rw [hv]; rfl, q⟩
  · exact ⟨x', by rw [Option.mem_def, List.getElem?_modify_ne _ _ c']; exact h', p, q⟩

/-! ## Wider caps -/
/-- The setup G with room for 2^20 moves. -/
abbrev roomy (G : MoulinHelped.Setup) : MoulinHelped.Setup := { G with maxRuns := 2 ^ 20, maxBatches := 2 ^ 20, maxReshares := 2 ^ 20, maxAttempts := 2 ^ 28 }
def kitUp (k : MoulinHelped.Kit G) : MoulinHelped.Kit (roomy G) := ⟨k.K, k.host, k.m⟩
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
  case signs b s | briefs b s =>
    rw [at_up]
    rcases w.sessions[b]? with _ | ⟨_, _, _, st', _⟩
    · rfl
    cases st' <;> first | rfl | exact after_up (by rintro ⟨(_ | _) | _, _, _⟩ <;> simp [World.put, World.up, Session.up, List.map_set])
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
  refine ite_up Iff.rfl (after_up ?_) (after_up ?_) <;> rintro ⟨⟨_, _⟩ | _, _⟩ <;> simp [World.put, World.up, Session.up, List.map_set]
/-- The world reads no cap but those on keys, so a run is also a run on wider caps. -/
theorem Plays.up {log} (h : Plays k X log w) : Plays (kitUp k) X (log.map entryUp) w.up := by
  induction h with
  | first seeds => exact Plays.first (k := kitUp k) (X := X) seeds
  | @step log w x u _ ih =>
    have go (x' : Call (roomy G)) {y w'} (e : World.move (kitUp k) X u x' w.up = (y, w')) : Plays (kitUp k) X (⟨x', y⟩ :: log.map entryUp) w' := by
      have := ih.step x' u; rwa [e] at this
    cases x with
    | ora z => exact go (.ora z) rfl
    | fn f => exact go (.fn f) rfl
    | committee ρ y => exact go (.committee ρ y) (enrol_up ρ y)
    | start j t => exact go (.start j t) (ite_up Iff.rfl (start_up (w := { w with count := w.count.after j t }) ..) rfl)
    | reply c y => exact go (.reply c y) (ite_up Iff.rfl (reply_up ..) rfl)
    | stop c => exact go (.stop c) (stop_up c)
    | sign c r => exact go (.sign c r) (ite_up Iff.rfl (sign_up ..) rfl)
theorem reads_up {x : Owned G} {key v} : World.Reads X x.up key v ↔ World.Reads X x key v :=
  exists₂_congr fun _ _ => and_congr_left' ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩
end Refine.Helped
