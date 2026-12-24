import Glaze.Finer.Game.Proof.Generated.WireSealsSteps
-- A copy of `Glaze.Game.Proof.Generated.WireSealsBase` for cells of 11 bits and more signers.
/-! # What the steps of the desk keep -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr k : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ)

/-! ## Calls of the board -/
theorem hosting_check (l x) (d : Desk π test) : hosting C k z i (.inr (.check l x)) d = pure (x ∈ d.board.signed l, d) := rfl
theorem hosting_read (v U) (d : Desk π test) : hosting C k z i (.inr (.read v U)) d = pure (d.board.mail (v, U, i), d) := rfl
theorem hosting_sign (x) (d : Desk π test) : hosting C k z i (.inr (.sign x)) d =
    pure ((), d.setBoard { d.board with signed := update d.board.signed i (insert x (d.board.signed i)) }) := rfl
theorem serve_checks_hosting (a) (d : Desk π test) : (checks a).serve (hosting C k z i) d = pure (fun l => a l ∈ d.board.signed l, d) := by
  rw [checks, serve_each_still (g := fun l => pure (a l ∈ d.board.signed l)) fun l => serve_call .., each_pure]; rfl

/-! ## Frames -/
/-- Only the board and the flag `odd` change. -/
def Inside (d d' : Desk π test) : Prop := ∃ b o, d' = { d.setBoard b with odd := o } ∧ (d.odd → o)
theorem Inside.refl (d : Desk π test) : Inside d d := ⟨d.board, d.odd, rfl, id⟩
theorem Inside.trans {d d' d'' : Desk π test} : Inside d d' → Inside d' d'' → Inside d d''
  | ⟨_, _, e, h⟩, ⟨b, o, e', h'⟩ => ⟨b, o, by subst e e'; rfl, fun x => h' (by subst e; exact h x)⟩
theorem ideal_inside (c x) (d : Desk π test) : Leaves (fun r => Inside d r.2) (d.ideal C c x) := lv_map (lv_all _ fun r => ⟨r.2, d.odd, rfl, id⟩)
theorem flag_inside (P) (d : Desk π test) : Inside d (d.flag P) := ⟨d.board, _, rfl, .inl⟩
theorem hosting_inside (y) (d : Desk π test) : Leaves (fun r => Inside d r.2) (hosting C k z i y d) := by
  rcases y with y | x
  · exact lv_map (lv_all _ fun _ => .refl d)
  · cases x with
    | send v U l s => exact lv_mono (ideal_inside C (some i) (.send v U l s) (d.flag (d.dealt (v, U, l) ≠ none))) fun _ => (flag_inside _ d).trans
    | mask v l =>
      have id := ideal_inside C (some i) (.mask v l) d
      simp only [hosting]
      split_ifs
      · exact lv_seq _ fun _ => id
      · refine lv_seq _ fun κ => ?_
        cases κ; exacts [flag_inside True d, lv_map (lv_all _ fun _ => .refl d)]
      · exact id
      · exact lv_map (lv_all _ fun _ => flag_inside (¬ Hidden C z (named v i l)) d)
    | sign x => exact ideal_inside C (some i) (.sign x) d
    | check l x => exact ideal_inside C (some i) (.check l x) d
    | read v U => exact ideal_inside C (some i) (.read v U) d
    | coins x y => exact ideal_inside C (some i) (.coins x y) d
theorem serve_inside {α : Type} (p : Calls₅ Γ α) (d : Desk π test) : Leaves (fun r => Inside d r.2) (p.serve (hosting C k z i) d) :=
  lv_keeps (I := Inside d) (fun y d' h => lv_mono (hosting_inside C k z i y d') fun _ => h.trans) p (.refl d)
/-- Only the inner game and the flag `odd` change. -/
def Played (d d' : Desk π test) : Prop := ∃ g o, d' = { d with game := g, odd := o } ∧ (d.odd → o)
theorem play_played (x) (d : Desk π test) : Leaves (fun r => Played d r.2) (play C n Qr k z i run x d) :=
  lv_ite (fun _ => lv_map (lv_mono (serve_inside C k z i _ d) fun _ ⟨_, o, e, h⟩ => ⟨_, o, by rw [e]; rfl, h⟩)) fun _ => ⟨d.game, d.odd, rfl, id⟩
/-- The log, the counts, the first messages, the digests, the listed keys and the flag `clash` stay. -/
structure Calm (d d' : Desk π test) : Prop where
  (log : d'.log = d.log) (count : d'.count = d.count) (first : d'.first = d.first) (seen : d'.seen = d.seen) (clash : d'.clash = d.clash)
  (keys : d'.register.keys = d.register.keys) (odd : d.odd → d'.odd)
theorem Calm.trans {d d' d'' : Desk π test} (h : Calm d d') (h' : Calm d' d'') : Calm d d'' :=
  ⟨h'.log.trans h.log, h'.count.trans h.count, h'.first.trans h.first, h'.seen.trans h.seen, h'.clash.trans h.clash, h'.keys.trans h.keys, fun x => h'.odd (h.odd x)⟩
theorem Played.calm {d d' : Desk π test} : Played d d' → Calm d d' | ⟨_, _, e, h⟩ => by subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩
theorem acting_calm (x t) (d : Desk π test) : Leaves (fun r => Calm d r.2) (acting C n Qr k z i run x t d) := by
  refine lv_bind (play_played C n Qr k z i run x d) fun r h => ?_
  have c := h.calm
  dsimp only; split
  · exact lv_seq _ fun _ => c.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact c
  · exact c.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · refine lv_pure ?_; dsimp only; split_ifs; exacts [c.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, c]
theorem dealing_calm (v) (d : Desk π test) : Leaves (fun r => Calm d r.2) (dealing C n Qr k z i run v d) :=
  lv_bind (play_played C n Qr k z i run _ d) fun _ h => lv_seq _ fun _ => lv_seq _ fun _ => lv_mono (acting_calm C n Qr k z i run _ _ _) fun _ =>
    Calm.trans (h.calm.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl⟩)
theorem reading_calm (t es) (d : Desk π test) : Leaves (fun r => Calm d r.2) (reading C n Qr k z i run t es d) :=
  lv_seq _ fun _ => lv_seq _ fun _ => lv_mono (acting_calm C n Qr k z i run _ _ _) fun _ => Calm.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl⟩
/-- What a move does to first messages, digests and flags. -/
def Noted (d d' : Desk π test) : Prop := (d.odd → d'.odd) ∧ (d'.first = d.first ∧ d.seen ⊆ d'.seen ∧ d'.clash = d.clash ∨
  ∃ i run b s, d'.first = update d.first (i, run) (some (b, s)) ∧ d'.seen = insert (i, b.digest) d.seen ∧ d'.clash = (d.clash ∨ (i, b.digest) ∈ d.seen))
theorem Calm.noted {d d' : Desk π test} (h : Calm d d') : Noted d d' := ⟨h.odd, .inl ⟨h.first, h.seen.ge, h.clash⟩⟩
theorem working_noted (x) (d : Desk π test) : Leaves (fun r => Noted d r.2) (working C n Qr k z i run x d) := by
  have act (x t) (d' : Desk π test) (h : Calm d d') : Leaves (fun r => Noted d r.2) (acting C n Qr k z i run x t d') :=
    lv_mono (acting_calm C n Qr k z i run x t d') fun _ c => (h.trans c).noted
  have same : Noted d { d with register.fixed := True } := Calm.noted ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  unfold working; dsimp only; split
  · refine lv_ite (fun _ => lv_seq _ fun e => lv_bind (acting_calm C n Qr k z i run _ _ _) fun r c => lv_pure ?_) fun _ => same
    dsimp only; split
    · exact ⟨c.odd, .inr ⟨i, run, _, _, by rw [c.first], by rw [c.seen], by rw [c.clash, c.seen]⟩⟩
    · exact ⟨c.odd, .inl ⟨c.first, c.seen.ge, c.clash⟩⟩
  · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · cases (d.view (i, run)).bind (·.2) with
    | none => exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    | some a => exact lv_ite (fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · cases d.view (i, run) with
    | none => exact same
    | some t =>
      refine lv_ite (fun _ => ?_) fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      split_ifs
      · exact lv_mono (dealing_calm C n Qr k z i run _ _) fun _ c => (Calm.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ c).noted
      · exact lv_mono (reading_calm C n Qr k z i run _ _ _) fun _ c => (Calm.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ c).noted
      · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem desk_noted (x) (d : Desk π test) : Leaves (fun r => Noted d r.2) (desk C n Qr k z x d) := by
  have same : Noted d d := ⟨id, .inl ⟨rfl, Subset.refl _, rfl⟩⟩
  have reg (r) : Noted d { d with register := r } := same
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact lv_map (lv_all _ fun _ => same)
  · cases y <;> simp only [desk]
    · exact lv_map (lv_all _ fun _ => same)
    · exact lv_map (lv_all _ fun _ => same)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> refine lv_seq _ fun _ => ?_ <;> split <;> exact lv_map (lv_all _ fun _ => ⟨id, .inl ⟨rfl, subset_insert .., rfl⟩⟩)
  · exact lv_ite (fun _ => lv_map (working_noted C n Qr k z i run x d)) fun _ => same
  · exact same
  · simp only [desk]
    refine lv_ite (fun _ => ?_) fun _ => same
    cases x <;> first | exact lv_map (lv_all _ fun _ => reg _) | skip
    exact lv_ite (fun _ => lv_map (lv_map (lv_all _ fun _ => same))) fun _ => lv_map (lv_all _ fun _ => reg _)
theorem Noted.clash {d d' : Desk π test} (h : Noted d d') (c : d.clash) : d'.clash := by
  rcases h.2 with ⟨-, -, e⟩ | ⟨_, _, _, _, -, -, e⟩ <;> rw [e]; exacts [c, .inl c]
/-- The flags stay up. -/
theorem serve_clash {α : Type} (p : Prog (Move (scheme₆ π test)) Move.Reply α) {d : Desk π test} (c : d.clash) :
    Leaves (fun r => r.2.clash) (p.serve (desk C n Qr k z) d) :=
  lv_keeps (I := Desk.clash) (fun x d c => lv_mono (desk_noted C n Qr k z x d) fun _ h => h.clash c) p c
theorem serve_odd {α : Type} (p : Prog (Move (scheme₆ π test)) Move.Reply α) {d : Desk π test} (c : d.odd) :
    Leaves (fun r => r.2.odd) (p.serve (desk C n Qr k z) d) :=
  lv_keeps (I := Desk.odd) (fun x d c => lv_mono (desk_noted C n Qr k z x d) fun _ h => h.1 c) p c
/-- The digests of first messages are noted, and without a clash they differ from run to run. -/
def Unique (d : Desk π test) : Prop := (∀ i run y, d.first (i, run) = some y → (i, y.1.digest) ∈ d.seen) ∧
  (¬ d.clash → ∀ i run run' y y', d.first (i, run) = some y → d.first (i, run') = some y' → y.1.digest = y'.1.digest → run = run')
theorem Noted.unique {d d' : Desk π test} (h : Noted d d') (u : Unique d) : Unique d' := by
  rcases h.2 with ⟨f, s, c⟩ | ⟨j, r, b, s, f, e, c⟩
  · exact ⟨fun i run y a => s (u.1 i run y (f ▸ a)), by rw [f, c]; exact u.2⟩
  · have get {i run y} (a : d'.first (i, run) = some y) : (i, run) = (j, r) ∧ y = (b, s) ∨ (i, run) ≠ (j, r) ∧ d.first (i, run) = some y := by
      rw [f] at a; by_cases q : (i, run) = (j, r)
      · rw [q, update_self] at a; exact .inl ⟨q, (Option.some.inj a).symm⟩
      · rw [update_of_ne q] at a; exact .inr ⟨q, a⟩
    refine ⟨fun i run y a => ?_, fun nc i run run' y y' a a' q => ?_⟩
    · rw [e]; rcases get a with ⟨q, rfl⟩ | ⟨-, a⟩
      · cases q; exact mem_insert_self ..
      · exact mem_insert_of_mem (u.1 _ _ _ a)
    · rw [c, not_or] at nc
      rcases get a with ⟨p, rfl⟩ | ⟨p, a⟩ <;> rcases get a' with ⟨p', rfl⟩ | ⟨p', a'⟩
      · cases p; cases p'; rfl
      · cases p; exact absurd (q ▸ u.1 _ _ _ a') nc.2
      · cases p'; exact absurd (q ▸ u.1 _ _ _ a) nc.2
      · exact u.2 nc.1 _ _ _ _ _ a a' q
/-- Without a clash, the key of a mixed pair is that of the run that sent the first message. -/
theorem Unique.mixed {d : Desk π test} (u : Unique d) (c : ¬ d.clash) {v i run s} (h : d.first (i, run) = some (v i, s)) (l) :
    d.mixed v i l = some <$> ask (.key (named v i l) (s l)) := by
  have e : ∃ y : Body Γ.ρ × (Party Γ.ρ → Shared32), y.1 = v i ∧ ∃ run, d.first (i, run) = some y := ⟨_, rfl, run, h⟩
  obtain ⟨a, run', b⟩ := e.choose_spec
  have := u.2 c i run run' _ _ h b (by rw [a])
  subst this
  rw [Desk.mixed, anyOf, dif_pos e, ← Option.some.inj (h.symm.trans b)]; rfl

/-! ## The desk in mode 0, between moves -/
def Desk.runOf (d : Desk π test) (i : Party Γ.ρ) (run : ℕ) : Option (Run Γ.ρ) := ((d.game.state i).1 run).1
structure Sane (d : Desk π test) : Prop where
  unique : Unique d
  view : ∀ i ∉ C, ∀ run, d.view (i, run) = (d.runOf i run).map fun r => (r.trail, r.ident)
  idle : ∀ i ∉ C, ∀ run, ∀ r ∈ d.runOf i run, r.dealt = false
  /-- Each first message came from a step of key generation in the log. -/
  count : ∀ i, d.count i ≤ (unsigned d.log).events.countP fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
  started : ∀ i run, d.first (i, run) ≠ none → i ∉ C ∧ ∃ t, d.log.Started i run t
  own : ∀ i ∉ C, ∀ run, ∀ r ∈ d.runOf i run, ∃ b s, d.first (i, run) = some (b, s) ∧ (r.trail = [] → r.own = b ∧ r.ident = none) ∧
    (r.trail ≠ [] → r.trail.step 1 i = b ∧ ∀ l, .inl ([], r.trail.step 1 l) ∈ d.board.signed l)
  keys : ∀ l ∉ C, d.register.keys l = z.public l
  links : ∀ i run y, d.first (i, run) = some y → ∀ l ∉ C, l ≠ i → ∃ j : Fin R₀, y.1.tag.1 l = π.toBytes (z.link (j, i, l)).1
  firsts : ∀ l ∉ C, ∀ b, .inl ([], b) ∈ d.board.signed l → ∃ run s, d.first (l, run) = some (b, s)
  live : ∀ x ∈ d.register.live, d.board.Certified x
  loaded : ∀ i ∉ C, ∀ x, (d.game.state i).2 x ≠ none → x ∈ d.register.live
/-- The invariant holds at the start, and each move keeps it. -/
def Keeps : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test R₀ (C : Finset (Party Γ.ρ)) n Qr (z : Stock π R₀),
  Sane C z (start C z : Desk π test) ∧ ∀ x (d : Desk π test), Sane C z d → Leaves (fun r => Sane C z r.2) (desk C n Qr 0 z x d)

end Glaze.Game.Generated.Seal
