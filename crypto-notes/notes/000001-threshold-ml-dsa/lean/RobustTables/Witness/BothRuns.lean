import RobustTables.Witness.BothAdmitted
import RobustTables.Witness.Run.Beside
import RobustTables.Witness.Run.NoBlind

/-! # Accounts beside the run: a run is played to a pass, and it breaks without blinds

The scripts on the run are carried into the joined game. Their steps change the records, and the ends read the game below alone. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTables.Both (Fns Hid Records recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Joined Recording
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Carrying
variable {α β : Type}

/-- All calls of the script meet a test. -/
def Only (ok : J.R.Calls C → Prop) : J.R.Player C α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask z k => ok z ∧ ∀ r, Only ok (k r)
/-- All moves of the holders pass as they are. -/
abbrev Stays (A : J.R.Player C α) : Prop := Only (fun z => ∀ x, z = .inr (.inl x) → ¬ Ledger.Gone x ∧ Ledger.trimmed x = x) A
/-- All calls are steps of runs. -/
abbrev Turns (A : J.R.Player C α) : Prop := Only (fun z => ∃ x, z = .inr (.inr x)) A
theorem Only.bind {ok} {A : J.R.Player C α} {f : α → J.R.Player C β} (h : Only ok A) (h' : ∀ a, Only ok (f a)) : Only ok (A >>= f) := by
  induction A with
  | ret a => exact h' a
  | draw l k ih => exact fun c => ih c (h c)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem of_plain {A : J.R.Player C α} (h : Plain A) : Stays A := by
  induction A with
  | ret a => trivial
  | draw l k ih => exact fun c => ih c (h c)
  | ask z k ih => exact ⟨fun x e => by subst e; exact h.1, fun r => ih r (h.2 r)⟩
theorem of_turns {A : J.R.Player C α} (h : Turns A) : Stays A := by
  induction A with
  | ret a => trivial
  | draw l k ih => exact fun c => ih c (h c)
  | ask z k ih => exact ⟨fun x e => h.1.elim fun _ c => (nomatch e.symm.trans c), fun r => ih r (h.2 r)⟩
theorem turns_pure (a : α) : Turns (pure a : J.R.Player C α) := trivial
theorem turns_turn (x : J.R.Turn C) : Turns (Run.turn x) := ⟨⟨x, rfl⟩, fun _ => trivial⟩
theorem turns_gather {f : p.Party → J.R.Player C β} (h : ∀ j, Turns (f j)) (L m) : Turns (Run.gather f L m) := by
  induction L generalizing m with
  | nil => trivial
  | cons j L ih => exact (h j).bind fun _ => ih _
theorem turns_all {f : p.Party → J.R.Player C (Option β)} (h : ∀ j, Turns (f j)) (b) : Turns (Run.all b f) := turns_gather h _ _
theorem turns_honest {f : p.Party → J.R.Player C (Option β)} (h : ∀ j, Turns (f j)) (b) : Turns (Run.honest b f) := turns_gather h _ _
theorem turns_tally (b g h) : Turns (Run.tally (Y := J.R) (C := C) b g h) := by
  unfold Run.tally
  refine (turns_turn _).bind fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ => turns_pure _ <;> exact turns_turn _
theorem turns_round (b K K₀ n g m) : Turns (Run.round (Y := J.R) (C := C) b K K₀ n g m) := by
  unfold Run.round
  refine (turns_turn _).bind fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ => turns_pure _
  exact turns_turn _
theorem turns_rounds (b K K₀ k n g m) : Turns (Run.rounds (Y := J.R) (C := C) b K K₀ k n g m) := by
  induction k generalizing n g m with
  | zero => exact (turns_round ..).bind fun _ => turns_tally ..
  | succ k ih =>
    refine (turns_round ..).bind fun y => ?_
    split_ifs
    exacts [ih .., trivial]
theorem turns_beside (U b g y) : Turns (Run.replyBeside (Y := J.R) (C := C) U b g y) := by
  unfold Run.replyBeside Run.tallyBeside
  refine (turns_turn _).bind fun _ => Only.bind (turns_honest (fun _ => ?_) _) fun _ => Only.bind (turns_gather (fun _ => ?_) _ _) fun _ =>
    (turns_turn _).bind fun _ => Only.bind (turns_honest (fun _ => ?_) _) fun _ => Only.bind (turns_honest (fun _ => ?_) _) fun _ => turns_pure _ <;> exact turns_turn _
theorem stays_play (b K K₀) : Stays (Run.play (Y := J.R) (C := C) b K K₀) := by
  unfold Run.play
  refine (of_plain (plain_prepare b)).bind fun _ => of_turns ((turns_turn _).bind fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ => turns_rounds ..)
  exact turns_turn _
theorem stays_beside (U b K) : Stays (Run.playBeside (Y := J.R) (C := C) U b K) := by
  unfold Run.playBeside
  refine (of_plain (plain_prepare b)).bind fun _ => of_turns ((turns_turn _).bind fun _ => Only.bind (turns_honest (fun _ => ?_) _) fun _ => turns_beside ..)
  exact turns_turn _
theorem stays_falsely (b) : Stays (Run.falsely (Y := J.R) (C := C) b) := by
  unfold Run.falsely Run.echo
  refine (of_plain (plain_prepare b)).bind fun _ => of_turns ((turns_turn _).bind fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ =>
    (turns_turn _).bind fun _ => Only.bind (turns_all (fun _ => ?_) _) fun _ => turns_tally ..) <;> exact turns_turn _
theorem lifted_bind (A : J.R.Player C α) (f : α → J.R.Player C β) : lifted (A >>= f) = lifted A >>= fun r => r.elim (pure none) fun a => lifted (f a) := by
  induction A with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    rcases z with z | x
    · exact congrArg (Prog.ask _) (funext ih)
    · refine congrArg (Prog.ask _) (funext fun r => ?_)
      cases r
      exacts [rfl, ih _]

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y}
/-- The ends of such a script are the ends of its lift on the game below. Accounts and keys stay as they were. -/
theorem ends_carried {A : J.R.Player C α} (hA : Stays A) {P : α → Run.World J.R C → Prop} (h : Run.Ends {} U Q key (fixedOf w g) P A (outOf s)) :
    Ends U w Q key g t (fun r u b' => (∃ a, r = some a ∧ P a (outOf u.1)) ∧ u.2.2 = O ∧ b' = b) (lifted A) (s, K, O) b := by
  induction A generalizing s K with
  | ret a => exact ends_pure ⟨⟨a, rfl, h (a, outOf s) (mem_lawWith_pure.2 rfl)⟩, rfl, rfl⟩
  | draw l k ih =>
    intro y hy
    rw [run_eq] at hy
    obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih c (hA c) (fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨c, hc, hz⟩)) y ((run_eq (lifted (k c)) _).symm ▸ hy)
  | ask z k ih =>
    have h' : Run.Ends {} U Q key (fixedOf w g) (fun r v => ∀ K, Ends U w Q key g t (fun r u b' => (∃ a, r = some a ∧ P a (outOf u.1)) ∧ u.2.2 = O ∧ b' = b)
        (lifted (k r)) (into v, K, O) b) (call (R := Course.Calls.Reply) z) (outOf s) :=
      Run.ends_call fun y hy K => ih y.1 (s := into y.2) (hA.2 _) fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, hz⟩)
    rcases z with z | x | x
    · refine ends_seq (A := call (R := Two (fun _ => Out) Deed.Reply) (.inl z)) (f := fun r => lifted (k r)) (ends_ask (J := J) (.inl z) fun y hy => ?_)
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
      rw [bench_port, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at hv
      obtain ⟨v, e, h⟩ := of_below h' (r := (g (.inl (.inl (.inl (.inl (.inl z))))), s)) ((PMF.mem_support_pure_iff ..).2 rfl)
      rw [hv, show s = into v from e]; exact h K
    · exact ends_seq (A := play' (.inl x)) (on_move (hA.1 x rfl) (h'.mono fun _ _ e => e K))
    · exact ends_seq (A := play' (.inr x)) (on_turn (h'.mono fun _ _ e => e _))
theorem from_first {A : J.R.Player C α} (hA : Stays A) {P : α → Run.World J.R C → Prop} (h : Run.Ends {} U Q key (fixedOf w g) P A (Run.World.first J.R C)) (O) :
    Ends U w Q key g t (fun r u b' => (∃ a, r = some a ∧ P a (outOf u.1)) ∧ u.2.2 = O ∧ b' = b) (lifted A) (Both.first J C, fun _ _ => none, O) b :=
  ends_carried (s := Both.first J C) hA h

/-! ## A party that has passed holds a record -/
/-- The step is an answered start of `j` on `n`. -/
def Started (j : p.Party) (n : Name) : (x : J.R.Turn C) → x.Reply → Prop | .start l a _, some _ => l = j ∧ a = n | _, _ => False
theorem running_starts {Z : Type} {A : Z → Type} (F v) (T : J.R.Track) (x : J.R.Turn C) (j n) : Leaves (fun r => (r.2.1.runs j n ≠ none → T.runs j n ≠ none ∨ Started j n x r.1) ∧
    ∀ y ∈ r.2.2, T.runs y.1 y.2.1 ≠ none) (Course.running (Q := Z) (A := A) U F v T x) := by
  have put {l a u ph} (h : T.runs l a ≠ none) (e : (T.put l a u ph).runs j n ≠ none) : T.runs j n ≠ none := by
    by_cases c : j = l ∧ n = a
    · rw [c.1, c.2]; exact h
    · rwa [show (T.put l a u ph).runs j n = T.runs j n from (Both.Turning.twice ..).trans (if_neg c)] at e
  cases x with
  | ask z => exact lv_any _ fun _ => ⟨.inl, nofun⟩
  | fix k => exact ⟨.inl, nofun⟩
  | offer a o =>
    rw [Course.running]; split_ifs
    exacts [lv_any _ fun _ => ⟨.inl, nofun⟩, ⟨.inl, nofun⟩]
  | start l a x =>
    rw [Course.running]; refine lv_onBatch ⟨.inl, nofun⟩ fun G => ?_
    split_ifs
    · refine lv_seq _ fun d => lv_seq _ fun m => ⟨fun e => ?_, nofun⟩
      by_cases c : j = l ∧ n = a
      · exact .inr ⟨c.1.symm, c.2.symm⟩
      · exact .inl fun k => e (((Both.Turning.twice ..).trans (if_neg c)).trans k)
    · exact ⟨.inl, nofun⟩
  | reply l a y =>
    rw [Course.running]; refine lv_onBatch ⟨.inl, nofun⟩ fun G => ?_
    split
    · rename_i u e
      have old : T.runs l a ≠ none := e.trans_ne nofun
      split_ifs
      · refine lv_seq _ fun a => ?_
        dsimp only
        split_ifs
        exacts [⟨fun k => .inl (put old k), nofun⟩, lv_seq _ fun _ => ⟨fun k => .inl (put old k), nofun⟩, lv_seq _ fun _ => ⟨fun k => .inl (put old k), nofun⟩]
      · exact ⟨.inl, nofun⟩
    · exact ⟨.inl, nofun⟩
  | root l a ρ =>
    rw [Course.running]; refine lv_onBatch ⟨.inl, nofun⟩ fun G => ?_
    split
    exacts [lv_any _ fun _ => ⟨.inl, nofun⟩, ⟨.inl, nofun⟩]
  | list l a E =>
    rw [Course.running]; refine lv_onBatch ⟨.inl, nofun⟩ fun G => ?_
    split
    · rename_i u e
      have old : T.runs l a ≠ none := e.trans_ne nofun
      refine lv_any _ fun r => ⟨fun k => .inl ?_, fun y hy => ?_⟩
      · dsimp only at k
        split_ifs at k
        exacts [k, put old k]
      · dsimp only at hy
        split_ifs at hy
        · cases hy; exact old
        · cases hy
    · exact ⟨.inl, nofun⟩
theorem record_stays (c) (x : J.R.Turn C) (r : x.Reply) {j n} (h : K j n ≠ none ∨ Started j n x r) : recordOf c K x r j n ≠ none := by
  have put {l a v} (h : K j n ≠ none ∨ l = j ∧ a = n) : update K l (update (K l) a (some v)) j n ≠ none := by
    rw [Both.Turning.twice]
    split_ifs with c
    exacts [nofun, h.resolve_right fun e => c ⟨e.1.symm, e.2.symm⟩]
  cases x with
  | start l a y => cases r; exacts [h.resolve_right id, put h]
  | reply l a y =>
    cases r
    · exact h.resolve_right id
    · simp only [recordOf]; cases K l a; exacts [h.resolve_right id, put (.inl (h.resolve_right id))]
  | root l a y =>
    cases r
    · exact h.resolve_right id
    · simp only [recordOf]; cases K l a; exacts [h.resolve_right id, put (.inl (h.resolve_right id))]
  | _ => exact h.resolve_right id
/-- If `j` has started or passed on `n`, it holds a record. -/
def Holds (j : p.Party) (n : Name) (s : J.Inside C) (K : Records J) : Prop := s.1.1.1.stage j n = .passed ∨ s.1.2.1.runs j n ≠ none → K j n ≠ none
theorem ends_holds {A : J.R.Player C α} (hA : Turns A) {j n} (h : Holds j n s K) : Ends U w Q key g t (fun _ u _ => Holds j n u.1 u.2.1) (lifted A) (s, K, O) b := by
  induction A generalizing s K with
  | ret a => exact ends_pure h
  | draw l k ih =>
    intro y hy
    rw [run_eq] at hy
    obtain ⟨c, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih c (hA c) h y ((run_eq (lifted (k c)) _).symm ▸ hy)
  | ask z k ih =>
    obtain ⟨x, rfl⟩ := hA.1
    refine ends_seq (A := play' (.inr x)) (ends_call (.move (.inr x)) fun y hy => ?_)
    obtain ⟨r, hr, rfl⟩ := mem_turn hy
    refine ih _ (hA.2 _) fun e => record_stays _ x _ ?_
    rw [Both.below_turn, PMF.mem_support_map_iff] at hr
    obtain ⟨⟨⟨a, T, o⟩, u⟩, hz, rfl⟩ := hr
    rw [Both.Turning.turned_eq] at hz
    obtain ⟨runs, pass⟩ := lawWith_leaves (running_starts _ _ _ x j n) _ _ hz
    rcases o with _ | y
    · exact e.elim (fun e => .inl (h (.inl e))) fun e => (runs e).imp_left fun e => h (.inr e)
    · refine e.elim (fun e => .inl (h ?_)) fun e => (runs e).imp_left fun e => h (.inr e)
      simp only [Both.passed, Front.note] at e
      split_ifs at e
      · exact (RobustTables.Run.Note.move_stage e).imp_right fun c => by rw [c.1, c.2.1]; exact pass y rfl
      · exact .inl e
end Carrying
open Carrying

variable {U : Sets p.Party p.f} {ε : ℝ} {key : Key} {n : Name}
/-- **An honest coordinator brings the run to a pass in the joined game.** Take a batch with no corrupt preparer, a set `K` of its attempts and a key that passes its test. Under all
fixed oracles, streams and keys the script ends in a run that is not broken. All preparers have passed with the set `K`, unless the check folds and a coin has met a node. -/
theorem both_run_plays (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew n, j ∉ C) {K : Finset Name} (hK : K ⊆ (X.attempts n).toFinset)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (run U w Q key g t (lifted (Run.play n (fun _ => K) K)) (State.first J C) b).support, let F := y.1.2.1.1.1.1; let T := y.1.2.1.1.2.1; let broken := y.1.2.1.1.2.2
      ¬ broken ∧ ((F.chosen n = some K ∧ ∀ j ∈ X.crew n, F.stage j n = .passed) ∨ (J.R.blocks n ≠ none ∧ Run.Stopped n T)) := fun y hy => by
  have e := Run.play_ends (N := Q) (E := fixedOf w g) (K := fun _ => K) (K₀ := K) (r := {}) ⟨fine, ok, free, trivial, trivial, fun _ => hK, fun _ => by simp⟩ hk
  obtain ⟨⟨_, -, h⟩, -⟩ := from_first (t := t) (b := b) (stays_play n _ K) e {} y hy
  exact Run.Done.same fine.ok U h
/-- **The run comes to a pass beside corrupt preparers in the joined game.** Take a batch with no fold, any corrupt set, a set `K` of attempts and a key that passes its test. Under all
fixed oracles, streams and keys the script ends in a run that is not broken, and all honest preparers have passed with the set `K`. -/
theorem both_run_plays_beside (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (flat : J.R.blocks n = none) {K : Finset Name} (hK : K ⊆ (X.attempts n).toFinset)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (run U w Q key g t (lifted (Run.playBeside U n K)) (State.first J C) b).support, let F := y.1.2.1.1.1.1; let broken := y.1.2.1.1.2.2
      ¬ broken ∧ F.chosen n = some K ∧ ∀ j ∈ X.crew n \ C, F.stage j n = .passed := fun y hy => by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew n \ C) by
    have := Passes.wide fine.ok U.2 (b := n); have := le_card_sdiff C (X.crew n); have := card_le_card fine.sub; have := fine.card; omega)
  obtain ⟨⟨_, -, h⟩, -⟩ := from_first (t := t) (b := b) (stays_beside U n K) (Run.playBeside_ends (N := Q) (E := fixedOf w g) fine ok hk flat hK) {} y hy
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  exact ⟨fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩
/-- **After a pass beside corrupt preparers the account of the run is given and answered.** Under the same premises, with caps that have room, name the streams of accounts first. At each
end the honest preparer `j` has passed and holds a record of its run. On request it sends a message with a signature on this record, and the honest holder `l` sends values on the summary.
It needs coins of accounts that meet no node, and a signer whose signatures pass. -/
theorem account_after_pass (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (hk : KeyTest key.2) (flat : J.R.blocks n = none) {K : Finset Name}
    (hK : K ⊆ (X.attempts n).toFinset) (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) {j l : p.Party} (hj : j ∈ X.crew n \ C) (hl : l ∉ C)
    (far : ∀ r, Far g (onRun n j r)) (signs : Signs b j) :
    ∀ y ∈ (run U w Q key g t (call' (.fix {} 0) >>= fun _ => lifted (Run.playBeside U n K)) (State.first J C) b).support,
      ¬ y.1.2.1.1.2.2 ∧ y.1.2.1.1.1.1.stage j n = .passed ∧ ∃ r, y.1.2.2.1 j n = some r ∧
        ∀ z ∈ (run U w Q key g t (account (onRun n j r) j l (.inr (n, r))) y.1.2 y.2.1).support, Served z.1.1 := fun y hy => by
  have held : Ends U w Q key g t (fun _ u _ => Holds j n u.1 u.2.1) (lifted (Run.playBeside U n K)) (Both.first J C, fun _ _ => none, { fixed := some ({}, 0) }) b := by
    unfold Run.playBeside
    rw [lifted_bind]
    refine ends_seq (ends_lifted (plain_prepare n) ((Run.prepare_ends fine.ok hk n).mono ?_))
    rintro _ v ⟨μ, h⟩
    refine ends_holds ((turns_turn _).bind fun _ => Only.bind (turns_honest (fun _ => turns_turn _) _) fun _ => turns_beside ..) ?_
    rintro (e | e)
    · exact nomatch (h.ready j hj).symm.trans e
    · exact (e (by rw [show (into v : J.Inside C).1.2.1 = _ from h.track])).elim
  have both := (from_first (t := t) (b := b) (stays_beside U n K) (Run.playBeside_ends (N := Q) (E := fixedOf w g) fine ok.course hk flat hK) { fixed := some ({}, 0) }).and held
  obtain ⟨⟨⟨_, -, h⟩, oath, keys⟩, held⟩ := ends_seq (A := call' (.fix {} 0)) (f := fun _ => lifted (Run.playBeside U n K)) (u := State.first J C) (on_fix both) y hy
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j hj).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (held (.inl ((h.done j hj).2 e)))
  obtain ⟨-, -, -, G, hG, -⟩ := (ends_kept fine _ (first_kept fine) y hy).records j n r hr
  refine ⟨fun c => (h.broken.1 c).elim fun _ x => x.2 e, (h.done j hj).2 e, r, hr, each_account_given fine ok room w Q key g t b _ (mem_sdiff.1 hj).2 hl _ _ y hy
    (by rw [oath]; nofun) (fun c => by simp [Both.groundOf, c] at hG) (by rw [oath]) (if_pos hr) (far r) (keys ▸ signs)⟩
/-- **The blinds are needed in the joined game.** Take a batch with no fold, an attempt and no corrupt preparer, and a key that passes its test. If the hidden pieces of the blinds are
zero, a script that hands one false `e_u` to all preparers ends in a broken run, which the game counts as a win, under all fixed oracles, other streams and keys. -/
theorem both_blind_needed (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew n, j ∉ C) (flat : J.R.blocks n = none) {a : Name}
    (ha : a ∈ X.attempts n) (w : Hid J C) (zero : w.2.2 = 0) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (run U w Q key g t (lifted (Run.falsely n)) (State.first J C) b).support, y.1.2.1.1.2.2 := fun y hy => by
  obtain ⟨⟨_, -, h⟩, -⟩ := from_first (t := t) (b := b) (stays_falsely n) (Run.falsely_ends (N := Q) (E := fixedOf w g) fine ok hk free flat ha zero) {} y hy
  exact h
/-- **The premises beside a corrupt preparer are met** among 4 holders with a stock key, for each scheme and each length of digests. All four prepare, one of them is corrupt, and the
coins of accounts can be set off the nodes. -/
theorem account_after_pass_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ ∀ (Γ : Scheme) (d : ℕ), ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Joint) (n : Name), JointFits J C U Γ d ∧ J.R.blocks n = none ∧
      X.crew n = univ ∧ #C = 1 ∧ X.attempts n ≠ [] ∧ ∃ g : Fns J C, ∀ S, Far g S := by
  obtain ⟨p, d, X, _, _, e, h, all⟩ := joint_met _ List.mem_cons_self
  simp only [Prod.mk.injEq] at e
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  refine ⟨p, X, ‹_›, ‹_›, (0, s), e.1, e.2.1, hs, hk, fun Γ d => ?_⟩
  have whole : #(univ : Finset p.Party) = 4 := by simp [e.1]
  obtain ⟨n, hn⟩ : ∃ n, X.crew n = univ := (h.laid.often univ (by rw [h.ok.holders.2.1]; omega)).nonempty
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := 1) (by omega)
  obtain ⟨U, J, fits⟩ := all Γ d C (by omega)
  obtain ⟨g, -, -, -, -, far⟩ := both_far_met fits.large.2 fun z => (Both.laws J C (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  refine ⟨C, U, J, n, fits, by rw [fits.run.folds, if_neg (by rw [hn]; omega)], hn, hC, fun c => ?_, g, far⟩
  simpa [h.laid.attempts] using congrArg List.length c

end RobustTables.Witness
