import LateApproval.Proof.Games
import MoulinTables.Proof.Engine.Runs.ToRuns

/-! # From the messages of the engine to its functionality, for each test on the message -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinTables MoulinTables.Run MoulinTables.Wire MoulinTables.Run.Frame MoulinTables.Run.Swap MoulinTables.Run.Local
open MoulinCores.Run (Enters.bare Enters.passing Enters.ideal_law Enters.passing_law)
open MoulinCores.Run.Swap (lift aside_serve serve_quiet serve_forM calls_aside calls_forM)
variable [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (T : Book p → Bytes → Prop) (N : ℕ)
section Ports
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}
/-- The game, for each way to draw the noise. -/
def playAt (E : Ports F C C' Q A Z β B) (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) (aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds))
  let r ← (P w).serve (hosting N E key υ) {}
  pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ ¬ T r.2.desk.book r.1.1))
variable {b : (c : Q) → σ → Prog Q' A' (A c × σ)} {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} (s : σ)
theorem play_serve {σ' : Type} {t : (c : Bytes ⊕ F.Turn C C' Z) → σ' → F.Player C C' Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ')}
    (a : (F.Dg → F.Rounds) → σ' → σ) (J : (F.Dg → F.Rounds) → F.Home → σ' → Prop) (s' : σ') (start : ∀ υ, a υ s' = s ∧ J υ {} s')
    (e : ∀ key υ c h s, J υ h s → (hosting N E key υ c h).serve (lift (lift b)) (a υ s) =
      (fun r => ((r.1.1, r.2), a υ r.1.2)) <$> (t c s).serve (hosting N E' key υ) h ∧
      Leaves (fun r => J υ r.2 r.1.2) ((t c s).serve (hosting N E' key υ) h))
    (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prod.fst <$> (playAt T N E P).serve b s = playAt T N E' (fun w => Prod.fst <$> (P w).serve t s') := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  have k (key w υ) := (start υ).1 ▸ swap (a υ) (J υ) (e key υ) (P w) {} s' (start υ).2
  rw [playAt, playAt, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, k, serve_map, serve_pure, map_pure]
  rfl
end Ports
variable (X : F.Rules C C')
def onRunsAt (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile matching).Pr (playAt T N (F.runPorts C C') P)

/-- The game below the simulator is the game on the functionality. -/
theorem play_bare (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) : Prod.fst <$> (playAt T N (F.mailPorts C C') P).serve (Enters.bare X.profile matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      playAt T N (barePorts F C C') (fun w => through X (P w)) := by
  refine play_serve T N _ whole Inv _ (fun υ => ⟨rfl, nofun, fun _ _ _ h => by simp [nameOf] at h⟩) ?_ P
  have W := mail_bridge X
  have mail (key : Key) (υ) (z : F.Mail C C') (h s) : (hosting N (F.mailPorts C C') key υ (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  have keep (key υ h) (s : (F.setting C C').Sim) (j : Inv υ h s) (x : F.Turn C C' (F.setting C C').Adv) (hx : ∀ k, x ≠ .fix k) : Leaves (fun r => Inv υ r.2 r.1.2)
      (((·, s) <$> call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr x)).serve
        (hosting N (barePorts F C C') key υ) h) := by
    rw [serve_map, serve_call]
    exact leaves_map' (turn_fixed N key υ h x hx) fun r e => ⟨fun a => j.1 (e ▸ a), j.2⟩
  have sim (key υ h) {s : (F.setting C C').Sim} (j : Inv υ h s) {c : (F.setting C C').Bare} (hc : (simulator X.profile matching c s).Calls isFix 0)
      (e : simulator X.profile matching c (whole υ s) = (fun r => (r.1, onto (s.known.map (Swap.patch υ)) r.2)) <$> simulator X.profile matching c s)
      (l : Leaves (fun r => r.2.known = s.known ∧ Local.Within (Swap.Holds υ s.known) r.2) (simulator X.profile matching c s)) :
      let y := ((simulator X.profile matching c s).via fun z => call (R := Two (fun _ => Out)
        (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve (hosting N (barePorts F C C') key υ) h
      (fun r => ((r.1, h), r.2)) <$> port (acts (simulator X.profile matching c (whole υ s))) = (fun r => ((r.1.1, r.2), whole υ r.1.2)) <$> y ∧
        Leaves (fun r => Inv υ r.2 r.1.2) y := by
    have l' : Leaves (fun r => r.2.known = s.known ∧ Local.Within (Swap.Holds υ s.known) r.2) (port (F := F) (acts (simulator X.profile matching c s))) :=
      leaves_via (leaves_via l _) _
    intro y
    simp only [y, serve_acts N key υ hc]
    refine ⟨?_, leaves_map' l' fun r hr => ⟨fun a => hr.1 ▸ j.1 a, hr.1 ▸ hr.2⟩⟩
    rw [e, acts, via_map, port_map, Functor.map_map, Functor.map_map, map_eq_pure_bind, map_eq_pure_bind]
    exact bind_leaves l' fun r hr => by simp only [whole, hr.1]
  rintro key υ (z | z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z) h s J
  · refine ⟨by simp only [hosting, serve_map, serve_hashed, serve_call, Functor.map_map], ?_⟩
    simp only [serve_map, serve_call, hosting, Functor.map_map]
    exact leaves_map _ fun _ => J
  · exact ⟨(turn_hash N (E := F.mailPorts C C') (E' := barePorts F C C') key υ h _ z).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.hash z) fun _ => nofun⟩
  · exact ⟨(turn_key N key υ h _ W a b).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.key a b) fun _ => nofun⟩
  · simp only [serve_map, serve_call, hosting, turnBy]
    obtain ⟨known, runs, tracks, sent, told, made⟩ := s
    split
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (J.1 ‹_›)
      exact ⟨rfl, J⟩
    · refine ⟨by cases known <;> rfl, leaves_map _ fun r => ⟨fun _ => rfl, fun i n rid hr => ?_⟩⟩
      obtain ⟨t, e, ht⟩ := J.2 i n rid hr
      cases e
      exact ⟨t, rfl, ht⟩
  · exact ⟨rfl, J⟩
  · exact ⟨(turn_draw N key υ h _ W j).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.draw j) fun _ => nofun⟩
  · simp only [serve_seq, serve_call, map_bind, hosting, turnBy]
    split
    · rename_i g
      obtain ⟨known, runs, tracks, sent, told, made⟩ := s
      obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (J.1 g.1)
      have one (rid : F.Dg) (n : ℕ) (h' : F.Home) := sim key υ h' (s := ⟨some fun P => { t P with src := update (t P).src rid (withRounds ((t P).src rid) (υ rid)) },
        runs, tracks, sent, told, made⟩) ⟨fun _ => rfl, fun i n r hr => by
          obtain ⟨t', e, ht⟩ := J.2 i n r hr
          cases e
          refine ⟨_, rfl, fun P => ?_⟩
          by_cases a : r = rid
          · subst a; simp only [update_self]; rfl
          · simpa only [update_of_ne a] using ht P⟩ (c := .started j n x rid) (MoulinCores.Run.Enters.started_calls ..) (started_onto _ _ _ _ fun _ => rfl)
        (started_leaves _ _ (fun i n r hr => by
          obtain ⟨t', e, ht⟩ := J.2 i n r hr
          cases e
          refine ⟨_, rfl, fun P => ?_⟩
          by_cases a : r = rid
          · subst a; simp only [update_self]; rfl
          · simpa only [update_of_ne a] using ht P) _ _ ⟨_, rfl, fun P => by simp only [update_self]; rfl⟩)
      have same (rid : F.Dg) : whole υ ⟨some fun P => { t P with src := update (t P).src rid (withRounds ((t P).src rid) (υ rid)) }, runs, tracks, sent, told, made⟩ =
          whole υ ⟨some t, runs, tracks, sent, told, made⟩ := by
        simp only [whole, onto, Option.map]
        congr 2; funext P
        simp only [Swap.patch]
        congr 1; funext r
        by_cases a : r = rid
        · subst a; simp only [update_self]; rfl
        · simp only [update_of_ne a]
      simp only [same] at one
      refine ⟨?_, ?_⟩
      · rw [serve_map, serve_port, bind_map_left]
        simp only [mailPorts, serve_call, Enters.bare, front, port_bind, map_bind]
        refine congrArg _ (funext fun a => ?_)
        obtain _ | ⟨rid, n⟩ := a
        · cases x <;> rfl
        · cases x <;>
          · simp only [serve_seq, serve_call, hosting, turnBy, if_pos g, pure_bind, serve_map, Option.getD, Option.map, port_map, Functor.map_map]
            have this (h' : F.Home) := congrArg (Functor.map fun r => ((some (rid, r.1.1), r.1.2), r.2)) (one rid n h').1
            simp only [Functor.map_map] at this
            exact this _
      · rw [bind_map_left]
        refine leaves_seq _ fun a => ?_
        obtain _ | ⟨rid, n⟩ := a
        · cases x <;> exact J
        · cases x <;>
          · simp only [serve_seq, serve_call, hosting, turnBy, if_pos g, pure_bind, serve_map, Option.getD, Option.map]
            exact leaves_map' (one rid n _).2 fun _ h => h
    · exact ⟨rfl, J⟩
  · exact ⟨(turn_collect N key υ h _ W j n).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.collect j n) fun _ => nofun⟩
  · exact ⟨(turn_commit N (E := F.mailPorts C C') (E' := barePorts F C C') key υ h _ j a).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.commit j a) fun _ => nofun⟩
  · exact ⟨rfl, keep key υ h s J (.show j n i k) fun _ => nofun⟩
  · exact ⟨(turn_late N (E := F.mailPorts C C') (E' := barePorts F C C') key υ h _ x).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.late x) fun _ => nofun⟩
  · rw [mail]
    cases z with
    | hash z => exact ⟨rfl, keep key υ h s J (.engine (.hash z)) fun _ => nofun⟩
    | join j n y => exact sim key υ h J (join_calls ..) (join_onto _ _ J.2 holds_flat y) (join_leaves _ _ J.2 y)
    | reply j n y => exact sim key υ h J (reply_calls ..) (reply_onto _ _ J.2 holds_flat y) (reply_leaves _ _ J.2 y)
    | verdict j n y => exact sim key υ h J (verdict_calls ..) (verdict_onto _ _ J.2 holds_flat y) (verdict_leaves _ _ J.2 y)

/-- Each entry is handed in at its call. -/
theorem play_passing (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    (playAt T N (barePorts F C C') P).via (Enters.passing id) = playAt T N (F.runPorts C C') P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (barePorts F C C') (F.runPorts C C') :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call ..⟩
  have := play_serve T N (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (E := barePorts F C C')
    (E' := F.runPorts C C') () (t := fun c s => (·, s) <$> call c) (fun _ s => s) (fun _ _ _ => True) () (fun _ => ⟨rfl, trivial⟩) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key υ c h s _
  refine ⟨?_, leaves_true _⟩
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z
  · simp only [hosting, serve_map, serve_hashed, Functor.map_map]
  · exact turn_hash N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s z
  · exact turn_key N key υ h s W a b
  · simp only [hosting, turnBy]; split <;> rfl
  · rfl
  · exact turn_draw N key υ h s W j
  · simp only [hosting, turnBy]; split <;> rfl
  · exact turn_collect N key υ h s W j n
  · exact turn_commit N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s j a
  · rfl
  · exact turn_late N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s x
  · cases z <;> rfl

theorem ideal_eq (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) :
    (ideal X.profile matching).Pr (playAt T N (F.mailPorts C C') P) = onRunsAt T N X (fun w => through X (P w)) := by
  have : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (Unit → Unit))
  rw [onRunsAt, Env.Pr, Env.Pr, Enters.ideal_law _ _ id, play_bare, ← play_passing, Enters.passing_law]

section Counts
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
theorem calls_play (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn C C' Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Draws.W → F.Player C C' Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (playAt T N E P).Calls o n := by
  rw [playAt]
  exact calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (calls_hosting N E store fix result draw start pass _ _) (h w) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Counts
theorem counts {P : Draws.W → F.MailPlayer C C' (Bytes × Sig)} {h h' h'' m b} (hP : ∀ w, MailCalls (P w) h h' h'' m b) :
    (⟨h'', m, m, m, m⟩ : Setting.Counts).Bound (playAt T N (F.mailPorts C C') P) := by
  have starts : (playAt T N (F.mailPorts C C') P).Calls isStart m := calls_play T N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1)
  refine ⟨calls_play T N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.1), calls_play T N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1),
    calls_play T N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), calls_play T N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), few_of_calls starts⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)

theorem to_by (good : ProgramGood) (ok : ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f), 1 ≤ p.f → C ⊆ C'.1 →
    (F.setting C C').Ok) (engine : SeedEngine.Realizes) {X : F.Rules C C'}
    (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) {k h h' h'' m b ε} (J : Joined X k ε) (hP : ∀ w, MailCalls (P w) h h' h'' m b) :
    (real X.profile).Pr (playAt T N (F.mailPorts C C') P) ≤ onRunsAt T N X (fun w => through X (P w)) + F.error k h'' m := by
  have g := good p F C C' X J.frame J.rules
  have r : residues F.R.K = Fintype.card F.R.K := by
    rw [residues, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue F.R.K) ⟨(IsLocalRing.residue F.R.K).injective, IsLocalRing.residue_surjective⟩).toEquiv).symm
  have e := engine _ (ok p F C C' J.sets.1 J.sets.2) X.profile matching g.1 k 0 J.fields.1
    (by rintro (_ | m | _ | _) -; exacts [r ▸ J.fields.2.1, m.elim, J.fields.2.2.1, J.fields.2.2.2])
    (.inr (by
      rintro (o | _) y hy
      · simp only [Rules.profile] at hy
        split at hy
        · cases hy; exact (g.2 o).2
        · cases hy
      · cases hy)) Prop _ _ (counts T N hP)
  rw [← ideal_eq, ← Swap.error_eq X, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

end LateApproval.Three.Run
