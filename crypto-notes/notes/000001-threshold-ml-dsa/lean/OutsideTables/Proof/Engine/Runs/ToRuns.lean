import SeedEngine.Proof.Game.MendFew
import SeedEngine.Main
import OutsideTables.Proof.Engine.Basic
import OutsideTables.Proof.Engine.Draws
import OutsideTables.Proof.Engine.Rules
import MoulinTables.Proof.Engine.Runs.Local
import MoulinCores.Proof.Engine.Runs.ToRuns

/-! # From messages to the functionality -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog
open MoulinCores.Run (Enters.bare Enters.passing Enters.ideal_law Enters.passing_law)
open MoulinCores.Run.Swap (lift aside_serve serve_quiet serve_forM calls_aside calls_forM)
open MoulinTables.Run.Local

namespace Swap
section General
variable {Q Q' Q₁ Q₂ σ σ' τ α : Type} {A : Q → Type} {A' : Q' → Type} {A₁ : Q₁ → Type} {A₂ : Q₂ → Type}
/-- Two hosts may change places if they do so on each call under an invariant, with a map between the states of the lower one. -/
theorem swap {k : (c : Q) → τ → Prog Q₁ A₁ (A c × τ)} {L : (c : Q₁) → σ' → Prog Q₂ A₂ (A₁ c × σ')}
    {t : (c : Q) → σ → Prog Q' A' (A c × σ)} {k' : (c : Q') → τ → Prog Q₂ A₂ (A' c × τ)} (a : σ → σ') (J : τ → σ → Prop)
    (e : ∀ c h s, J h s → (k c h).serve L (a s) = (fun r => ((r.1.1, r.2), a r.1.2)) <$> (t c s).serve k' h ∧
      Leaves (fun r => J r.2 r.1.2) ((t c s).serve k' h)) (P : Prog Q A α) (h : τ) (s : σ) (j : J h s) :
    (P.serve k h).serve L (a s) = (fun r => ((r.1.1, r.2), a r.1.2)) <$> (P.serve t s).serve k' h := by
  induction P using Prog.induction_do generalizing h s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, map_bind, ih _ _ _ j]
  | hc x f ih =>
    simp only [serve_seq, serve_call, (e _ _ _ j).1, bind_map_left, map_bind]
    exact bind_leaves (e _ _ _ j).2 fun r hr => ih _ _ _ hr
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (N : ℕ)
section Ports
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}
variable (b : (c : Q) → σ → Prog Q' A' (A c × σ))
theorem serve_port (x : Prog Q A α) (s : σ) : (port (F := F) x).serve (lift (lift b)) s = port (x.serve b s) := by
  rw [port, port, serve_via, via_serve]
  congr; funext c s
  simp only [serve_call, lift, via_via, via_call]
theorem serve_hashed (z : Bytes) (s : σ) : (hashed (F := F) z).serve (lift (lift b)) s = (·, s) <$> hashed z := by
  simp only [hashed, serve_call, lift, via_map, via_call]
theorem serve_look (z : Wire.Table F.R) (s : σ) :
    (look z : F.Code Q A _).serve (lift (lift b)) s = (·, s) <$> (look z : F.Code Q' A' _) := serve_call ..
theorem serve_outer (x : With F.R Bytes (fun _ => Out) α) (s : σ) :
    (outer x : F.Code Q A α).serve (lift (lift b)) s = (·, s) <$> (outer x : F.Code Q' A' α) :=
  serve_quiet (by rintro (z | z) s; exacts [serve_hashed b z s, serve_look b z s]) x s
theorem serve_wired (key : Key) (x : Move F.R) (h : F.Home) (s : σ) :
    (wired C C' Cs N key x h : F.Code Q A _).serve (lift (lift b)) s = (·, s) <$> (wired C C' Cs N key x h : F.Code Q' A' _) := by
  rw [wired_eq, wired_eq, serve_map, serve_outer, Functor.map_map, Functor.map_map]
theorem serve_hand (m : Mine F.R) (ν : Named F.R) (M : Mat) (a : p.Helper) (noise n x) (s : σ) :
    (hand C Cs m ν M a noise n x : F.Code Q A _).serve (lift (lift b)) s = (·, s) <$> (hand C Cs m ν M a noise n x : F.Code Q' A' _) := by
  rw [← outer_hand, serve_outer, outer_hand]

/-- The host `b` passes the calls of honest code that read no stream. -/
structure Bridge (E : Ports F C C' Q A Z β B) (E' : Ports F C C' Q' A' Z' β' B') : Prop where
  store : ∀ i v y s, (E.store i v y).serve b s = (·, s) <$> E'.store i v y
  draw : ∀ j s, (E.draw j).serve b s = (·, s) <$> E'.draw j
  result : ∀ j n s, (E.result j n).serve b s = (·, s) <$> E'.result j n
  name : ∀ o s, (E.name o).serve b s = (·, s) <$> E'.name o

variable {b} {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} (key : Key) (υ : F.Dg → F.Rounds) (h : F.Home) (s : σ)
theorem turn_key (W : Bridge b E E') (x y) : (turnBy Cs N E key υ (.key x y) h).serve (lift (lift b)) s = (·, s) <$> turnBy Cs N E' key υ (.key x y) h := by
  simp only [turnBy, turn]
  rw [serve_seq, serve_wired, bind_map_left, map_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨k, t⟩ := r
  dsimp only
  split
  · rw [serve_seq, serve_forM fun i => (serve_port b _ s).trans ((congrArg port (W.store ..)).trans (port_map ..)), bind_map_left, map_bind]
    rfl
  · rfl
theorem turn_draw (W : Bridge b E E') (j) : (turnBy Cs N E key υ (.draw j) h).serve (lift (lift b)) s = (·, s) <$> turnBy Cs N E' key υ (.draw j) h := by
  simp only [turnBy, turn]
  split
  · rfl
  · rw [serve_map, serve_port, W.draw, port_map, Functor.map_map, Functor.map_map]
theorem turn_hand (W : Bridge b E E') (j n ν) :
    (turnBy Cs N E key υ (.hand j n ν) h).serve (lift (lift b)) s = (·, s) <$> turnBy Cs N E' key υ (.hand j n ν) h := by
  simp only [turnBy, turn]
  cases h.runs j n with
  | none => rfl
  | some r =>
    simp only [Option.elim]
    split
    · rfl
    · rw [serve_seq, serve_port, W.result, port_map, bind_map_left, map_bind]
      refine congrArg _ (funext fun out => ?_)
      cases out with
      | none => rfl
      | some out =>
        dsimp only
        split
        · rw [serve_seq, serve_look, bind_map_left, map_bind]
          refine congrArg _ (funext fun lock => ?_)
          rw [serve_map, serve_hand, Functor.map_map, Functor.map_map]
        · rfl
theorem turn_join (W : Bridge b E E') (j o) : (turnBy Cs N E key υ (.join j o) h).serve (lift (lift b)) s = (·, s) <$> turnBy Cs N E' key υ (.join j o) h := by
  simp only [turnBy, turn]
  split
  · rfl
  · rw [serve_seq, serve_port, W.name, port_map, bind_map_left, map_bind]
    refine congrArg _ (funext fun rid => ?_)
    rw [serve_map, serve_wired, Functor.map_map, Functor.map_map]
theorem turn_late (x) : (turnBy Cs N E key υ (.late x) h).serve (lift (lift b)) s = (·, s) <$> turnBy Cs N E' key υ (.late x) h := by
  simp only [turnBy, turn]
  split
  exacts [serve_wired .., rfl]

/-- The host of the game. -/
def hosting (N : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds) : (c : Bytes ⊕ F.Turn C C' Z) → F.Home →
    F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) c × F.Home)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turnBy Cs N E key υ x s
theorem play_eq (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : playBy Cs N E P = aside (fun _ => unif Out) (aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds))
    let r ← (P w).serve (hosting Cs N E key υ) {}
    pure (r.2.clash ∨ (← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)) := by
  unfold playBy
  congr! 10
/-- **The game with the host below is the game with a translated adversary.** -/
theorem play_serve {σ' : Type} {t : (c : Bytes ⊕ F.Turn C C' Z) → σ' → F.Player C C' Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ')}
    (a : (F.Dg → F.Rounds) → σ' → σ) (J : (F.Dg → F.Rounds) → F.Home → σ' → Prop) (s' : σ') (start : ∀ υ, a υ s' = s ∧ J υ {} s')
    (e : ∀ key υ c h s, J υ h s → (hosting Cs N E key υ c h).serve (lift (lift b)) (a υ s) =
      (fun r => ((r.1.1, r.2), a υ r.1.2)) <$> (t c s).serve (hosting Cs N E' key υ) h ∧
      Leaves (fun r => J υ r.2 r.1.2) ((t c s).serve (hosting Cs N E' key υ) h))
    (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prod.fst <$> (playBy Cs N E P).serve b s = playBy Cs N E' (fun w => Prod.fst <$> (P w).serve t s') := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  have k (key w υ) := (start υ).1 ▸ swap (a υ) (J υ) (e key υ) (P w) {} s' (start υ).2
  rw [play_eq, play_eq, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, k, serve_map, serve_pure, map_pure]
  rfl
theorem file_fixed (rid o) : (h.file rid o).fixed = h.fixed := by unfold Home.file; dsimp only; split <;> rfl
theorem file_key (rid o) : (h.file rid o).desk.book.key = h.desk.book.key := by unfold Home.file; dsimp only; split <;> rfl
theorem wired_fixed (x) : Leaves (fun r => r.2.fixed = h.fixed) (wired C C' Cs N key x h : F.Code Q A _) := leaves_map _ fun _ => rfl
/-- Moves but the naming of streams keep the mark that they are named. -/
theorem turn_fixed (x : F.Turn C C' Z) (hx : ∀ k, x ≠ .fix k) : Leaves (fun r => r.2.fixed = h.fixed) (turnBy Cs N E key υ x h) := by
  rcases x with ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ν⟩ | ⟨j, o⟩ | x | z <;> simp only [turnBy, turn]
  · refine leaves_bind (wired_fixed Cs N key h _) fun r e => ?_
    obtain ⟨k, t⟩ := r
    dsimp only
    split
    exacts [leaves_seq _ fun _ => e, e]
  · exact absurd rfl (hx k)
  · rfl
  · exact leaves_ite rfl (leaves_map _ fun g => by split <;> rfl)
  · exact leaves_ite (leaves_map _ fun g => by split; exacts [file_fixed .., rfl]) rfl
  · cases h.runs j n with
    | none => rfl
    | some r =>
      refine leaves_ite rfl (leaves_seq _ fun o => ?_)
      cases o with
      | none => rfl
      | some o => exact leaves_ite (leaves_seq _ fun _ => leaves_map _ fun _ => rfl) rfl
  · exact leaves_ite rfl (leaves_seq _ fun rid => leaves_map' (wired_fixed Cs N key _ _) fun _ e => e.trans (file_fixed ..))
  · exact leaves_ite (wired_fixed ..) rfl
  · exact leaves_map _ fun _ => rfl
end Ports

variable (X : F.Rules C C')
variable (F C C') in
/-- The two sides of the functionality, with no entry handed in. -/
def barePorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv ℕ (Adv.Ans _) :=
  { F.runPorts C C' with pass | .fix _ => pure () | z => call (R := Both.Ans _) (Sum.inr z) }
theorem serve_acts {α : Type} (key : Key) (υ) {x : (F.setting C C').Acts α} (hx : x.Calls isFix 0) (h : F.Home) :
    (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
      (hosting Cs N (barePorts F C C') key υ) h = (·, h) <$> port (acts x) := by
  rw [acts, via_congr hx (g' := (barePorts F C C').pass) (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> first | rfl | cases e), port, via_via]
  exact serve_quiet (fun z s => by rw [serve_call]; rfl) x h

/-- The table with the pieces `υ` under all names. -/
def patch (υ : F.Dg → F.Rounds) (k : (F.setting C C').Program → (F.setting C C').Table) (P : (F.setting C C').Program) : (F.setting C C').Table :=
  { k P with src := fun rid => withRounds ((k P).src rid) (υ rid) }
/-- The state of the simulator with the whole table. -/
def whole (υ : F.Dg → F.Rounds) (s : (F.setting C C').Sim) : (F.setting C C').Sim := onto (s.known.map (patch υ)) s
/-- The table holds the pieces `υ` under this name. -/
def Holds (υ : F.Dg → F.Rounds) (k : Option ((F.setting C C').Program → (F.setting C C').Table)) (rid : F.Dg) : Prop :=
  ∃ t, k = some t ∧ ∀ P, withRounds ((t P).src rid) (υ rid) = (t P).src rid
def Inv (υ : F.Dg → F.Rounds) (h : F.Home) (s : (F.setting C C').Sim) : Prop := (h.fixed → s.known.isSome) ∧ Within (Holds υ s.known) s
theorem holds_flat {υ} {s : (F.setting C C').Sim} (rid : F.Dg) (h : Holds υ s.known rid) (P) :
    flat ((onto (s.known.map (patch υ)) s).table P) rid = flat (s.table P) rid := by
  obtain ⟨t, e, h⟩ := h
  simp only [Sim.table, onto, e, Option.map, Option.getD, flat, patch, h]

theorem mail_bridge : Bridge (Enters.bare X.profile matching) (F.mailPorts C C') (barePorts F C C') where
  store _ _ _ _ := serve_call ..
  draw _ _ := serve_call ..
  result _ _ _ := serve_call ..
  name _ _ := serve_call ..

/-- The game below the simulator is the game on the functionality. -/
theorem play_bare (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) : Prod.fst <$> (playBy Cs N (F.mailPorts C C') P).serve (Enters.bare X.profile matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      playBy Cs N (barePorts F C C') (fun w => through X (P w)) := by
  refine play_serve Cs N _ whole Inv _ (fun υ => ⟨rfl, nofun, fun _ _ _ h => by simp [MoulinTables.Run.Local.nameOf] at h⟩) ?_ P
  have W := mail_bridge X
  have mail (key : Key) (υ) (z : F.Mail C C') (h s) : (hosting Cs N (F.mailPorts C C') key υ (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  have keep (key υ h) (s : (F.setting C C').Sim) (j : Inv υ h s) (x : F.Turn C C' (F.setting C C').Adv) (hx : ∀ k, x ≠ .fix k) : Leaves (fun r => Inv υ r.2 r.1.2)
      (((·, s) <$> call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr x)).serve
        (hosting Cs N (barePorts F C C') key υ) h) := by
    rw [serve_map, serve_call]
    exact leaves_map' (turn_fixed Cs N key υ h x hx) fun r e => ⟨fun a => j.1 (e ▸ a), j.2⟩
  have sim (key υ h) {s : (F.setting C C').Sim} (j : Inv υ h s) {c : (F.setting C C').Bare} (hc : (simulator X.profile matching c s).Calls isFix 0)
      (e : simulator X.profile matching c (whole υ s) = (fun r => (r.1, onto (s.known.map (patch υ)) r.2)) <$> simulator X.profile matching c s)
      (l : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (simulator X.profile matching c s)) :
      let y := ((simulator X.profile matching c s).via fun z => call (R := Two (fun _ => Out)
        (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve (hosting Cs N (barePorts F C C') key υ) h
      (fun r => ((r.1, h), r.2)) <$> port (acts (simulator X.profile matching c (whole υ s))) = (fun r => ((r.1.1, r.2), whole υ r.1.2)) <$> y ∧
        Leaves (fun r => Inv υ r.2 r.1.2) y := by
    have l' : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (port (F := F) (acts (simulator X.profile matching c s))) :=
      leaves_via (leaves_via l _) _
    intro y
    simp only [y, serve_acts Cs N key υ hc]
    refine ⟨?_, leaves_map' l' fun r hr => ⟨fun a => hr.1 ▸ j.1 a, hr.1 ▸ hr.2⟩⟩
    rw [e, acts, via_map, port_map, Functor.map_map, Functor.map_map, map_eq_pure_bind, map_eq_pure_bind]
    exact bind_leaves l' fun r hr => by simp only [whole, hr.1]
  rintro key υ (z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ν⟩ | ⟨j, o⟩ | x | z) h s J
  · refine ⟨by simp only [hosting, serve_map, serve_hashed, serve_call, Functor.map_map], ?_⟩
    simp only [serve_map, serve_call, hosting, Functor.map_map]
    exact leaves_map _ fun _ => J
  · exact ⟨(turn_key Cs N key υ h _ W a b).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.key a b) fun _ => nofun⟩
  · simp only [serve_map, serve_call, hosting, turnBy, turn]
    obtain ⟨known, runs, tracks, sent, told, made⟩ := s
    split
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (J.1 ‹_›)
      exact ⟨rfl, J⟩
    · refine ⟨by cases known <;> rfl, leaves_map _ fun r => ⟨fun _ => rfl, fun i n rid hr => ?_⟩⟩
      obtain ⟨t, e, ht⟩ := J.2 i n rid hr
      cases e
      exact ⟨t, rfl, ht⟩
  · exact ⟨rfl, J⟩
  · exact ⟨(turn_draw Cs N key υ h _ W j).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.draw j) fun _ => nofun⟩
  · simp only [serve_seq, serve_call, map_bind, hosting, turnBy, turn]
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
        simp only [patch]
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
          · simp only [serve_seq, serve_call, hosting, turnBy, turn, file_fixed, file_key, if_pos g, pure_bind, serve_map, Option.getD, Option.map, port_map, Functor.map_map]
            have this (h' : F.Home) := congrArg (Functor.map fun r => ((some (rid, r.1.1), r.1.2), r.2)) (one rid n h').1
            simp only [Functor.map_map] at this
            exact this _
      · rw [bind_map_left]
        refine leaves_seq _ fun a => ?_
        obtain _ | ⟨rid, n⟩ := a
        · cases x <;> exact J
        · cases x <;>
          · simp only [serve_seq, serve_call, hosting, turnBy, turn, file_fixed, file_key, if_pos g, pure_bind, serve_map, Option.getD, Option.map]
            exact leaves_map' (one rid n _).2 fun _ h => h
    · exact ⟨rfl, J⟩
  · exact ⟨(turn_hand Cs N key υ h _ W j n ν).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.hand j n ν) fun _ => nofun⟩
  · exact ⟨(turn_join Cs N key υ h _ W j o).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.join j o) fun _ => nofun⟩
  · exact ⟨(turn_late Cs N (E := F.mailPorts C C') (E' := barePorts F C C') key υ h _ x).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.late x) fun _ => nofun⟩
  · rw [mail]
    cases z with
    | hash z => exact ⟨rfl, keep key υ h s J (.engine (.hash z)) fun _ => nofun⟩
    | join j n y => exact sim key υ h J (join_calls ..) (join_onto _ _ J.2 holds_flat y) (join_leaves _ _ J.2 y)
    | reply j n y => exact sim key υ h J (reply_calls ..) (reply_onto _ _ J.2 holds_flat y) (reply_leaves _ _ J.2 y)
    | verdict j n y => exact sim key υ h J (verdict_calls ..) (verdict_onto _ _ J.2 holds_flat y) (verdict_leaves _ _ J.2 y)

/-- Each entry is handed in at its call. -/
theorem play_passing (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    (playBy Cs N (barePorts F C C') P).via (Enters.passing id) = playBy Cs N (F.runPorts C C') P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (barePorts F C C') (F.runPorts C C') :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call .., fun _ _ => serve_call ..⟩
  have := play_serve Cs N (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (E := barePorts F C C')
    (E' := F.runPorts C C') () (t := fun c s => (·, s) <$> call c) (fun _ s => s) (fun _ _ _ => True) () (fun _ => ⟨rfl, trivial⟩) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key υ c h s _
  refine ⟨?_, leaves_true _⟩
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ν⟩ | ⟨j, o⟩ | x | z
  · simp only [hosting, serve_map, serve_hashed, Functor.map_map]
  · exact turn_key Cs N key υ h s W a b
  · simp only [hosting, turnBy, turn]; split <;> rfl
  · rfl
  · exact turn_draw Cs N key υ h s W j
  · simp only [hosting, turnBy, turn]; split <;> rfl
  · exact turn_hand Cs N key υ h s W j n ν
  · exact turn_join Cs N key υ h s W j o
  · exact turn_late Cs N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s x
  · cases z <;> rfl

theorem ideal_eq (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) :
    (ideal X.profile matching).Pr (playBy Cs N (F.mailPorts C C') P) = onRunsBy Cs N X (fun w => through X (P w)) := by
  haveI : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (Unit → Unit))
  rw [onRunsBy, Env.Pr, Env.Pr, Enters.ideal_law _ _ id, play_bare, ← play_passing, Enters.passing_law]

/-! ## The calls of the engine -/
section Counts
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
/-- The mark, on the calls of code. -/
abbrev inCode (o : Q → Bool) : (Q ⊕ Bytes) ⊕ Wire.Table F.R → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
theorem calls_port {α : Type} {x : Prog Q A α} {n} (h : x.Calls o n) : (port (F := F) x).Calls (inCode o) n := by
  simpa [port] using Calls.via (k := 1) (o' := inCode (F := F) o) (fun z => by simpa using Calls.call (o := inCode (F := F) o) (.inl (.inl z))) h
theorem calls_outer {α : Type} (x : With F.R Bytes (fun _ => Out) α) (n : ℕ) : (outer x : F.Code Q A α).Calls (inCode o) n :=
  (Calls.via (k := 0) (o := fun _ => false) (m := 0) (by rintro (z | z) <;> exact Calls.call_zero rfl _) (Calls.none x 0)).mono (Nat.zero_le _)
theorem calls_wired (key : Key) (x h n) : (wired C C' Cs N key x h : F.Code Q A _).Calls (inCode o) n := by
  rw [wired_eq]; exact (calls_outer ..).map

theorem calls_hosting (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn C C' Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (name : ∀ j x, (E.name x).Calls o (c (.inr (.join j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    (key : Key) (υ) : ∀ x s, (hosting Cs N E key υ x s).Calls (inCode o) (1 * (c x).toNat) := by
  have hashed' (z n) : (hashed (F := F) (A := A) z).Calls (inCode o) n := Calls.call_zero rfl n
  rintro (z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ν⟩ | ⟨j, x⟩ | x | z) s <;> simp only [hosting, turnBy, turn, one_mul]
  · exact (hashed' ..).map
  · generalize Finset.toList _ = l
    refine Calls.bind_le (a := 0) (b := 0) (calls_wired ..) (fun r => ?_) (Nat.zero_le _)
    obtain ⟨k, t⟩ := r
    dsimp only
    split
    exacts [Calls.bind_le (b := 0) (calls_forM (k := 0) (fun i => calls_port (store ..)) l) (fun _ => Calls.pure _ 0) (by simp), trivial]
  · exact Calls.ite trivial ((calls_port (fix _)).map.mono (Nat.zero_le _))
  · trivial
  · exact Calls.ite trivial (calls_port (draw j)).map
  · exact Calls.ite (calls_port (start ..)).map trivial
  · cases s.runs j n with
    | none => trivial
    | some r =>
      refine Calls.ite trivial (Calls.bind_le (a := 0) (b := 0) (calls_port (result ..)) (fun out => ?_) (Nat.zero_le _))
      cases out with
      | none => trivial
      | some out =>
        refine Calls.ite (Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl 0) (fun _ => Calls.map ?_) le_rfl) trivial
        rw [← outer_hand]; exact calls_outer ..
  · exact Calls.ite trivial (Calls.bind_le (b := 0) (calls_port (name j x)) (fun _ => (calls_wired ..).map) le_rfl)
  · exact Calls.ite (calls_wired ..) trivial
  · exact (calls_port (pass z)).map
theorem calls_play (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn C C' Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (name : ∀ j x, (E.name x).Calls o (c (.inr (.join j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Draws.W → F.Player C C' Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (playBy Cs N E P).Calls o n := by
  rw [play_eq]
  exact calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (calls_hosting Cs N E store fix result draw start name pass _ _) (h w) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Counts

/-- Two counts add. -/
theorem calls_add {Q α : Type} {A : Q → Type} {o o₁ o₂ : Q → Bool} (e : ∀ c, o c → o₁ c ∨ o₂ c) {x : Prog Q A α} {n₁ n₂ : ℕ} (h₁ : x.Calls o₁ n₁)
    (h₂ : x.Calls o₂ n₂) : x.Calls o (n₁ + n₂) := by
  induction x generalizing n₁ n₂ with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask c k ih =>
    have a := h₁.1; have b := h₂.1
    have d : (o c).toNat ≤ (o₁ c).toNat + (o₂ c).toNat := by
      have := e c; revert this; cases o c <;> cases o₁ c <;> cases o₂ c <;> simp
    exact ⟨by omega, fun r => (ih r (h₁.2 r) (h₂.2 r)).mono (by omega)⟩
/-- The call is a start. -/
def isStart {G : Setting} [G.Chosen] : G.Call → Bool | .start .. => true | _ => false
theorem few_of_calls {G : Setting} [G.Chosen] {α : Type} {x : Prog G.Call (Call.Ans G) α} {m : ℕ}
    (h : x.Calls isStart m) : Few Call.taken m x ∅ := by
  suffices ∀ n S, x.Calls isStart n → #S + n ≤ m → Few Call.taken m x S from this m ∅ h (by simp)
  clear h
  induction x with
  | ret a => exact fun n S _ h => (Nat.le_add_right ..).trans h
  | draw l k ih => exact fun n S h e b => ih b n S (h b) e
  | ask c k ih =>
    refine fun n S h e r => ih r _ _ (h.2 r) ?_
    have a := h.1
    have b : #(S ∪ (Call.taken c r).toFinset) ≤ #S + (isStart c).toNat :=
      (card_union_le ..).trans (Nat.add_le_add_left (by cases c <;> first | exact le_rfl | (cases r <;> simp [Call.taken, isStart])) _)
    omega
theorem counts {P : Draws.W → F.MailPlayer C C' (Bytes × Sig)} {h g h' m u b} (hP : ∀ w, MailCalls (P w) h g h' m u b) :
    (⟨h' + b, m, m, m, m⟩ : Setting.Counts).Bound (playBy Cs N (F.mailPorts C C') P) := by
  have starts : (playBy Cs N (F.mailPorts C C') P).Calls isStart m := calls_play Cs N _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1)
  have names (w) : (P w).Calls (fun | .inr (.engine (.hash _)) | .inr (.join ..) => true | _ => false) (h' + b) :=
    calls_add (by rintro (z | _ | _ | _ | _ | _ | _ | _ | _ | z | _ | _ | _) <;> simp) (hP w).2.2.1 (hP w).2.2.2.2.2
  refine ⟨calls_play Cs N _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ names, calls_play Cs N _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1),
    calls_play Cs N _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), calls_play Cs N _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), few_of_calls starts⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)

theorem error_eq (k h m : ℕ) : bound X.profile ⟨h, m, m, m, m⟩ k 0 = F.error k h m := by
  have r : residues F.R.K = Fintype.card F.R.K := by
    rw [residues, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue F.R.K) ⟨(IsLocalRing.residue F.R.K).injective, IsLocalRing.residue_surjective⟩).toEquiv).symm
  have s : ∑ c : (F.setting C C').Rg, 1 / (residues ((F.setting C C').ring c).Λ : ℝ) =
      1 / (Fintype.card F.R.K : ℝ) + 1 / (residues F.words.check.Λ : ℝ) := by
    rw [← r, ← sum_subset (subset_univ {.two, .more ()}) (by rintro (_ | m | _) _ h <;> first | exact m.elim | simp at h), 
      sum_pair (a := Ring3.two) (b := Ring3.more ()) (fun h => by cases h)]
  simp only [bound, error, Counts.all, Counts.calls, Setting.Profile.perCall, Rules.profile, s, Nat.cast_zero, zero_mul, add_zero, Fintype.card_fin,
    show 1 + (p.M + 2) = p.M + 3 by omega]
end Swap

/-- **From messages to the functionality,** for each way to draw. -/
theorem to_by {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {X : F.Rules C C'} (Cs : Finset p.Holder) (N : ℕ)
    (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) {k h g h' m u b ε ε'} (J : Joined Cs X k ε ε') (hP : ∀ w, MailCalls (P w) h g h' m u b) :
    (real X.profile).Pr (playBy Cs N (F.mailPorts C C') P) ≤ onRunsBy Cs N X (fun w => through X (P w)) + F.error k (h' + b) m := by
  have good := programGood p F C C' X J.frame J.rules
  have r : residues F.R.K = Fintype.card F.R.K := by
    rw [residues, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue F.R.K) ⟨(IsLocalRing.residue F.R.K).injective, IsLocalRing.residue_surjective⟩).toEquiv).symm
  have e := SeedEngine.realizes _ (setting_ok F J.one J.layer.sub) X.profile matching good.1 k 0 J.fields.1
    (by rintro (_ | m | _) -; exacts [r ▸ J.fields.2.1, m.elim, J.fields.2.2])
    (.inr (by
      rintro (o | _) y hy
      · simp only [Rules.profile] at hy
        split at hy
        · cases hy; exact (good.2 o).2
        · cases hy
      · cases hy)) Prop _ _ (Swap.counts Cs N hP)
  rw [← Swap.ideal_eq, ← Swap.error_eq X, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

end OutsideTables.Run
