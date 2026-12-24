import SeedEngine.Proof.Game.MendFew
import MoulinTables.Proof.Two.Engine.Draws
import MoulinTables.Proof.Engine.Runs.Local
import MoulinCores.Proof.Engine.Runs.ToRuns

/-! # From messages to the functionality, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Common.Prog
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

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ)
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
theorem port_map {γ : Type} (f : α → γ) (x : Prog Q A α) : port (F := F) (f <$> x) = f <$> port x := via_map ..
theorem port_bind {γ : Type} (x : Prog Q A α) (f : α → Prog Q A γ) : port (F := F) (x >>= f) = port x >>= fun a => port (f a) := via_bind ..
/-- The same code above and below the host `b`, which it does not call. -/
def Alike {γ : Type} (x : F.Code Q A γ) (x' : F.Code Q' A' γ) : Prop := ∀ s, x.serve (lift (lift b)) s = (·, s) <$> x'
namespace Alike
variable {b} {γ δ : Type}
theorem pure (a : γ) : Alike (F := F) b (Pure.pure a) (Pure.pure a) := fun _ => rfl
theorem look (z : Wire.Table F.R) : Alike b (look z) (look z) := serve_look b z
theorem hashed (z : Bytes) : Alike (F := F) b (hashed z) (hashed z) := serve_hashed b z
theorem sample (μ : PMF γ) : Alike (F := F) b (sample μ) (sample μ) := fun _ => serve_sample ..
theorem bind {x : F.Code Q A γ} {x' f f'} (h : Alike b x x') (k : ∀ a, Alike (γ := δ) b (f a) (f' a)) : Alike b (x >>= f) (x' >>= f') := fun s => by
  rw [serve_seq, h, bind_map_left, map_bind]; exact congrArg _ (funext fun a => k a s)
theorem map {x : F.Code Q A γ} {x'} (f : γ → δ) (h : Alike b x x') : Alike b (f <$> x) (f <$> x') := fun s => by
  rw [serve_map, h, Functor.map_map, Functor.map_map]
theorem ite {c : Prop} [Decidable c] {x y : F.Code Q A γ} {x' y'} (h : Alike b x x') (k : Alike b y y') :
    Alike b (if c then x else y) (if c then x' else y') := by split <;> assumption
theorem each {n : ℕ} {g : Fin n → F.Code Q A γ} {g'} (e : ∀ i, Alike b (g i) (g' i)) : Alike b (each n g) (each n g') := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => .pure _
theorem all {ι : Type} [Fintype ι] {g : ι → F.Code Q A γ} {g'} (e : ∀ i, Alike b (g i) (g' i)) : Alike b (all g) (all g') :=
  .map _ (.each fun _ => e _)
theorem send (m : Mine F.R) (j chals t M y l) : Alike b (m.send C j chals t M y l) (m.send C j chals t M y l) := by
  refine (look _).bind fun _ => Alike.bind ?_ fun _ => Alike.bind ?_ fun _ => .pure _
  · rcases l with _ | _ | v
    · exact .ite (.map _ ((all fun _ => .map _ (look _)).bind fun _ => (all fun _ => .map _ (look _)).bind fun _ =>
        (all fun _ => .map _ (look _)).bind fun _ => .pure _)) (.pure _)
    · exact .pure _
    · exact .map _ (.each fun _ => .ite (.map _ (look _)) (.pure _))
  · rcases l with _ | _ | v
    · exact .ite (.map _ (all fun _ => look _)) (.pure _)
    · exact .pure _
    · exact .map _ (.each fun _ => .ite (look _) (.pure _))
theorem inner {Y τ : Type} {U : Y → Type} {g : (c : Y) → τ → F.Code Q A (U c × τ)} {g'} (e : ∀ c t, Alike b (g c t) (g' c t))
    (x : Prog Y U γ) (t : τ) : Alike b (x.serve g t) (x.serve g' t) := by
  induction x using Prog.induction_do generalizing t with
  | hp a => exact .pure _
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact (sample _).bind fun _ => ih _ _
  | hc x f ih => simp only [serve_seq, serve_call]; exact (e _ _).bind fun _ => ih _ _
theorem beside (key : Key) (x : Two.Code p γ) (V) : Alike (F := F) b (Frame.beside key x V) (Frame.beside key x V) :=
  inner (by rintro (z | z) V; exacts [.map _ (hashed z), .ite (sample _) (.pure _)]) x V
end Alike

/-- The host `b` passes the calls of honest code that read no stream. -/
structure Bridge (E : Ports F C C' Q A Z β B) (E' : Ports F C C' Q' A' Z' β' B') : Prop where
  store : ∀ k i v y s, (E.store k i v y).serve b s = (·, s) <$> E'.store k i v y
  draw : ∀ j s, (E.draw j).serve b s = (·, s) <$> E'.draw j
  result : ∀ j n s, (E.result j n).serve b s = (·, s) <$> E'.result j n

variable {b} {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} (key : Key) (υ : F.Dg → F.Rounds) (h : F.Home) (s : σ)
theorem turn_hash (z) : (turnBy N E key υ (.hash z) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.hash z) h := by
  simp only [turnBy]
  rw [serve_map, serve_look, Functor.map_map, Functor.map_map]
theorem turn_key (W : Bridge b E E') (x y z) :
    (turnBy N E key υ (.key x y z) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.key x y z) h := by
  have st (k i v y) : Alike (F := F) b (port (E.store k i v y)) (port (E'.store k i v y)) := fun s =>
    (serve_port b _ s).trans ((congrArg port (W.store ..)).trans (port_map ..))
  simp only [turnBy]
  exact Alike.ite (.pure _) (.ite (Alike.bind (fun s => serve_forM (fun i => st _ _ _ _ s) _) fun _ =>
    Alike.bind (fun s => serve_forM (fun i => st _ _ _ _ s) _) fun _ => .pure _) (.pure _)) s
theorem turn_draw (W : Bridge b E E') (j) : (turnBy N E key υ (.draw j) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.draw j) h := by
  simp only [turnBy]
  split
  · rfl
  · rw [serve_map, serve_port, W.draw, port_map, Functor.map_map, Functor.map_map]
theorem turn_collect (W : Bridge b E E') (j n ρ) :
    (turnBy N E key υ (.collect j n ρ) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.collect j n ρ) h := by
  simp only [turnBy]
  cases h.runs j n with
  | none => rfl
  | some r => simp only [Option.elim]; rw [serve_map, serve_port, W.result, port_map, Functor.map_map, Functor.map_map]
theorem turn_commit (j a) : (turnBy N E key υ (.commit j a) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.commit j a) h := by
  simp only [turnBy]
  exact Alike.ite ((Alike.sample _).bind fun _ => (Alike.map _ (.look _)).bind fun _ => (Alike.send _ _ _ _ _ _ _).bind fun _ => .pure _) (.pure _) s
theorem turn_late (x) : (turnBy N E key υ (.late x) h).serve (lift (lift b)) s = (·, s) <$> turnBy N E' key υ (.late x) h := by
  simp only [turnBy]
  refine Alike.ite ((Alike.beside _ _ _).bind fun r => ?_) (.pure _) s
  split
  exacts [(Alike.beside _ _ _).bind fun _ => .map _ (.send _ _ _ _ _ _ _), .pure _]

/-- The host of the game. -/
def hosting (N : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds) : (c : Bytes ⊕ F.Turn C C' Z) → F.Home →
    F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) c × F.Home)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turnBy N E key υ x s
theorem play_eq (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : playBy N E P = aside (fun _ => unif Out) (aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds))
    let r ← (P w).serve (hosting N E key υ) {}
    pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)) := by
  unfold playBy
  congr! 10
/-- **The game with the host below is the game with a translated adversary.** -/
theorem play_serve {σ' : Type} {t : (c : Bytes ⊕ F.Turn C C' Z) → σ' → F.Player C C' Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ')}
    (a : (F.Dg → F.Rounds) → σ' → σ) (J : (F.Dg → F.Rounds) → F.Home → σ' → Prop) (s' : σ') (start : ∀ υ, a υ s' = s ∧ J υ {} s')
    (e : ∀ key υ c h s, J υ h s → (hosting N E key υ c h).serve (lift (lift b)) (a υ s) =
      (fun r => ((r.1.1, r.2), a υ r.1.2)) <$> (t c s).serve (hosting N E' key υ) h ∧
      Leaves (fun r => J υ r.2 r.1.2) ((t c s).serve (hosting N E' key υ) h))
    (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prod.fst <$> (playBy N E P).serve b s = playBy N E' (fun w => Prod.fst <$> (P w).serve t s') := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  have k (key w υ) := (start υ).1 ▸ swap (a υ) (J υ) (e key υ) (P w) {} s' (start υ).2
  rw [play_eq, play_eq, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, k, serve_map, serve_pure, map_pure]
  rfl
/-- Moves but the naming of streams keep the mark that they are named. -/
theorem turn_fixed (x : F.Turn C C' Z) (hx : ∀ k, x ≠ .fix k) : Leaves (fun r => r.2.fixed = h.fixed) (turnBy N E key υ x h) := by
  rcases x with z | ⟨a, b, c'⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z <;> simp only [turnBy]
  · exact leaves_map _ fun _ => rfl
  · exact leaves_ite rfl (leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => rfl) rfl)
  · exact absurd rfl (hx k)
  · rfl
  · exact leaves_ite rfl (leaves_map _ fun g => by split <;> rfl)
  · exact leaves_ite (leaves_map _ fun g => by split <;> rfl) rfl
  · cases h.runs j n with
    | none => rfl
    | some r => exact leaves_map _ fun o => by cases o <;> rfl
  · exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl) rfl
  · show _ = _; split <;> rfl
  · refine leaves_ite (leaves_seq _ fun r => ?_) rfl
    split
    exacts [leaves_seq _ fun _ => leaves_map _ fun _ => rfl, rfl]
  · exact leaves_map _ fun _ => rfl
end Ports

variable (X : F.Rules C C')
variable (F C C') in
/-- The two sides of the functionality, with no entry handed in. -/
def barePorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv ℕ (Adv.Ans _) :=
  { F.runPorts C C' with pass | .fix _ => pure () | z => call (R := Both.Ans _) (Sum.inr z) }
theorem serve_acts {α : Type} (key : Key) (υ) {x : (F.setting C C').Acts α} (hx : x.Calls isFix 0) (h : F.Home) :
    (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
      (hosting N (barePorts F C C') key υ) h = (·, h) <$> port (acts x) := by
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
  store _ _ _ _ _ := serve_call ..
  draw _ _ := serve_call ..
  result _ _ _ := serve_call ..

/-- The game below the simulator is the game on the functionality. -/
theorem play_bare (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) : Prod.fst <$> (playBy N (F.mailPorts C C') P).serve (Enters.bare X.profile matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      playBy N (barePorts F C C') (fun w => through X (P w)) := by
  refine play_serve N _ whole Inv _ (fun υ => ⟨rfl, nofun, fun _ _ _ h => by simp [nameOf] at h⟩) ?_ P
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
      (e : simulator X.profile matching c (whole υ s) = (fun r => (r.1, onto (s.known.map (patch υ)) r.2)) <$> simulator X.profile matching c s)
      (l : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (simulator X.profile matching c s)) :
      let y := ((simulator X.profile matching c s).via fun z => call (R := Two (fun _ => Out)
        (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve (hosting N (barePorts F C C') key υ) h
      (fun r => ((r.1, h), r.2)) <$> port (acts (simulator X.profile matching c (whole υ s))) = (fun r => ((r.1.1, r.2), whole υ r.1.2)) <$> y ∧
        Leaves (fun r => Inv υ r.2 r.1.2) y := by
    have l' : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (port (F := F) (acts (simulator X.profile matching c s))) :=
      leaves_via (leaves_via l _) _
    intro y
    simp only [y, serve_acts N key υ hc]
    refine ⟨?_, leaves_map' l' fun r hr => ⟨fun a => hr.1 ▸ j.1 a, hr.1 ▸ hr.2⟩⟩
    rw [e, acts, via_map, port_map, Functor.map_map, Functor.map_map, map_eq_pure_bind, map_eq_pure_bind]
    exact bind_leaves l' fun r hr => by simp only [whole, hr.1]
  rintro key υ (z | z | ⟨a, b, c'⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z) h s J
  · refine ⟨by simp only [hosting, serve_map, serve_hashed, serve_call, Functor.map_map], ?_⟩
    simp only [serve_map, serve_call, hosting, Functor.map_map]
    exact leaves_map _ fun _ => J
  · exact ⟨(turn_hash N (E := F.mailPorts C C') (E' := barePorts F C C') key υ h _ z).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.hash z) fun _ => nofun⟩
  · exact ⟨(turn_key N key υ h _ W a b c').trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.key a b c') fun _ => nofun⟩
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
  · exact ⟨(turn_collect N key υ h _ W j n ρ).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.collect j n ρ) fun _ => nofun⟩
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
    (playBy N (barePorts F C C') P).via (Enters.passing id) = playBy N (F.runPorts C C') P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (barePorts F C C') (F.runPorts C C') :=
    ⟨fun _ _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call ..⟩
  have := play_serve N (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') id c) (E := barePorts F C C')
    (E' := F.runPorts C C') () (t := fun c s => (·, s) <$> call c) (fun _ s => s) (fun _ _ _ => True) () (fun _ => ⟨rfl, trivial⟩) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key υ c h s _
  refine ⟨?_, leaves_true _⟩
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | z | ⟨a, b, c'⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z
  · simp only [hosting, serve_map, serve_hashed, Functor.map_map]
  · exact turn_hash N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s z
  · exact turn_key N key υ h s W a b c'
  · simp only [hosting, turnBy]; split <;> rfl
  · rfl
  · exact turn_draw N key υ h s W j
  · simp only [hosting, turnBy]; split <;> rfl
  · exact turn_collect N key υ h s W j n ρ
  · exact turn_commit N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s j a
  · rfl
  · exact turn_late N (E := barePorts F C C') (E' := F.runPorts C C') key υ h s x
  · cases z <;> rfl

theorem ideal_eq (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) :
    (ideal X.profile matching).Pr (playBy N (F.mailPorts C C') P) = onRunsBy N X (fun w => through X (P w)) := by
  haveI : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (Unit → Unit))
  rw [onRunsBy, Env.Pr, Env.Pr, Enters.ideal_law _ _ id, play_bare, ← play_passing, Enters.passing_law]

/-! ## The calls of the engine -/
section Counts
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
/-- The mark, on the calls of code. -/
abbrev inCode (o : Q → Bool) : (Q ⊕ Bytes) ⊕ Wire.Table F.R → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
theorem calls_port {α : Type} {x : Prog Q A α} {n} (h : x.Calls o n) : (port (F := F) x).Calls (inCode o) n := by
  simpa [port] using Calls.via (k := 1) (o' := inCode (F := F) o) (fun z => by simpa using Calls.call (o := inCode (F := F) o) (.inl (.inl z))) h
theorem calls_each {n : ℕ} {γ : Type} {g : Fin n → F.Code Q A γ} (h : ∀ i, (g i).Calls (inCode o) 0) : (each n g).Calls (inCode o) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact Calls.bind_le (a := 0) (b := 0) (h 0) (fun _ => Calls.bind_le (a := 0) (b := 0) (ih fun i => h i.succ) (fun _ => trivial) le_rfl) le_rfl
theorem zero_seq {γ δ : Type} {x : F.Code Q A γ} {f : γ → F.Code Q A δ} (h : x.Calls (inCode o) 0) (k : ∀ a, (f a).Calls (inCode o) 0) :
    (x >>= f).Calls (inCode o) 0 := Calls.bind_le (a := 0) (b := 0) h k le_rfl
theorem calls_look (z : Wire.Table F.R) : (look z : F.Code Q A _).Calls (inCode o) 0 := Calls.call_zero rfl 0
theorem calls_all {ι γ : Type} [Fintype ι] {g : ι → F.Code Q A γ} (h : ∀ i, (g i).Calls (inCode o) 0) : (all g).Calls (inCode o) 0 :=
  (calls_each fun _ => h _).map
theorem calls_send (m : Mine F.R) (j chals t M y l) : (m.send C j chals t M y l : F.Code Q A _).Calls (inCode o) 0 := by
  refine zero_seq (calls_look _) fun _ => zero_seq ?_ fun _ => zero_seq ?_ fun _ => trivial
  · rcases l with _ | _ | v
    · refine Calls.ite (Calls.map ?_) trivial
      exact zero_seq (calls_all fun _ => (calls_look _).map) fun _ => zero_seq (calls_all fun _ => (calls_look _).map) fun _ =>
        zero_seq (calls_all fun _ => (calls_look _).map) fun _ => Calls.pure _ 0
    · trivial
    · exact Calls.map (calls_each fun i => Calls.ite (calls_look _).map (Calls.pure _ 0))
  · rcases l with _ | _ | v
    · exact Calls.ite (Calls.map (calls_all fun y : Cell p × p.Party => calls_look (.hash (.row _ j y.1 y.2 _)))) trivial
    · trivial
    · exact Calls.map (calls_each fun i => Calls.ite (calls_look _) (Calls.pure _ 0))
theorem calls_beside {γ : Type} (key : Key) (x : Two.Code p γ) (V) : (Frame.beside key x V : F.Code Q A _).Calls (inCode o) 0 := by
  refine (Calls.serve (k := 0) (o := fun _ => false) (m := 0) ?_ (Calls.none _ 0) _).mono le_rfl
  rintro (z | z) V
  exacts [(Calls.call_zero rfl _).map, Calls.ite (Calls.sample _ _) trivial]

theorem calls_hosting (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn C C' Z → Bool} (store : ∀ k i v y, (E.store k i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    (key : Key) (υ) : ∀ x s, (hosting N E key υ x s).Calls (inCode o) (1 * (c x).toNat) := by
  have hashed' (z n) : (hashed (F := F) (A := A) z).Calls (inCode o) n := Calls.call_zero rfl n
  rintro (z | z | ⟨a, b, c'⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z) s <;> simp only [hosting, turnBy, one_mul]
  · exact (hashed' ..).map
  · exact (Calls.call_zero rfl _).map
  · generalize Finset.toList _ = l
    generalize List.finRange 128 = l'
    exact Calls.ite trivial (Calls.ite ((zero_seq ((calls_forM (k := 0) (fun i => calls_port (store ..)) l).mono (by simp)) fun _ =>
      zero_seq ((calls_forM (k := 0) (fun i => calls_port (store ..)) l').mono (by simp)) fun _ => Calls.pure _ 0).mono (Nat.zero_le _)) trivial)
  · exact Calls.ite trivial ((calls_port (fix _)).map.mono (Nat.zero_le _))
  · trivial
  · exact Calls.ite trivial (calls_port (draw j)).map
  · exact Calls.ite (calls_port (start ..)).map trivial
  · cases s.runs j n with
    | none => trivial
    | some r => exact (calls_port (result ..)).map.mono (Nat.zero_le _)
  · exact Calls.ite (Calls.sample_bind fun _ => (zero_seq (calls_look _).map fun _ => zero_seq (calls_send ..) fun _ => Calls.pure _ 0).mono (Nat.zero_le _)) trivial
  · trivial
  · refine Calls.ite ((zero_seq (calls_beside ..) fun r => ?_).mono (Nat.zero_le _)) trivial
    split
    exacts [zero_seq (calls_beside ..) fun _ => (calls_send ..).map, trivial]
  · exact (calls_port (pass z)).map
theorem calls_play (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn C C' Z → Bool} (store : ∀ k i v y, (E.store k i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Draws.W → F.Player C C' Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (playBy N E P).Calls o n := by
  rw [play_eq]
  exact calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (calls_hosting N E store fix result draw start pass _ _) (h w) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Counts

/-- The call is a start. -/
def isStart {G : Setting} [G.Chosen] : G.Call → Bool | .start .. => true | _ => false
theorem few_of_calls {G : Setting} [G.Chosen] {α : Type} {x : Prog G.Call (Setting.Call.Ans G) α} {m : ℕ}
    (h : x.Calls isStart m) : Few Setting.Call.taken m x ∅ := by
  suffices ∀ n S, x.Calls isStart n → #S + n ≤ m → Few Setting.Call.taken m x S from this m ∅ h (by simp)
  clear h
  induction x with
  | ret a => exact fun n S _ h => (Nat.le_add_right ..).trans h
  | draw l k ih => exact fun n S h e b => ih b n S (h b) e
  | ask c k ih =>
    refine fun n S h e r => ih r _ _ (h.2 r) ?_
    have a := h.1
    have b : #(S ∪ (Setting.Call.taken c r).toFinset) ≤ #S + (isStart c).toNat :=
      (card_union_le ..).trans (Nat.add_le_add_left (by cases c <;> first | exact le_rfl | (cases r <;> simp [Setting.Call.taken, isStart])) _)
    omega
theorem counts {P : Draws.W → F.MailPlayer C C' (Bytes × Sig)} {h h' h'' m b} (hP : ∀ w, MailCalls (P w) h h' h'' m b) :
    (⟨h'', m, m, m, m⟩ : Setting.Counts).Bound (playBy N (F.mailPorts C C') P) := by
  have starts : (playBy N (F.mailPorts C C') P).Calls isStart m := calls_play N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1)
  refine ⟨calls_play N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.1), calls_play N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1),
    calls_play N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), calls_play N _ ?_ ?_ ?_ ?_ ?_ ?_ (fun w => (hP w).2.2.2.1), few_of_calls starts⟩
  all_goals first
    | exact fun _ _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)

omit [Draws] in
theorem residues_field (K : Type) [Field K] [Fintype K] : residues K = Fintype.card K := by
  rw [SeedEngine.residues, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue K) ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩).toEquiv).symm
theorem error_eq (k h m : ℕ) : bound X.profile ⟨h, m, m, m, m⟩ k 0 = F.error k h m := by
  have s : ∑ c : (F.setting C C').Rg, 1 / (residues ((F.setting C C').ring c).Λ : ℝ) =
      1 / (Fintype.card F.R.K : ℝ) + 1 / (residues F.words.check.Λ : ℝ) + 1 / (Fintype.card F.L : ℝ) := by
    rw [← residues_field F.R.K, ← residues_field F.L, ← sum_subset (subset_univ {.two, .more false, .more true})
      (by rintro (_ | m | _ | _) _ h <;> first | exact m.elim | simp at h), sum_insert (by simp), sum_pair (by simp), add_assoc]
  simp only [bound, error, Counts.all, Counts.calls, Setting.Profile.perCall, Rules.profile, s, Nat.cast_zero, zero_mul, add_zero, Fintype.card_fin,
    show 1 + (p.N + 2) = p.N + 3 by omega]
end Swap

theorem to_by (good : ProgramGood) (ok : ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f), 1 ≤ p.f → C ⊆ C'.1 →
    (F.setting C C').Ok) (engine : SeedEngine.Realizes) {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} (N : ℕ)
    (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) {k h h' h'' m b ε} (J : Joined X k ε) (hP : ∀ w, MailCalls (P w) h h' h'' m b) :
    (real X.profile).Pr (playBy N (F.mailPorts C C') P) ≤ onRunsBy N X (fun w => through X (P w)) + F.error k h'' m := by
  have g := good p F C C' X J.frame J.rules
  have e := engine _ (ok p F C C' J.sets.1 J.sets.2) X.profile matching g.1 k 0 J.fields.1
    (by
      rintro (_ | m | _ | _) -
      exacts [J.fields.2.1.trans_eq (Swap.residues_field _).symm, m.elim, J.fields.2.2.1, J.fields.2.2.2.trans_eq (Swap.residues_field _).symm])
    (.inr (by
      rintro (o | _) y hy
      · simp only [Rules.profile] at hy
        split at hy
        · cases hy; exact (g.2 o).2
        · cases hy
      · cases hy)) Prop _ _ (Swap.counts N hP)
  rw [← Swap.ideal_eq, ← Swap.error_eq X, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

end MoulinTables.Two.Run
