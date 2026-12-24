import Glaze.Game.Proof.RimeKeys.AgreesDefs
import Glaze.Game.Proof.Generated.PlantAgreesReal
/-! # Calls in order: the game is the caller over the machine -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Order (serve_lens same_abs lv_map lv_serve lv_ite lv_seq)
variable {Γ : Setting} {R : ℕ}
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (runs : Party Γ.ρ → ℕ) (X : Fin R → Made Γ.ρ)
namespace Real

/-! ## The state without notes -/
abbrev Table (Γ : Setting) := (z : Ora₇ Γ.ρ) → Option z.Ans
abbrev Flat (Γ : Setting) := ((Party Γ.ρ × ℕ → Secrets) × (Party Γ.ρ → Stored Γ)) × Board Γ × Table Γ
def secs (u : St Γ R) (p : Party Γ.ρ × ℕ) : Secrets := ⟨u.1.coin p, u.1.op p, u.2.drawn p⟩
def stored (u : St Γ R) (i : Party Γ.ρ) : Stored Γ := (fun x => u.2.sealed (i, x), fun y => u.1.states (i, y))
def low (m : Mach Γ R) : Board Γ × Table Γ := (m.board, m.table)
def flat (u : St Γ R) : Flat Γ := ((secs u, stored u), low u.1)
def lift (m : Mach Γ R) (b : Board Γ × Table Γ) : Mach Γ R := { m with board := b.1, table := b.2 }
abbrev keeper : (c : Hash₃ Γ ⊕ Ora₇ Γ.ρ) → Table Γ → OnHash Γ (Hashes₇ Γ c × Table Γ) := keeps (V := Hashes₃ Γ) Ora₇.law
/-- Resources and oracles of the game, as one host. -/
def linked (i : Party Γ.ρ) (y : (Hash₃ Γ ⊕ Ora₇ Γ.ρ) ⊕ Ask₇ Γ) (u : Board Γ × Table Γ) :
    OnHash Γ (Two (Hashes₇ Γ) Ask₇.Ans y × Board Γ × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((scheme₇ Γ fun _ => test).link (· ∈ C) i y u.1).serve keeper u.2
theorem board_kept (bad c x) (z : Board Γ) (T : Table Γ) :
    (board bad c x z : Prog _ (Hashes₇ Γ) _).serve keeper T = (·, T) <$> (board bad c x z : OnHash Γ _) := by
  cases x with
  | key s l =>
    cases c with
    | none => rfl
    | some i => simp only [board, Option.elim_some, cell]; cases z.keys (s, min i l, max i l) <;> rfl
  | coins x y => simp only [board]; split <;> rfl
  | _ => rfl
theorem read_kept (m : Mach Γ R) (z : Ora₇ Γ.ρ) : m.read z = (fun r => (r.1, lift m (m.board, r.2))) <$> keeper (.inr z) m.table := by
  simp only [Mach.read, keeper, keeps]; cases m.table z <;> rfl
theorem ask_kept (m : Mach Γ R) (c x) : m.ask C c x =
    (fun r => (r.1.1, lift m (r.1.2, r.2))) <$> (board (· ∈ C) c x m.board : Prog _ (Hashes₇ Γ) _).serve keeper m.table := by
  rw [board_kept, Mach.ask, Functor.map_map]; rfl
theorem read_eq (i) (m : Mach Γ R) (z : Ora₇ Γ.ρ) : m.read z = (fun r => (r.1, lift m r.2)) <$> linked test C i (.inl (.inr z)) (low m) := by
  rw [read_kept]; simp only [linked, Scheme.link, serve_map, serve_call, Functor.map_map]; rfl
theorem ask_eq (i) (m : Mach Γ R) (x) : m.ask C (some i) x = (fun r => (r.1, lift m r.2)) <$> linked test C i (.inr x) (low m) := by
  rw [ask_kept, linked, Functor.map_map]; rfl
/-- A program whose calls go to the machine's table and board. -/
theorem served {Q α : Type} {V : Q → Type} (i) (g : (x : Q) → Calls₇ Γ (V x)) (h : (x : Q) → Mach Γ R → OnHash Γ (V x × Mach Γ R))
    (e : ∀ x m, h x m = (fun r => (r.1, lift m r.2)) <$> (g x).serve (linked test C i) (low m)) (p : Prog Q V α) (m : Mach Γ R) :
    p.serve h m = (fun r => (r.1, lift m r.2)) <$> (p.via g).serve (linked test C i) (low m) := by
  rw [serve_via, ← serve_lens low lift (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]
  exact congrArg (p.serve · m) (funext₂ e)
theorem keys_eq (i salt) (m : Mach Γ R) : keysAt C i salt m =
    (fun r => (r.1, lift m r.2)) <$> (each _ fun l => ask₇ (.key salt l)).serve (linked test C i) (low m) := by
  rw [keysAt, served test C i (fun l => ask₇ (.key salt l)) _ fun l m => by rw [ask₇, serve_call]; exact ask_eq .., via_each]
  simp only [via_call]
theorem step_eq (i run x y z) (m : Mach Γ R) : m.stepOn C i run x y z = (fun r => (r.1, lift m r.2)) <$> (((scheme₃ Γ).step i run y () z).via fun
    | .inl y => call (R := Two (Hashes₇ Γ) Ask₇.Ans) (.inl (.inl y)) | .inr y => ask₇ (.coins x y)).serve (linked test C i) (low m) := by
  refine served test C i _ _ (fun c m => ?_) _ m
  rcases c with c | c
  · rfl
  · exact (ask_eq test C i m _).trans (congrArg _ (serve_call ..).symm)

/-- The party's code for an operation, on its own part of the state. -/
def operated (i : Party Γ.ρ) (run : ℕ) (o : Op₇ Γ) (u : (Secrets × Stored Γ) × Board Γ × Table Γ) :
    OnHash Γ (o.Ans × (Secrets × Stored Γ) × Board Γ × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate₇ test True i run o u.1).serve (linked test C i) u.2
def pick (i : Party Γ.ρ) (run : ℕ) (u : Flat Γ) : (Secrets × Stored Γ) × Board Γ × Table Γ := ((u.1.1 (i, run), u.1.2 i), u.2)
def place (i : Party Γ.ρ) (run : ℕ) (u : Flat Γ) (s : (Secrets × Stored Γ) × Board Γ × Table Γ) : Flat Γ :=
  ((update u.1.1 (i, run) s.1.1, update u.1.2 i s.1.2), s.2)
theorem place_pick (i run) (u : Flat Γ) : place i run u (pick i run u) = u := by simp only [place, pick, update_eq_self]
variable {i : Party Γ.ρ} {run : ℕ} {u u' : St Γ R} {s : Secrets} {k : Stored Γ} {b : Board Γ × Table Γ}
theorem placed (hs : ∀ p, secs u' p = update (secs u) (i, run) s p) (hk : ∀ l, stored u' l = update (stored u) i k l) (hb : low u'.1 = b) :
    flat u' = place i run (flat u) ((s, k), b) := Prod.ext (Prod.ext (funext hs) (funext hk)) hb
theorem keeps_secs (h : secs u' = secs u) (p) : secs u' p = update (secs u) (i, run) (secs u (i, run)) p := by rw [update_eq_self, h]
theorem keeps_stored (h : stored u' = stored u) (l) : stored u' l = update (stored u) i (stored u i) l := by rw [update_eq_self, h]
theorem lifted (m : Mach Γ R) (e b) : flat (lift m b, e) = place i run (flat (m, e)) ((secs (m, e) (i, run), stored (m, e) i), b) :=
  placed (keeps_secs rfl) (keeps_stored rfl) rfl
theorem new_state (m : Mach Γ R) (e b y z) : flat ({ lift m b with states := update m.states (i, y) z }, e) =
    place i run (flat (m, e)) ((secs (m, e) (i, run), fun x => e.sealed (i, x), update (fun y => m.states (i, y)) y z), b) := by
  refine placed (keeps_secs rfl) (fun l => ?_) rfl
  by_cases a : l = i
  · subst a; rw [update_self]
    refine Prod.ext rfl (funext fun y' => ?_)
    by_cases c : y' = y
    · subst c; simp [stored]
    · simp [stored, c]
  · rw [update_of_ne a]; exact Prod.ext rfl (funext fun y' => by simp [stored, lift, a])
theorem flat_after (m : Mach Γ R) (e y a) : flat (m.after y a, e) = flat (m, e) := by
  unfold Mach.after; split <;> first | rfl | (rename_i o; cases o <;> rfl)
theorem flat_before (m : Mach Γ R) (e y) : flat (m.before j y, e) = flat (m, e) := by
  unfold Mach.before; split
  · split <;> rfl
  · rfl
theorem flat_seeded (m : Mach Γ R) (e v salt A) : flat (seeded m v salt A, e) = flat (m, e) := by unfold seeded; split <;> rfl
theorem numbering_flat (v c) (m : Mach Γ R) (e) : ∃ m', numbering j 1 X v c m = pure m' ∧ flat (m', e) = flat (m, e) := by
  unfold numbering; split
  · exact ⟨_, if_neg (by omega), rfl⟩
  · exact ⟨_, rfl, rfl⟩
theorem hide_flat (t salt A) (m : Mach Γ R) (e) : (fun r => (r.1, flat r.2)) <$> (do
      let d ← sample samples
      (piece test d).elim (pure (none, m, e)) fun p => do
        let op ← sample (Common.unif B32)
        (fun r => (some (r.1.1, image A p + r.1.2), r.2, { e with drawn := update e.drawn (i, run) d })) <$>
          { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }.read (.pad t i op) : OnHash Γ (Option (Dig × Image) × St Γ R)) =
    (fun r => (r.1, place i run (flat (m, e)) r.2)) <$> operated test C i run (.hide t salt A) (pick i run (flat (m, e))) := by
  simp only [operated, operate₇, serve_seq, serve_sample, bind_map_left, map_bind, Functor.map_map]
  refine congrArg _ (funext fun d => ?_)
  cases piece test d with
  | none => exact congrArg (fun u => Prog.ret (none, u)) (place_pick i run _).symm
  | some p =>
    simp only [Option.elim_some, serve_seq, serve_sample, bind_map_left, map_bind, Functor.map_map, serve_map, ora₇, serve_call, read_eq test C i,
      if_true]
    refine congrArg _ (funext fun op => congrArg (· <$> _) (funext fun r => congrArg (_, ·) ?_))
    refine placed (fun p => ?_) (keeps_stored rfl) rfl
    by_cases a : p = (i, run)
    · subst a; simp [secs, lift, pick, flat]
    · simp [secs, lift, a]
theorem reply_flat (o) (m : Mach Γ R) (e) : (fun r => (r.1, flat r.2)) <$> reply test C j X (.act i run o) (m, e) =
    (fun r => (r.1, place i run (flat (m, e)) r.2)) <$> operated test C i run o (pick i run (flat (m, e))) := by
  have still {β : Type} (a : β) : (pure (a, flat (m, e)) : OnHash Γ _) = pure (a, place i run (flat (m, e)) (pick i run (flat (m, e)))) := by
    rw [place_pick]
  cases o with
  | ora z =>
    simp only [reply, answer, read_eq test C i, operated, operate₇, ora₇, serve_map, serve_call, Functor.map_map, lifted (i := i) (run := run)]; rfl
  | sign x =>
    simp only [reply, answer, ask_eq test C i, operated, operate₇, ask₇, serve_map, serve_call, Functor.map_map, lifted (i := i) (run := run)]; rfl
  | check l x =>
    simp only [reply, answer, ask_eq test C i, operated, operate₇, ask₇, serve_map, serve_call, Functor.map_map, lifted (i := i) (run := run)]; rfl
  | toss =>
    simp only [reply, operated, operate₇, serve_seq, serve_sample, bind_map_left, map_bind, Functor.map_map, serve_map, ora₇, serve_call,
      read_eq test C i]
    refine congrArg _ (funext fun c => congrArg (· <$> _) (funext fun r => congrArg (_, ·) ?_))
    refine placed (fun p => ?_) (keeps_stored rfl) rfl
    by_cases a : p = (i, run)
    · subst a; simp [secs, lift]
    · simp [secs, lift, a]
  | coin v =>
    obtain ⟨m', a, f⟩ := numbering_flat j X v (m.coin (i, run)) m e
    simp only [reply, answer, show ¬ 2 ≤ 1 by omega, if_false, pure_bind, a, map_pure]
    split
    · simp only [map_pure, f]; exact still _
    · exact still _
  | hide t salt A =>
    refine (hide_flat test C t salt A (seeded m (t.step 1) salt A) e).trans ?_
    rw [flat_seeded]
  | «open» t =>
    simp only [reply, answer, show ¬ 2 ≤ 1 by omega, false_and, if_false, map_pure]
    exact still _
  | keep x =>
    simp only [reply, operated, operate₇, serve_pure, map_pure]
    rw [show (pick i run (flat (m, e))).1.1.drawn = e.drawn (i, run) from rfl]
    split
    · exact still _
    · refine congrArg (fun u => pure (True, u)) (placed (keeps_secs rfl) (fun l => ?_) rfl)
      by_cases a : l = i
      · subst a; rw [update_self]
        refine Prod.ext (funext fun x' => ?_) rfl
        by_cases c : x' = x
        · subst c; simp [stored]
        · simp [stored, pick, flat, c]
      · rw [update_of_ne a]; exact Prod.ext (funext fun x' => by simp [stored, a]) rfl
  | load x =>
    simp only [reply, operated, operate₇]
    rw [show (pick i run (flat (m, e))).1.2.1 x = e.sealed (i, x) from rfl]
    cases (e.sealed (i, x)).bind (x.load test i) with
    | none => exact still _
    | some p =>
      simp only [Option.elim_some, keys_eq test C i, serve_seq, serve_pure, Functor.map_map, map_bind, map_pure]
      rw [← bind_pure_comp]
      exact congrArg _ (funext fun r => congrArg (fun u => pure (True, u)) (new_state m e r.2 _ _))
  | session x y =>
    simp only [reply, answer, show ¬ 4 ≤ 1 by omega, if_false, operated, operate₇]
    rw [show (pick i run (flat (m, e))).1.2.2 (x, process run) = m.states (i, x, process run) from rfl]
    cases m.states (i, x, process run) with
    | none => exact still _
    | some z =>
      simp only [Option.elim_some, step_eq test C i, serve_map, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (_, ·) (new_state m e r.2 _ _))
theorem plain_flat (y) (u : St Γ R) : (fun r => (r.1, flat r.2)) <$> plain test C j n Qr runs X y u =
    (fun r => (r.1, flat r.2)) <$> reply test C j X y ((u.1.halt (¬ u.1.Allows C j n Qr runs y)).before j y, u.2) := by
  simp only [plain, Functor.map_map, flat_after]
theorem act_flat (i run o) (u : St Γ R) : (fun r => (r.1, flat r.2)) <$> plain test C j n Qr runs X (.act i run o) u =
    (fun r => (r.1, place i run (flat u) r.2)) <$> operated test C i run o (pick i run (flat u)) := by
  refine (plain_flat ..).trans ((reply_flat ..).trans ?_); rw [flat_before]; rfl
/-- The steps of a party over the machine. -/
theorem steps_flat {α : Type} (i run) (p : Code₇ Γ α) (u : St Γ R) :
    (fun r => (r.1, flat r.2)) <$> (p.via fun o => call (R := Inner.Ans) (.act i run o)).serve (plain test C j n Qr runs X) u =
      (fun r => (r.1, place i run (flat u) r.2)) <$> p.serve (operated test C i run) (pick i run (flat u)) := by
  rw [serve_via]; simp only [serve_call]
  exact (serve_abs flat (h' := fun o u => (fun r => (r.1, place i run u r.2)) <$> operated test C i run o (pick i run u))
    (act_flat test C j n Qr runs X i run) p u).trans (serve_lens (pick i run) (place i run) (fun _ _ => by simp only [pick, place, update_self])
      (fun _ _ _ => by simp only [place, update_idem]) (place_pick i run) _ p _)

/-! ## The moves -/
/-- The state of the game. -/
def config (g : Top Γ fun _ => test) (u : Flat Γ) : Config (scheme₇ Γ fun _ => test) × Table Γ :=
  (⟨g.1, fun i => (fun run => (g.2 i run, u.1.1 (i, run)), u.1.2 i), u.2.1⟩, u.2.2)
def upper (x : Move (scheme₇ Γ fun _ => test)) (u : (Top Γ fun _ => test) × St Γ R) : OnHash Γ (x.Reply × (Top Γ fun _ => test) × St Γ R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling C n Qr (fun _ => test) runs x u.1).serve (plain test C j n Qr runs X) u.2
def game (x : Move (scheme₇ Γ fun _ => test)) (u : Config (scheme₇ Γ fun _ => test) × Table Γ) :
    OnHash Γ (x.Reply × Config (scheme₇ Γ fun _ => test) × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((model₇ Γ (fun _ => test) True runs n.Qa n.Qs Qr).answer x u.1).serve keeper u.2
theorem ruling_corrupt (x) (g : Top Γ fun _ => test) (h : ∀ i, g.1.Corrupt i ↔ i ∈ C) :
    Leaves (fun r => ∀ i, r.2.1.Corrupt i ↔ i ∈ C) (ruling C n Qr (fun _ => test) runs x g) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => h
  · exact fun _ => h
  · refine lv_ite (fun _ => lv_seq _ fun r l => ?_) fun _ => h
    rw [← h l]; simp [Log.Corrupt, Log.add]
  · exact h
  · exact lv_ite (fun _ _ => h) fun _ => h
theorem move_same (x) (u : (Top Γ fun _ => test) × St Γ R) (h : ∀ i, u.1.1.Corrupt i ↔ i ∈ C) :
    ((fun r => (r.1, config test r.2.1 (flat r.2.2))) <$> upper test C j n Qr runs X x u).Same
      (game test n Qr runs x (config test u.1 (flat u.2))) := by
  obtain ⟨⟨w, st⟩, m, ex⟩ := u
  have bad : w.Corrupt = (· ∈ C) := funext fun i => propext (h i)
  have one (y : Inner Γ) {β : Type} (f : y.Ans → Flat Γ → β) : (fun r => f r.1 (flat r.2)) <$> plain test C j n Qr runs X y (m, ex) =
      (fun r => f r.1 r.2) <$> (fun r => (r.1, flat r.2)) <$> reply test C j X y ((m.halt (¬ m.Allows C j n Qr runs y)).before j y, ex) := by
    rw [← plain_flat test C j n Qr runs X y (m, ex), Functor.map_map]
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .refl _
  · refine .of_eq ?_
    simp only [upper, ruling, serve_map, serve_call, Functor.map_map]
    refine (one (.ora z) fun a u => (a, config test (w, st) u)).trans ?_
    simp only [reply, answer, read_kept, game, Model.answer, serve_map, serve_call, Functor.map_map]; rfl
  · simp only [upper, game, ruling, Model.answer, config, bad]
    split
    swap
    · exact .refl _
    refine .trans (.of_eq ?_) (((Prog.Same.sample_pure () _).serve _ _).map _).symm
    have e := steps_flat test C j n Qr runs X i run (control₇ True i x (st i run)) (m, ex)
    have link {α : Type} (p : Calls₇ Γ α) (b T) : (p.serve ((scheme₇ Γ fun _ => test).link (· ∈ C) i) b).serve keeper T =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (linked test C i) (b, T) := serve_serve_pair ..
    have code {α : Type} (p : Code₇ Γ α) (s u) : (p.serve (operate₇ test True i run) s).serve (linked test C i) u =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (operated test C i run) (s, u) := serve_serve_pair ..
    simp only [serve_seq, serve_map, serve_pure, link, code, map_bind, bind_map_left, map_pure, Functor.map_map]
    have e' := congrArg (· >>= fun r => pure ((some (r.1.1, match r.1.1 with | .loaded x => [.key x.k.pk] | _ => []) :
        Move.Reply (S := scheme₇ Γ fun _ => test) (.step i run x)),
      config test (w.add (.step i run x r.1.1 (match r.1.1 with | .loaded x => [.key x.k.pk] | _ => [])), update st i (update (st i) run r.1.2)) r.2)) e
    simp only [bind_map_left] at e'
    refine e'.trans (congrArg _ (funext fun r => congrArg pure (Prod.ext rfl (Prod.ext ?_ rfl))))
    refine congrArg (Config.mk _ · _) (funext fun l => ?_)
    by_cases a : l = i
    · subst a
      simp only [update_self, place, flat]
      refine congrArg (·, _) (funext fun k => ?_)
      by_cases b : k = run
      · subst b; simp only [update_self]
      · simp [b]
    · simp [a, place, flat]
  · refine .of_eq ?_
    simp only [game, Model.answer]
    rw [if_neg fun a => a.1]; rfl
  · refine .of_eq ?_
    simp only [upper, game, ruling, Model.answer, config, bad]
    split
    · simp only [serve_map, serve_call, Functor.map_map]
      refine (one (.ask c x) fun a u => (some a, config test (w, st) u)).trans ?_
      simp only [reply, answer, ask_kept, Functor.map_map]; rfl
    · rfl
theorem valid_kept (f : Result Γ) (T : Table Γ) :
    (onOracles (valid f) : Prog _ (Hashes₇ Γ) _).serve keeper T = (·, T) <$> valid f := by
  rw [onOracles, serve_via]
  exact (serve_still call _ T).trans (by rw [via_self])
end Real
open Real

theorem rewritten : Rewritten test C j n Qr runs X := fun A => by
  have e := same_abs (fun u => config test u.1 (flat u.2)) (I := fun u => ∀ i, u.1.1.Corrupt i ↔ i ∈ C)
    (move_same test C j n Qr runs X) (fun x u h => lv_map (lv_serve (ruling_corrupt test C n Qr runs x u.1 h) _ _))
    (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none))
    (s := ((⟨(), C.toList.map .corrupt⟩, fun _ _ => none), (({}, {}) : St Γ R))) (fun i => by simp [Log.Corrupt])
  have e' := e.left fun r => (fun ok => ok ∧ r.2.1.shared.Certified r.1.1 ∧ ∀ i run q, r.2.1.log.Started i run (.sign q) → q.aux = r.1.1 →
    (plainRequest q).share = holding r.1.1.k → q.msg ≠ r.1.2.1) <$> valid r.1
  refine .trans (.of_eq ?_) (e'.symm.trans (.of_eq ?_))
  · simp only [aside, Model.game, Model.play, pure_bind, serve_seq, map_bind]
    rw [serve_serve_pair, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨⟨x, M, σ⟩, g, T⟩ := r
    simp only [forged, serve_seq, serve_pure]
    erw [valid_kept (x, M, σ)]
    simp only [map_bind, bind_map_left, map_pure, bind_pure_comp, Functor.map_map]
  · rw [whole, serve_serve_pair, bind_map_left, bind_map_left]
    exact congrArg _ (funext fun r => (bind_pure_comp _ _).symm)

end Glaze.Game.RimeKeys.Plant.Order
