import Glaze.Finer.Game.Proof.Generated.PlantAgreesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesReal` for cells of 11 bits and more signers.
/-! # Calls in order: the game is the caller over the machine -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}

/-! ## Rules for hosts -/
section
variable {Q Q' α σ τ : Type} {V : Q → Type} {V' : Q' → Type}
/-- A host that works on one part of its state. -/
theorem serve_lens (get : τ → σ) (put : τ → σ → τ) (gp : ∀ a s, get (put a s) = s) (pp : ∀ a s s', put (put a s) s' = put a s')
    (pg : ∀ a, put a (get a) = a) (h : (x : Q) → σ → Prog Q' V' (V x × σ)) (p : Prog Q V α) (a : τ) :
    p.serve (fun x a => (fun r => (r.1, put a r.2)) <$> h x (get a)) a = (fun r => (r.1, put a r.2)) <$> p.serve h (get a) := by
  induction p using Prog.induction_do generalizing a with
  | hp b => simp only [serve_pure, map_pure, pg]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, map_bind, ih, gp, pp]
theorem same_right_of {β : Type} {P : α → Prop} {p : Prog Q V α} (l : Leaves P p) {f f' : α → Prog Q V β} (e : ∀ a, P a → (f a).Same (f' a)) :
    (p >>= f).Same (p >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves l s r hr) σ h r.2
/-- A host read through a map of states, on the states of an invariant. -/
theorem same_abs (abs : σ → τ) {I : σ → Prop} {h : (x : Q) → σ → Prog Q' V' (V x × σ)} {h' : (x : Q) → τ → Prog Q' V' (V x × τ)}
    (e : ∀ x s, I s → ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (k : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (p : Prog Q V α) {s : σ} (i : I s) : ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact .refl _
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact .right _ fun b => ih b i
  | hc x f ih =>
    simp only [serve_seq, serve_call, map_bind]
    refine .trans (same_right_of (k x s i) fun r hr => ih r.1 hr) ?_
    have := (e x s i).left fun r => (f r.1).serve h' r.2
    rwa [bind_map_left] at this
end

variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ) (X : Fin R → Full Γ)

/-! ## The state without notes -/
abbrev Table (Γ : Setting) := (z : Ora₅ Γ.ρ) → Option z.Ans
abbrev Flat (Γ : Setting) := ((Party Γ.ρ × ℕ → Secrets Γ.ρ) × (Party Γ.ρ → Loaded Γ)) × Board Γ × Table Γ
def flat (m : Mach Γ R) : Flat Γ := ((m.secrets, m.keys), m.board, m.table)
abbrev keeper : (c : Hash₃ Γ ⊕ Ora₅ Γ.ρ) → Table Γ → OnHash Γ (Hashes₅ Γ c × Table Γ) := keeps (V := Hashes₃ Γ) Ora₅.law
/-- Resources and oracles of the game, as one host. -/
def linked (i : Party Γ.ρ) (y : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) (u : Board Γ × Table Γ) :
    OnHash Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Board Γ × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((scheme₅ Γ test).link (· ∈ C) i y u.1).serve keeper u.2
theorem board_kept (bad c x) (z : Board Γ) (T : Table Γ) :
    (board bad c x z : Prog _ (Hashes₅ Γ) _).serve keeper T = (·, T) <$> (board bad c x z : OnHash Γ _) := by
  cases x with
  | mask v l =>
    cases c with
    | none => rfl
    | some i => simp only [board, Option.elim_some, cell]; cases z.masks (v, min i l, max i l) <;> rfl
  | coins x y => simp only [board]; split <;> rfl
  | _ => rfl
theorem read_flat (m : Mach Γ R) (z : Ora₅ Γ.ρ) :
    (fun r => (r.1, flat r.2)) <$> m.read z = (fun r => (r.1, (flat m).1, m.board, r.2)) <$> keeper (.inr z) m.table := by
  simp only [Mach.read, keeper, keeps]; cases m.table z <;> rfl
theorem ask_flat (m : Mach Γ R) (c x) : (fun r => (r.1, flat r.2)) <$> m.ask C c x =
    (fun r => (r.1.1, (flat m).1, r.1.2, r.2)) <$> (board (· ∈ C) c x m.board : Prog _ (Hashes₅ Γ) _).serve keeper m.table := by
  rw [board_kept, Mach.ask, Functor.map_map, Functor.map_map]; rfl
theorem low_flat (i v y) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> low C 1 i v y m =
    (fun r => (r.1, (flat m).1, r.2)) <$> linked test C i y (flat m).2 := by
  have read (z : Ora₅ Γ.ρ) : (fun r => (r.1, flat r.2)) <$> m.read z =
      (fun r => (r.1, (flat m).1, r.2)) <$> linked test C i (.inl (.inr z)) (flat m).2 := by
    rw [read_flat]; simp only [linked, Scheme.link, serve_map, serve_call, Functor.map_map]; rfl
  rcases y with (z | z) | x
  · rfl
  · cases z <;> first | exact read _ | (simp only [low]; rw [if_neg (by omega)]; exact read _) | (simp only [low]; rw [if_neg (fun h => by omega)]; exact read _)
  · simp only [low]; rw [ask_flat, linked, Functor.map_map]; rfl

/-- The party's code for an operation, on its own part of the state. -/
def operated (i : Party Γ.ρ) (run : ℕ) (o : Op₅ Γ) (u : (Secrets Γ.ρ × Loaded Γ) × Board Γ × Table Γ) :
    OnHash Γ (o.Ans × (Secrets Γ.ρ × Loaded Γ) × Board Γ × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate₅ test i run o u.1).serve (linked test C i) u.2
def pick (i : Party Γ.ρ) (run : ℕ) (u : Flat Γ) : (Secrets Γ.ρ × Loaded Γ) × Board Γ × Table Γ := ((u.1.1 (i, run), u.1.2 i), u.2)
def place (i : Party Γ.ρ) (run : ℕ) (u : Flat Γ) (s : (Secrets Γ.ρ × Loaded Γ) × Board Γ × Table Γ) : Flat Γ :=
  ((update u.1.1 (i, run) s.1.1, update u.1.2 i s.1.2), s.2)
theorem place_pick (i run) (u : Flat Γ) : place i run u (pick i run u) = u := by simp only [place, pick, update_eq_self]
theorem low_serve {α : Type} (i v) (p : Calls₅ Γ α) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> p.serve (low C 1 i v) m =
    (fun r => (r.1, (flat m).1, r.2)) <$> p.serve (linked test C i) (flat m).2 :=
  (serve_abs flat (h' := fun y u => (fun r => (r.1, u.1, r.2)) <$> linked test C i y u.2) (low_flat test C i v) p m).trans
    (serve_lens Prod.snd (fun u s => (u.1, s)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (linked test C i) p (flat m))
theorem byCode_flat (i run v o) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> byCode test C 1 i run v o m =
    (fun r => (r.1, place i run (flat m) r.2)) <$> operated test C i run o (pick i run (flat m)) := by
  have := congrArg ((fun r => (r.1.1, place i run r.2 (r.1.2, r.2.2))) <$> ·)
    (low_serve test C i v (operate₅ test i run o (m.secrets (i, run), m.keys i)) m)
  simp only [Functor.map_map] at this
  rw [byCode, operated, Functor.map_map, Functor.map_map]
  exact this
theorem flat_after (m : Mach Γ R) (y a) : flat (m.after y a) = flat m := by
  unfold Mach.after; split <;> first | rfl | (split <;> rfl) | (rename_i o; cases o <;> rfl)
theorem flat_before (m : Mach Γ R) (y) : flat (m.before C y) = flat m := by unfold Mach.before; split <;> rfl
theorem numbering_flat (v) (m : Mach Γ R) : ∃ m', numbering C 1 X v m = pure m' ∧ flat m' = flat m := by
  unfold numbering; split
  · exact ⟨_, if_neg (by omega), rfl⟩
  · exact ⟨_, rfl, rfl⟩
theorem reply_flat (i run o) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> reply test C X (.act i run o) m =
    (fun r => (r.1, place i run (flat m) r.2)) <$> operated test C i run o (pick i run (flat m)) := by
  cases o with
  | ora z =>
    show _ <$> m.read z = _
    rw [read_flat]
    simp only [operated, operate₅, ora₅, linked, Scheme.link, serve_map, serve_call, Functor.map_map, place, pick, update_eq_self]; rfl
  | coin v =>
    obtain ⟨m', e, f⟩ := numbering_flat C X v
      { m with opened := update m.opened v (update (m.opened v) i (some ((m.secrets (i, run)).coin, (m.secrets (i, run)).seeds))) }
    simp only [reply, answer, show ¬ 2 ≤ 1 by omega, if_false, pure_bind, e, map_pure, f]
    exact congrArg (fun u => pure (_, u)) (place_pick i run (flat m)).symm
  | commit t salt A => simp only [reply]; refine (byCode_flat ..).trans ?_; split <;> rfl
  | «open» t =>
    simp only [reply, answer, show ¬ 2 ≤ 1 by omega, show ¬ 5 ≤ 1 by omega, if_false, pure_bind, map_pure]
    exact congrArg (fun u => pure (_, u)) (place_pick i run (flat m)).symm
  | _ => exact byCode_flat ..
theorem plain_flat (y) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> plain test C n Qr R₀ X y m =
    (fun r => (r.1, flat r.2)) <$> reply test C X y ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y) := by
  simp only [plain, Functor.map_map, flat_after]
theorem act_flat (i run o) (m : Mach Γ R) : (fun r => (r.1, flat r.2)) <$> plain test C n Qr R₀ X (.act i run o) m =
    (fun r => (r.1, place i run (flat m) r.2)) <$> operated test C i run o (pick i run (flat m)) := by
  refine (plain_flat ..).trans ((reply_flat ..).trans ?_); rw [flat_before]; rfl
/-- The steps of a party over the machine. -/
theorem steps_flat {α : Type} (i run) (p : Code₅ Γ α) (m : Mach Γ R) :
    (fun r => (r.1, flat r.2)) <$> (p.via fun o => call (R := Inner.Ans) (.act i run o)).serve (plain test C n Qr R₀ X) m =
      (fun r => (r.1, place i run (flat m) r.2)) <$> p.serve (operated test C i run) (pick i run (flat m)) := by
  rw [serve_via]; simp only [serve_call]
  exact (serve_abs flat (h' := fun o u => (fun r => (r.1, place i run u r.2)) <$> operated test C i run o (pick i run u))
    (act_flat test C n Qr R₀ X i run) p m).trans (serve_lens (pick i run) (place i run) (fun _ _ => by simp only [pick, place, update_self])
      (fun _ _ _ => by simp only [place, update_idem]) (place_pick i run) _ p _)

/-! ## The moves -/
/-- The state of the game. -/
def config (g : Top Γ test) (u : Flat Γ) : Config (scheme₅ Γ test) × Table Γ :=
  (⟨g.1, fun i => (fun run => (g.2 i run, u.1.1 (i, run)), u.1.2 i), u.2.1⟩, u.2.2)
def upper (x : Move (scheme₅ Γ test)) (u : Top Γ test × Mach Γ R) : OnHash Γ (x.Reply × Top Γ test × Mach Γ R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling test C n Qr R₀ x u.1).serve (plain test C n Qr R₀ X) u.2
def game (x : Move (scheme₅ Γ test)) (u : Config (scheme₅ Γ test) × Table Γ) : OnHash Γ (x.Reply × Config (scheme₅ Γ test) × Table Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((model₅ Γ test True R₀ n.Qa n.Qs Qr).answer x u.1).serve keeper u.2
theorem ruling_corrupt (x) (g : Top Γ test) (h : ∀ i, g.1.Corrupt i ↔ i ∈ C) :
    Leaves (fun r => ∀ i, r.2.1.Corrupt i ↔ i ∈ C) (ruling test C n Qr R₀ x g) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => h
  · exact fun _ => h
  · refine lv_ite (fun _ => lv_seq _ fun r l => ?_) fun _ => h
    rw [← h l]; simp [Log.Corrupt, Log.add]
  · exact h
  · exact lv_ite (fun _ _ => h) fun _ => h
theorem move_same (x) (u : Top Γ test × Mach Γ R) (h : ∀ i, u.1.1.Corrupt i ↔ i ∈ C) :
    ((fun r => (r.1, config test r.2.1 (flat r.2.2))) <$> upper test C n Qr R₀ X x u).Same
      (game test n Qr R₀ x (config test u.1 (flat u.2))) := by
  obtain ⟨⟨w, st⟩, m⟩ := u
  have bad : w.Corrupt = (· ∈ C) := funext fun i => propext (h i)
  have one (y : Inner Γ) {β : Type} (f : y.Ans → Flat Γ → β) : (fun r => f r.1 (flat r.2)) <$> plain test C n Qr R₀ X y m =
      (fun r => f r.1 r.2) <$> (fun r => (r.1, flat r.2)) <$> reply test C X y ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y) := by
    rw [← plain_flat, Functor.map_map]
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .refl _
  · refine .of_eq ?_
    simp only [upper, ruling, serve_map, serve_call, Functor.map_map]
    refine (one (.ora z) fun a u => (a, config test (w, st) u)).trans ?_
    erw [read_flat]
    simp only [game, Model.answer, serve_map, serve_call, Functor.map_map]; rfl
  · simp only [upper, game, ruling, Model.answer, config, bad]
    split
    swap
    · exact .refl _
    refine .trans (.of_eq ?_) (((Prog.Same.sample_pure () _).serve _ _).map _).symm
    have e := steps_flat test C n Qr R₀ X i run (control₅ True i x (st i run)) m
    have link {α : Type} (p : Calls₅ Γ α) (b T) : (p.serve ((scheme₅ Γ test).link (· ∈ C) i) b).serve keeper T =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (linked test C i) (b, T) := serve_serve_pair ..
    have code {α : Type} (p : Code₅ Γ α) (s u) : (p.serve (operate₅ test i run) s).serve (linked test C i) u =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (operated test C i run) (s, u) := serve_serve_pair ..
    simp only [serve_seq, serve_map, serve_pure, link, code, map_bind, bind_map_left, map_pure, Functor.map_map]
    have e' := congrArg (· >>= fun r => pure ((some (r.1.1, match r.1.1 with | .loaded x => [.key x.k.pk] | _ => []) : Move.Reply (S := scheme₅ Γ test) (.step i run x)),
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
      erw [ask_flat]
      simp only [Functor.map_map]; rfl
    · rfl

theorem valid_kept (f : Result Γ) (T : Table Γ) :
    (onOracles (valid f) : Prog _ (Hashes₅ Γ) _).serve keeper T = (·, T) <$> valid f := by
  rw [onOracles, serve_via]
  exact (serve_still call _ T).trans (by rw [via_self])
theorem rewritten : Rewritten test C n Qr R₀ X := fun A => by
  have e := same_abs (fun u => config test u.1 (flat u.2)) (I := fun u => ∀ i, u.1.1.Corrupt i ↔ i ∈ C)
    (move_same test C n Qr R₀ X) (fun x u h => lv_map (lv_serve (ruling_corrupt test C n Qr R₀ x u.1 h) _ _))
    (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none))
    (s := ((⟨(), C.toList.map .corrupt⟩, fun _ _ => none), ({} : Mach Γ R))) (fun i => by simp [Log.Corrupt])
  have e' := e.left fun r => (fun ok => ok ∧ r.2.1.shared.Certified r.1.1 ∧ #(numbered r.2.1.log) ≤ R ∧
    ∀ i run q, r.2.1.log.Started i run (.sign q) → (plainRequest q).share = holding r.1.1.k → q.msg ≠ r.1.2.1) <$> valid r.1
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

end Glaze.Game.Generated.Plant.Order
