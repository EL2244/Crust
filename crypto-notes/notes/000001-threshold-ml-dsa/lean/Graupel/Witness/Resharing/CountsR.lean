import Graupel.Witness.Resharing.Claims
import Graupel.Witness.Resharing.Count
/-! # Graupel across resharing: the rule on released messages at a committee reached by a move -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β : Type} {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
attribute [local irreducible] rings Model.game

/-! ## The game, with the adversary's view of the corrupt machines -/
theorem sure_rest' {win : Goal (scheme F) α} {A k κ} {P : Prop → Prop}
    (h : ∀ a, Plays g (A ((κ.table, k.1), shown C (start F C k κ a).state)) (start F C k κ a) fun r => Sure g (win r.1 r.2) P) :
    Sure g (rest F C win A k κ) P := fun a _ => by exact (sure_bind (p := (A _).serve _ _)).2 (h a)
theorem sure_game' {win : Goal (scheme F) α} {A} {P : Prop → Prop} (opened : Opened kem) (h : ∀ k (κ : Keys) a, Matched k →
      (∃ s, Opens κ.table.pk s) → Plays g (A ((κ.table, k.1), shown C (start F C k κ a).state)) (start F C k κ a) fun r =>
        Sure g (win r.1 r.2) P) :
    Sure g ((model F).game C win A) P :=
  game_eq win A ▸ (sure_rings opened).bind fun k m => sure_dealer.bind fun κ o => sure_rest' fun a => h k κ a m o
theorem game_ge' {win : Goal (scheme F) α} {A} (opened : Opened kem) (h : ∀ g k (κ : Keys) a, Matched k → Short κ →
      Plays g (A ((κ.table, k.1), shown C (start F C k κ a).state)) (start F C k κ a) fun r => Sure g (win r.1 r.2) id) :
    1 - 2 ^ (-1248 : ℝ) ≤ (model F).adv (.random Oracles.dist) C win A := by
  have one := chance_one Oracles.dist (p := (rings L kem).via (·.elim) >>= fun _ => pure True) fun _ => sure_skip fun _ => trivial
  have two := Live.random_le Oracles.dist fun g => Live.fixed_le (f := fun _ => pure True)
    (f' := fun k => dealer >>= rest F C win A k) (f'' := fun _ => dealer >>= fun κ => pure (¬ Short κ))
    ((sure_rings (g := g) opened).mono fun k m => by
      refine (PMF.coe_le_one ..).trans ((Live.fixed_one (p := dealer >>= fun _ => pure True) (sure_skip fun _ => trivial)).ge.trans
        (Live.fixed_le (sure_all _ fun κ => (PMF.coe_le_one ..).trans ?_)))
      by_cases s : Short κ
      · rw [Live.fixed_one (sure_rest' fun a => h g k κ a m s)]; exact le_self_add
      · rw [Live.fixed_one (p := pure (¬ Short κ)) s]; exact le_add_self)
  have three := long_le (L := L) (kem := kem) E
  rw [Model.adv, game_eq]
  linarith

/-! ## Logs only grow -/
theorem stepAt_grow {run : ℕ} {x : Seat L → Given' L kem} (l : List (Seat L)) {w : Conf F} :
    Plays g (stepAt (F := F) run x l) w fun r => w.log.events ⊆ r.2.log.events := by
  induction l generalizing w with
  | nil => exact fun _ => id
  | cons j l ih =>
    refine Sure.bind (answer_log w _ run _) fun r e => Plays.map (Sure.mono ih fun y u m hm => u ?_)
    rcases e with e | ⟨o, n, e⟩ <;> rw [e]
    exacts [hm, .tail _ hm]
theorem requested_grow {pk : PK} {c : L.Place} {t : Task} {I : Finset Attempt} {msg : Bytes} {l : List Party} {w : Conf F} :
    Plays g (requestedAt (F := F) pk c t I msg l) w fun r => w.log.events ⊆ r.2.log.events := by
  have prep : Plays g (prepareAt (F := F) c t) w fun r => w.log.events ⊆ r.2.log.events := by
    unfold prepareAt
    exact (stepAt_grow _).bind fun _ h₁ => (stepAt_grow _).bind fun _ h₂ => (stepAt_grow _).bind fun _ h₃ =>
      (stepAt_grow _).bind fun _ h₄ m hm => h₄ (h₃ (h₂ (h₁ hm)))
  unfold requestedAt
  exact prep.bind fun _ h₁ => Plays.map (Sure.mono (stepAt_grow _) fun _ h₂ m hm => h₂ (h₁ hm))

/-! ## Fresh signers after a move -/
theorem holding_self {w : Conf F} {s : Seat L} {st : State E} (h : (w.state s).1.held = some st) : Holding w w s st := by
  unfold Holding; rw [← h]; rfl

/-! ## The forger, on any line of committees -/
theorem sure_excusedAt {w : Conf F} {msg} {h' : Common.Threshold.Holding (types L kem.EK)}
    (line : (model F).Line w.log true ⟨pub.1.pk, committee 0⟩ h')
    (triv : ∃ y, (model F).Trivial w.log (w.log.Released y) true h' msg 4) :
    Plays g (breaker F pub.1.pk msg) w fun y => Sure g (goal F .opened y.1 y.2) Not := by
  show Sure g (goal F .opened ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩ w) Not
  refine sure_bind.2 (sure_all _ fun v => sure_pure.2 fun ⟨_, u⟩ => ?_)
  obtain ⟨y, t⟩ := triv
  exact u y _ line t
/-- The forger wins for sure if each holding that the key reached is tolerated and no request on its message was
released by all its honest signers. -/
theorem sure_wins_gen {w : Conf F} {msg} {moment : Moment} (h : Shape pub C n cmd w.log) (opens : ∃ s, Opens pub.1.pk s)
    (listed : ∀ {key k}, (model F).Reach w.log true ⟨key, committee 0⟩ k → ∃ p : L.Place, k = ⟨key, committee p⟩ ∧ Tolerated C p)
    (left : ∀ i run (r : Common.Threshold.Request (types L kem.EK)), w.log.Started i run (.sign r) → r.msg = msg →
      ∃ c ∈ r.signers, c ∉ C ∧ ∀ y, ¬ w.log.Released y c r) :
    Plays g (breaker F pub.1.pk msg) w fun y => Sure g (goal F moment y.1 y.2) id := by
  have reach {key k} (l : (model F).Line w.log true ⟨key, committee 0⟩ k) : (model F).Reach w.log true ⟨key, committee 0⟩ k := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  have unsigned (y key) {p : L.Place} (tol : Tolerated C p) :
      ¬ (model F).Trivial w.log (w.log.Released y) true ⟨key, committee p⟩ msg 4 := by
    rintro ⟨r, ⟨-, e⟩, enough, all, -⟩
    obtain ⟨c, i, -, run, s, -⟩ := one_of h tol enough
    obtain ⟨c', m, bad, no'⟩ := left _ _ _ s e
    exact no' y (all c' m ((honest_iff h ..).2 bad))
  have unfinished (y key) {p : L.Place} (tol : Tolerated C p) :
      ¬ (model F).Trivial w.log (Finished w.log y) true ⟨key, committee p⟩ msg 4 := by
    rintro ⟨r, ⟨-, e⟩, enough, all, -⟩
    obtain ⟨c, -, run, x, x', s, -⟩ := one_of h tol enough
    obtain ⟨c', m, bad, no'⟩ := left _ _ _ s e
    obtain ⟨-, run', x, x', s', noted, -⟩ := all c' m ((honest_iff h ..).2 bad)
    exact no' y.1 ⟨c', rfl, run', s', noted⟩
  have valid : Sure g ((model F).valid w.log 4 ⟨⟨pub.1.pk, committee 0⟩, msg,
      (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩) id := by
    have := forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl z)) (msg := msg) opens
    refine ⟨this, .inl (h.pub ▸ rfl), fun k l => ?_⟩
    obtain ⟨p, rfl, tol⟩ := listed l
    exact few h _ tol
  show Sure g (goal F moment ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩ w) id
  cases moment
  · exact valid.bind fun _ v => ⟨v, fun y k l => by obtain ⟨p, rfl, tol⟩ := listed (reach l); exact unsigned y _ tol⟩
  · exact valid.bind fun _ v => ⟨v, fun y k l => by obtain ⟨p, rfl, tol⟩ := listed (reach l); exact unfinished y _ tol⟩
/-- With one move ordered, from committee 0 to committee r, the key reaches these two committees alone. -/
theorem listed_moved {w : Log (scheme F)} {table : Table} {S : Finset Party} {r : L.Place} (h : Shape pub C n cmd w)
    (only : ∀ c', cmd c' → ∀ k new aux, c' = .reshare k new aux → c' = order F table S r) (t0 : Tolerated C (0 : L.Place))
    (tr : Tolerated C r) {key k} (l : (model F).Reach w true ⟨key, committee 0⟩ k) :
    ∃ p : L.Place, k = ⟨key, committee p⟩ ∧ Tolerated C p := by
  induction l with
  | first => exact ⟨0, rfl, t0⟩
  | next _ s ih =>
    obtain ⟨p, rfl, tol⟩ := ih
    obtain ⟨aux, s⟩ := s
    obtain ⟨c, i, -, run, s⟩ := one_of h tol s
    have e := only _ (h.started _ _ _ s) _ _ _ rfl
    exact ⟨r, congrArg _ (Command.reshare.inj e).2.1, tr⟩

theorem stepAt_shape {run : ℕ} {x : Seat L → Given' L kem} (l : List (Seat L)) {w : Conf F} {cmd' : Command (types L kem.EK) → Prop}
    (h : Shape pub C n cmd w.log) (more : ∀ c, cmd c → cmd' c) (u : ∀ s c, x s = .inl c → cmd' c) :
    Plays g (stepAt (F := F) run x l) w fun r => Shape pub C (n + l.length) cmd' r.2.log := by
  induction l generalizing w n cmd with
  | nil => exact h.more le_rfl more
  | cons j l ih =>
    refine Sure.bind (answer_log w _ run _) fun r e => Plays.map (Sure.mono (ih (n := n + 1) (cmd := cmd') ?_ fun _ => id)
      fun (_ : _ × Conf F) s => Shape.more s (by simp; omega) fun _ => id)
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    exacts [h.more (by omega) more, ⟨h.pub, Nat.succ_le_succ h.short, fun i => corrupt_add.trans (h.corrupt i),
      fun _ _ c s => (started_add s).elim (fun s => more _ (h.started _ _ _ s)) fun e => u _ c e.2⟩]
theorem requested_shape {pk : PK} {c : L.Place} {t : Task} {I : Finset Attempt} {msg : Bytes} {l : Finset Party} {w : Conf F}
    (h : Shape pub C n cmd w.log) :
    Plays g (requestedAt (F := F) pk c t I msg l.toList) w fun r => Shape pub C (n + 640)
      (fun c' => Plus cmd t c' ∨ c' = .sign (requestAt pk c t r.1.1.1 I msg)) r.2.log := by
  have len := length_seatsOf c t.signers
  have len' := length_seatsOf c l
  have prep : Plays g (prepareAt (F := F) c t) w fun r => Shape pub C (n + 512) (Plus cmd t) r.2.log := by
    unfold prepareAt
    refine (stepAt_shape (cmd' := Plus cmd t) _ h (fun _ => Or.inl) fun _ _ e => Or.inr (Sum.inl.inj e).symm).bind fun _ h => ?_
    refine (stepAt_shape (cmd' := Plus cmd t) _ h (fun _ => id) (by intro _ _ e; cases e)).bind fun _ h => ?_
    refine (stepAt_shape (cmd' := Plus cmd t) _ h (fun _ => id) (by intro _ _ e; cases e)).bind fun _ h => ?_
    exact (stepAt_shape (cmd' := Plus cmd t) _ h (fun _ => id) (by intro _ _ e; cases e)).bind fun _ h =>
      h.more (by omega) fun _ => id
  unfold requestedAt
  exact prep.bind fun b h => Plays.map (Sure.mono (stepAt_shape (cmd' := fun c' => Plus cmd t c' ∨
    c' = .sign (requestAt pk c t b.1.1 I msg)) _ h (fun _ => Or.inl) fun _ _ e => Or.inr (Sum.inl.inj e).symm)
    fun (_ : _ × Conf F) s => Shape.more s (by omega) fun _ => id)
end Graupel.Reshare.Control
