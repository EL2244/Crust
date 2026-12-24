import Graupel.Witness.Resharing.Claims
import Graupel.Witness.Resharing.Count
/-! # Graupel across resharing: the rule on released messages decides in both directions -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
  {g : (z : Oracles) → z.Ans} {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
attribute [local irreducible] rings Model.game

/-! ## The events of a round -/
theorem stepAt_events {run : ℕ} {x : Seat L → Given' L kem} (l : List (Seat L)) {w : Conf F} :
    Plays g (stepAt (F := F) run x l) w fun r => ∀ e ∈ r.2.log.events, e ∈ w.log.events ∨
      ∃ s ∈ l, ∃ o m, e = .step s run (x s) o m := by
  induction l generalizing w with
  | nil => exact fun e m => .inl m
  | cons j l ih =>
    refine Sure.bind (answer_log w _ run _) fun r e => Plays.map (Sure.mono ih fun y u ev m => ?_)
    rcases u ev m with u | ⟨s, ms, o, n, rfl⟩
    · rcases e with e | ⟨o, n, e⟩ <;> rw [e] at u
      · exact .inl u
      · rcases List.mem_cons.1 u with rfl | u
        exacts [.inr ⟨j, .head _, o, n, rfl⟩, .inl u]
    · exact .inr ⟨s, .tail _ ms, o, n, rfl⟩
/-- The events of a batch: B1 commands and inputs, in run 1. -/
theorem prepare_events {c : L.Place} {t : Task} {w : Conf F} : Plays g (prepareAt (F := F) c t) w fun r => ∀ e ∈ r.2.log.events,
    e ∈ w.log.events ∨ ∃ s o m x, e = .step s 1 x o m ∧ ∀ c', x ≠ .inl (.sign c') := by
  unfold prepareAt
  refine (stepAt_events _).bind fun r h₁ => (stepAt_events _).bind fun r' h₂ => (stepAt_events _).bind fun r'' h₃ =>
    (stepAt_events _).bind fun r''' h₄ => fun e m => ?_
  rcases h₄ e m with m | ⟨s, -, o, n, rfl⟩
  swap; · exact .inr ⟨s, o, n, _, rfl, nofun⟩
  rcases h₃ e m with m | ⟨s, -, o, n, rfl⟩
  swap; · exact .inr ⟨s, o, n, _, rfl, nofun⟩
  rcases h₂ e m with m | ⟨s, -, o, n, rfl⟩
  swap; · exact .inr ⟨s, o, n, _, rfl, nofun⟩
  rcases h₁ e m with m | ⟨s, -, o, n, rfl⟩
  exacts [.inl m, .inr ⟨s, o, n, _, rfl, nofun⟩]

/-! ## The forger against requests to sign -/
/-- With no move, the forger wins for sure unless every honest signer of some request on its message released. -/
theorem sure_wins_signed {w : Conf F} {msg} (h : Shape pub C n cmd w.log) (fits : Fits C)
    (no : ∀ c', cmd c' → ∀ k new aux, c' ≠ .reshare k new aux) (opens : ∃ s, Opens pub.1.pk s)
    (left : ∀ i run (r : Common.Threshold.Request (types L kem.EK)), w.log.Started i run (.sign r) → r.msg = msg →
      ∃ c ∈ r.signers, c ∉ C ∧ ∀ y, ¬ w.log.Released y c r) :
    Plays g (breaker F pub.1.pk msg) w fun y => Sure g (goal F moment y.1 y.2) id := by
  have listed {key k} (l : (model F).Reach w.log true ⟨key, committee 0⟩ k) : k = ⟨key, committee 0⟩ := by
    induction l with
    | first => rfl
    | next _ s ih =>
      obtain ⟨aux, s⟩ := s
      subst ih
      obtain ⟨c, i, -, run, s⟩ := one_of h ((card_filter_le ..).trans_lt fits.1) s
      exact (no _ (h.started _ _ _ s) _ _ _ rfl).elim
  have reach {key k} (l : (model F).Line w.log true ⟨key, committee 0⟩ k) : (model F).Reach w.log true ⟨key, committee 0⟩ k := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  have tol : Tolerated C (0 : L.Place) := (card_filter_le ..).trans_lt fits.1
  have unsigned (y key) : ¬ (model F).Trivial w.log (w.log.Released y) true ⟨key, committee 0⟩ msg 4 := by
    rintro ⟨r, ⟨-, e⟩, enough, all, -⟩
    obtain ⟨c, i, -, run, s, -⟩ := one_of h tol enough
    obtain ⟨c', m, bad, no'⟩ := left _ _ _ s e
    exact no' y (all c' m ((honest_iff h ..).2 bad))
  have unfinished (y key) : ¬ (model F).Trivial w.log (Finished w.log y) true ⟨key, committee 0⟩ msg 4 := by
    rintro ⟨r, ⟨-, e⟩, enough, all, -⟩
    obtain ⟨c, -, run, x, x', s, -⟩ := one_of h tol enough
    obtain ⟨c', m, bad, no'⟩ := left _ _ _ s e
    obtain ⟨-, run', x, x', s', noted, -⟩ := all c' m ((honest_iff h ..).2 bad)
    exact no' y.1 ⟨c', rfl, run', s', noted⟩
  have valid : Sure g ((model F).valid w.log 4 ⟨⟨pub.1.pk, committee 0⟩, msg,
      (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩) id := by
    have := forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl z)) (msg := msg) opens
    refine ⟨this, .inl (h.pub ▸ rfl), fun k l => ?_⟩
    rw [listed l]
    exact few h _ tol
  show Sure g (goal F moment ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩ w) id
  cases moment
  · exact valid.bind fun _ v => ⟨v, fun y k l => by rw [listed (reach l)]; exact unsigned y _⟩
  · exact valid.bind fun _ v => ⟨v, fun y k l => by rw [listed (reach l)]; exact unfinished y _⟩

/-- The forger's message does not count if a request on it was released by enough honest signers of committee 0. -/
theorem sure_excused {w : Conf F} {msg} (triv : ∃ y, (model F).Trivial w.log (w.log.Released y) true ⟨pub.1.pk, committee 0⟩ msg 4)
 :
    Plays g (breaker F pub.1.pk msg) w fun y => Sure g (goal F .opened y.1 y.2) Not := by
  show Sure g (goal F .opened ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩ w) Not
  refine sure_bind.2 (sure_all _ fun v => sure_pure.2 fun ⟨_, u⟩ => ?_)
  obtain ⟨y, t⟩ := triv
  exact u y _ .first t

/-! ## Counts at the dealer's committee -/
theorem requested_events {pk : PK} {c : L.Place} {t : Task} {I : Finset Attempt} {msg : Bytes} {l : List Party} {w : Conf F} :
    Plays g (requestedAt (F := F) pk c t I msg l) w fun r => ∀ e ∈ r.2.log.events, e ∈ w.log.events ∨
      (∃ s o m x, e = .step s 1 x o m ∧ ∀ c', x ≠ .inl (.sign c')) ∨
      ∃ s ∈ seatsOf c l, ∃ o m, e = .step s 2 (.inl (.sign (requestAt pk c t r.1.1.1 I msg))) o m := by
  unfold requestedAt
  refine prepare_events.bind fun r h₁ => Plays.map (Sure.mono (stepAt_events _) fun r' h₂ e m => ?_)
  rcases h₂ e m with m | ⟨s, ms, o, n, rfl⟩
  · rcases h₁ e m with u | u
    exacts [.inl u, .inr (.inl u)]
  · exact .inr (.inr ⟨s, ms, o, n, rfl⟩)
variable (F C) in
/-- The dealer's share of party j, as a state of signing. -/
def dealtSecrets (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) (j : Party) : Secrets :=
  ⟨j, L.t 0, L.n 0, κ.table, F.hash (.inl (.sharing κ.table.toPublished (L.t 0) (L.n 0))), shares κ a j, 0⟩
theorem fresh_start (k : Rings L kem) (κ : Keys) (a) {t : Task} (pos : 0 < L.t 0) (many : L.t 0 ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < L.n 0 ∧ (0, j) ∉ C) :
    Fresh (C := C) (start F C k κ a) 0 t (dealtSecrets F κ a) (F.hash (.inl (.sharing κ.table.toPublished (L.t 0) (L.n 0))))
      κ.table := by
  refine ⟨fun j _ => rfl, fun j m => ⟨rfl, many, fun i n => (good i n).1⟩, fun _ _ => rfl, fun _ _ => rfl, fun j m => (good j m).2,
    fun j _ => ⟨fun c ⟨o, n, e⟩ => ?_, fun c ⟨o, n, e⟩ => ?_⟩, card_pos.1 (pos.trans_le many), fun _ _ => rfl, fun _ _ => rfl⟩ <;>
  · simp only [start, List.mem_map] at e
    obtain ⟨_, -, e⟩ := e
    cases e

theorem countsAt : CountsAt := fun E L kem F C t I msg fits opened many good any has passes => by
  have pos := (fits.2 0).1
  have start_none {k κ a} {e : Event (scheme F)} (m : e ∈ (start F C k κ a).log.events) (i run x o n)
      (h : e = .step i run x o n) : False := by
    simp only [start, List.mem_map] at m
    obtain ⟨_, -, rfl⟩ := m
    cases h
  refine ⟨chance_zero _ fun g => sure_game opened fun k κ a y _ opens => ?_, fun j m => chance_one _ fun g =>
    sure_game opened fun k κ a y _ opens => ?_⟩
  · have fr := fresh_start (F := F) (C := C) k κ a pos many good
    refine Plays.bind (Sure.and (plays_requestedAt fr (shape_start k κ a) (by norm_num) (fun _ => passes ..) any has
      (Subset.refl _)) requested_events) ?_
    rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨⟨-, -, view, h⟩, ev⟩
    dsimp only at h ev ⊢
    refine sure_excused (pub := (κ.table, k.1)) ⟨view, requestAt κ.table.pk 0 t rid I msg, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · refine many.trans (card_le_card_of_injOn (fun j => ((0 : L.Place), j)) (fun j m => mem_coe.2 (mem_filter.2
        ⟨mem_filter.2 ⟨mem_univ _, rfl, (good j (mem_coe.1 m)).1⟩, .inl ?_⟩)) fun _ _ _ _ e => congrArg Prod.snd e)
      obtain ⟨_, _, -, o⟩ := h j (mem_coe.1 m)
      exact o.released
    · intro c' m' _
      obtain ⟨j, m, rfl⟩ := mem_image.1 m'
      obtain ⟨_, _, -, o⟩ := h j m
      exact o.released
    · rintro - c' - ⟨y', i, rfl, run, ⟨o, n, s⟩, -⟩
      refine ⟨?_, nofun⟩
      rcases ev _ s with s | ⟨_, _, _, _, e, no⟩ | ⟨s', ms, _, _, e⟩
      · exact (start_none s _ _ _ _ _ rfl).elim
      · cases e; exact (no _ rfl).elim
      · obtain ⟨e1, mj⟩ := mem_seatsOf.1 ms
        cases e
        exact mem_image.2 ⟨_, mem_toList.1 mj, Prod.ext e1.symm rfl⟩
  · have fr := fresh_start (F := F) (C := C) k κ a pos many good
    refine Plays.bind (Sure.and (plays_requestedAt fr (shape_start k κ a) (by norm_num) (fun _ => passes ..) any has
      (erase_subset j _)) requested_events) ?_
    rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨⟨sh, -, -⟩, ev⟩
    dsimp only at sh ev ⊢
    have only {i run} {r' : Common.Threshold.Request (types L kem.EK)} (s : w.log.Started i run (.sign r')) :
        r' = requestAt κ.table.pk 0 t rid I msg ∧ i.1 = 0 ∧ i.2 ∈ t.signers.erase j := by
      obtain ⟨o, n, s⟩ := s
      rcases ev _ s with s | ⟨_, _, _, _, e, no⟩ | ⟨s', ms, _, _, e⟩
      · exact (start_none s _ _ _ _ _ rfl).elim
      · cases e; exact (no _ rfl).elim
      · obtain ⟨e1, mj⟩ := mem_seatsOf.1 ms
        cases e
        exact ⟨rfl, e1, mem_toList.1 mj⟩
    refine sure_wins_signed (pub := (κ.table, k.1)) sh fits (fun c' u _ _ _ e => ?_) opens fun i run r' s _ => ?_
    · rcases u with (u | u) | u <;> cases e <;> cases u
    · obtain ⟨rfl, -, -⟩ := only s
      refine ⟨(0, j), mem_image.2 ⟨j, m, rfl⟩, (good j m).2, fun y ⟨i', e, run', s', _⟩ => ?_⟩
      obtain ⟨-, -, n⟩ := only s'
      rw [show i' = (0, j) from e] at n
      exact notMem_erase j _ n
end Graupel.Reshare.Control
