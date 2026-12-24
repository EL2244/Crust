import Graupel.Witness.Resharing.Run
/-! # Graupel across resharing: the claims on honest runs, on a changed list, and on the forger -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
  {g : (z : Oracles) → z.Ans} {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
  {w : Log (scheme F)}
attribute [local irreducible] rings Model.game

/-! ## Honest and corrupt parties -/
theorem honest_iff (h : Shape pub C n cmd w) (k c) : (model F).Honest w k c ↔ c ∉ C := by
  simp [Model.Honest, Log.Party, scheme, model, ← h.corrupt]
theorem few (h : Shape pub C n cmd w) (key) {p : L.Place} (fits : Tolerated C p) :
    #{c ∈ (committee (EK := kem.EK) p).parties | ¬ (model F).Honest w ⟨key, committee p⟩ c} < L.t p := by
  refine (card_le_card_of_injOn (t := {j ∈ bad C p | (j : Party).val < L.n p}) Prod.snd (fun c m => ?_) fun c m c' m' e => ?_).trans_lt fits
  · have u := mem_filter.1 (mem_coe.1 m)
    exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p, rfl, (mem_filter.1 u.1).2.1 ▸ not_not.1 ((honest_iff h ..).not.1 u.2)⟩,
      (mem_filter.1 u.1).2.2⟩)
  · exact Prod.ext ((mem_filter.1 (mem_filter.1 (mem_coe.1 m)).1).2.1.trans (mem_filter.1 (mem_filter.1 (mem_coe.1 m')).1).2.1.symm) e
/-- Corrupt parties alone do not reach the threshold. -/
theorem one_of (h : Shape pub C n cmd w) {key} {p : L.Place} (fits : Tolerated C p) {P}
    (e : (model F).Enough w ⟨key, committee p⟩ P) :
    ∃ c, P c := by_contra fun no => ((few h key fits).trans_le (le_trans e (card_le_card fun c m =>
  mem_filter.2 ((mem_filter.1 m).imp_right fun u => u.resolve_left fun v => no ⟨c, v⟩)))).false

/-! ## Honest runs -/
theorem ends : Ends := fun E L kem F C moment S r fits opened later many old new most => game_ge opened fun g k κ a y m short => by
  have h : Fair C S r := ⟨fits, later, many, old, new⟩
  refine Sure.mono (plays_moving h m 0) ?_
  rintro ⟨_, w⟩ ⟨sh, u, e⟩
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have done (i : Party) (v : i.val < L.n r) :
      w.log.Noted (r, i) 0 (.key κ.table.pk) ∧ share F w (r, i) = some (s.total (point i)).1 ∧ (Core.held (w.state (r, i)).1).map
        (·.secrets.handle) = some (s.name (marked (·.val < L.n r) fun j => s.list g (point j) + (0 : Party → Values) j)) := by
    refine (if_pos ⟨(marked_pos v).trans (congrArg some (add_zero _)), ((s.total_low h).lists (h.pos _) _ _).passes
      (fits.2 r).2.1 (fits.2 r).2.2 (fun j x => by rw [marked_pos x]; exact add_zero _) fun l => ?_⟩).mp (e.new i v)
    rw [s.total_zero h]
    exact list_small short (fun l j => by have := (g (.inr (s.rid, marked (·.val < L.n r) s.bytes)) l j).2
                                          simp only [Scene.weights, abs_le]; omega) most _ _
  have pk : w.log.pub.1.pk = κ.table.pk := congrArg (·.1.pk) sh.pub
  have zero : (0 : Party).val < L.n r := (h.pos r).trans_le (fits.2 r).2.1
  refine ⟨⟨_, fun i v => ⟨pk ▸ (done i v).1, (done i v).2.2⟩⟩, pk ▸ .next .first ⟨.inr (S, first F κ.table), ?_⟩
    (c' := (r, 0)) (mem_filter.2 ⟨mem_univ _, rfl, zero⟩) ⟨_, rfl, 0, _, seat_new (q := s.q) 0 ▸ e.started _ (.inr (new_iff.2 zero)),
      (done 0 zero).1⟩, fun P big inside => ?_⟩
  · refine many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j v => mem_coe.2 (mem_filter.2
      ⟨mem_filter.2 ⟨mem_univ _, rfl, (old j v).1⟩, .inl ⟨_, rfl, 0, ?_⟩⟩)) fun _ _ _ _ x => congrArg (·.2) x)
    exact seat_old (q := s.q) j ▸ e.started _ (.inl (old_iff.2 v))
  · refine (sum_congr rfl fun i v => congrArg (lagrange P i • Option.getD · 0) (done i (inside i v)).2.1).trans
      (Eq.trans ?_ (sum_congr rfl fun j _ => congrArg (lagrange S j • Option.getD · 0) (e.old j)).symm)
    exact (((s.total_low h).map (LinearMap.fst ZQ _ _)) P big 0).trans ((congrArg (·.1) (s.total_zero h)).trans (s.secret h).symm)
theorem refuses : Refuses := fun E L kem F C moment S r fits opened later many old new i v high inside ne =>
  chance_zero _ fun g => sure_game opened fun k κ a y m _ => by
    have h : Fair C S r := ⟨fits, later, many, old, new⟩
    refine Sure.mono (plays_moving h m _) ?_
    rintro ⟨_, w⟩ ⟨-, u, e⟩ ⟨j, held⟩
    let s : Scene F := ⟨k, κ, a, S, r, u⟩
    by_cases x : j.val < L.n r
    swap
    · rw [e.out j (not_lt.1 x)] at held; cases held
    rw [(if_neg fun ok => ne ?_).mp (e.new j x)] at held
    · cases held
    have := (ok.2.1 i inside).trans (((s.total_low h).lists (h.pos _) _ _).first (fits.2 r).2.1 (fits.2 r).2.2 (fun b y => by
      rw [marked_pos (y.trans_le (fits.2 r).2.1), Pi.single_eq_of_ne fun c : b = i => high.not_gt (c ▸ y)]; exact add_zero _) _)
    beta_reduce at this
    rw [marked_pos inside, Pi.single_eq_same] at this
    exact add_eq_left.1 this

/-! ## The forger -/
theorem sure_wins {w : Conf F} {S r msg} (h : Shape pub C n (· = order F pub.1 S r) w.log) (fits : Fits C)
    (new : ∀ i : Party, i.val < L.n r → (r, i) ∉ C) (opens : ∃ s, Opens pub.1.pk s) : Plays g (breaker F pub.1.pk msg) w fun y => Sure g (goal F moment y.1 y.2) id := by
  have listed {key k} (l : (model F).Reach w.log true ⟨key, committee 0⟩ k) :
      ∃ p : L.Place, k = ⟨key, committee p⟩ ∧ Tolerated C p := by
    induction l with
    | first => exact ⟨0, rfl, (card_filter_le ..).trans_lt fits.1⟩
    | next _ s ih =>
      obtain ⟨p, rfl, tol⟩ := ih
      obtain ⟨aux, s⟩ := s
      obtain ⟨c, i, -, run, s⟩ := one_of h tol s
      refine ⟨r, congrArg _ (Command.reshare.inj (h.started _ _ _ s)).2.1, (card_eq_zero.2 (filter_eq_empty_iff.2 ?_)).trans_lt
        (fits.2 r).1⟩
      intro j m lt
      obtain ⟨p, e, c⟩ := (mem_filter.1 m).2
      exact new j lt (Fin.ext e ▸ c)
  have reach {key k} (l : (model F).Line w.log true ⟨key, committee 0⟩ k) : (model F).Reach w.log true ⟨key, committee 0⟩ k := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  have unsigned (y key) {p : L.Place} (tol : Tolerated C p) :
      ¬ (model F).Trivial w.log (w.log.Released y) true ⟨key, committee p⟩ msg 4 :=
    fun ⟨_, _, enough, _⟩ => let ⟨_, _, _, _, s, _⟩ := one_of h tol enough; nomatch h.started _ _ _ s
  have unfinished (y key) {p : L.Place} (tol : Tolerated C p) :
      ¬ (model F).Trivial w.log (Finished w.log y) true ⟨key, committee p⟩ msg 4 :=
    fun ⟨_, _, enough, _⟩ => let ⟨_, _, _, _, _, s, _⟩ := one_of h tol enough; nomatch h.started _ _ _ s
  have valid : Sure g ((model F).valid w.log 4 ⟨⟨pub.1.pk, committee 0⟩, msg,
      (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩) id := by
    have := forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl z)) (msg := msg) opens
    refine ⟨this, .inl (h.pub ▸ rfl), fun k l => ?_⟩
    obtain ⟨p, rfl, tol⟩ := listed l
    exact few h _ tol
  show Sure g (goal F moment ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) pub.1.pk msg).sig⟩ w) id
  cases moment
  · exact valid.bind fun _ v => ⟨v, fun y k l => let ⟨_, e, tol⟩ := listed (reach l); e ▸ unsigned y _ tol⟩
  · exact valid.bind fun _ v => ⟨v, fun y k l => let ⟨_, e, tol⟩ := listed (reach l); e ▸ unfinished y _ tol⟩
theorem won : Won := fun E L kem F C moment S r fits opened later many old new msg =>
  ⟨chance_one _ fun _ => sure_game opened fun k κ a _ _ opens =>
    sure_wins (S := S) (r := r) ((shape_start k κ a).more le_rfl nofun) fits new opens,
  chance_one _ fun _ => sure_game opened fun k κ a _ m opens =>
    (plays_moving ⟨fits, later, many, old, new⟩ m 0).bind fun _ u => sure_wins u.1 fits new opens⟩
theorem met : Met := by
  let L : Line := ⟨1, fun r => if r = 0 then 2 else 3, fun r => if r = 0 then 3 else 5⟩
  refine ⟨L, ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩, {(0, 2)}, {0, 1}, 1, singleton_nonempty _,
    ⟨(card_le_one.2 fun a ha b hb => ?_).trans_lt (by decide), fun r => ?_⟩, fun _ _ _ => rfl, by decide, by decide, by decide,
    fun i _ m => absurd (Prod.mk.inj (mem_singleton.1 m)).1 (by decide), by decide⟩
  · obtain ⟨_, -, u⟩ := (mem_filter.1 ha).2; obtain ⟨_, -, v⟩ := (mem_filter.1 hb).2
    exact (congrArg (·.2) (mem_singleton.1 u)).trans (congrArg (·.2) (mem_singleton.1 v)).symm
  · simp only [L]; split_ifs <;> omega
end Graupel.Reshare.Control
