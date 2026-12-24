import Graupel.Witness.Resharing.Count
/-! # Graupel across resharing: a coordinator that runs the corrupt machines itself

The adversary is given the state of each corrupt machine. It runs their steps itself, by the honest code on their key
stores, and sends the honest machines what they would have sent. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β : Type} {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
attribute [local irreducible] rings Model.game

variable (C) in
/-- The state of machine s: the adversary's copy if s is corrupt, and the game's if it is honest. -/
def cur (w : Conf F) (loc : Seat L → (scheme F).State) (s : Seat L) : (scheme F).State := if s ∈ C then loc s else w.state s
theorem plays_oracles {w : Conf F} {p : Prog Oracles Oracles.Ans α} {P : α → Prop} (h : Sure g p P) :
    Plays g (p.via fun z => call (Move.oracle (S := scheme F) z)) w fun r => P r.1 ∧ r.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem plays_local {w : Conf F} {m : (scheme F).State} {x : Given' L kem} {Q} (h : Does g m x Q) :
    Plays g (localStep m x) w fun r => Q r.1 ∧ r.2 = w :=
  plays_oracles (sure_map.2 h)
theorem roundL_steps {q : Request L} (inj : Injective q.seat) {x : Number → Given' L kem} (l : List Number) (nd : l.Nodup)
    {w : Conf F} {loc : Seat L → (scheme F).State}
    (fresh : ∀ k ∈ l, (x k).isLeft → ∀ c, ¬ w.log.Started (q.seat k) 0 c) (no : ∀ k r, x k ≠ .inl (.sign r))
    (small : (taken w.log).length + l.length ≤ 2 ^ 30) (corrupt : ∀ s, w.log.Corrupt s ↔ s ∈ C)
    {Q : Number → _ → Prop} (h : ∀ k ∈ l, Does g (cur C w loc (q.seat k)) (x k) (Q k)) :
    Plays g (roundL F C q x loc l) w fun r =>
      (∀ k ∈ l, ∃ o, r.1.1 k = some o ∧ Q k (o, cur C r.2 r.1.2 (q.seat k)) ∧ (q.seat k ∉ C →
        .step (q.seat k) 0 (x k) o (notes (Core.table (w.state (q.seat k)).1).pk o) ∈ r.2.log.events)) ∧
      (∀ k ∉ l, r.1.1 k = none ∧ cur C r.2 r.1.2 (q.seat k) = cur C w loc (q.seat k)) ∧ w.log.events ⊆ r.2.log.events ∧
      (taken r.2.log).length ≤ (taken w.log).length + l.length ∧ (∀ s, r.2.log.Corrupt s ↔ s ∈ C) ∧
      (∀ i run c, r.2.log.Started i run c → w.log.Started i run c ∨ ∃ k ∈ l, i = q.seat k ∧ run = 0 ∧ x k = .inl c) ∧
      r.2.log.pub = w.log.pub := by
  induction l generalizing w loc with
  | nil => exact ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id, by simp, corrupt, fun _ _ _ s => .inl s, rfl⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : q.seat i ≠ q.seat j := fun e => out (inj e ▸ m)
    unfold roundL
    split_ifs with bad
    · have hj := h j (.head _)
      rw [cur, if_pos bad] at hj
      refine Plays.bind (plays_local hj) ?_
      rintro ⟨⟨o, m'⟩, w'⟩ ⟨v, hw⟩
      rw [show ((o, m'), w').2 = w from hw]
      have cur_up (k) (m : k ∈ l) : cur C w (update loc (q.seat j) m') (q.seat k) = cur C w loc (q.seat k) := by
        unfold cur; split_ifs; exacts [update_of_ne (other m) .., rfl]
      refine Plays.map (Sure.mono (ih (loc := update loc (q.seat j) m') nd (fun i m => fresh i (.tail _ m))
        (by simp at small; omega) corrupt fun i m => cur_up i m ▸ h i (.tail _ m)) ?_)
      rintro r ⟨a, b, c, d, e, f, pub⟩
      refine ⟨fun i m => ?_, fun i m => ?_, c, by simp at d ⊢; omega, e, fun i run c' s => (f i run c' s).imp_right
        fun ⟨k, m, u⟩ => ⟨k, .tail _ m, u⟩, pub⟩
      · rcases List.mem_cons.1 m with rfl | m
        · refine ⟨o, update_self .., ?_, fun z => (z bad).elim⟩
          have := (b i out).2
          simp only [cur, if_pos bad] at this ⊢
          rw [this, update_self]; exact v
        · obtain ⟨o, e, u, z⟩ := a i m
          exact ⟨o, (update_of_ne (show i ≠ j from fun e => out (e ▸ m)) ..).trans e, u, z⟩
      · have ne : i ≠ j := fun e => m (e ▸ .head _)
        have u := b i fun u => m (.tail _ u)
        refine ⟨(update_of_ne ne ..).trans u.1, u.2.trans ?_⟩
        unfold cur; split_ifs; exacts [update_of_ne (inj.ne ne) .., rfl]
    · have hj := h j (.head _)
      rw [cur, if_neg bad] at hj
      refine Sure.bind (answer_step ⟨(corrupt _).not.2 bad, allows_any (by simp at small; omega) _ _ _, fresh j (.head _)⟩ hj) ?_
      rintro ⟨y, w'⟩ ⟨o, v, said, log, same⟩
      dsimp only at v said log same
      have cur_same (k) (m : k ∈ l) : cur C w' loc (q.seat k) = cur C w loc (q.seat k) := by
        unfold cur; split_ifs; exacts [rfl, same _ (other m)]
      refine Plays.map (Sure.mono (ih (w := w') (loc := loc) nd
        (fun i m u c s => (started_add (log ▸ s)).elim (fresh i (.tail _ m) u c) fun e => other m e.1)
        (by have := (congrArg (taken · |>.length) log).trans (taken_add ..); simp at small; omega)
        (fun s => by rw [log]; exact corrupt_add.trans (corrupt s)) fun i m => cur_same i m ▸ h i (.tail _ m)) ?_)
      rintro r ⟨a, b, c, d, e, f, pub⟩
      have t1 : (taken w'.log).length = (taken w.log).length + 1 := (congrArg (taken · |>.length) log).trans (taken_add ..)
      rw [log] at c f pub
      refine ⟨fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m), by simp at d ⊢; omega, e,
        fun i run c' s => (f i run c' s).elim (fun s => (started_add' s).imp id fun u => ⟨j, .head _, u.1, u.2.1, u.2.2⟩)
          fun ⟨k, m, u⟩ => .inr ⟨k, .tail _ m, u⟩, pub⟩
      · rcases List.mem_cons.1 m with rfl | m
        · refine ⟨o, (update_self ..).trans said, ?_, fun _ => c (.head _)⟩
          have := (b i out).2
          simp only [cur, if_neg bad] at this ⊢
          rw [this]; exact v
        · obtain ⟨o, e, u, z⟩ := a i m
          exact ⟨o, (update_of_ne (show i ≠ j from fun e => out (e ▸ m)) ..).trans e, u, fun nb => by
            have := z nb; rwa [same _ (other m)] at this⟩
      · have ne : i ≠ j := fun e => m (e ▸ .head _)
        have u := b i fun u => m (.tail _ u)
        refine ⟨(update_of_ne ne ..).trans u.1, u.2.trans ?_⟩
        unfold cur; split_ifs; exacts [rfl, same _ (inj.ne ne)]

variable {q : Request L}
theorem roundL_all {cmd' : Command (types L kem.EK) → Prop} {x : Number → Given' L kem} {P : Number → Prop} {w : Conf F}
    {loc : Seat L → (scheme F).State} (inj : Injective q.seat) (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 20)
    (fresh : ∀ k, (x k).isLeft → ∀ c, ¬ cmd c) (more : ∀ c, cmd c → cmd' c) (u : ∀ k c, x k = .inl c → cmd' c)
    (no : ∀ k r, x k ≠ .inl (.sign r)) {Q : Number → _ → Prop} (spec : ∀ k, P k → Does g (cur C w loc (q.seat k)) (x k) (Q k)) :
    Plays g (roundL F C q x loc (univ.filter P).toList) w fun r => Shape pub C (n + 256) cmd' r.2.log ∧
      (∀ k, P k → ∃ o, r.1.1 k = some o ∧ Q k (o, cur C r.2 r.1.2 (q.seat k)) ∧ (q.seat k ∉ C →
        .step (q.seat k) 0 (x k) o (notes (Core.table (w.state (q.seat k)).1).pk o) ∈ r.2.log.events)) ∧
      (∀ k, ¬ P k → r.1.1 k = none ∧ cur C r.2 r.1.2 (q.seat k) = cur C w loc (q.seat k)) ∧ w.log.events ⊆ r.2.log.events := by
  have len : (univ.filter P).toList.length ≤ 256 := by simpa using card_le_univ (univ.filter P)
  have mem {k} : k ∈ (univ.filter P).toList ↔ P k := by simp
  refine Sure.mono (roundL_steps inj _ (nodup_toList _) (fun k _ l c s => fresh k l c (h.started _ _ _ s)) no
    (by have := h.short; omega) h.corrupt fun k m => spec k (mem.1 m)) ?_
  rintro r ⟨a, b, c, d, e, f, pub⟩
  have := h.short
  refine ⟨⟨pub.trans h.pub, by omega, e, fun i run c' s => (f i run c' s).elim (fun s => more _ (h.started _ _ _ s))
    fun ⟨k, _, _, _, z⟩ => u k c' z⟩, fun k m => a k (mem.2 m), fun k m => b k (mt mem.1 m), c⟩
theorem roundL_later {q : Request L} {x : Number → Given' L kem} (l : List Number) {w : Conf F} {loc : Seat L → (scheme F).State}
    (h : ∀ s n, Free w.log s (n + 1)) : Plays g (roundL F C q x loc l) w fun r => ∀ s n, Free r.2.log s (n + 1) := by
  induction l generalizing w loc with
  | nil => exact h
  | cons j l ih =>
    unfold roundL
    split_ifs
    · refine Plays.bind (plays_local (Q := fun _ => True) (sure_all _ fun _ => trivial)) ?_
      rintro ⟨y, w'⟩ ⟨-, hw⟩
      rw [show ((y, w').2 : Conf F) = w from hw]
      exact Plays.map (ih h)
    · refine Sure.bind (answer_log w _ 0 _) fun r e => Plays.map (ih ?_)
      rcases e with e | ⟨o, m, e⟩ <;> rw [e]
      · exact h
      · exact fun s n c st => (started_add' st).elim (h s n c) fun u => nomatch u.2.1
theorem movingL_later {k κ a S r change loc} : Plays g (movingL F C (Keys.table κ) S r change loc) (start F C k κ a) fun r =>
    ∀ s n, Free r.2.log s (n + 1) := by
  unfold movingL
  exact (roundL_later _ fun s _ c ⟨o, n, e⟩ => by simp [start] at e).bind fun _ h => (roundL_later _ h).bind fun _ h =>
    (roundL_later _ h).bind fun _ h => (roundL_later _ h).bind fun _ h => (roundL_later _ h).bind fun _ h =>
    (roundL_later _ h).bind fun _ h => Plays.map (roundL_later _ h)
end Graupel.Reshare.Control
