import Graupel.Keygen.Links.Proof.Sim.Change
/-! # A message of a party keeps the relation -/
noncomputable section
namespace Graupel.Keygen.Links.World
open Classical Finset Function Common Whole
open Whole.Order (update_twice)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early} {W : World Λ} {i : Party} {κ : ℕ} {a a' : Seat Λ} {w : View} {m : Mid Λ}
  {u : Padded}

theorem Ready.fresh (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) {ι : ℕ} (l : κ ≤ ι) : W.log i ι = none :=
  c.unlogged (by have := r.round; omega) (by have := r.round; omega)
theorem Ready.older (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) {j ι} (e : (W.log j ι).isSome) : j ≠ i ∨ ι < κ := by
  by_contra n; push Not at n
  rw [n.1, r.fresh c n.2] at e; cases e
theorem noted_eq (h : κ ≠ 24) (h' : κ ≠ 25) : W.noted T N C i κ a = W.s := by rw [noted, if_neg h, if_neg h']
theorem noted_share : (W.noted T N C i κ a).share T = W.s.share T := rfl
theorem sends_later (c : W.Core T N C v) (r : W.Ready T N C v i κ a w)
    (s : W.Spoke T N C v i κ a w (Order.padded T N C (W.noted T N C i κ a) i κ w u) a' m) : Later W (W.sends T N C i κ a w a' m u) := by
  have rr := r.round
  have seat : ∀ {β : Type} (f : Seat Λ → β) j ι, (W.log j ι).isSome → (ι < κ → f a' = f (W.a i)) →
      f (update W.a i a' j) = f (W.a j) := fun f j ι e h => by
    by_cases x : j = i
    · subst x; rw [update_self]; exact h ((r.older c e).resolve_left (by simp))
    · rw [update_of_ne x]
  have two : ∀ {β : Type} (f : Party → ℕ → β) j ι y, (W.log j ι).isSome → update f i (update (f i) κ y) j ι = f j ι :=
    fun f j ι y e => by rw [update_twice, if_neg]; rintro ⟨rfl, rfl⟩; simpa using r.older c e
  refine ⟨.refl _, fun j ι h e => (two W.log j ι _ (by simp [e])).trans e, fun j => ?_, fun j e => update_of_ne ?_ _ _,
    ⟨rfl, rfl, rfl, congrArg (·.sealed) s.tables.1⟩, fun j e => ⟨congrArg (·.names j) s.tables.1, congrArg (·.keys j) s.tables.1,
      seat (·.hist.1) j 23 e fun l => by rw [← r.hist.1 l]; exact congrArg (·.hist.1) s.seat, rfl⟩,
    fun j ι e => ⟨two W.s.sent j ι _ e, two W.s.pads j ι _ e, s.shown ι j ((r.older c e).imp id ne_of_lt)⟩,
    fun j ι e => s.fixed ι j ((r.older c e).imp id ne_of_lt), fun j e => ⟨?_, seat (·.dealt) j 24 e fun l => ?_⟩,
    fun j e => ⟨?_, seat (·.sealed) j 25 e fun l => ?_⟩, fun j e => seat (·.vow) j 30 e fun l => ?_,
    fun j e => ⟨seat (·.vows) j 31 e (by omega), seat (·.opening) j 31 e (by omega), fun x z y => s.com x j z y ?_⟩, s.read,
    fun x y e => (congrArg (·.pads x) s.tables.1).trans e, fun x y e => (congrArg (·.prints x) s.tables.1).trans e⟩
  · by_cases x : j = i
    · subst x; right; rw [sends]; dsimp only; rw [update_self, s.seat]; dsimp only; omega
    · rw [sends]; dsimp only; rw [update_of_ne x]; omega
  · rintro rfl; omega
  · show (if _ then _ else _ : Party → Party → Point) j = _
    split_ifs
    · exact update_of_ne ((r.older c e).resolve_right (by omega)) _ _
    · rfl
  · rw [s.seat]; exact r.kept.2.1.trans (if_neg (by omega))
  · show (if _ then _ else _ : Party → Point) j = _
    split_ifs
    · exact update_of_ne ((r.older c e).resolve_right (by omega)) _ _
    · rfl
  · rw [s.seat]; exact r.kept.2.2 (by omega)
  · exact (s.kept.2 (by omega)).trans r.kept.1
  · exact (r.older c e).resolve_right (by omega)
/-- **A message keeps the relation.** -/
theorem Core.send (c : W.Core T N C v) (r : W.Ready T N C v i κ a w)
    (s : W.Spoke T N C v i κ a w (Order.padded T N C (W.noted T N C i κ a) i κ w u) a' m) : (W.sends T N C i κ a w a' m u).Core T N C v := by
  have l := sends_later c r s
  have rr := r.round
  have n := c.now i
  set W' := W.sends T N C i κ a w a' m u with hW
  have ea : W'.a i = a' := update_self ..
  have em : W'.m = m := rfl
  have log : ∀ j ι, W'.log j ι = if j = i ∧ ι = κ then some a.hist else W.log j ι := fun j ι => update_twice ..
  have sent : ∀ j ι, W'.s.sent j ι = if j = i ∧ ι = κ then some w else W.s.sent j ι := fun j ι => update_twice ..
  have pads : W'.s.pads i κ = Order.padded T N C (W.noted T N C i κ a) i κ w u := (update_twice ..).trans (if_pos ⟨rfl, rfl⟩)
  have mine : (W'.log i κ).isSome := by simp [log]
  have round : a'.round = κ := by rw [s.seat]
  have hist : a'.hist = a.hist := by rw [s.seat]
  have view : a'.view = a.view := by rw [s.seat]
  have names : m.t.names = W.m.t.names := by rw [s.tables.1]
  have keys : m.t.keys = W.m.t.keys := by rw [s.tables.1]
  obtain ⟨k₁, -, k₃⟩ := known_congr (N := N) (C := C) (congrFun keys i)
  have at' : m.t.at = W.m.t.at := by funext j k x; rw [Tables.at, names]; rfl
  have ended : ∀ j, (W'.a j).round = 32 → (W.a j).round = 32 := fun j e => by
    by_cases x : j = i
    · rw [x, ea] at e; omega
    · rwa [show W'.a j = W.a j from update_of_ne x ..] at e
  have dealing : W'.s.dealing T N C i = (W.noted T N C i κ a).dealing T N C i := rfl
  refine c.step l (fun j => ?_) (fun j ι h e => ?_) (fun j e => .inl (ended j e)) (fun x e => .inl (by rwa [em, s.tables.1] at e))
    (by rw [em, s.tables.1]; exact c.prints) (fun x e => (s.due x e).imp id fun d => due_of x d (fun _ => mine) (by omega))
    (fun x e => (s.spent x e).imp id fun d => spent_of x d (fun _ => mine) (by omega)) (.inl ⟨rfl, ended⟩) s.tables.2
  · by_cases x : j = i
    swap
    · exact .inl ⟨update_of_ne x .., update_of_ne x .., ⟨update_of_ne x .., rfl, update_of_ne x ..⟩,
        fun ι => ⟨s.shown ι j (.inl x), (s.fixed ι j (.inl x)).1, (s.fixed ι j (.inl x)).2.1⟩, s.vowed.1 j (.inl x)⟩
    subst x
    refine .inr ⟨by rw [ea, s.seat]; exact r.me, by rw [ea]; omega, ?_, fun _ => r.mem, by rw [ea, s.seat]; exact r.held,
      by rw [ea]; omega, fun _ _ => ?_, fun p _ => ?_, fun _ _ => ?_, fun _ => ?_, fun ι e => ?_, fun ι e => ?_,
      fun p => absurd p (by rw [ea]; omega)⟩
    · rw [ea, round, if_neg (by omega)]; exact update_self ..
    · rw [ea, round, hist, view, log, if_pos ⟨rfl, rfl⟩]; exact ⟨rfl, r.hist.2⟩
    · rw [ea, round]
      by_cases k : κ = 24
      · rw [if_neg (by omega)]; exact (s.dealer k).1 p
      · rw [(s.kept.1 k).1, r.draw p]; split_ifs <;> first | rfl | omega
    · rw [ea, round]
      by_cases k : κ = 24
      · rw [if_neg (by omega), if_pos (by omega)]; exact (s.dealer k).2
      · rw [(s.kept.1 k).2, r.points]
        by_cases k₁ : κ < 24
        · rw [if_pos k₁, if_pos k₁.le]
        rw [if_neg k₁, if_neg (by omega)]
        split_ifs
        · rw [l.dealing (c.logged (by omega) (by omega) (by omega))]
        · rfl
        · by_cases k₂ : κ = 29
          · rw [Run.points, Run.points, (l.extra j (c.logged (by omega) (by omega) (by omega))).1]
            exact congrArg (· + _) (sum_congr rfl fun k hk => by
              rw [l.dealing (c.down (ι := 28) (by simp [(r.weights k₂ k (mem_filter.1 hk).1).1]) (by omega) (by omega))])
          · rw [l.points c (c.logged (by omega) (by omega) (by omega))]
    · rw [ea, round, em, k₃, hist]
      exact ⟨fun p => (s.vowed.1 j (.inr p)).trans ((n.vowed (by omega)).1 (by omega)), s.vowed.2⟩
    · rw [log] at e; rw [sent]
      split_ifs at e ⊢ with p
      exact ⟨(n.unsent ι e).1, (s.shown ι j (.inr fun q => p ⟨rfl, q⟩)).trans (n.unsent ι e).2⟩
    · rw [log] at e
      split_ifs at e with p
      have := s.fixed ι j (.inr fun q => p ⟨rfl, q⟩)
      exact ⟨this.1.trans (n.unfixed ι e).1, this.2.1.trans (n.unfixed ι e).2⟩
  rw [log] at e
  split_ifs at e with p
  swap
  · exact .inl e
  obtain ⟨rfl, rfl⟩ := p
  cases e
  have se : W'.s.sent j ι = some w := by simp [sent]
  have vows : a'.vows = a.vows := by rw [s.seat]
  have dealt : a'.dealt = a.dealt := by rw [s.seat]
  refine .inr ⟨r.mem, rr.2, by rw [ea]; omega, by rw [ea, hist], fun p => ?_, ⟨a.view, r.hist.2, fun p => by rw [se, r.view.1 p], fun p => ?_⟩,
    fun p => ?_, fun p => ?_, fun p => ?_, fun p k hk => ?_, fun p => ?_, fun p => ?_⟩
  · have := (n.now (by omega) (by omega)).1
    rw [r.hist.1 p, show ι - 1 = (W.a j).round by omega]; exact l.log _ _ _ this
  · obtain ⟨y, q, z⟩ := r.view.2 p
    exact ⟨y, by rw [ea, vows]; exact l.commits (fun k hk => c.begun ((r.vows p).2 k hk).1) q, by rw [← p, se, z]⟩
  · obtain ⟨x, y, z, q, q'⟩ := s.pad p
    rw [se, em, names, pads]
    refine ⟨x, y, z, q, q'.imp id fun q' k hk => ?_⟩
    by_cases e : k = j
    · exact e ▸ mine
    · exact l.logged (q' k (mem_erase.2 ⟨e, hk⟩))
  · rw [ea, dealt, em, k₁, at', dealing]
    refine ⟨r.kept.2.1.trans (if_pos p), fun x _ => ?_, s.deal p⟩
    show (if _ then _ else _ : Party → Party → Point) j x = _
    rw [if_pos p, update_self]
  · show (if _ then _ else _ : Party → Point) j = _
    rw [if_pos p, update_self, ea, dealt, show a'.sealed = a.sealed by rw [s.seat], em, Tables.added, Tables.added, k₁, s.tables.1]
  · rw [em, names, r.hist.1 (by omega)]
    exact ⟨l.log _ _ _ (r.weights p k hk).1, (r.weights p k hk).2⟩
  · subst p
    obtain ⟨x, y, z⟩ := s.vow rfl
    rw [se, em, names]
    exact ⟨x, y, z.imp id fun ⟨k, hk, g, e, e'⟩ => ⟨k, hk, g, l.log _ _ _ e, e'⟩⟩
  · subst p
    obtain ⟨x, y⟩ := s.opening rfl
    rw [ea, vows, em, k₃, pads, s.kept.2 (by omega), r.hist.1 (by omega)]
    refine ⟨(r.vows rfl).1, fun k hk => ?_, x, by rw [← r.hist.1 (by omega)]; exact y⟩
    obtain ⟨e, e'⟩ := (r.vows rfl).2 k hk
    exact ⟨l.log _ _ _ e, e'.trans (l.vow k (by simp [e])).symm⟩
end Graupel.Keygen.Links.World
