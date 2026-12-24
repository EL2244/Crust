import Seed.Proof.EpochLateRealNear
/-! # The start of the phase and the name of the view, in both games -/
noncomputable section
namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Session Seed.Session.Real
open Session.Frame (Safe Off Near Acts)
variable {w : World} {leaf : w.Root → w.R → Option Timelock.Ek} {y : w.Seeds × w.KeysDraws} {g : w.R}
  {T₀ T₁ : Finset (w.Run × w.V)} {e l e' l' : w.State} {β : Type}

theorem exec_gather {Q St : Type} {A : Q → Type} {h : (x : Q) → St → A x × St} {J : St → Prop} {k : Zp → Prog Q A β}
    {v : Zp → β} (hk : ∀ j s, J s → (exec h (k j) s).1 = v j ∧ J (exec h (k j) s).2) (T : Finset Zp) (d : β) {s}
    (hs : J s) : (exec h (gather T d k) s).1 = (fun j => if j ∈ T then v j else d) ∧ J (exec h (gather T d k) s).2 := by
  have : ∀ (L : List Zp) s, J s → (exec h (L.mapM fun j => (j, ·) <$> k j) s).1 = L.map (fun j => (j, v j)) ∧
      J (exec h (L.mapM fun j => (j, ·) <$> k j) s).2 := fun L => by
    induction L with
    | nil => exact fun s hs => ⟨rfl, hs⟩
    | cons i L ih =>
      intro s hs
      simp only [List.mapM_cons, exec_bind, exec_map, exec_pure, List.map_cons, (hk i s hs).1]
      exact ⟨congrArg _ (ih _ (hk i s hs).2).1, (ih _ (hk i s hs).2).2⟩
  rw [World.gather, exec_map]
  refine ⟨funext fun j => ?_, (this _ s hs).2⟩
  simp only [(this _ s hs).1, List.find?_map, Option.map_map]
  split_ifs with c
  · rcases f : T.toList.find? _ with _ | i
    · exact absurd (List.find?_eq_none.1 f j (mem_toList.2 c)) (by simp)
    · have := List.find?_some f
      simp only [Function.comp, decide_eq_true_eq] at this
      simp [this]
  · rw [List.find?_eq_none.2 fun i hi => by simpa using fun d : i = j => c (d ▸ mem_toList.1 hi)]
    rfl
variable (y) in
def Idle (e e' : w.State) : Prop := st y e'.1 = st y e.1 ∧ told e'.1 = told e.1 ∧ e'.2 = e.2
theorem IR.idle (h : IR y g T₀ T₁ e l) (h1 : Idle y e e') (h2 : Idle y l l') : IR y g T₀ T₁ e' l' := by
  obtain ⟨a, h⟩ := h
  exact ⟨a, by rwa [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]⟩
variable (y) in
def stand (e : w.State) (r : w.Run) (j : Zp) : Option (Bool × Bool × Bool × Bool) :=
  ans y (st y e.1) (told e.1) (onGame (.standing r j))
theorem idle_stand (h : Idle y e e') (r j) : stand y e' r j = stand y e r j ∧
    Idle y e (onGame (.standing r j) :: e'.1, e'.2) :=
  ⟨by rw [stand, h.1, h.2.1, stand], by rw [Idle, st_cons, nxt_game (by exact id)]; exact h⟩
theorem IR.stand (h : IR y g T₀ T₁ e l) (r j) : stand y e r j = stand y l r j := by
  obtain ⟨a, h1, h2, -⟩ := h
  rw [Naming.stand, h1, h2, ans_retail (by exact id), Naming.stand]
variable (y) in
def holders (e : w.State) (r : w.Run) : Finset Zp := {j ∈ parties r | ((stand y e r j).getD default).2.2.2}
theorem run_standing {h : (x : w.Inner) → w.State → x.Reply × w.State}
    (hh : ∀ x σ, h (.seed x) σ = (ans y (st y σ.1) (told σ.1) x, x :: σ.1, σ.2)) (r : w.Run) (e : w.State) :
    {j ∈ parties r | ((exec h (standing r) e).1 j).2.2.2} = holders y e r ∧ Idle y e (exec h (standing r) e).2 := by
  have := exec_gather (h := h) (J := Idle y e) (v := fun j => (stand y e r j).getD default) (k := fun j =>
    (fun a : Option _ => a.getD default) <$> ask (.seed (onGame (.standing r j)))) (fun j s hs => by
      rw [exec_map, ask, exec_call, hh]
      exact ⟨congrArg (·.getD default) (idle_stand hs r j).1, (idle_stand hs r j).2⟩) (parties r) default
    (s := e) ⟨rfl, rfl, rfl⟩
  refine ⟨filter_congr fun j hj => ?_, this.2⟩
  rw [standing, this.1]
  simp only [hj, if_true]
theorem holder_record (h : Recorded (st y l.1)) {r} (c : ¬ #(holders y l r) ≤ w.f) : (st y l.1).record r ≠ none := by
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (not_le.1 c))
  refine kept_record (z := (expand y.1.2).1.2.to (fr y)) (j := j) h ?_
  have := (mem_filter.1 hj).2
  simp only [stand, ans, sReply] at this
  rwa [if_neg (by exact id)] at this
theorem test_reply (σ : Seen y) (u) (q : w.Run × w.V) :
    (ans y σ u (onGame (.testTail q.1 q.2)) : Option (Option _)).join = none ↔
      σ.record q.1 = none ∨ q ∉ (σ.book.step Safe (.testTail q.1 q.2)).tailTests := by
  simp only [ans, sReply]
  rw [if_neg (by exact id)]
  simp only [answerAt, Call.back, Call.to, reply, step, Option.join_some]
  cases σ.record q.1 <;> simp
theorem test_next (σ : Seen y) (q : w.Run × w.V) :
    nxt y σ (onGame (.testTail q.1 q.2)) = { σ with book := σ.book.step Safe (.testTail q.1 q.2) } := nxt_game id
theorem left_eq {a} (h : st y e.1 = retail (st y l.1) a T₁) (r : w.Run) :
    left r (phaseKeys y.1.1) y.1.2 e.1 = left r (phaseKeys y.1.1) y.1.2 l.1 := by
  unfold st at h
  simp only [left, h]
  rfl

/-- The early start on a row that is closed. -/
theorem start_live (hr : w.row.Injective) {r n u} (h : IR y g ∅ ∅ e l) (hn : l.2.named = none)
    (c1 : ¬ ((none : Option w.Run) ≠ none ∨ parties r ≠ w.keys.keys.base.committee ∨ w.p.f r.1 ≠ w.f ∨ ¬ w.mine r.1))
    (c2 : ¬ #(holders y l r) ≤ w.f) :
    let o := exec (leafHost leaf y) (front (.start r g) (none, n)) e
    (o.1 = (true, some r, n) ∧ IR y g ∅ {(r, w.row g)} o.2 (exec (lateHost leaf y) (follow r)
      (lateHost leaf y (.begin r u (holders y l r)) l).2).2) ∨
    (o.1.1 = false ∧ Off (u := fr y) (r, w.row g) (st y l.1).book) := by
  intro o
  have s := run_standing (y := y) (h := leafHost leaf y) early_seed r e
  have hh : holders y e r = holders y l r := filter_congr fun j _ => by rw [h.stand]
  have h := h.idle s.2 ⟨rfl, rfl, rfl⟩
  simp only [o, front, if_neg c1, exec_bind, s.1, hh, if_neg c2]
  generalize (exec (leafHost leaf y) (standing r) e).2 = e at h ⊢
  obtain ⟨a, h1, h2, h3, h4, -, h6⟩ := h
  have eb : (st y l.1).book.ret a ∅ = (st y l.1).book := by rw [h3.same rfl, ← h3.tests]; rfl
  have h1 : st y e.1 = st y l.1 := by rw [h1, retail, eb]
  have t := test_reply (st y l.1) (told e.1) (r, w.row g)
  simp only [ask, exec_call, early_seed, h1]
  by_cases c : (r, w.row g) ∉ (st y l.1).book.tails ∧ Safe (st y l.1).book r (w.row g) true
  swap
  · have off : Off (u := fr y) (r, w.row g) (st y l.1).book :=
      ⟨by simp [h3.tests], (_root_.em _).imp_right fun d s => c ⟨d, s⟩⟩
    rw [if_pos (t.2 (.inr (by rw [off.test]; exact off.1)))]
    exact .inr ⟨rfl, off⟩
  have tk := Session.Frame.test_take (u := fr y) (q := (r, w.row g)) h3.seeds h3.tests c.1 c.2
  have rc := holder_record h4 c2
  rw [if_neg (t.not.2 (not_or.2 ⟨rc, by rw [tk]; exact not_not.2 (mem_singleton_self _)⟩))]
  simp only [exec_bind, exec_call, exec_pure]
  have i0 : IR y g ∅ {(r, w.row g)} (onGame (.testTail r (w.row g)) :: e.1, e.2) l :=
    ⟨(st y l.1).book.tails, by rw [st_cons, h1]; exact (test_next _ (r, w.row g)).trans (by rw [tk]; rfl), h2,
      ⟨h3.seeds, h3.tests, .inl rfl, fun q hq => mem_singleton.1 hq ▸ ⟨c.1, c⟩, by simp, h3.read⟩, h4,
      fun q hq => mem_singleton.1 hq ▸ rc, h6⟩
  have i1 := exec_inv (h := leafHost leaf y) (I := fun e => IR y g ∅ {(r, w.row g)} e l)
    (ok := fun x => ∃ v ≠ g, x = .seed (onGame (.tail r (w.row v)))) (fun x e hx ⟨a, b1, b2, b3, b4⟩ => by
      obtain ⟨v, hv, rfl⟩ := hx
      have m : (r, w.row v) ∉ ({(r, w.row g)} : Finset _) := fun d => hv (hr (Prod.ext_iff.1 (mem_singleton.1 d)).2)
      rw [early_seed]
      refine ⟨insert (r, w.row v) a, ?_, b2, b3.marked m (by simp), b4⟩
      rw [st_cons, b1, nxt_game (by exact id)]
      exact congrArg (fun B => { st y l.1 with book := B }) (b3.mark m))
    (Only.forM (g := fun v => (fun _ => ()) <$> call (R := Inner.Reply) (.seed (onGame (.tail r (w.row v)))))
      (univ.erase g).toList fun v hv => (Only.call ⟨v, ne_of_mem_erase (mem_toList.1 hv), rfl⟩).map _) i0
  refine .inl ⟨trivial, (plain_run (only_follow r) ?_).2⟩
  generalize (exec (leafHost leaf y) _ _).2 = e at i1 ⊢
  obtain ⟨a, b1, b2, b3, b4, b5, b6⟩ := i1
  have n1 : e.2.named = none := by rw [b6, re, hn]; rfl
  simp only [lateHost, hn, leafHost, host, KeysOpen.serve, n1, if_true, left_eq b1]
  exact ⟨a, b1, b2, b3, b4, b5, by rw [b6]; rfl⟩
/-- The late name of the guessed view. -/
theorem name_live {r} (h : IR y g ∅ {(r, w.row g)} e l) (hn : l.2.named ≠ none) :
    let x := onGame (.testTail r (w.row g)); let l' := (lateHost leaf y (.begin r g ∅) (x :: l.1, l.2)).2
    (ans y (st y l.1) (told l.1) x : Option (Option _)).join ≠ none ∧
      IR y g {(r, w.row g)} {(r, w.row g)} e l' ∧ re g l'.2 = l'.2 ∧ l'.2.named ≠ none := by
  intro x l'
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := h
  have c := h3.live _ (mem_singleton_self _)
  have tk := Session.Frame.test_take (u := fr y) (q := (r, w.row g)) h3.seeds h3.tests c.2.1 c.2.2
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hn
  have el : l' = (x :: l.1, { l.2 with named := some (n.1, g) }) := by simp only [l', lateHost, hn]
  have nx : st y (x :: l.1) = retail (st y l.1) (st y l.1).book.tails {(r, w.row g)} := by
    rw [st_cons]; exact (test_next _ (r, w.row g)).trans (by rw [tk]; rfl)
  rw [el]
  refine ⟨(test_reply _ _ (r, w.row g)).not.2 (not_or.2 ⟨h5 _ (mem_singleton_self _),
    by rw [tk]; exact not_not.2 (mem_singleton_self _)⟩), ⟨a, ?_, h2, ?_, ?_, ?_, ?_⟩, rfl, nofun⟩
  · rw [nx]; exact h1
  · rw [nx]; exact ⟨h3.seeds, rfl, .inr rfl, h3.live, by simp, h3.read⟩
  · rw [nx]; exact h4
  · rw [nx]; exact h5
  · rw [h6, re, hn]; rfl
end Seed.EpochReal.Naming
