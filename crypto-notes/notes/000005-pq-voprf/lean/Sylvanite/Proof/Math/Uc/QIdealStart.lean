import Sylvanite.Proof.Math.Uc.QIdealBase
/-! The start of a session in both worlds. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

variable {ex : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {s : PSt X} {n : Inner (O := O) X}
  {u : Tr Q R}

theorem wrap_hide_all (i : ℕ) (t : Bytes) (xs : List Bytes) (l : Bytes × List Triple) :
    wrap lowReal (xs.mapM fun x => low (M := M) (Leak := Leak) (.hide (i, t, x))) l =
      .pure (xs.map fun _ => (), l.1, (xs.map (i, t, ·)).reverse ++ l.2) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, wrap_bind]
    erw [wrap_low]
    simp [lowReal, ih]

theorem sim_hides (i : ℕ) (t : Bytes) (xs : List Bytes) (n : Inner (O := O) X) :
    (xs.mapM fun x => low (M := M) (.hide (i, t, x))).sim (lowH K X) n =
      .pure (xs.map fun _ => (), n.1, if i ∈ n.2.book.corrupt then n.2 else
        { n.2 with hidden := (xs.map (i, t, ·)).reverse ++ n.2.hidden }) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons, sim_bind]
    erw [sim_low]
    by_cases c : i ∈ n.2.book.corrupt <;> simp [lowIdeal, ih, c]

theorem Rel.hide {b f g u} (r : Rel S T ex hs f₀ b f g F u) {N : List Triple} {i : ℕ}
    (hN : ∀ p ∈ N, p.1 = i) (m : ¬ Meet b f hs (N ++ hs)) :
    Rel S T ex (N ++ hs) f₀ b f (if i ∈ g.book.corrupt then g else { g with hidden := N ++ g.hidden }) F u := by
  simp only [Meet, not_or, not_not, not_exists, not_and] at m
  have new : ∀ p ∈ N, p.1 ∉ b.corrupt → p ∉ f.used ∧ p ∉ b.given ∧ p ∉ b.tested := fun p hp =>
    m.2 p (List.mem_append_left _ hp) fun a => (List.nodup_append.1 m.1).2.2 p hp p a rfl
  have tk : ∀ j ∉ b.corrupt, ∀ t, cntU f.used (N ++ hs) j t = cntU f.used hs j t := fun j hj t =>
    List.countP_congr fun p hp => by
      simp only [List.mem_append, not_or, decide_eq_true_eq, and_congr_right_iff, and_iff_right_iff_imp]
      intro e _ a
      cases e
      exact (new p a hj).1 hp
  split_ifs with c
  · exact { r with
      hid := fun p a => List.mem_append_right _ (r.hid p a)
      hid' := fun p a d => r.hid' p ((List.mem_append.1 a).resolve_left fun e =>
        d (hN p e ▸ (r.cor i).1 c)) d
      cached := fun p a a' => r.cached p a fun e => a' (List.mem_append_right _ e)
      tick := fun j hj t => tk j hj t ▸ r.tick j hj t }
  · refine { r with
      hid := fun p a => (List.mem_append.1 a).elim (List.mem_append_left _)
        fun a => List.mem_append_right _ (r.hid p a)
      hid' := fun p a d => (List.mem_append.1 a).elim (List.mem_append_left _)
        fun a => List.mem_append_right _ (r.hid' p a d)
      cached := fun p a a' => r.cached p a fun e => a' (List.mem_append_right _ e)
      tick := fun j hj t => tk j hj t ▸ r.tick j hj t
      trace := fun m a => ?_ }
    obtain ⟨p, ⟨e, h1, h2⟩ | ⟨e, h1⟩⟩ := r.trace m a
    · refine ⟨p, .inl ⟨e, fun a => (List.mem_append.1 a).elim (fun a => ?_) h1, h2⟩⟩
      have nc : p.1 ∉ b.corrupt := fun d => c ((r.cor i).2 (hN p a ▸ d))
      have := new p a nc
      tauto
    · exact ⟨p, .inr ⟨e, List.mem_append_right _ h1⟩⟩

theorem exS_put_new {c : Core S} {j} (h : ∀ e ∈ c.sessions, e.1 < j) {e : Own S.St} (he : e.reply = none) :
    exS (c.put j e) = exS c := by
  funext i t
  have : c.sessions.filter (·.1 ≠ j) = c.sessions :=
    List.filter_eq_self.2 fun a ha => by simpa using (h a ha).ne
  simp only [exS, cntS, Core.put, this, List.countP_cons, he]; simp

theorem core_start {o : Outer S} (hi : Inv₀ o s.1.1 s.1.2.2)
    (h : RM S T (exS o.core) o.low.2 o.f s n F u) (k t lens) :
    Lift (fun a c => a.1.1.2.failed = true ∨ Meet s.1.1 s.1.2.2 o.low.2 a.1.2.2 ∨
        DM S (exS a.1.1.2) a.1.2.2 a.2 ∨
        (a.1.1 = c.1.1.1 ∧ RM S T (exS a.1.1.2) a.1.2.2 o.f a.2 c.1.1.2 c.1.2 c.2)) 0
      (evS K X T (wrap lowReal (core K (.start o.f.sessions.length k t lens) o.core) o.low) s)
      (exU K T ((core K (.start o.f.sessions.length k t lens) o.core).sim (lowH K X) n) F u) := by
  simp only [core]
  split
  · exact .pure (.inr (.inr (.inr ⟨rfl, h⟩)))
  split
  · exact .pure (.inr (.inr (.inr ⟨rfl, h⟩)))
  rename_i ck _ _ i _
  split_ifs
  · simp only [wrap_map, sim_map, evS_map, exU_map]
    refine Lift.map_iff (((Mild.alone _).lift o.low h).mono ?_ le_rfl)
    rintro ⟨⟨a, _⟩, a'⟩ ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ ⟨rfl, e | ⟨rfl, r⟩⟩
    exacts [.inr (.inr (.inl e)), .inr (.inr (.inr ⟨rfl, r⟩))]
  simp only [wrap_bind, sim_bind, wrap_coin, sim_coin, evS_bind, exU_bind, evS_map, exU_map, evS_coin,
    exU_coin, wrap_hide_all, sim_hides, PMF.bind_map, PMF.map_comp, Function.comp_def, evS_pure, exU_pure,
    PMF.pure_bind]
  refine Lift.bind_same _ fun xs _ => ?_
  have q : ∀ hs, Mild (M := M) (Leak := Leak) hs (alone (hon (S.blind ck t xs))) := fun _ => .alone _
  by_cases m : Meet s.1.1 s.1.2.2 o.low.2 ((xs.map (i, t, ·)).reverse ++ o.low.2)
  · refine Lift.of_forall fun a ha _ _ => .inr (.inl ?_)
    obtain ⟨c, hc, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    have := (q []).low _ _ c hc
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
    simp only [this]
    exact m
  have r : RM S T (exS o.core) ((xs.map (i, t, ·)).reverse ++ o.low.2) o.f s (n.1,
      if i ∈ n.2.book.corrupt then n.2 else
        { n.2 with hidden := (xs.map (i, t, ·)).reverse ++ n.2.hidden }) F u :=
    ⟨h.1, h.2.hide (i := i) (by simp) m⟩
  refine zero_add (0 : ℝ≥0∞) ▸ Lift.bind ((q _).lift _ r) ?_
  rintro ⟨⟨⟨l, r⟩, _⟩, a'⟩ - ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ - ⟨rfl, e⟩
  have x : exS (r.elim o.core fun r => o.core.put o.f.sessions.length
      ⟨i, t, lens, r.1, xs, r.2, r.2, none⟩) = exS o.core := by
    cases r; exacts [rfl, exS_put_new hi.lt rfl]
  refine Lift.of_forall fun a ha c hc => .inr (.inr ?_)
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hc
  simp only [x]
  rcases e with e | ⟨rfl, e⟩
  exacts [.inl e, .inr ⟨rfl, e⟩]

theorem alike_start (k t xs) : Answered K X lim v T (.cli (.start k t xs)) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  rcases e : o.f.held[k]?.join with _ | ref <;> simp only [outer, functionality, e]
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h.set rfl rfl⟩)))
  simp only [evS_map, evW_bind]
  rw [evS_run, evW_core rfl]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def, evW_pure']
  refine Lift.map_iff ((core_start hi h k t _).mono ?_ le_rfl)
  rintro ⟨⟨⟨⟨lk, r⟩, cl⟩, l⟩, a'⟩ ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ (e | e | e | ⟨rfl, e⟩)
  · exact .inl (by simp only [Outer.Bad, show cl.failed = true from e, Bool.or_true])
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  obtain ⟨tk', rfl⟩ := e.fn
  cases r with
  | none => exact .inr (.inr (.inr ⟨rfl, rfl, e.set rfl rfl⟩))
  | some r =>
    by_cases fl : o.f.fresh S.reqId ref t r ∧ xs.length = S.nOut
    swap
    · exact .inl (by simp only [Outer.Bad, Option.any_some, decide_eq_true fl, Bool.or_true, Bool.true_or])
    have : decide (Fn.fresh S.reqId { o.f with tickets := tk' } ref t r ∧ xs.length = S.nOut) = true :=
      decide_eq_true fl
    simp only [Good, Option.filter_some, this, if_true]
    exact .inr (.inr (.inr ⟨trivial, trivial, e.set rfl rfl⟩))

end Sylvanite.Final.Uc.Wrap
