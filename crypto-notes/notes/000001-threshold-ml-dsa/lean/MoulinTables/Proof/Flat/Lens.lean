import MoulinTables.Proof.Plan
import MoulinCores.Proof.Redraw

/-! # Two steps for hosts that can lose: a cell that is drawn again where it is first read, and factors that a count pays -/
noncomputable section
namespace MoulinTables.Flat
open Common Common.KeyOnly Function Classical
open MoulinCores (OneCell lawWith_late redraw_pure ratioLe_left)
open scoped ENNReal
variable {Q τ ι β : Type} {R : Q → Type} (ok : Q → τ → Prop) (no : (x : Q) → R x)

/-- The guarded host with a flag for the loss, which keeps its last state. -/
def flagged (h : (x : Q) → τ → PMF (R x × Option τ)) (x : Q) (u : Bool × τ) : PMF (R x × Bool × τ) :=
  if u.1 = false ∧ ok x u.2 then (h x u.2).map fun r => (r.1, r.2.elim (true, u.2) (false, ·)) else pure (no x, true, u.2)
theorem flagged_abs (h : (x : Q) → τ → PMF (R x × Option τ)) (x : Q) (u : Bool × τ) :
    (flagged ok no h x u).map (fun r => (r.1, if r.2.1 then none else some r.2.2)) = guarded ok no h x (if u.1 then none else some u.2) := by
  obtain ⟨_ | _, s⟩ := u
  · by_cases c : ok x s
    · rw [flagged, if_pos ⟨rfl, c⟩, PMF.map_comp]
      refine Eq.trans ?_ (if_pos c).symm
      refine (congrArg (PMF.map · _) (funext fun r => ?_)).trans (PMF.map_id _)
      obtain ⟨a, _ | t⟩ := r <;> rfl
    · rw [flagged, if_neg fun e => c e.2]
      exact (PMF.pure_map _ _).trans (if_neg c).symm
  · rw [flagged, if_neg fun e => nomatch e.1]
    exact PMF.pure_map _ _
theorem odds_flagged (h : (x : Q) → τ → PMF (R x × Option τ)) (s : τ) (D : Prog Q R Prop) :
    (kept (guarded ok no h) s).odds D = (mean (lawWith (flagged ok no h) D (false, s)) fun r => ind (r.1 ∧ r.2.1 = false)).toReal := by
  have := lawWith_abs (h := flagged ok no h) (fun u => if u.1 then none else some u.2) (flagged_abs ok no h) D (false, s)
  simp only [Bool.false_eq_true, if_false] at this
  rw [Run.odds, ← this, ← mean_ind, mean_map]
  congr 2
  funext r
  obtain ⟨a, _ | _, t⟩ := r <;> simp

variable (get : τ → ι → β) (put : τ → (ι → β) → τ) (clean : τ → τ)
/-- The reply, and the new state as its part with no cell and its cells. -/
def parts {ρ : Type} (r : ρ × Option τ) : ρ × Option (τ × (ι → β)) := (r.1, r.2.map fun t => (clean t, get t))
variable {ok no} {h h' : (x : Q) → τ → PMF (R x × Option τ)} (post : τ → ι → PMF β)
/-- A call that reads no cell. -/
def Idle (h h' : (x : Q) → τ → PMF (R x × Option τ)) (x : Q) (s : τ) : Prop :=
  (∀ m, (h x (put (clean s) m)).map (parts get clean) = (h' x s).map fun r => (r.1, r.2.map fun t => (clean t, m))) ∧
  ∀ r ∈ (h' x s).support, ∀ t ∈ r.2, post t = post s
/-- A call that reads and changes the cell `a` alone, and does not lose. -/
def Cell (h h' : (x : Q) → τ → PMF (R x × Option τ)) (x : Q) (s : τ) : Prop :=
  ∃ (a : ι) (f : β → PMF (R x × τ × β)) (L : PMF (R x × τ)), h' x s = L.map (fun r => (r.1, some r.2)) ∧
    (∀ m, (h x (put (clean s) m)).map (parts get clean) = (f (m a)).map fun r => (r.1, some (r.2.1, update m a r.2.2))) ∧
    (post s a).bind f = L.bind (fun r => (post r.2 a).map fun b => (r.1, clean r.2, b)) ∧ ∀ r ∈ L.support, ∀ b, b ≠ a → post r.2 b = post s b

/-- **A late draw of cells.** Given the state of the second host, the cells of the first have the distributions `post`. -/
theorem kept_late [Nonempty ι] (Inv : τ → Prop) (hok : ∀ x s, ok x (clean s) ↔ ok x s)
    (blind : ∀ x s, (h x (put (clean s) (get s))).map (parts get clean) = (h x s).map (parts get clean))
    (keeps : ∀ x s, Inv s → ok x s → ∀ r ∈ (h' x s).support, ∀ t ∈ r.2, Inv t)
    (step : ∀ x s, Inv s → ok x s → Idle get put clean post h h' x s ∨ Cell get put clean post h h' x s)
    (s₀ : τ) (i₀ : Inv s₀) (start : ∀ a, post s₀ a = .pure (get s₀ a)) (D : Prog Q R Prop) :
    (kept (guarded ok no h) s₀).odds D = (kept (guarded ok no h') s₀).odds D := by
  let pr (u : Bool × τ) : Option τ := if u.1 then none else some (clean u.2)
  let out {ρ : Type} (m : ι → β) (r : ρ × Option (τ × (ι → β))) : ρ × Option τ × (ι → β) := (r.1, r.2.map (·.1), r.2.elim m (·.2))
  let E (x : Q) (u : Option τ × (ι → β)) : PMF (R x × Option τ × (ι → β)) := u.1.elim (pure (no x, none, u.2)) fun s =>
    if ok x s then ((h x (put s u.2)).map (parts get clean)).map (out u.2) else pure (no x, none, u.2)
  have yes (x s m) (c : ok x s) : E x (pr (false, s), m) = ((h x (put (clean s) m)).map (parts get clean)).map (out m) := if_pos ((hok x s).2 c)
  have off (x) (u : Bool × τ) (m) (c : ¬ (u.1 = false ∧ ok x u.2)) : E x (pr u, m) = pure (no x, none, m) := by
    obtain ⟨_ | _, s⟩ := u
    · exact if_neg fun e => c ⟨rfl, (hok x s).1 e⟩
    · rfl
  have a := lawWith_abs (h := flagged ok no h) (h' := E) (fun u => (pr u, get u.2)) (fun x u => by
    by_cases c : u.1 = false ∧ ok x u.2
    · obtain ⟨b, s⟩ := u
      obtain ⟨rfl, c⟩ := c
      rw [yes x s _ c, blind, flagged, if_pos ⟨rfl, c⟩, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      obtain ⟨a, _ | t⟩ := r <;> rfl
    · rw [off x u _ c, flagged, if_neg c]
      exact PMF.pure_map _ _) D (false, s₀)
  have b := lawWith_late (L := flagged ok no h') (E := E) (pr := pr) (post := fun u => post u.2) (fun u => Inv u.2)
    (fun x u i r hr => by
      rw [flagged] at hr
      split_ifs at hr with c
      · obtain ⟨⟨a, _ | t⟩, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exacts [i, keeps x u.2 i c.2 _ hr' t rfl]
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact i)
    (fun x u i => by
      by_cases c : u.1 = false ∧ ok x u.2
      swap
      · have e : flagged ok no h' x u = pure (no x, true, u.2) := if_neg c
        refine ⟨Classical.arbitrary _, _, .idle _ (fun m => ?_) fun r hr b => ?_⟩
        · rw [off x u m c, e]
          refine Eq.trans ?_ (PMF.pure_map _ _).symm
          rfl
        · rw [e] at hr
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
          rfl
      obtain ⟨b, s⟩ := u
      obtain ⟨rfl, c⟩ := c
      have e : flagged ok no h' x (false, s) = (h' x s).map fun r => (r.1, r.2.elim (true, s) (false, ·)) := if_pos ⟨rfl, c⟩
      rcases step x s i c with ⟨h1, h2⟩ | ⟨a, f, L, e', h1, h2, h3⟩
      · refine ⟨Classical.arbitrary _, _, .idle _ (fun m => ?_) fun r hr b => ?_⟩
        · rw [yes x s m c, h1, e, PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun r => ?_)
          obtain ⟨a, _ | t⟩ := r <;> rfl
        · rw [e] at hr
          obtain ⟨⟨a, _ | t⟩, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
          exacts [rfl, congrFun (h2 _ hr' t rfl) b]
      · have e2 : flagged ok no h' x (false, s) = L.map fun r => (r.1, false, r.2) := by rw [e, e', PMF.map_comp]; rfl
        refine ⟨a, fun c => (f c).map fun r => (r.1, some r.2.1, r.2.2), fun m => ?_, ?_, fun r hr b hb => ?_⟩
        · rw [yes x s m c, h1, PMF.map_comp, PMF.map_comp]; rfl
        · have := congrArg (PMF.map fun r : R x × τ × β => (r.1, some r.2.1, r.2.2)) h2
          rw [PMF.map_bind, PMF.map_bind] at this
          rw [e2, PMF.bind_map]
          refine this.trans (congrArg _ (funext fun r => ?_))
          rw [PMF.map_comp]; rfl
        · rw [e2] at hr
          obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
          exact h3 r' hr' b hb)
    D (false, s₀) (.pure (get s₀)) i₀ fun a => by rw [start, redraw_pure]
  rw [PMF.pure_bind, ← a, PMF.map_comp] at b
  have := congrArg (mean · fun r : Prop × Option τ => ind (r.1 ∧ r.2 ≠ none)) b
  simp only [mean_map] at this
  have ev (r : Prop × Bool × τ) : ind (r.1 ∧ r.2.1 = false) = ind (r.1 ∧ pr r.2 ≠ none) := by obtain ⟨a, _ | _, t⟩ := r <;> simp [pr]
  rw [odds_flagged, odds_flagged]
  simp only [ev]
  exact congrArg _ this

/-- **A count pays the factors.** -/
theorem kept_ratio {c : ℝ} (c1 : 1 ≤ c) (left : τ → ℕ) (step : ∀ x s, ok x s →
      (h x s = h' x s ∧ ∀ r ∈ (h x s).support, ∀ t ∈ r.2, left t ≤ left s) ∨
      RatioLe (.ofReal c) (h x s) (h' x s) ∧ 0 < left s ∧ ∀ r ∈ (h x s).support, ∀ t ∈ r.2, left t < left s) (s₀ : τ) :
    Bounded (kept (guarded ok no h) s₀) (kept (guarded ok no h') s₀) fun y => c ^ left s₀ * y := by
  intro D
  have two := ratioLe_left (h := guarded ok no h) (h' := guarded ok no h') (ENNReal.one_le_ofReal.2 c1) (fun _ => True) (·.elim 0 left)
    (fun x u _ => ⟨fun _ _ => trivial, by
      have lost : ∀ r ∈ (pure (no x, none) : PMF (R x × Option τ)).support, r.2.elim 0 left ≤ u.elim 0 left := fun r hr => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact Nat.zero_le _
      obtain _ | s := u
      · exact .inl ⟨rfl, lost⟩
      · simp only [guarded]
        split_ifs with k
        · rcases step x s k with ⟨e, l⟩ | ⟨e, p, l⟩
          · exact .inl ⟨e, fun ⟨_, t⟩ hr => by cases t; exacts [Nat.zero_le _, l _ hr _ rfl]⟩
          · exact .inr ⟨e, fun ⟨_, t⟩ hr => by cases t; exacts [p, l _ hr _ rfl]⟩
        · exact .inl ⟨rfl, lost⟩⟩) D (fun r => ind (r.1 ∧ r.2 ≠ none)) (some s₀) trivial
  rw [mean_ind, mean_ind, ← ENNReal.ofReal_pow (zero_le_one.trans c1)] at two
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [← mean_ind]; exact mean_ind_ne_top _ _)) two
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans c1) _)] at this

/-! ## What the rules keep -/
variable {F : Form} {p : Profile}
/-- Committed attempts were made, and the attempts of complete lists are committed. -/
structure Sound (s : Seen F p) : Prop where
  made : ∀ a, s.commits a ≠ none → s.covers a ≠ none
  listed : ∀ n e, s.lists n = some e → ∀ x ∈ e.list.positions, s.commits x.attempt ≠ none
theorem sound_start : Sound ({} : Seen F p) := ⟨fun _ h => absurd rfl h, fun _ _ h => nomatch h⟩
theorem Sound.note {s : Seen F p} (i : Sound s) {Q : ℕ} {x : Use F p} (al : s.Rules Q x) (r : x.Reply) (o : Drawn) : Sound (s.note x r o) := by
  cases x with
  | nonce a v => exact ⟨fun b h => by by_cases c : b = a <;> simp [Seen.note, Seen.after, c, update_apply]; exact i.made b h, i.listed⟩
  | commit a v =>
    have up (b) (h : s.commits b ≠ none) : (s.note (.commit a v) r o).commits b ≠ none := by
      by_cases c : b = a <;> simp [Seen.note, Seen.after, c, update_apply]; exact h
    refine ⟨fun b h => ?_, fun n e h x hx => up _ (i.listed n e h x hx)⟩
    by_cases c : b = a
    · exact c ▸ al.1
    · exact i.made b (by simpa [Seen.note, Seen.after, c] using h)
  | complete l =>
    refine ⟨i.made, fun n e h x hx => ?_⟩
    by_cases c : n = l.coin
    · subst c
      obtain rfl : _ = e := by simpa [Seen.note, Seen.after] using h
      exact (al.2.2.2.2 x hx).1
    · exact i.listed n e (by simpa [Seen.note, Seen.after, c] using h) x hx
  | verdict a κ c D =>
    refine ⟨i.made, fun n e h x hx => ?_⟩
    simp only [Seen.note, Seen.after] at h
    split_ifs at h
    · obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact i.listed n e' h' x hx
    · exact i.listed n e h x hx
  | _ => exact ⟨i.made, i.listed⟩
theorem Sound.at {s : Seen F p} (i : Sound s) {a κ e j} (h : s.At a κ e j) : s.commits a ≠ none := by
  obtain ⟨-, h, x, hx, rfl, -⟩ := h
  exact i.listed _ e h x (List.mem_of_getElem? hx)

end MoulinTables.Flat
