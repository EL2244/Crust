import Gyre.Keyed.Proof.FollowMono
/-! # From single moves to whole runs: the start, the run and the end -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {enc : Text p π → Bytes} {H : Bytes → Out} {E : Rho → Mat}

theorem tied_start : Tied g z ω enc (reader g z wd ω) Full.start.shadow Full.start.shadow ⟨[], [], [], [], []⟩ where
  twin := rfl
  bare := ⟨rfl, by simp [Full.start]⟩
  listed n e h := by simp [Full.start] at h
  shows sid i y h := by simp [Full.start, Shadow.dealer] at h
  good := ⟨fun n x h => by simp [Full.start] at h, fun i m h => by simp [Reader.Signed, reader, Full.start, Book.empty] at h⟩
  length := rfl
  procs n x h := by simp [Full.start] at h
  said y h := by simp at h
  disk := .nil
  first := .nil
  shown n h := by simp [Full.start] at h
theorem forall₂_left {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {a} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, r⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
theorem forall₂_map {γ : Type} {f : α → γ} {f' : β → γ} {l l'} (h : List.Forall₂ (fun a b => f a = f' b) l l') : l.map f = l'.map f' := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [r, ih]
theorem same_of_bare {t t' : State p π} (h : t'.bare = t.bare) : Same t t' := fun s sid i => by
  have e (n : ℕ) : (t'.procs[n]?).map Proc.bare = (t.procs[n]?).map Proc.bare := by
    rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (·.procs[n]?) h
  simp only [Shadow.dealer, Shadow.on]
  refine congrArg _ (funext fun n => ?_)
  have := e n
  cases a : t'.procs[n]? <;> cases b : t.procs[n]? <;> simp only [a, b, Option.map_some, Option.map_none, Option.some.injEq] at this
  · rfl
  · cases this
  · cases this
  · rename_i x y
    have c1 : x.party = y.party := congrArg (·.party) this; have c2 : x.job = y.job := congrArg (·.job) this
    have c3 : x.members = y.members := congrArg (·.members) this; have c4 : x.out = y.out := congrArg (·.out) this
    have c5 : x.own = y.own := congrArg (·.own) this
    simp only [Option.filter, c1, c2, c3]; split <;> simp [c4, c5]
/-- A win of game 4 that is not bad is a win in the ideal game, under the translated name. -/
theorem tied_wins {s s' t} (T : Tied g z ω enc (reader g z wd ω) s s' t) (nb : ¬ s.Bad) {NG N y} (w : Wins H E NG N y s.state) :
    ∃ b, trName s y.1 = some b ∧ IdealWins H E NG N (b, y.2) t := by
  obtain ⟨w1, ⟨i, w2⟩, w3, w4, w5⟩ := w
  have short : s.entries.length < q ^ 16 := not_le.1 fun h => nb (.inl h)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ w2)
  have hx' := List.find?_some hx
  simp only [decide_eq_true_eq] at hx'
  obtain ⟨d, hd, d1, d2, -⟩ := forall₂_left T.disk (List.mem_of_find?_eq_some hx)
  rw [hx'.2] at d2
  obtain ⟨W, hW, e⟩ := Option.map_eq_some_iff.1 d2
  refine ⟨d.2.1, d2, by rw [← e]; exact w1, ⟨i, ?_⟩, fun ⟨k, B, M, V, h⟩ => w3 ?_, ?_, ?_⟩
  · simp only [Engine.State.stored, Option.isSome_map, List.find?_isSome, decide_eq_true_eq]
    exact ⟨d, hd, d1.symm.trans hx'.1, rfl⟩
  · have src (j) (hj : (j, (Task.sign d.2.1 k B, M), Statement.vouch (V ++ [.message y.2.1])) ∈ t.said) :
        ∃ V' : Script p π, trView s (.sign y.1 k B, M) (V'.push (.message y.2.1)) = some (V ++ [.message y.2.1]) ∧ ∃ x ∈ s.state.procs,
          x.party = j ∧ x.job = .sign y.1 k B ∧ x.members.map (·.1) = some M ∧ .vouch (V'.push (.message y.2.1)) ∈ x.said := by
      obtain ⟨n, x, M', h1, h2, h3, h4, c, h5, h6⟩ := T.said _ hj
      have e' : (x.job, M'.1) = (.sign y.1 k B, M) := sid_inj T.listed short h4 (by simp [trSid, trTask, d2])
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
      cases c <;> simp only [trClaim, Option.map_eq_some_iff, Statement.vouch.injEq, reduceCtorEq, and_false, exists_false,
        Option.some.injEq] at h6
      rename_i U
      obtain ⟨_, h6, rfl⟩ := h6
      have : U.rest = V.tail ++ [.message y.2.1] := by
        unfold trView at h6; split at h6 <;> [skip; cases h6]
        cases V <;> simp_all
      have eU : U = Script.push ⟨U.D, U.heads, V.tail⟩ (.message y.2.1) := by cases U; simp_all [Script.push]
      exact ⟨_, by rw [← eU, ← e1]; exact h6, x, List.mem_of_getElem? h1, h3, e1, by simp [h2], eU ▸ h5⟩
    by_cases ne : ∃ j, (j, (Task.sign d.2.1 k B, M), Statement.vouch (V ++ [.message y.2.1])) ∈ t.said
    · obtain ⟨V₀, v₀, -⟩ := src _ ne.choose_spec
      refine ⟨k, B, M, V₀, h.trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _)⟩
      obtain ⟨V', v', x, r⟩ := src j (mem_filter.1 hj).2
      exact mem_filter.2 ⟨mem_univ _, x, view_inj T.listed short v' v₀ ▸ r⟩
    · refine ⟨k, B, M, y.1.script, h.trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _)⟩
      exact (ne ⟨j, (mem_filter.1 hj).2⟩).elim
  · refine le_trans (le_of_eq ?_) w4
    have := forall₂_map (f := fun a : Batch p π × Script p π × ℕ => (match a.1.1 with | .keygen => some a.1.2 | _ => none : Option (Members p)))
      (f' := fun b : Sid p × View p × ℕ => match b.1.1 with | .keygen => some b.1.2 | _ => none) (T.first.imp fun a b r => by
        obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 r.1
        rw [← e]
        cases h : a.1.1 <;> simp only [h, trTask, Option.some.injEq, Option.map_eq_some_iff] at hc
        · subst hc; rfl
        · obtain ⟨_, -, rfl⟩ := hc; rfl)
    have fm {γ : Type} (l : List γ) (f : γ → Option (Members p)) : l.reverse.filterMap f = (l.map f).reverse.filterMap id := by
      rw [← List.map_reverse, List.filterMap_map]; rfl
    rw [Engine.State.born, State.born, fm t.first, fm s.state.first]
    exact congrArg (fun l : List _ => (l.reverse.filterMap id).eraseDups.length) this.symm
  · rw [← forall₂_map (f := fun a : Batch p π × Script p π × ℕ => a.2.2) (T.first.imp fun _ _ r => r.2.2)]; exact w5
/-- The single moves, for all tables. -/
def Steps (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E z keys ω g, p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Injective enc →
  Step g z keys ω enc Γ H E fun _ => True
theorem tracks_of {Γ : Suite} (h : Steps Γ) : Tracks Γ := fun p π enc H E 𝒜 NG N _ _ ok hT hr inj _ _ z keys ω g => by
  have proj := lawWith_abs (h := fun x m => fixed g (hostDeep z keys ω enc Γ H E x m))
    (h' := fun x s => lft g (hostSim z keys ω enc Γ H E x) s) Full.shadow (fixed_hostDeep z keys ω enc Γ H E g) (𝒜 z.public) .start
  have run := until_bad (h := fun x s => lft g (hostSim z keys ω enc Γ H E x) s)
    (h' := fun x u => rgt g ω Γ H E (respond z enc Γ H E keys x) u) (Bad := Shadow.Bad)
    (Inv := fun s u => Tied g z ω enc (reader g z (widthOf Γ H E) ω) s u.1 u.2)
    (fun x s b r hr => (leaves_fixed ((Gains.hostSim z keys ω enc Γ H E x).out s) r hr).bad b)
    (fun x s u T nb => h p π enc H E z keys ω g ok hT hr inj x s u.1 u.2 trivial T nb) (𝒜 z.public)
    (t := (Full.start.shadow, ⟨[], [], [], [], []⟩)) (.inr tied_start)
  rw [fixed_serve, rightRun, fixed_bind, mean_bind, fixed_serve]
  refine (mean_ind_mono _ (E' := fun y => Wins H E NG N y.1 y.2.shadow.state ∧ ¬ y.2.shadow.Bad)
    fun y _ w => ⟨w.1, fun b => w.2 (.inr b)⟩).trans ?_
  rw [← mean_map _ (fun y : _ × Full p π => (y.1, y.2.shadow)) fun y => Common.ind (Wins H E NG N y.1 y.2.state ∧ ¬ y.2.Bad), proj]
  refine le_trans (run _ _ (fun _ => ind_le_one _) fun r r' e => ?_) (le_of_eq ((add_zero _).trans (one_mul _)))
  by_cases w : Wins H E NG N r.1 r.2.state ∧ ¬ r.2.Bad
  swap; · rw [ind_neg w]; exact zero_le
  obtain ⟨e, T⟩ := e.resolve_left w.2
  obtain ⟨b, hb, iw⟩ := tied_wins T w.2 w.1
  obtain ⟨y, s', t⟩ := r'
  obtain ⟨_, s⟩ := r
  cases e
  have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t)
    (Blind.name y.1 s s'.state (same_of_bare T.bare.1)).1 (Tri.name T.listed y.1)
  rw [← T.twin] at c
  rw [fixed_bind, mean_bind]
  refine (ind_le_one _).trans ((mean_const (lft g (name y.1).run s) 1).ge.trans (le_trans (c _ _ (fun _ => le_rfl) fun a a' e => ?_)
    (le_of_eq ((add_zero _).trans (one_mul _)))))
  obtain ⟨rfl, ⟨-, -, e1, e2⟩, -⟩ := e
  have : a.1 = some b := by rw [e1, e2 (Option.isSome_iff_exists.2 ⟨b, hb⟩)]; exact hb
  refine le_trans ?_ (Eq.ge (mean_pure _ _))
  simp only [this, Option.getD_some]; exact (ind_pos iw).ge
end Gyre.Keyed
