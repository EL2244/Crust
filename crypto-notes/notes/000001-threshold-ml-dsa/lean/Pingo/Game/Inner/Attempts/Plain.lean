import Pingo.Game.Inner.Attempts.PlainReal

/-! # Pingo: the plain form of the game on attempts has the same chance of a forgery -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Pingo.Game (Fips fipsRo)
variable {T : Test} {N : Counts} {κ : T.Known} {k : Key} {dr : T.Drawer}

/-- There are at most as many messages as closed attempts. -/
def Core.Capped (N : Counts) (s : T.Core) : Prop :=
  s.2.2.length ≤ #((range N.a).filter fun a => ∃ z, s.1 a = some z ∧ z.closed ≠ none)
theorem Core.Capped.room {s : T.Core} (h : s.Capped N) {a z} (e : s.1 a = some z) (ha : a < N.a) (o : z.closed = none) :
    s.2.2.length < N.a := by
  refine h.trans_lt ((card_lt_card (filter_ssubset.2 ⟨a, mem_range.2 ha, ?_⟩)).trans_eq (card_range _))
  rintro ⟨z', e', c⟩
  cases e.symm.trans e'
  exact c o
theorem capped_step (x) {s : T.Core} (t : Fips) (low : ∀ a z, s.1 a = some z → a < N.a) (h : s.Capped N) :
    ∀ r ∈ (T.cleanAt N k dr x (s, t)).support, r.2.1.Capped N := by
  suffices z : mean (T.cleanAt N k dr x (s, t)) (fun r => ind (¬ Core.Capped N r.2.1)) = 0 from
    fun r hr => not_not.1 ((mean_ind_eq_zero ..).1 z r hr)
  rcases x with y | x | ⟨a, x⟩
  · rw [cleanAt_hash, mean_map]; exact (mean_ind_eq_zero ..).2 fun _ _ => not_not.2 h
  · simp only [cleanAt, under, cleanHost, mean_map, mean_lawWith_pure]; exact ind_neg (not_not.2 h)
  have grow {v : T.Clean} (m : ∀ z, s.1 a = some z → z.closed ≠ none → v.closed ≠ none) :
      ((range N.a).filter fun b => ∃ z, s.1 b = some z ∧ z.closed ≠ none) ⊆
        (range N.a).filter fun b => ∃ z, update s.1 a (some v) b = some z ∧ z.closed ≠ none := by
    refine monotone_filter_right _ fun b _ ⟨z, e, c⟩ => ?_
    by_cases q : b = a
    · subst q; exact ⟨v, update_self .., m z e c⟩
    · exact ⟨z, (update_of_ne q ..).trans e, c⟩
  rcases e : s.1 a with _ | z
  · rw [mean_none e]
    refine ind_neg (not_not.2 ?_)
    cases x <;> try exact h
    dsimp only; split_ifs
    · exact h.trans (card_le_card (grow fun z e' => by simp [e] at e'))
    · exact h
  by_cases ok : z.Allows x ∧ (x.isRelease → s.2.1 < N.s)
  swap
  · rw [mean_refused e ok]; exact ind_neg (not_not.2 h)
  rw [mean_allowed e ok]
  refine (mean_ind_eq_zero ..).2 fun r hr => not_not.2 ?_
  have sub := grow (v := r.1.2) fun z' e' c => (mem_act hr).2 (.inl (by cases e.symm.trans e'; exact c))
  cases x
  case last i tw msg shift =>
    refine Nat.succ_le_of_lt (h.trans_lt (card_lt_card ((ssubset_iff_of_subset sub).2 ⟨a, ?_, ?_⟩)))
    · exact mem_filter.2 ⟨mem_range.2 (low a z e), _, update_self .., (mem_act hr).2 (.inr (List.cons_ne_nil _ _))⟩
    · refine fun m => ?_
      obtain ⟨z', e', c⟩ := (mem_filter.1 m).2
      cases e.symm.trans e'
      exact c ok.1.2.2.2
  all_goals exact h.trans (card_le_card sub)

/-- The state of the game, with the messages and the table. -/
abbrev Real (T : Test) := (((ℕ → Option T.Slot) × ℕ) × List Bytes) × Fips
variable (κ k) in
def Real.flat (s : T.Real) : T.Core × Fips := ((fun a => (s.1.1.1 a).map (Slot.flat κ k), s.1.1.2, s.1.2), s.2)
variable (N κ k) in
def realAt : (x : Bytes ⊕ T.Call) → T.Real → PMF (Two (fun _ => Out) T.Reply x × T.Real) :=
  under fipsRo (hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k)
def Real.Good (N : Counts) (s : T.Real) : Prop := ∀ a z, s.1.1.1 a = some z → a < N.a ∧ ∀ i, z.images i ≠ none → z.drawn i ≠ none
theorem map_update {σ τ : Type} (f : σ → τ) (s : ℕ → Option σ) (a : ℕ) (z : σ) :
    (fun b => (update s a (some z) b).map f) = update (fun b => (s b).map f) a (some (f z)) := by
  funext b; by_cases e : b = a <;> simp [e]
theorem real_step (x) (s : T.Real) (g : s.Good N) (h : (s.flat κ k).1.Capped N) :
    (realAt N κ k x s).map (fun r => (r.1, r.2.flat κ k)) = T.cleanAt N k (own κ k) x (s.flat κ k) := by
  obtain ⟨⟨⟨s, n⟩, l⟩, t⟩ := s
  refine ext_mean fun φ => ?_
  rcases x with y | x | ⟨a, x⟩
  · simp only [Real.flat, cleanAt_hash, realAt, under, hostAll, mean_map, mean_lawWith_map, lawWith_call]
  · simp only [Real.flat, cleanAt, cleanHost, realAt, under, hostAll, mean_map, mean_lawWith_map, serve_pure, mean_lawWith_pure]
  simp only [realAt, under, hostAll, mean_map, mean_lawWith_map, Real.flat]
  rcases e : s a with _ | z
  · rw [mean_none (by simp only [e, Option.map_none]), Proof.route_none (s := (s, n)) e, serve_pure, mean_lawWith_pure]
    have u : update s a none = s := by rw [← e, update_eq_self]
    cases x <;> simp only [u, ite_self]
    split_ifs
    · rw [map_update]; rfl
    · rfl
  have e' : (fun a => (s a).map (Slot.flat κ k)) a = some (z.flat κ k) := by simp only [e, Option.map_some]
  rw [Proof.route_some (s := (s, n)) e]
  by_cases ok : z.Allows x ∧ (x.isRelease → n < N.s)
  swap
  · rw [if_neg ok, mean_refused (s := (_, n, l)) e' ok, serve_pure, mean_lawWith_pure]
  rw [if_pos ok, mean_allowed (s := (_, n, l)) e' ok, serve_map, mean_lawWith_map]
  simp only [map_update]
  refine act_eq (g a z e).2 ok.1 (fun m => ?_) t fun r z' l' t' =>
    φ (r, (update (fun a => (s a).map (Slot.flat κ k)) a (some z'), n + x.isRelease.toNat, l'), t')
  cases x <;> try exact (m rfl).elim
  exact h.room e' (g a z e).1 ok.1.2.2.2
theorem good_step (x) (s : T.Real) (g : s.Good N) : ∀ r ∈ (realAt N κ k x s).support, r.2.Good N := by
  intro r₀ h₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₀
  clear h₀
  rcases x with y | x | ⟨a, x⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact g
  · obtain rfl := mem_lawWith_pure.1 hr; exact g
  obtain ⟨r₁, h₁, rfl⟩ := mem_lawWith_map.1 hr
  clear hr
  rw [lawWith_serve] at h₁
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
  have up {v : T.Slot} (l : a < N.a) (m : ∀ i, v.images i ≠ none → v.drawn i ≠ none) (b z) (e : update s.1.1.1 a (some v) b = some z) :
      b < N.a ∧ ∀ i, z.images i ≠ none → z.drawn i ≠ none := by
    by_cases q : b = a
    · subst q; rw [update_self] at e; cases e; exact ⟨l, m⟩
    · exact g b z ((update_of_ne q ..).symm.trans e)
  intro b z e
  rcases Proof.mem_route (F := id) hr with ⟨q, -⟩ | ⟨l, -, -, A, q⟩ | ⟨z', e', -, r', hr', q, -⟩
  · exact g b z (q ▸ e)
  · exact up l (fun i c => (c rfl).elim) b z (q ▸ e)
  · exact up (g a z' e').1 (good_act hr' (g a z' e').2) b z (q ▸ e)

theorem own_eq (A : T.Forger) : T.cleanWin N k (own κ k) A = T.realWin N k κ A := by
  have := Proof.lawWith_abs_inv (h := realAt N κ k) (h' := T.cleanAt N k (own κ k)) (Real.flat κ k)
    (fun s => s.Good N ∧ (s.flat κ k).1.Capped N) (fun x s h => real_step x s h.1 h.2)
    (fun x s h r hr => ⟨good_step x s h.1 r hr, capped_step (k := k) (dr := own κ k) x (s.flat κ k).2
      (fun a z e => by obtain ⟨z', e', -⟩ := Option.map_eq_some_iff.1 e; exact (h.1 a z' e').1) h.2 (r.1, r.2.flat κ k)
      (real_step x s h.1 h.2 ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩) A
    (s := (((fun _ => none, 0), []), fun _ => none)) ⟨fun _ _ e => (nomatch e), Nat.zero_le _⟩
  have e := congrArg (mean · fun r => won k r.1 r.2.1.2.2 r.2.2) this
  simp only [mean_map] at e
  exact e.symm
/-- **The plain form has the chance of the game**, for each drawer with the joint distributions of the game. -/
theorem clean_eq (h : T.Draws k dr κ) (A : T.Forger) : T.cleanWin N k dr A = T.realWin N k κ A := by
  rw [← own_eq]
  refine value_eq (fun A i hi tw c => (h A i hi tw c).trans ?_) A _
  simp only [own, PMF.bind_map, comp_def, PMF.map_comp]
theorem clean_le (h : T.Draws k dr κ) (A : T.Forger) : T.cleanWin N k dr A ≤ T.realWin N k κ A := (clean_eq h A).le
end JointTest.Test
