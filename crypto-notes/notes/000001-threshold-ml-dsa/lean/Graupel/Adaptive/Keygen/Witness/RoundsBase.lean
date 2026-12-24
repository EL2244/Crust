import Graupel.Adaptive.Keygen.Witness.RoundsSpec
import Graupel.Adaptive.Keygen.Witness.NetMoves
/-! # All rounds on real messages: the hosts as one host, simple tosses, and the refusals -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map)
open Moulin.Engine (Crs Echo Coins)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve may_each)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {α β : Type}

/-! ## Hosts -/
variable (J) in
abbrev Ground := Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key
variable (J) in
abbrev Pot := Tosses.State (J.plan ∅)
def pot : (x : Below J) → Pot J → Prog (Wire.Cell J.late ⊕ Tag J) (Ground J) (x.Ans × Pot J)
  | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)
variable (T F) in
def base (x : Wire.Call J.late T N F ⊕ Below J) (u : Wire.Stage J.late T N F × Pot J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (below T J (fun _ => True) F x u.1).serve pot u.2
variable (T F) in
def top (n : ℕ) (s : Crs (Base N)) (x : Move T J F) (u : (Front J × Finset Party) × Wire.Stage J.late T N F × Pot J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (tracked n (own T J F s) x u.1).serve (base T F) u.2
theorem flat (n s) (p : Player T J F α) (a v z) : ((p.serve (tracked n (own T J F s)) a).serve (below T J (fun _ => True) F) v).serve pot z =
    (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (top T F n s) (a, v, z) :=
  (serve_serve_pair ..).trans ((congrArg _ (serve_serve_pair ..)).trans (Functor.map_map ..))
variable {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z} {s : Crs (Base N)} {v : Wire.Stage J.late T N F} {z : Pot J}
theorem base_tag (x : Tag J) (u) : ((own T J F s).tag x).serve (base T F) u = (·, u) <$> call (R := Ground J) (.inr x) := rfl
theorem base_toss (x : Toss J) : ((own T J F s).toss x).serve (base T F) (v, z) =
    .draw (Tosses.host true x z) fun r => .ret (r.1, v, r.2) := rfl
theorem sure_cells {p : Wire.Code J.late α} {P} (h : Sure (fun x => g (.inl x)) p P) :
    Sure g ((cells J p).serve pot z) fun r => P r.1 ∧ r.2 = z := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ih _ h
theorem sure_later (x : Wire.Call J.late T N F) (ne : ∀ j y, x ≠ .seat j y) {P}
    (h : Sure (fun x => g (.inl x)) (Wire.answer J.late T N (fun _ => True) F (.inl x) v) P) :
    Sure g (((own T J F s).later x).serve (base T F) (v, z)) fun r => P (r.1, r.2.1) ∧ r.2.2 = z := by
  have e : below T J (fun _ => True) F (.inl x) v = cells J (Wire.answer J.late T N (fun _ => True) F (.inl x) v) := by
    cases x <;> first | rfl | exact absurd rfl (ne _ _)
  refine (congrArg (Sure g · _) (serve_call ..)).mpr (sure_map.2 ?_)
  rw [e]; exact sure_cells h
section
variable (zero : ∀ x, g (.inr x) = 0) (u : Wire.Stage J.late T N F × Pot J)
include zero
theorem may_tags (l i e d x) : May g ((tags (own T J F s).tag l i e d x).serve (base T F) u) (· = (0, u)) := by
  refine may_mono (may_each (I := fun _ y => y = u) (P := fun _ a _ => a = 0) (fun j y q => ?_) rfl) fun r q => Prod.ext (funext q.2) q.1
  split_ifs
  exacts [⟨q, zero _, fun _ _ _ => id⟩, ⟨q, rfl, fun _ _ _ => id⟩]
theorem may_tested (C l i e d x) : May g ((tested (own T J F s).tag C l i e d x 0).serve (base T F) u) (· = (True, u)) := by
  refine may_serve (may_mono (may_each (I := fun _ y => y = u) (P := fun _ a _ => a) (fun j y q => ?_) rfl) fun r q =>
    Prod.ext (eq_true q.2) q.1)
  split_ifs
  exacts [⟨q, zero _, fun _ _ _ => id⟩, ⟨q, trivial, fun _ _ _ => id⟩]
end

/-! ## Tosses on one path -/
/-- All pieces, openings and values of G for commitments are 0, and the toss of the echo e is τ e. -/
structure Plain (τ : Echo → Coins (Base N)) (z : Pot J) : Prop where
  (com : ∀ x y, z.com x = some y → y = (0, 0)) (toss : ∀ x y, z.toss x = some y → y = τ x.1.2) (done : ∀ s, z.done s = none)
  vowed : ∀ x c, z.vowed x = some c → c = ((0, J.enc 0), some 0)
theorem kept_value {X Y : Type} {_ : DecidableEq X} {t : X → Option Y} {f : X → Y} (old : ∀ x y, t x = some y → y = f x) {x v} (e : v = f x) :
    ∀ x' y, update t x (some v) x' = some y → y = f x' := fun x' y e' => by
  by_cases q : x' = x
  · subst q; rw [update_self] at e'; exact (Option.some.inj e').symm.trans e
  · exact old x' y (by rwa [update_of_ne q] at e')
theorem mem_value {X Y : Type} {μ : PMF Y} {t : X → Option Y} {f : X → Y} (old : ∀ x y, t x = some y → y = f x) (x) (m : f x ∈ μ.support) :
    ∃ t', (f x, t') ∈ (value μ t x).support ∧ ∀ x' y, t' x' = some y → y = f x' := by
  refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨f x, ?_, rfl⟩, kept_value old rfl⟩
  rcases e : t x with _ | y'
  exacts [m, (PMF.mem_support_pure_iff ..).2 (old x y' e).symm]
variable {τ : Echo → Coins (Base N)} (plain : Plain τ z)
include plain
theorem plain_hash (s j r) : ∃ z', ((0, 0), z') ∈ (Tosses.hash (.commit s j r) z).support ∧ Plain τ z' := by
  obtain ⟨t, m, p⟩ := mem_value (μ := unif _) (f := fun _ => (0, 0)) plain.com (s, j, r) (PMF.mem_support_uniformOfFintype _)
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, { plain with com := p }⟩
theorem plain_commit (s j) : ∃ y ∈ (Tosses.host true (.commit s j) z).support, y.1 = (0, J.enc 0) ∧ Plain τ y.2 := by
  simp only [Tosses.host]
  rcases e : z.vowed (s, j) with _ | c
  · obtain ⟨z', m, p⟩ := plain_hash plain s j 0
    rw [if_pos (.inl trivial)]
    exact ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
      ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩⟩⟩, Prod.ext rfl (zero_add _),
      { p with vowed := kept_value (f := fun _ => ((0, J.enc 0), some 0)) plain.vowed (Prod.ext (Prod.ext rfl (zero_add _)) rfl) }⟩
  · cases plain.vowed _ _ e
    exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl, plain⟩
theorem plain_reveal (s j d) : (0, z) ∈ (Tosses.host true (.reveal s j d) z).support := by
  simp only [Tosses.host]
  rcases e : z.vowed (s, j) with _ | c
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · cases plain.vowed _ _ e
    exact (PMF.mem_support_pure_iff ..).2 rfl
theorem plain_total {s d} (list : ∀ k, (J.plan ∅).list s d k = (0, J.enc 0)) (l) :
    ∃ z', (some 0, z') ∈ (Tosses.total s d 0 l 0 z).support ∧ Plain τ z' := by
  induction l generalizing z with
  | nil => exact ⟨z, (PMF.mem_support_pure_iff ..).2 rfl, plain⟩
  | cons j l ih =>
    obtain ⟨z₁, m, p⟩ := plain_hash plain s j 0
    obtain ⟨z₂, m', p'⟩ := ih p
    refine ⟨z₂, (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩, p'⟩
    have e := list j
    generalize (J.plan ∅).list s d j = c at e ⊢
    subst e
    simpa only [if_true, sub_zero, Equiv.symm_apply_apply, add_zero] using m'
theorem plain_read {s d} (list : ∀ k, (J.plan ∅).list s d k = (0, J.enc 0)) :
    ∃ z', (some (τ s.2, ()), z') ∈ (Tosses.host true (.read s d 0) z).support ∧ Plain τ z' := by
  obtain ⟨z₁, m, p⟩ := plain_total plain list (((J.plan ∅).who s).sort (· ≤ ·))
  obtain ⟨t, m', p'⟩ := mem_value (μ := unif _) (f := fun x : (Nonces N × Echo) × _ => τ x.1.2) p.toss (s, 0) (PMF.mem_support_uniformOfFintype _)
  refine ⟨{ z₁ with toss := t }, (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩, { p with toss := p' }⟩
  simp only [p.done]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m', rfl⟩, ?_⟩
  rw [if_neg id]
  exact (PMF.mem_support_pure_iff ..).2 rfl
omit plain

/-! ## The refusals -/
theorem each_pure {Q : Type} {R : Q → Type} {k : ℕ} (f : Fin k → α) : (each k fun i => (pure (f i) : Prog Q R α)) = pure f := by
  induction k with
  | zero => exact congrArg pure (Subsingleton.elim ..)
  | succ k ih => rw [each, pure_bind, ih, pure_bind]; exact congrArg pure (Fin.cons_self_tail f)
theorem falseTag : FalseTag := fun T N J E F n Q R P f C u j i r x t names a e k p tag run wait ne good bad => by
  simp only [moves, run, wait, Option.bind_some]
  rcases (u.lines j i).nonces with _ | ns
  · rfl
  simp only [Option.map_some, Option.elim_some]
  refine ite_eq_left_iff.2 fun _ => ?_
  have : tested P.tag C (u.lines j i) j e a.dg r.aux t = pure False := by
    rw [tested, tag, show (fun p : Seat N => _) = fun p : Seat N => pure (if p ≠ j ∧ p.party ∉ C then
      f (((u.lines j i).names p.party, min j p, max j p), e, p, j, a.dg, r.aux p) = t p else True) from funext fun _ => by split_ifs <;> rfl,
      each_pure]
    refine (congrArg pure (eq_false fun all => bad ?_) : (pure _ : Prog Q R Prop) = _)
    simpa only [if_pos (And.intro ne good), eq_comm] using all p
  rw [this, pure_bind, if_pos id]
theorem total_none {P : Tosses.Plan} {s d r p y} (bad : y.1 ≠ (P.list s d p).1) {l} (m : p ∈ l) {a} {z : Tosses.State P}
    (e : z.com (s, p, r p) = some y) : ∀ v ∈ (Tosses.total s d r l a z).support, v.1 = none := by
  induction l generalizing a z with
  | nil => cases m
  | cons j l ih =>
    intro v hv
    obtain ⟨_, hx, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    obtain ⟨x, old, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    dsimp only at hv
    split_ifs at hv with q
    swap; · rw [(PMF.mem_support_pure_iff ..).1 hv]
    have ne : p ≠ j := fun same => by
      subst same
      rw [e] at old
      exact bad ((PMF.mem_support_pure_iff ..).1 old ▸ q)
    exact ih ((List.mem_cons.1 m).resolve_left ne) (by
      simp [update_apply, ne, e]) v hv
theorem falseOpening : FalseOpening := by
  refine ⟨fun N J s d r z p y e bad v hv => ?_, fun T N J E F n Q R P C u j i r x t names a e k none run wait o => ?_⟩
  · obtain ⟨⟨a, z'⟩, hx, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    cases total_none bad ((mem_sort _).2 (mem_univ p)) e _ hx
    rw [(PMF.mem_support_pure_iff ..).1 hv]
  simp only [moves, run, wait, Option.bind_some]
  rcases (u.lines j i).nonces with _ | ns
  · rfl
  simp only [Option.map_some, Option.elim_some, Option.filter_some, o, decide_true, if_true, none, pure_bind, Option.elim_none, ite_self]
  split_ifs
  exacts [rfl, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl]
end Graupel.Adaptive.Keygen.Rounds.Control
