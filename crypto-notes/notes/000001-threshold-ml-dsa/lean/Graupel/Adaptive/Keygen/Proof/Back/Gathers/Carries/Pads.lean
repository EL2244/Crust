import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries.Flow
import Adaptive.Main
/-! # The offset on its way through the pads: two runs over any host for the calls of Game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded View Reply Stream honest lead)
open Graupel.Keygen.Whole.Mirror (with_left of_left map_same bind_same)
open Graupel.Adaptive.Keygen.Pads (Cover Edge)
open scoped ENNReal

/-! ## Tools -/
section
variable {α β α' β' Q σ τ : Type} {R : Q → Type}
theorem bind_one {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Coupled Rel 1 0 p p') (e : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by
  simpa using c.bind e
theorem coupled_each {g : (x : Q) → σ → PMF (R x × σ)} {g' : (x : Q) → τ → PMF (R x × τ)} {I : σ → τ → Prop} :
    ∀ {n : ℕ} {f f' : Fin n → Prog Q R α} {Rel : Fin n → α → α → Prop}, (∀ j s t, I s t →
      Coupled (fun r r' => Rel j r.1 r'.1 ∧ I r.2 r'.2) 1 0 (lawWith g (f j) s) (lawWith g' (f' j) t)) → ∀ s t, I s t →
      Coupled (fun r r' => (∀ j, Rel j (r.1 j) (r'.1 j)) ∧ I r.2 r'.2) 1 0 (lawWith g (each n f) s) (lawWith g' (each n f') t)
  | 0, _, _, _, _, _, _, i => Coupled.pure ⟨fun j => j.elim0, i⟩
  | n + 1, f, f', Rel, e, s, t, i => by
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine bind_one (e 0 s t i) fun a a' u => ?_
    rw [lawWith_seq, lawWith_seq]
    exact bind_one (coupled_each (Rel := fun j => Rel j.succ) (fun j => e j.succ) _ _ u.2) fun b b' w =>
      Coupled.pure ⟨fun j => j.cases u.1 w.1, w.2⟩
theorem keeps_none {Z V : Type} (g : (x : Q) → σ → PMF (R x × σ)) (ν : PMF V) {z : Z} {tb : Tab fun _ : Z => V} (e : tb z = none) (s : σ) :
    ∃ f : V → Tab fun _ : Z => V, (∀ v, f v z = some v) ∧ (∀ v y, y ≠ z → f v y = tb y) ∧
      under g (keeps fun _ => ν) (.inr z) (tb, s) = ν.map fun v => (v, f v, s) := by
  refine ⟨fun v => update tb z (some v), fun _ => update_self .., fun _ _ n => update_of_ne n .., ?_⟩
  simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem sum_shift {M ι : Type} [AddCommMonoid M] [Fintype ι] {f g x : ι → M} (e : ∀ j, f j = g j + x j) :
    ∑ j, f j = ∑ j, g j + ∑ j, x j := by simp only [e, sum_add_distrib]
end
variable {T N : ℕ} {h : Party} {D : Tape} {E : Evaluator} {F : Primitives E} {o : Padded} {τ : Type}
abbrev Host (T N : ℕ) (D : Tape) (F : Primitives E) (τ : Type) := (x : Call T N F ⊕ Names) → τ → PMF (Ans T N D F x × τ)
abbrev Drawn := Tab fun _ : Edge => Padded
/-- The host H with the private oracle of the pads. -/
def pads (H : Host T N D F τ) := under H (keeps fun _ : Edge => unif Padded)
theorem pads_left (H : Host T N D F τ) (x) (tb : Drawn) (t : τ) : pads H (.inl x) (tb, t) = (H x t).map fun r => (r.1, tb, r.2) := by
  simp only [pads, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem pads_some (H : Host T N D F τ) {z v} {tb : Drawn} (e : tb z = some v) (t : τ) : pads H (.inr z) (tb, t) = .pure (v, tb, t) := by
  simp only [pads, under, keeps, e, lawWith_pure, PMF.pure_map]
theorem pads_none (H : Host T N D F τ) {z} {tb : Drawn} (e : tb z = none) (t : τ) : ∃ f : Padded → Drawn, (∀ v, f v z = some v) ∧
    (∀ v y, y ≠ z → f v y = tb y) ∧ pads H (.inr z) (tb, t) = (unif Padded).map fun v => (v, f v, t) := keeps_none H _ e t

/-! ## The two hosts -/
variable (h o) in
/-- The host H' is H with o in the message of h in round 23. J ties the layer's round of h and fallen set to the state below. -/
structure Fits (H' H : Host T N D F τ) (J : ℕ → Finset Party → τ → Prop) : Prop where
  same : ∀ x t, (∀ r O u, x ≠ .inl (.reply h r O u)) → H' x t = H x t
  own : ∀ r O u ι C t, J ι C t →
    H' (.inl (.reply h r O u)) t = (H (.inl (.reply h r O u)) t).map fun y => (y.1.map (shifted o (ι + 1)), y.2)
  reply : ∀ i r O u ι C t, J ι C t → ∀ y ∈ (H (.inl (.reply i r O u)) t).support,
    (y.1.isSome → i ∈ honest N C) ∧ J (if y.1.isSome ∧ i = h then ι + 1 else ι) C y.2
  fall : ∀ i ι C t, J ι C t → ∀ y ∈ (H (.inl (.fall i)) t).support,
    (y.1.isSome → i ∈ honest N C) ∧ J ι (if y.1.isSome then insert i C else C) y.2
  other : ∀ x ι C t, (∀ i r O u, x ≠ .inl (.reply i r O u)) → (∀ i, x ≠ .inl (.fall i)) → J ι C t → ∀ y ∈ (H x t).support, J ι C y.2
variable {H' H : Host T N D F τ} {J : ℕ → Finset Party → τ → Prop} {μ : Moved}
def shift (μ : Moved) (z : Edge) : Padded := if z.2.1 = 23 then μ z.1 else 0
variable (μ J) in
/-- The tables differ by μ in round 23, and the states below are equal. -/
def Near (ι : ℕ) (C : Finset Party) (s s' : Drawn × τ) : Prop :=
  (∀ z, s.1 z = (s'.1 z).map (· + shift μ z)) ∧ s.2 = s'.2 ∧ J ι C s.2
variable {ι : ℕ} {C : Finset Party}
theorem draw_near (z : Edge) {s s'} (e : Near J μ ι C s s') :
    Coupled (fun r r' => r.1 = r'.1 + shift μ z ∧ Near J μ ι C r.2 r'.2) 1 0 (pads H' (.inr z) s) (pads H (.inr z) s') := by
  obtain ⟨tb, t⟩ := s; obtain ⟨tb', t'⟩ := s'
  obtain ⟨a, b, j⟩ := e
  dsimp only at a b j
  subst b
  rcases u : tb' z with _ | v
  · obtain ⟨f, f₁, f₂, e⟩ := pads_none H' ((a z).trans (by rw [u]; rfl)) t
    obtain ⟨g, g₁, g₂, e'⟩ := pads_none H u t
    rw [e, e']
    intro G G' _ le
    rw [mean_map, mean_map, one_mul, add_zero, ← mean_unif_equiv (Equiv.addRight (shift μ z))]
    refine mean_mono _ fun v _ => le _ _ ⟨rfl, fun y => ?_, rfl, j⟩
    by_cases n : y = z
    · subst n; dsimp only; rw [f₁, g₁]; rfl
    · dsimp only; rw [f₂ _ _ n, g₂ _ _ n]; exact a y
  · rw [pads_some H' ((a z).trans (by rw [u]; rfl)), pads_some H u]
    exact Coupled.pure ⟨rfl, a, rfl, j⟩
/-- The state of the layer with nothing moved or added. -/
def plain (k : Cover) : Cover := { k with moved := 0, adds := 0 }
theorem pad_near (k : Cover) (z : Edge) {s s'} (e : Near J μ ι C s s') :
    Coupled (fun r r' => r.1 = r'.1 + shift (μ - k.moved) z ∧ Near J μ ι C r.2 r'.2) 1 0
      (lawWith (pads H') (Pads.pad T N D F (plain k) z) s) (lawWith (pads H) (Pads.pad T N D F k z) s') := by
  unfold Pads.pad
  rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  refine Coupled.map ((draw_near z e).mono (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
  dsimp only [plain, shift] at u ⊢
  rw [u.1]
  split_ifs
  · rw [Pi.sub_apply, Pi.zero_apply]; abel
  · rfl
set_option maxRecDepth 8000 in
theorem total_near (k : Cover) (i n v) {s s'} (e : Near J μ ι C s s') :
    Coupled (fun r r' => r.1 = r'.1 + (if n = 23 then signed N (μ - k.moved) i else 0) ∧ Near J μ ι C r.2 r'.2) 1 0
      (lawWith (pads H') (Pads.total T N D F (plain k) i n v) s) (lawWith (pads H) (Pads.total T N D F k i n v) s') := by
  unfold Pads.total
  rw [lawWith_map, lawWith_map]
  let x (j : Party) : Padded := shift (μ - k.moved) ((min i j, max i j), n, v)
  refine Coupled.map ((coupled_each (I := Near J μ ι C) (Rel := fun j a a' =>
    a = a' + if j.val < N ∧ j ≠ i then (if i < j then x j else -x j) else 0) (fun j s s' e => ?_) s s' e).mono
      (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
  · split_ifs with a b
    all_goals first | exact Coupled.pure ⟨(add_zero _).symm, e⟩ | skip
    all_goals
      rw [lawWith_map, lawWith_map]
      refine Coupled.map ((pad_near k _ e).mono (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
      dsimp only
      rw [u.1]
    exact neg_add ..
  · refine (sum_shift u.1).trans (congrArg (_ + ·) ?_)
    by_cases q : n = 23
    · rw [if_pos q, signed]
      exact sum_congr rfl fun j _ => by rw [show x j = _ from if_pos q]
    · rw [if_neg q]
      exact sum_eq_zero fun j _ => by rw [show x j = 0 from if_neg q, neg_zero, ite_self, ite_self]
variable (fits : Fits h o H' H J)
include fits
theorem call_near (x) (a : ∀ i r O u, x ≠ .inl (.reply i r O u)) (b : ∀ i, x ≠ .inl (.fall i)) {s s'} (e : Near J μ ι C s s') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near J μ ι C r.2 r'.2) 1 0 (pads H' (.inl x) s) (pads H (.inl x) s') := by
  obtain ⟨tb, t⟩ := s; obtain ⟨tb', t'⟩ := s'
  obtain ⟨tabs, rfl, j⟩ := e
  rw [pads_left, pads_left, fits.same x _ (a h)]
  exact map_same _ fun y hy => ⟨rfl, tabs, rfl, fits.other x ι C _ a b j y hy⟩
theorem views_near {α : Type} (p : Keygen.Whole.Code α) {s s'} (e : Near J μ ι C s s') :
    let q := p.via fun | .inl z => Pads.game T N D F (.move (.oracle (.inl z))) | .inr z => Pads.game T N D F (.stream z)
    Coupled (fun r r' => r.1 = r'.1 ∧ Near J μ ι C r.2 r'.2) 1 0 (lawWith (pads H') q s) (lawWith (pads H) q s') := by
  intro q
  rw [lawWith_via, lawWith_via]
  refine (Keygen.Whole.Mirror.run (Lost := fun _ => False) (Rel := Near J μ ι C) (fun _ _ f => f.elim) (fun z s s' e => ?_) p e).mono
    (fun _ _ u => u.resolve_left id) le_rfl le_rfl
  rcases z with z | z <;> simp only [Pads.game] <;> erw [lawWith_call, lawWith_call]
  · exact (call_near fits (.inl (.move (.oracle (.inl z)))) nofun nofun e).mono (fun _ _ u => Or.inr u) le_rfl le_rfl
  · exact (call_near fits (.inl (.stream z)) nofun nofun e).mono (fun _ _ u => Or.inr u) le_rfl le_rfl

/-! ## One call of the adversary -/
omit fits
abbrev Stand (τ : Type) := Cover × Drawn × τ
variable (N o) in
/-- The values that the other run has moved after the call x with the reply y. -/
def ghost : (x : Pads.Call T N F) → x.Ans T N D F → Finset Party → Moved → Moved
  | .inl (.inl (.fall i)), y, C, m => if y.isSome then next N o i C m else m
  | _, _, _, m => m
variable (o H') in
/-- The run with the offset in the message of h, beside the values that the other run moves. -/
def marked (x : Pads.Call T N F) (s : Stand τ × Moved) : PMF (x.Ans T N D F × Stand τ × Moved) :=
  (padded D Cover.fell H' x s.1).map fun r => (r.1, r.2, ghost N o x r.1 s.1.1.fallen s.2)
variable (N h o μ J) in
def Linked (s : Stand τ × Moved) (s' : Stand τ) : Prop := s.1.1 = plain s'.1 ∧ s'.1.moved = s.2 ∧ s'.1.adds = carrier N o ∧
  Near J μ (s'.1.round h) s'.1.fallen s.1.2 s'.2
theorem padded_eq (fell) (H : Host T N D F τ) (x) (s : Stand τ) : padded D fell H x s =
    (lawWith (pads H) (Pads.answer T N D F fell x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem covered_eq {k : Cover} {i : Party} {x : Padded} (e : x + (if i = h then o else 0) = k.adds k.fallen i) (n w m) :
    Pads.covered (plain k) i n (w + if n = 23 then x else 0) (if i = h then shifted o n m else m) = Pads.covered k i n w m := by
  have one : (if i = h then shifted o n m else m) = { m with padded := m.padded + if n = 23 then (if i = h then o else 0) else 0 } := by
    unfold shifted; split_ifs <;> first | rfl | rw [add_zero]
  rw [one]
  refine congrArg (fun y => ({ m with padded := y } : Keygen.Whole.Message)) ?_
  show m.padded + _ + (if _ then _ else if _ then (0, 0, 0, k.check i) else _ + if _ then 0 else 0) = _
  by_cases q : n = 23
  · subst q
    generalize (if i = h then o else 0) = y at e
    rw [← e]
    simp only [if_true, Nat.reduceEqDiff, or_self, if_false]
    abel_nf
  · rw [if_neg q, if_neg q, if_neg q, if_neg q, add_zero, add_zero]
include fits
theorem linked_step (x : Pads.Call T N F) {s s'} (flow : Flow N h o μ s.1.1.fallen s.2) (e : Linked N h o J μ s s') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Linked N h o J μ r.2 r'.2) 1 0 (marked o H' x s) (padded D (carry N o) H x s') := by
  obtain ⟨⟨_, s⟩, _⟩ := s; obtain ⟨k, s'⟩ := s'
  obtain ⟨rfl, rfl, adds, near⟩ := e
  dsimp only at flow adds near
  rw [marked, padded_eq, padded_eq, PMF.map_comp]
  refine Coupled.map ?_
  dsimp only [comp_apply]
  have still (x : Call T N F ⊕ Names) (a : ∀ i r O u, x ≠ .inl (.reply i r O u)) (b : ∀ i, x ≠ .inl (.fall i)) :
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Linked N h o J μ ((r.1.2, r.2), k.moved) (r'.1.2, r'.2)) 1 0
        (lawWith (pads H') ((·, plain k) <$> call (Sum.inl x)) s) (lawWith (pads H) ((·, k) <$> call (Sum.inl x)) s') := by
    rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
    exact Coupled.map ((call_near fits x a b near).mono (fun _ _ u => ⟨u.1, rfl, rfl, adds, u.2⟩) le_rfl le_rfl)
  rcases x with ((x | z | ⟨i, r, O, u⟩ | i) | σ) | z
  · exact still _ nofun nofun
  · exact still _ nofun nofun
  · simp only [Pads.answer]
    rw [show (plain k).view = k.view from rfl, show (plain k).round = k.round from rfl]
    rcases (k.view i).take (k.round i) r with _ | p
    · exact Coupled.pure ⟨rfl, rfl, rfl, adds, near⟩
    simp only [Option.elim_some]
    rw [lawWith_seq, lawWith_seq]
    refine bind_one (views_near fits p near) ?_
    rintro ⟨v, s⟩ ⟨_, s'⟩ ⟨rfl, near⟩
    rw [lawWith_seq, lawWith_seq]
    refine bind_one (total_near k i (k.round i + 1) v near) ?_
    rintro ⟨w₀, tb, t⟩ ⟨w, tb', t₀⟩ ⟨e₁, tabs, e₂, j⟩
    dsimp only at e₁ e₂ tabs j ⊢
    subst e₁ e₂
    have check : (w + if k.round i + 1 = 23 then signed N (μ - k.moved) i else 0).2.2.2 = w.2.2.2 := by
      split_ifs
      · exact (congrArg (_ + ·) (signed_check (fun p => sub_eq_zero.2 (flow.check p)) i)).trans (add_zero _)
      · rw [add_zero]
    rw [check, lawWith_map, lawWith_map, Pads.game, lawWith_call, lawWith_call, pads_left, pads_left]
    have law : H' (.inl (.reply i r O w.2.2.2)) t = (H (.inl (.reply i r O w.2.2.2)) t).map fun y =>
        (y.1.map fun m => if i = h then shifted o (k.round i + 1) m else m, y.2) := by
      by_cases q : i = h
      · subst q; simp only [if_true]; exact fits.own _ _ _ _ _ _ j
      · simp only [q, if_false, Option.map_id']
        exact (fits.same _ _ fun _ _ _ u => q (by cases u; rfl)).trans (PMF.map_id _).symm
    rw [law, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine map_same _ ?_
    rintro ⟨_ | m, t'⟩ hy <;> obtain ⟨a, b⟩ := fits.reply i r O _ _ _ _ j _ hy
    · exact ⟨rfl, rfl, rfl, adds, tabs, rfl, by simpa using b⟩
    refine ⟨congrArg some ?_, rfl, rfl, adds, tabs, rfl, ?_⟩
    · exact covered_eq ((flow.sums i (a rfl)).trans (congrFun₂ adds _ _).symm) ..
    · show J (update k.round i (k.round i + 1) h) k.fallen t'
      by_cases q : i = h
      · subst q; rw [update_self]; simpa using b
      · rw [update_of_ne (Ne.symm q)]; simpa [q] using b
  · obtain ⟨tb, t⟩ := s; obtain ⟨tb', _⟩ := s'
    obtain ⟨tabs, rfl, j⟩ := near
    simp only [Pads.answer]
    rw [lawWith_map, lawWith_map, Pads.game, lawWith_call, lawWith_call, pads_left, pads_left, fits.same (.inl (.fall i)) _ nofun,
      PMF.map_comp, PMF.map_comp]
    refine map_same _ ?_
    rintro ⟨_ | y, t'⟩ hy <;> obtain ⟨-, b⟩ := fits.fall i _ _ _ j _ hy
    exacts [⟨rfl, rfl, rfl, adds, tabs, rfl, b⟩, ⟨rfl, rfl, rfl, adds, tabs, rfl, b⟩]
  · exact still _ nofun nofun
  · simp only [Pads.answer]
    rw [show (plain k).fallen = k.fallen from rfl]
    split_ifs with q
    swap
    · exact Coupled.pure ⟨rfl, rfl, rfl, adds, near⟩
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ((pad_near k z near).mono (fun _ _ u => ⟨congrArg some (u.1.trans ?_), rfl, rfl, adds, u.2⟩) le_rfl le_rfl)
    rw [shift, Pi.sub_apply, flow.shown _ q, sub_self, ite_self, add_zero]
end Graupel.Adaptive.Keygen.Back.Gather.Carry
