import Pingo.Robust.Proof.Owner.Unshown

/-! # Lemma O (b): the protocol and the simulator, call by call

Given the view and what the simulator keeps, the polynomials of blinds and masks are independent. A blind of a summary with no showing has its first
distribution. A mask is uniform given its corrupt points and, once it is read, its value at 0. A showing fixes its blind and its mask. -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Common.Subgaussian Seeds Robust.Owner Seeds.Proof Setting
open scoped Polynomial ENNReal

/-- The tape splits into a draw that fixes the answer and a tape given this draw. -/
lemma step_split {Q Ω ρ τ β Y : Type} {R : Q → Type} {h : (x : Q) → Ω → ρ → R x × ρ} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Fit : ρ → τ → PMF Ω → Prop} {x : Q} {r : ρ} {t : τ} (l : PMF Y) (next : Y → PMF Ω) (a : Y → R x) (r' : Y → ρ) (t' : Y → τ)
    (e : ∀ y ∈ l.support, ∀ ω ∈ (next y).support, h x ω r = (a y, r' y)) (e' : h' x t = l.map fun y => (a y, t' y))
    (f : ∀ y ∈ l.support, Fit (r' y) (t' y) (next y)) : Step h h' Fit β x r t (l.bind next) 0 := by
  intro Φ Ψ ε H
  rw [e', PMF.bind_map, PMF.bind_bind, zero_add]
  refine (excess_bind_right _ _ _).trans (mean_le _ fun y hy => ?_)
  rw [Common.bind_congr_support (next y) (g := Φ (a y) (r' y)) fun ω hω => by rw [e y hy ω hω]]
  exact H _ _ _ _ (f y hy)

variable {W M F α β : Type} {n d : ℕ} [Field F] [Fintype F] (S : Setting W M F n d) (π : Places n F)

/-- The coefficients of a blind or mask other than the constant one, given its value `v` at 0. -/
def others (u : W ⊕ M) (v : F) : PMF (Fin d → F) := throughZero π d S.corrupt (S.seen π u · - v)

/-- What a showing has fixed: the blind, the mask, and the point that each place tests. -/
def Fixed (l : W ⊕ M → PMF F[X]) (w : W) (s : Scene M F) (k : Shown M F d) : Prop :=
  ∃ Γ g, l (.inl w) = .pure Γ ∧ l (.inr s.mask) = .pure g ∧ ∀ j χ,
    χ * (checkOf g s).eval (π.x j) + Γ.eval (π.x j) = zeroed π k.sent j + (χ - k.χ) * zeroed π k.spare j + k.g

/-- The distributions `l` of the polynomials fit the record `r` of the protocol and the book `b` of the simulator. -/
structure Fits (r : W → Option (Scene M F)) (b : (M → Option F) × (W → Option (Shown M F d))) (l : W ⊕ M → PMF F[X]) : Prop where
  masks : ∀ w, (b.2 w).map (·.mask) = (r w).map (·.mask)
  blind : ∀ w, r w = none → l (.inl w) = first S π id (.inl w)
  free : ∀ m, S.owner (.inr m) ∉ S.corrupt → (∀ w, (r w).map (·.mask) ≠ some m) →
    l (.inr m) = (S.drawn b.1 m).bind fun v => (others S π (.inr m) v).map (whole v)
  settled : ∀ m, (S.owner (.inr m) ∈ S.corrupt ∨ ∃ w, (r w).map (·.mask) = some m) →
    ∃ v, S.drawn b.1 m = .pure v ∧ ∀ g ∈ (l (.inr m)).support, g.eval 0 = v
  shown : ∀ w s, r w = some s → ∃ k, b.2 w = some k ∧ Fixed π l w s k

variable [Fintype W] [Fintype M]
/-- The relation along a run. -/
def Fit (r : (W → Option (Scene M F)) × Prop) (b : (M → Option F) × (W → Option (Shown M F d))) (μ : PMF (W ⊕ M → F[X])) : Prop :=
  ∃ l, μ = Subgaussian.pi l ∧ Fits S π r.1 b l

variable {S π} {r : (W → Option (Scene M F)) × Prop} {b : (M → Option F) × (W → Option (Shown M F d))} {l : W ⊕ M → PMF F[X]}

omit [Fintype W] [Fintype M] in
lemma drawn_other {m m' : M} (h : m' ≠ m) (v : M → Option F) (x : Option F) : S.drawn (update v m x) m' = S.drawn v m' := by
  simp only [drawn, update_of_ne h]

omit [Fintype W] [Fintype M] in
lemma drawn_self {m : M} (h : S.owner (.inr m) ∉ S.corrupt) (v : M → Option F) (x : F) :
    S.drawn (update v m (some x)) m = .pure x := by
  simp only [drawn, if_neg h, update_self, Option.elim_some]
  rfl

omit [Fintype W] [Fintype M] in
lemma drawn_again {m : M} {v : M → Option F} {x : F} (h : S.drawn v m = .pure x) : S.drawn (update v m (some x)) = S.drawn v := by
  funext m'
  by_cases c : m' = m
  · subst c
    by_cases o : S.owner (.inr m') ∈ S.corrupt
    · simp only [drawn, if_pos o]
    · rw [drawn_self o, h]
  · exact drawn_other c _ _

lemma step_value (h : Fits S π r.1 b l) (m : M) :
    Step (fun x P r => stepOf S π P x r) (S.simulate π) (Fit S π) β (.value m) r b (Subgaussian.pi l) 0 := by
  by_cases c : S.owner (.inr m) ∈ S.corrupt ∨ ∃ w, (r.1 w).map (·.mask) = some m
  · obtain ⟨v, e, k⟩ := h.settled m c
    refine Step.same (a := v) (r' := r) (t' := (update b.1 m (some v), b.2))
      (fun P hP => Prod.ext (k _ (mem_pi hP _)) rfl) (by simp only [simulate, e, PMF.pure_map])
      ⟨l, rfl, h.masks, h.blind, ?_, ?_, h.shown⟩
    · simpa only [drawn_again e] using h.free
    · simpa only [drawn_again e] using h.settled
  obtain ⟨o, u⟩ := not_or.1 c
  have split : Subgaussian.pi l = (S.drawn b.1 m).bind fun v =>
      Subgaussian.pi (update l (.inr m) ((others S π (.inr m) v).map (whole v))) := by
    conv_lhs => rw [← update_eq_self (.inr m) l, h.free m o (not_exists.1 u), pi_update, PMF.bind_bind]
    simp only [pi_update]
  rw [split]
  refine step_split _ _ id (fun _ => r) (fun v => (update b.1 m (some v), b.2)) (fun v _ P hP => Prod.ext ?_ rfl) rfl
    fun v _ => ⟨_, rfl, h.masks, fun w z => (update_of_ne Sum.inl_ne_inr _ _).trans (h.blind w z), fun m' o' u' => ?_,
      fun m' c' => ?_, fun w s z => ?_⟩
  · have := mem_pi hP (.inr m)
    rw [update_self, PMF.mem_support_map_iff] at this
    obtain ⟨a, -, e⟩ := this
    exact (congrArg (Polynomial.eval 0) e).symm.trans (whole_zero v a)
  · by_cases q : m' = m
    · rw [q, update_self, drawn_self o, PMF.pure_bind]
    · rw [update_of_ne (by simpa using q), drawn_other q, h.free m' o' u']
  · have q : m' ≠ m := by rintro rfl; exact c c'
    rw [update_of_ne (by simpa using q), drawn_other q]
    exact h.settled m' c'
  · obtain ⟨k, a, Γ, g, e₁, e₂, e₃⟩ := h.shown w s z
    have q : s.mask ≠ m := fun q => u ⟨w, by simp [z, q]⟩
    exact ⟨k, a, Γ, g, (update_of_ne Sum.inl_ne_inr _ _).trans e₁, (update_of_ne (by simpa using q) _ _).trans e₂, e₃⟩

omit [Fintype F] [Fintype W] [Fintype M] in
lemma check_whole {s : Scene M F} (h : s.rest.degree ≤ d) (z : s.rest.eval 0 = 0) (v : F) (a : Fin d → F) :
    checkOf (whole v a) s = whole 0 (upper d s.rest + s.weight • a) := by
  conv_lhs => rw [checkOf, ← whole_upper h, z, whole_zero]
  simp only [whole, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

lemma step_show (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (h : Fits S π r.1 b l) (w : W) (s : Scene M F) (χ : F → F) :
    Step (fun x P r => stepOf S π P x r) (S.simulate π) (Fit S π) β (.show w s χ) r b (Subgaussian.pi l) 0 := by
  have same : (fun w => (b.2 w).map (·.mask)) = fun w => (r.1 w).map (·.mask) := funext h.masks
  by_cases c : S.Shows (fun w => (r.1 w).map (·.mask)) w s
  swap
  · exact Step.same (a := none) (fun P _ => if_neg c) (by simp only [simulate, same, if_neg c]; rfl) ⟨l, rfl, h⟩
  obtain ⟨o, z, o', u, hw, hd, h0⟩ := id c
  have z : r.1 w = none := by simpa using z
  have om : S.owner (.inr s.mask) ∉ S.corrupt := o' ▸ o
  let L : PMF ((F × (Fin d → F)) × F × (Fin d → F)) := (S.drawn b.1 s.mask).bind fun v => (others S π (.inr s.mask) v).bind fun a' =>
    (unif F).bind fun g => (others S π (.inl w) g).map fun a => ((v, a'), g, a)
  let next (y : (F × (Fin d → F)) × F × (Fin d → F)) : W ⊕ M → PMF F[X] :=
    update (update l (.inr s.mask) (.pure (whole y.1.1 y.1.2))) (.inl w) (.pure (whole y.2.1 y.2.2))
  let spare (a : Fin d → F) := upper d s.rest + s.weight • a
  have split : Subgaussian.pi l = L.bind fun y => Subgaussian.pi (next y) := by
    rw [pi_first l (.inr s.mask), h.free _ om u]
    simp only [L, PMF.bind_bind, PMF.bind_map, comp_def]
    congr; funext v; congr; funext a'
    rw [pi_first _ (.inl w), update_of_ne Sum.inl_ne_inr, h.blind w z, show first S π id (.inl w) = _ from blinds_poly π o hC hn _]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    rfl
  rw [split]
  refine step_split L _ (fun y => some (y.2.1, χ y.2.1 • spare y.1.2 + y.2.2)) (fun _ => (update r.1 w (some s), r.2))
    (fun y => (update b.1 s.mask (some y.1.1), update b.2 w (some ⟨s.mask, y.2.1, χ y.2.1, χ y.2.1 • spare y.1.2 + y.2.2, spare y.1.2⟩)))
    (fun y _ P hP => ?_) ?_ fun y _ => ⟨next y, rfl, fun w' => ?_, fun w' q => ?_, fun m o₁ u₁ => ?_, fun m c₁ => ?_, fun w' s' q => ?_⟩
  · have e₁ : P (.inl w) = whole y.2.1 y.2.2 := by simpa [next] using mem_pi hP (.inl w)
    have e₂ : P (.inr s.mask) = whole y.1.1 y.1.2 := by simpa [next] using mem_pi hP (.inr s.mask)
    simp only [stepOf, if_pos c, e₁, e₂, whole_zero, check_whole hd h0, upper_add, upper_mul, upper_whole, spare]
  · refine ext_mean fun φ => ?_
    simp only [simulate, same, if_pos c, L, mean_bind', mean_pure', mean_bind, mean_map]
    refine mean_congr _ fun v _ => ?_
    rw [← throughZero_map π (upper d s.rest) hw (y := (S.seen π (.inr s.mask) · - v))
      fun j _ => by rw [zeroed_upper π hd, h0, sub_zero]]
    simp only [mean_map]
    rw [mean_congr _ fun g _ => mean_comm _ _ _, mean_comm]
    refine mean_congr _ fun a' ha' => mean_congr _ fun g _ => ?_
    rw [← throughZero_map π (χ g • spare a') one_ne_zero (y := (S.seen π (.inl w) · - g)) fun j hj => by
      rw [zeroed_smul, zeroed_add, zeroed_smul, zeroed_upper π hd, h0, throughZero_passes π hC ha' j hj]; ring, mean_map]
    simp only [one_smul]
    rfl
  · by_cases q : w' = w <;> simp [q, h.masks]
  · have ne : w' ≠ w := by rintro rfl; simp at q
    simp only [update_of_ne ne] at q
    rw [← h.blind w' q]
    simp [next, ne]
  · have ne : m ≠ s.mask := fun q => u₁ w (by simp [q])
    rw [drawn_other ne, ← h.free m o₁ fun w' q => u₁ w' (by simpa only [update_of_ne (show w' ≠ w by rintro rfl; simp [z] at q)] using q)]
    simp [next, ne]
  · by_cases q : m = s.mask
    · exact ⟨y.1.1, by rw [q]; exact drawn_self om _ _, fun g hg => by rw [show g = whole y.1.1 y.1.2 by simpa [next, q] using hg, whole_zero]⟩
    · rw [drawn_other q, show next y (.inr m) = l (.inr m) by simp [next, q]]
      refine h.settled m (c₁.imp_right fun ⟨w', e⟩ => ⟨w', ?_⟩)
      have ne : w' ≠ w := by rintro rfl; exact q (by simpa [eq_comm] using e)
      simpa only [update_of_ne ne] using e
  · by_cases ne : w' = w
    · subst ne
      obtain rfl : s = s' := by simpa using q
      refine ⟨_, update_self w' _ b.2, whole y.2.1 y.2.2, whole y.1.1 y.1.2, by simp [next], by simp [next], fun j x => ?_⟩
      simp only [check_whole hd h0, whole_at, zeroed_add, zeroed_smul, spare]
      ring
    · simp only [update_of_ne ne] at q ⊢
      obtain ⟨k, a, Γ, g, e₁, e₂, e₃⟩ := h.shown w' s' q
      have : s'.mask ≠ s.mask := fun e => u w' (by simp [q, e])
      exact ⟨k, a, Γ, g, by simpa [next, ne] using e₁, by simpa [next, this] using e₂, e₃⟩

lemma step_test (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (h : Fits S π r.1 b l) (j : Fin n) (x : Fin n → Option (Item W M F)) (y : F) :
    Step (fun x P r => stepOf S π P x r) (S.simulate π) (Fit S π) β (.test j x y) r b (Subgaussian.pi l)
      (if ∃ p, ∃ i ∈ x p, r.1 i.sm = none then (Fintype.card F : ℝ≥0∞)⁻¹ else 0) := by
  have non (w) : b.2 w = none ↔ r.1 w = none := by simpa using congrArg (· = none) (h.masks w)
  split_ifs with c
  · refine Step.of_bad (a := False) (r' := r) (t' := b) _ (guess_le π id hC hn (fun x => by simp [piece, PMF.map_id]) h.blind (j := j) y c)
      (fun P _ z => by simp only [stepOf, eq_false z, false_and, or_false]) ?_ ⟨l, rfl, h⟩
    obtain ⟨p, i, hi, z⟩ := c
    exact congrArg (fun a : Prop => PMF.pure (a, b)) (eq_false fun q => q.2.1 p i hi ((non _).2 z))
  · refine Step.same (r' := r) (fun P hP => ?_) rfl ⟨l, rfl, h⟩
    simp only [stepOf, eq_false c, and_false, or_false]
    refine Prod.ext (propext (and_congr_right fun _ => ?_)) rfl
    rw [and_iff_right fun p i hi z => c ⟨p, i, hi, (non _).1 z⟩]
    refine Eq.congr_right (sum_congr rfl fun p _ => ?_)
    cases hx : x p with
    | none => exact (rfl : (0 : F) = 0)
    | some i =>
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 fun z => c ⟨p, i, hx, z⟩
      obtain ⟨k, a, Γ, g, e₁, e₂, e₃⟩ := h.shown _ s hs
      have a₁ : P (.inl i.sm) = Γ := by simpa [e₁] using mem_pi hP (.inl i.sm)
      have a₂ : P (.inr s.mask) = g := by simpa [e₂] using mem_pi hP (.inr s.mask)
      simp only [Option.elim_some, termOf, hs, a, a₁, a₂, e₃]

omit [Fintype W] [Fintype M] in
lemma fits_start (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) : Fits S π (fun _ => none) (fun _ => none, fun _ => none) (first S π id) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun m o _ => ?_, fun m c => ?_, nofun⟩
  · rw [drawn, if_neg o]
    exact blinds_poly π o hC hn _
  · have o := c.resolve_right nofun
    refine ⟨_, if_pos o, fun g hg => ?_⟩
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hg
    rw [eval_poly_zero]
    exact congrArg value (without_congr fun _ hU => if_neg (not_hidden o hU))

theorem hides : Hides := by
  intro n d W M F α _ _ _ _ π S A m hC hn hm
  have := excess_run (h := fun x P r => stepOf S π P x r) (h' := S.simulate π) (Fit := Fit S π) (p := fun _ => false)
    (q := Call.tests) (δ := 0) (γ := (Fintype.card F : ℝ≥0∞)⁻¹) (fun x r b μ ⟨l, e, h⟩ => by
      subst e
      cases x with
      | value m => exact (step_value h m).mono zero_le
      | «show» w s χ => exact (step_show hC hn h w s χ).mono zero_le
      | test j x y => exact (step_test hC hn h j x y).mono (by split_ifs <;> simp [Call.tests]))
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A 0 m (calls_false A) hm (fun _ => none, False) _ _ ⟨_, rfl, fits_start hC hn⟩
  rw [← real_run S π id A fun a _ => a, mul_zero, zero_add] at this
  refine (statDist_le_toReal (ENNReal.mul_ne_top (by simp) (by simp)) (le_of_eq_of_le ?_ this)).trans (by simp [div_eq_mul_inv])
  congr 1
  exact PMF.pure_bind _ _

theorem readsCorrupt : ReadsCorrupt := by
  intro n d W M F _ _ π S w s E χ b h h'
  have e (y y' : Fin n → F) (q : ∀ j ∈ S.corrupt, y j = y' j) : throughZero π d S.corrupt y = throughZero π d S.corrupt y' :=
    congrArg (given _) (funext fun a => propext (forall₂_congr fun j hj => by rw [q j hj]))
  simp only [simulate]
  refine if_congr (by simp only [Shows, h']) ?_ rfl
  congr; funext v; congr; funext g
  rw [e _ _ fun j hj => by rw [h j hj], e (fun j => E.eval (π.x j) + _) _ fun j hj => by rw [h j hj]]

end Pingo.Robust.Proof.Owner
