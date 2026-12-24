import LowerBounds.Votes.Proof.Voters
import LowerBounds.Votes.Witness.Linear
import LowerBounds.Votes.Witness.Lasting
/-! # Witnesses and controls for new voters -/
noncomputable section
namespace LowerBounds.Votes.Voters
open Classical Finset Common LowerBounds.Entropy LowerBounds.Copies
open scoped ENNReal Polynomial

/-! ## Keeping the old voters -/

/-- A committee of 25 in which `k` parties leave and `k` join, with no fault so far. -/
def swap (k : ℕ) : Change ℕ := ⟨range 25, Ico k (25 + k), ∅, ∅, by simp, by simp⟩

/-- At 25 parties and 8 faults, one leaver lets the chain halt. -/
theorem one_leaver : ∃ stop ⊆ (swap 1).old, Halts (swap 1).old stop 8 ∧ #((swap 1).faults stop) ≤ 8 := by
  refine (keep_holds ℕ (swap 1) 8 8 (by simp [swap]) (by simp [swap, Change.faults])).2 ?_
  have : 0 < #((swap 1).old \ (swap 1).new) := card_pos.2 ⟨0, by simp [swap]⟩
  simp only [swap, card_empty] at this ⊢
  omega

/-- **Control.** With no leaver, it does not. -/
theorem no_leaver : ¬ ∃ stop ⊆ (swap 0).old, Halts (swap 0).old stop 8 ∧ #((swap 0).faults stop) ≤ 8 := fun h => by
  have := (keep_holds ℕ (swap 0) 8 8 (by simp [swap]) (by simp [swap, Change.faults])).1 h
  have e : (swap 0).old \ (swap 0).new = ∅ := sdiff_eq_empty_iff_subset.2 fun x hx =>
    mem_Ico.2 ⟨Nat.zero_le x, mem_range.1 hx⟩
  rw [e, card_empty] at this
  omega

/-- **Control.** If the bound on faults follows the committee that is kept, it has a quorum. -/
theorem kept_runs {P : Type} [DecidableEq P] (old stop : Finset P) (f₀ : ℕ) (h : #stop ≤ f₀) : ¬ Halts old stop f₀ := by
  have := le_card_sdiff stop old
  unfold Halts; omega

/-! ## Dealing earlier -/

/-- A seed of one bit keeps its bit beside a late voter that shows its coin. -/
theorem late_witness :
    Hc (fun _ : Bool × Bool => (1 / 2 * (1 / 2) : ℝ)) Prod.fst (fun p => (((), ()), p.2)) = Real.log 2 := by
  simp [Hc, H, pa, mass, Fintype.sum_prod_type]
  simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Real.log_div, Real.log_inv, Lasting.log_quarter]
  try ring

/-- **Control.** Let the public data read the voter's coin itself, as when the dealer shares a pad with it. Then the vote
opens a seed that was hidden. -/
theorem early_control :
    Hc (fun _ : Bool × Bool => (1 / 4 : ℝ)) Prod.fst (fun p => (((), xor p.1 p.2), p.2)) = 0 ∧
    Hc (fun _ : Bool × Bool => (1 / 4 : ℝ)) Prod.fst (fun p => ((), xor p.1 p.2)) = Real.log 2 :=
  ⟨Hc_eq_zero_of_det ⟨fun _ => by norm_num, by norm_num⟩ (by unfold Det; decide), Lasting.witness.2.2.1⟩

/-- Over a field with more than `n` elements, any `T` points open a polynomial of degree below `T`, and as a control no
smaller set does. -/
theorem points_witness (F : Type) [Field F] [Fintype F] (n T : ℕ) (hn : n < Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ ∀ Q, Opens α T Q ↔ T ≤ #Q := by
  obtain ⟨α, hα, h0⟩ := Linear.exists_points hn
  exact ⟨α, hα, h0, fun Q => ⟨fun h => not_lt.1 fun h' => not_opens h0 h' h, opens_of_le hα⟩⟩

/-! ## Surviving a restart

A small ideal form of the dealing. Pads and masks are uniform, the pads of a base fix a polynomial, and the seed is its
value at 0. Each honest process echoes once, and a process that restarts from its disk has forgotten that it did. The
process of a branch stands for the committee's openings: the coin, the check values and the offsets between points and
pads. It names both possible openings, and only the one that `read` returns counts as opened, so the toy is an ideal
object and no protocol. A decision is held once `f + 1` honest parties have echoed. The coin holds a late party's part
exactly when that party has run on the branch. -/
section Toy
variable {G F : Type} [Fintype G] [Field F] [Fintype F] {N : ℕ} (α : Fin N → F) (base early : Finset (Fin N)) (f : ℕ)

/-- Pads, masks, the coin, and the late party's part of it. -/
abbrev Draw (F : Type) [Field F] (N : ℕ) := (Fin N → F) × (Fin N → F) × F × Fˣ
/-- The coin, the check values and the offsets. -/
abbrev Shown (F : Type) (N : ℕ) := F × (Fin N → F) × (Fin N → F)

/-- What opens on the branch `b`. -/
def shown (ω : Draw F N) (b : Bool) : Shown F N :=
  let Δ := ω.2.2.1 + if b then (ω.2.2.2 : F) else 0
  (Δ, fun k => ω.2.1 k + Δ * ω.1 k, fun k => (Lagrange.interpolate base α ω.1).eval (α k) - ω.1 k)

/-- The processes take one step each. -/
def turn (t : ℕ) : Lives G := if h : t < Fintype.card (Lives G) then (Fintype.equivFin _).symm ⟨t, h⟩ else .inr false

/-- A process speaks when it is asked for the first time. -/
def once {ι : Type} (who : ℕ → ι) (V : Type) : Net ι (V × Bool) Bool (Option V) :=
  ⟨who, fun _ s ask => pure ((s.1, s.2 || ask), if ask && !s.2 then some s.1 else none)⟩

theorem run_once {ι V : Type} (who : ℕ → ι) (c : ℕ) (hw : ∀ s < c, ∀ t < c, who s = who t → s = t) (v : ι → V)
    (A : List (Option V) → Bool) (a : ℕ → Bool) (hA : ∀ h, A h = a h.length) (m : ℕ) (x : ι → V × Bool)
    (l : List (Option V)) (hm : l.length + m ≤ c) (hx : ∀ t, l.length ≤ t → t < l.length + m → x (who t) = (v (who t), false)) :
    ((once who V).run A m (x, l)).map Prod.snd =
      pure (l ++ (List.range' l.length m).map fun t => if a t then some (v (who t)) else none) := by
  induction m generalizing x l with
  | zero => simp [Net.run, PMF.pure_map, pure]
  | succ m ih =>
    have e : (once who V).tick A (x, l) = PMF.pure (Function.update x (who l.length) (v (who l.length), a l.length),
        l ++ [if a l.length then some (v (who l.length)) else none]) := by
      simp [Net.tick, once, hx l.length le_rfl (by omega), hA, pure, PMF.pure_map]
    rw [Net.run, e, PMF.pure_bind, ih]
    · simp [List.range'_succ]
    · rw [List.length_append, List.length_singleton]; omega
    · intro t h1 h2
      rw [List.length_append, List.length_singleton] at h1 h2
      rw [Function.update_of_ne fun h => by have := hw _ (by omega) _ (by omega) h; omega, hx t (by omega) (by omega)]

variable (late : G)

/-- What a process says when it is first asked. -/
def speech (ω : Draw F N) : Lives G → G ⊕ (Bool → Shown F N)
  | .inl (x, _) => .inl x
  | .inr _ => .inr (shown α base ω)

/-- An ideal dealing: the coin holds the late party's part exactly when that party has taken part on the branch. -/
def toy : Dealing (Draw F N) Unit G ((G ⊕ (Bool → Shown F N)) × Bool) Bool (Option (G ⊕ (Bool → Shown F N))) F F (Fin N)
    (Shown F N) F where
  start := unif _
  net := once turn _
  first ω p := (speech α base ω p, false)
  record _ := ()
  pad ω := ω.1
  mask ω := ω.2.1
  early := early
  read _ _ l := if h : f < #{x : G | some (some (.inl x)) ∈ l} ∧ ∃ d, some (some (.inr d)) ∈ l then
    some (h.2.choose (decide (some (some (.inl late)) ∈ l))) else none
  coin d := d.1
  check d := d.2.1
  seed ω _ := (Lagrange.interpolate base α ω.1).eval 0
  opens d Q x := (Lagrange.interpolate Q α fun k => if h : k ∈ Q then x ⟨k, h⟩ + d.2.2 k else 0).eval 0

theorem toy_held (U : Set (Lives G)) (b : Bool) (hb : .inr b ∈ U) (ω : Draw F N) :
    (toy α base early f late).held false (Fintype.card (Lives G)) U (fun _ _ => true) b ω =
      pure (if f < #{x : G | ∃ r, .inl (x, r) ∈ U} then some (shown α base ω (decide (∃ r, .inl (late, r) ∈ U))) else none) := by
  have h0 : ∀ t j, (Prepared.sets U ∅).world t j = (Prepared.sets U ∅).world t (.inr b) ↔ j ∈ U := fun t j => by
    by_cases hj : j ∈ U <;> simp [Prepared.sets, hb, hj]
  have e := run_once (turn (G := G)) (Fintype.card (Lives G)) (fun s hs t ht h => by
    simpa only [turn, dif_pos hs, dif_pos ht, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] using h) (speech α base ω)
    ((Prepared.sets U ∅).alone turn (fun _ _ => true) false (.inr b))
    (fun t => decide (turn t ∈ U)) (fun h => by simp [Worlds.alone, h0]) (Fintype.card (Lives G))
    (fun p => (speech α base ω p, false)) [] (by simp) fun _ _ _ => rfl
  have e' := congrArg (PMF.map fun l => (toy (G := G) α base early f late).read () b ((Prepared.sets U ∅).heard turn (.inr b) l)) e
  rw [PMF.map_comp] at e'
  refine e'.trans ?_
  simp only [pure, PMF.pure_map, List.nil_append, List.length_nil]
  congr 1
  generalize hl : Worlds.heard _ _ _ _ = l
  have mem : ∀ o, some (some o) ∈ l ↔ ∃ p ∈ U, speech α base ω p = o := fun o => by
    simp only [← hl, Worlds.heard, List.mem_mapIdx, h0, List.length_map, List.length_range', List.getElem_map,
      List.getElem_range']
    constructor
    · rintro ⟨t, -, h⟩
      by_cases ht : turn t ∈ U
      · exact ⟨_, ht, by simpa [ht] using h⟩
      · simp [ht] at h
    · rintro ⟨p, hp, rfl⟩
      have : turn (Fintype.equivFin _ p : ℕ) = p := by
        rw [turn, dif_pos (Fin.is_lt _)]; exact Equiv.symm_apply_apply _ p
      exact ⟨Fintype.equivFin _ p, Fin.is_lt _, by simp [this, hp]⟩
  have m1 : ∀ x, some (some (Sum.inl x)) ∈ l ↔ ∃ r, .inl (x, r) ∈ U := fun x => by
    simp [mem, speech]
  have m2 : ∀ d, some (some (Sum.inr d)) ∈ l ↔ d = shown α base ω := fun d => by
    rw [mem]
    constructor
    · rintro ⟨(⟨x, r⟩ | c), -, h⟩
      · simp [speech] at h
      · simpa [speech, eq_comm] using h
    · rintro rfl; exact ⟨_, hb, rfl⟩
  have hc : ∀ h : ∃ d, some (some (Sum.inr d)) ∈ l, h.choose = shown α base ω := fun h => (m2 _).1 h.choose_spec
  simp only [toy, hc]
  simp [m1, m2]

theorem toy_fits (hα : Function.Injective α) (ω : Draw F N) (b : Bool) :
    (toy α base early f late).Fits #base ω (shown α base ω b) := by
  refine ⟨fun k _ => rfl, fun Q _ hQ => ?_⟩
  refine congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate_of_eval_eq _ hα.injOn ?_ fun k hk => ?_).symm
  · rw [hQ]; exact Lagrange.degree_interpolate_lt _ hα.injOn
  · simp only [toy, shown, dif_pos hk]; ring

theorem toy_ends (hα : Function.Injective α) (hG : Fintype.card G = 2 * f + 1) (D A : Finset G) (b : Bool) (hA : #A ≤ f) :
    (toy α base early f late).Ends false (Fintype.card (Lives G)) (running D A b) (fun _ _ => true) b #base fun _ => 1 :=
  fun ω => by
    have : f < #{x : G | ∃ r, .inl (x, r) ∈ running D A b} := by
      refine lt_of_lt_of_le (show f < #Aᶜ by rw [card_compl]; omega) (card_le_card fun x hx => ?_)
      by_cases h : x ∈ D <;> simp_all [running]
    rw [toy_held _ _ _ _ _ (running D A b) b rfl, if_pos this]
    refine ⟨by simp [pure], fun d hd => ?_⟩
    cases (PMF.mem_support_pure_iff _ _).1 hd
    exact toy_fits α base early f late hα ω _

/-- When the late party is silent on the first branch alone, the clash is 0. -/
theorem toy_clash (D A A' : Finset G) (h1 : late ∈ A) (h2 : late ∉ D) (h3 : late ∉ A') :
    (toy α base early f late).clash false (Fintype.card (Lives G))
    (running D A false) (running ∅ A' true) (fun _ _ => true) (fun _ _ => true) = 0 := by
  rw [Dealing.clash, ← mean_const (toy (G := G) α base early f late).start 0]
  congr 1
  funext ω
  rw [toy_held _ _ _ _ _ (running D A false) false rfl, toy_held _ _ _ _ _ (running ∅ A' true) true rfl]
  simp only [both, pure, PMF.pure_map, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  refine if_neg ?_
  rintro ⟨d, d', h, hu⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
  split_ifs at e1 e2
  cases e1
  cases e2
  exact hu (by simp [toy, shown, running, h1, h2, h3])
/-- **Control.** If the copied party is the late one, the two coins are equal. -/
theorem toy_clash_copy (hG : Fintype.card G = 2 * f + 1) (A A' : Finset G) (hA : #A ≤ f) (hA' : #A' ≤ f) (h3 : late ∉ A') :
    (toy α base early f late).clash false (Fintype.card (Lives G))
    (running {late} A false) (running ∅ A' true) (fun _ _ => true) (fun _ _ => true) = 1 := by
  have c : ∀ (D A : Finset G) b, #A ≤ f → f < #{x : G | ∃ r, .inl (x, r) ∈ running D A b} := fun D A b hA => by
    refine lt_of_lt_of_le (show f < #Aᶜ by rw [card_compl]; omega) (card_le_card fun x hx => ?_)
    by_cases h : x ∈ D <;> simp_all [running]
  rw [Dealing.clash, ← mean_const (toy (G := G) α base early f late).start 1]
  congr 1
  funext ω
  rw [toy_held _ _ _ _ _ (running {late} A false) false rfl, toy_held _ _ _ _ _ (running ∅ A' true) true rfl,
    if_pos (c _ _ _ hA), if_pos (c _ _ _ hA')]
  simp only [both, pure, PMF.pure_map, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  refine if_pos ⟨_, _, rfl, ?_⟩
  simp [toy, shown, running, h3]

end Toy

/-- **The premises can be met.** At `N = 3f + 1`, with all parties but one early, the toy ends for certain beside one restart
and `f` silent parties. If any honest party `x` but the late one is copied, two branches share no process and have the late one
silent on the first alone. There the coins differ, so one copy of a disk opens the seed for certain. -/
theorem restart_witness (F : Type) [Field F] [Fintype F] (f : ℕ) (hf : 1 ≤ f) (hF : 3 * f + 1 < Fintype.card F)
    (late x : Fin (2 * f + 1)) (hx : x ≠ late) :
    ∃ (α : Fin (3 * f + 1) → F) (base : Finset (Fin (3 * f + 1))) (n : ℕ), Function.Injective α ∧ #base = 2 * f + 1 ∧
      let E := toy α base (univ.erase 0) f late
      (∀ D A b, #D ≤ 1 → #A ≤ f → E.Ends false n (running D A b) (fun _ _ => true) b (2 * f + 1) fun _ => 1) ∧
      ∃ A A' Q, late ∈ A ∧ late ∉ A' ∧ #A ≤ f ∧ #A' ≤ f ∧ Q ⊆ E.early ∧ #Q = 2 * f + 1 ∧
        Disjoint (running {x} A false) (running ∅ A' true) ∧
        E.clash false n (running {x} A false) (running ∅ A' true) (fun _ _ => true) (fun _ _ => true) = 0 ∧
        1 ≤ E.win n (running {x} A false) (running ∅ A' true) (fun _ _ => true) (fun _ _ => true) Q := by
  obtain ⟨α, hα, -⟩ := Linear.exists_points hF
  obtain ⟨base, -, hb⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := 2 * f + 1) (by simp; omega)
  refine ⟨α, base, Fintype.card (Lives (Fin (2 * f + 1))), hα, hb, ?_⟩
  intro E
  have h1 : 2 * f + 1 ≤ #E.early := by simp [E, toy]; omega
  have h2 : ∀ D A b, #D ≤ 1 → #A ≤ f → E.Ends false _ (running D A b) (fun _ _ => true) b (2 * f + 1) fun _ => 1 :=
    fun D A b _ hA => hb ▸ toy_ends α base _ f late hα (by simp) D A b hA
  have hT := restart_holds _ _ _ _ _ _ _ _ _ _ _ E (fun _ _ _ _ _ => true) false _ f _ _ h2
  obtain ⟨A, A', a1, a2, hA, hA', hd⟩ := hT.2 (by simp) x late hx
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq h1
  have h := hT.1 {x} A A' Q (by simp) hA hA' hd hQ hc
  have h0 := toy_clash α base (univ.erase 0) f late {x} A A' a1 (by simpa using hx.symm) a2
  rw [h0, mean_const, one_pow, add_zero] at h
  exact ⟨h2, A, A', Q, a1, a2, hA, hA', hQ, hc, hd, h0, h⟩

/-- **Control.** With no restart, two branches that each miss at most `f` of `2f + 1` honest parties share a process. -/
theorem restart_needed {G : Type} [Fintype G] (f : ℕ) (hG : Fintype.card G = 2 * f + 1) (A A' : Finset G) (h : #A ≤ f)
    (h' : #A' ≤ f) : ¬ Disjoint (running ∅ A false) (running ∅ A' true) := fun hd => by
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(A ∪ A')ᶜ by have := card_union_le A A'; rw [card_compl]; omega)
  simp only [mem_compl, mem_union, not_or] at hx
  have h1 : (.inl (x, false) : Lives G) ∈ running ∅ A false := ⟨notMem_empty x, hx.1⟩
  exact Set.disjoint_left.1 hd h1 ⟨notMem_empty x, hx.2⟩

/-- **Control.** Under one coin the check value hides the pad: each pad fits it with exactly one mask. -/
theorem one_coin_hides {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (Δ : R) (χ x : M) : ∃! r, r + Δ • x = χ :=
  ⟨χ - Δ • x, sub_add_cancel _ _, fun _ h => eq_sub_of_add_eq h⟩

end LowerBounds.Votes.Voters
