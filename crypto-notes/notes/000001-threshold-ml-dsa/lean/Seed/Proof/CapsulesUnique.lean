import Seed.Statement.Capsules
import Seed.Proof.Unique
import Seed.Proof.Complete
/-! # Uniqueness and completeness with real capsules

The proof of uniqueness moves masks and parts of the coin alone, so it holds for each fixed choice of the secrets, the
key seeds and the coins of the capsules. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Uq
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

/-- The call of the ideal game that moves the state alike. -/
def plain : p.RCall K C → Option (p.Call K)
  | .game (.fix ..) => none
  | .game y => some y
  | .fix s X => some (.fix s (shape X))
  | _ => none
def plains (xs : List (p.RCall K C)) : List (p.Call K) := xs.filterMap plain
abbrev after' (rule : Rule p K) (xs : List (p.RCall K C)) : p.RState K C :=
  Tree.after (rStep rule) ({}, fun _ => none) xs

theorem after_plains (rule : Rule p K) (xs : List (p.RCall K C)) : (after' rule xs).1 = after rule (plains xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | game y => cases y <;> first | exact ih | exact congrArg (step · rule _) ih
    | fix s X => exact congrArg (step · rule _) ih
    | _ => exact ih

/-- Draws that differ in neither secrets nor H(key; ·), and answer the ideal calls alike, answer the real calls alike. -/
theorem reply_alike (rule : Rule p K) (real : Bool) {r r' : p.RDraws K Y Sd Cn} (h2 : r'.2 = r.2)
    (hs : r'.1.secret = r.1.secret) (hk : r'.1.key = r.1.key) (x : p.RCall K C) (ys : List (p.RCall K C))
    (h : ∀ y, plain x = some y →
      rep rule real (realize p kem r') (plains ys) y = rep rule real (realize p kem r) (plains ys) y) :
    rReply (kem := kem) real r' (after' rule (x :: ys)) x = rReply (kem := kem) real r (after' rule (x :: ys)) x := by
  obtain ⟨ω, t⟩ := r
  obtain ⟨ω', t'⟩ := r'
  cases h2
  have base : ∀ y, plain x = some y → reply (after' rule (x :: ys)).1 real (realize p kem (ω', t)) y =
      reply (after' rule (x :: ys)).1 real (realize p kem (ω, t)) y := fun y hy => by
    rw [after_plains, show plains (x :: ys) = y :: plains ys from List.filterMap_cons_some hy]
    exact h y hy
  cases x with
  | game y =>
    cases y with
    | vote s v j =>
      have e1 : (realize p kem (ω', t)).key = (realize p kem (ω, t)).key := hk
      have e2 : (realize p kem (ω', t)).secret = (realize p kem (ω, t)).secret := by
        funext n; cases n
        · exact congrFun hs _
        · rfl
      funext k
      simp only [rReply, rVote, rDerived, trueKey, e1, e2]
      rfl
    | fix => rfl
    | _ => exact base _ rfl
  | fix s X => exact base _ rfl
  | _ => rfl

theorem rComplete : p.RComplete K Y kem := by
  intro r s D X v j hl h0 hc hj hf ω ks
  have ok : ∀ h, h = 0 ∨ h ∈ X.listed \ X.forged → ks h = trueKey ω s v j h := by
    rintro h (rfl | hh)
    · exact if_pos rfl
    · have a : h ≠ 0 := fun e => h0 (e ▸ (mem_sdiff.1 hh).1)
      simp only [ks, rDerived, if_neg a, if_neg (mem_sdiff.1 hh).2, hf h hh, trueKey, Setup.name]
      rfl
  by_cases hT : j ∈ D.dealers
  · have he : (dealt ω s D j 0).1 v = truePad ω s v j 0 := by rw [dealt, if_neg hj, honest_zero]
    refine ⟨{0}, ⟨by simp [places, hT], by simp [hT], fun h hh => ?_⟩, read_true (.inl rfl) fun h hh => ?_⟩ <;>
      obtain rfl := mem_singleton.1 hh
    · simp only [Fits, entry, if_true, ok 0 (.inl rfl), he, truePad]
    · simp only [gives, entry, if_true, ok 0 (.inl rfl), he, truePad, add_sub_cancel, point]
  · have hs : p.f s + 1 ≤ #(X.listed \ X.forged) := by
      have := le_card_sdiff X.forged X.listed
      omega
    obtain ⟨J, hJ, hn⟩ := exists_subset_card_eq hs
    have hm : ∀ h ∈ J, h ≠ 0 ∧ h ∉ (shape (K := K) X).forged := fun h hh =>
      ⟨fun e => h0 (e ▸ (mem_sdiff.1 (hJ hh)).1), (mem_sdiff.1 (hJ hh)).2⟩
    have hd : ∀ h ∈ J, ks h = trueKey ω s v j h := fun h hh => ok h (.inr (hJ hh))
    refine ⟨J, ⟨?_, by simp [hT, hn], fun h hh => ?_⟩, read_true (.inr hn.ge) fun h hh => ?_⟩
    · rw [places, if_neg hT]; exact hJ.trans sdiff_subset
    · simp only [hd h hh, Fits, entry, if_neg (hm h hh).1, file, if_neg (hm h hh).2, trueFile, check_sub, truePad,
        sub_sub_cancel]
    · simp only [hd h hh, gives, entry, if_neg (hm h hh).1, file, if_neg (hm h hh).2, trueFile, truePad, Prod.fst_sub,
        add_sub_cancel]

/-- A bound on each fibre of g bounds the whole. -/
theorem fibres_le {Ω G : Type} (A : Finset Ω) (E : Ω → Prop) {i : DecidablePred E} (g : Ω → G) (a b : ℝ≥0∞)
    (h : ∀ q, (#{r ∈ {r ∈ A | g r = q} | E r} : ℝ≥0∞) + a * #{r ∈ A | g r = q} ≤ b * #{r ∈ A | g r = q}) :
    (#{r ∈ A | E r} : ℝ≥0∞) + a * #A ≤ b * #A := by
  have tot : ∀ A' ⊆ A, #A' = ∑ q ∈ A.image g, #{r ∈ A' | g r = q} := fun A' hA =>
    card_eq_sum_card_fiberwise fun r hr => mem_coe.2 (mem_image_of_mem _ (hA hr))
  rw [tot {r ∈ A | E r} (filter_subset _ _), tot A subset_rfl, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun q _ => by rw [filter_comm]; exact h q

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

theorem rUnique (N : ℕ) (ε : ℝ) : p.RUnique K Y kem N ε := fun hp rule real 𝒜 n hn => by
  let rrep : Tree.Rep (p.RDraws K Y Sd Cn) (p.RCall K C) (RCall.Reply Y Sd Cn EK) :=
    fun r xs x => rReply (kem := kem) real r (after' rule (x :: xs)) x
  let B (r : p.RDraws K Y Sd Cn) (xs : List (p.RCall K C)) : Prop :=
    Bad (realize p kem r) (after rule (plains xs)) (padCalls (plains xs))
  let W (xs : List (p.RCall K C)) : ℕ := waiting N (after rule (plains xs)) (padCalls (plains xs))
  have main := Tree.hits_le rrep (fun r xs x => ¬ B r xs ∧ B r (x :: xs)) (fun _ _ => False)
    (fun xs => W xs * ENNReal.ofReal ε) (· matches .game (.hashPad ..)) (ENNReal.ofReal ε) (fun xs x A hA => ?_)
    (fun xs A _ => by simp) 𝒜 n hn
  · refine (Tree.chance_eq (rStep rule) ({}, fun _ => none) (fun r σ x => rReply (kem := kem) real r σ x) 𝒜
      fun _ r σ => OtherValue σ.1 (realize p kem r)).trans_le ?_
    have first : ∀ r xs, B r xs → ∃ x ys, x :: ys <:+ xs ∧ ¬ B r ys ∧ B r (x :: ys) := fun r xs h => by
      induction xs with
      | nil => obtain ⟨s, hs, -⟩ := h; simp [plains, after, Tree.after] at hs
      | cons x xs ih =>
        by_cases e : B r xs
        · obtain ⟨y, ys, hs, hy⟩ := ih e
          exact ⟨y, ys, hs.trans (List.suffix_cons _ _), hy⟩
        · exact ⟨x, xs, List.suffix_refl _, e, h⟩
    have h := (Tree.prob_mono rrep 𝒜 (E := fun _ r xs => OtherValue (after' rule xs).1 (realize p kem r))
      fun _ r xs h => .inr (first r xs (bad_of_otherValue (after_plains rule xs ▸ h)))).trans main
    have w : W [] = Fintype.card S * Fintype.card V * N ^ 2 := by
      simp [W, plains, waiting, after, Tree.after, padCalls, mul_assoc]
    rw [w, ← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hp.1) h).trans_eq ?_
    push_cast
    ring
  · cases hx : plain x with
    | none =>
      have e : plains (x :: xs) = plains xs := List.filterMap_cons_none hx
      have same : ∀ r, ¬ (¬ B r xs ∧ B r (x :: xs)) := fun r a => a.1 (by simpa only [B, e] using a.2)
      simp only [same, filter_false, card_empty, Nat.cast_zero, W, e, zero_add]
      gcongr
      exact le_self_add
    | some y =>
      have e : plains (x :: xs) = y :: plains xs := List.filterMap_cons_some hx
      refine fibres_le A _ (fun r => (r.1.secret, r.2)) _ _ fun q => ?_
      set A' := {r ∈ A | (r.1.secret, r.2) = q}
      have inj : Set.InjOn (realize p kem) (A' : Set (p.RDraws K Y Sd Cn)) := fun r hr r' hr' h => by
        have a := Prod.ext_iff.1 ((mem_filter.1 hr).2.trans (mem_filter.1 hr').2.symm)
        refine Prod.ext ?_ a.2
        show ({ realize p kem r with secret := r.1.secret } : p.Draws K Y) =
          { realize p kem r' with secret := r'.1.secret }
        rw [h, show r.1.secret = r'.1.secret from a.1]
      obtain ⟨m, h1, h2⟩ := hit_le (xs := plains xs) hp rule real y (A'.image (realize p kem)) fun ω hω ω' hs hk ha => by
        obtain ⟨r, hr, rfl⟩ := mem_image.1 hω
        have back : realize p kem ({ ω' with secret := r.1.secret }, r.2) = ω' := by
          show ({ ω' with secret := (realize p kem r).secret } : p.Draws K Y) = ω'
          rw [← hs]
        refine mem_image.2 ⟨({ ω' with secret := r.1.secret }, r.2), mem_filter.2 ⟨hA r (mem_filter.1 hr).1 _
          fun z zs hz => reply_alike kem rule real (r := r) (r' := ({ ω' with secret := r.1.secret }, r.2)) rfl rfl hk z zs
            fun w hw => ?_, (mem_filter.1 hr).2⟩, back⟩
        rw [back]
        refine ha w _ ?_
        have := hz.filterMap plain
        rwa [List.filterMap_cons_some hw] at this
      rw [card_image_of_injOn inj, filter_image, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))),
        ← e] at h1
      rw [← e] at h2
      refine (add_le_add (le_of_eq_of_le (by congr!) h1) le_rfl).trans ?_
      rw [← add_mul, ← add_mul, ← add_mul]
      gcongr ?_ * _ * _
      norm_cast
      refine h2.trans (Nat.add_le_add_left (le_of_eq ?_) _)
      cases x with
      | game z => cases z <;> cases hx <;> rfl
      | fix => cases hx; rfl
      | _ => cases hx
end Seed.Setup.Caps
