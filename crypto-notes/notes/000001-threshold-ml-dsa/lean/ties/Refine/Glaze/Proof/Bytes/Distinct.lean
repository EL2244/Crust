import Refine.Glaze.Proof.Bytes.Turn
import Refine.GlazeProof.Proof.HashDraws
/-! # The law of the first distinct values -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (unif)
open Argument (fresh distinct draws_succ fresh_push)
open scoped ENNReal
variable {α β : Type}

/-- A law that is constant on T and zero elsewhere. -/
theorem eq_given [Fintype β] [Nonempty β] {p : PMF β} {T : β → Prop} (h0 : ∀ x, ¬ T x → p x = 0) (h1 : ∀ x y, T x → T y → p x = p y) :
    p = Common.given (unif β) T := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have ta : T a := by_contra fun n => ha (h0 a n)
  have z : (unif β).toOuterMeasure {x | T x} ≠ 0 := Common.event_ne_zero_iff.2 ⟨a, ta, PMF.mem_support_uniformOfFintype _⟩
  have one (q : PMF β) (c) (e : ∀ x, q x = if T x then c else 0) : (Finset.univ.filter T).card * c = 1 := by
    rw [← q.tsum_coe, tsum_fintype, Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e1 (x) : p x = if T x then p a else 0 := by split; exacts [h1 _ _ ‹_› ta, h0 _ ‹_›]
  have e2 (x) : Common.given (unif β) T x = if T x then Common.given (unif β) T a else 0 := by
    rw [Common.given_apply z, Common.given_apply z, if_pos ta]
    split <;> simp [PMF.uniformOfFintype_apply]
  have n0 : ((Finset.univ.filter T).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨a, by simpa using ta⟩).ne'
  have := (ENNReal.mul_right_inj n0 (ENNReal.natCast_ne_top _)).1 ((one _ _ e1).trans (one _ _ e2).symm)
  exact PMF.ext fun x => by rw [e1, e2, this]
theorem given_unif [Fintype β] [Nonempty β] {T : β → Prop} (ne : ∃ x, T x) (x) :
    Common.given (unif β) T x = if T x then ((Finset.univ.filter T).card : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨a, ta⟩ := ne
  have z : (unif β).toOuterMeasure {x | T x} ≠ 0 := Common.event_ne_zero_iff.2 ⟨a, ta, PMF.mem_support_uniformOfFintype _⟩
  have e (x) : Common.given (unif β) T x = if T x then Common.given (unif β) T a else 0 := by
    rw [Common.given_apply z, Common.given_apply z, if_pos ta]
    split <;> simp [PMF.uniformOfFintype_apply]
  have := (Common.given (unif β) T).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at this
  rw [e, ENNReal.eq_inv_of_mul_eq_one_left this]

/-- One new value after another. -/
def picks (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (i : ℕ) : ℕ → Option (List α × ℕ)
  | 0 => some ([], i)
  | n + 1 => (picks t keep i n).bind fun y => (retry t (fun x => keep x ∧ x ∉ y.1) y.2).map fun z => (y.1 ++ [z.1], z.2)
variable {t : ℕ → Option (α × ℕ)} {keep : α → Prop}
theorem picks_of : ∀ {m p}, draws t m 0 = some p → ∃ j, picks t keep 0 (fresh keep p.1).length = some (fresh keep p.1, j) ∧
    retry t (fun x => keep x ∧ x ∉ fresh keep p.1) j = retry t (fun x => keep x ∧ x ∉ fresh keep p.1) p.2
  | 0, _, e => by cases e; exact ⟨0, rfl, rfl⟩
  | m + 1, _, e => by
    obtain ⟨q, r, e1, e2, rfl⟩ := draws_succ.1 e
    obtain ⟨j, a, b⟩ := picks_of e1
    have s := retry_eq t (fun x => keep x ∧ x ∉ fresh keep q.1) q.2
    rw [e2, Option.bind_some] at s
    dsimp only
    rw [fresh_push]
    split <;> rename_i c
    · exact ⟨r.2, by rw [List.length_append, List.length_singleton, picks, a, Option.bind_some, b, s, if_pos c]; rfl, rfl⟩
    · exact ⟨j, a, by rw [b, s, if_neg c]⟩
theorem retry_draws {l : List α} : ∀ (k : ℕ) {m p x}, draws t m 0 = some p → fresh keep p.1 = l → tried t k p.2 >>= t = some x →
    (∀ n < k, ¬ ∃ y ∈ tried t n p.2 >>= t, keep y.1 ∧ y.1 ∉ l) → ∃ m' q, draws t m' 0 = some (q, x.2) ∧
      fresh keep q = if keep x.1 ∧ x.1 ∉ l then l ++ [x.1] else l
  | 0, m, p, x, e, f, a, _ => ⟨m + 1, p.1 ++ [x.1], draws_succ.2 ⟨p, x, e, a, rfl⟩, by rw [fresh_push, f]⟩
  | k + 1, m, p, x, e, f, a, n => by
    obtain ⟨j, a1, a2⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨y, a3, rfl⟩ := Option.map_eq_some_iff.1 a1
    obtain ⟨m', q, e', f'⟩ := retry_draws k e f a3 fun r hr => n r (by omega)
    rw [if_neg fun c => n k (by omega) ⟨y, a3, c⟩] at f'
    exact ⟨m' + 1, q ++ [x.1], draws_succ.2 ⟨_, x, e', a2, rfl⟩, by rw [fresh_push, f']⟩
theorem draws_of : ∀ {n y}, picks t keep 0 n = some y → y.1.length = n ∧ ∃ m q, draws t m 0 = some (q, y.2) ∧ fresh keep q = y.1
  | 0, _, e => by cases e; exact ⟨rfl, 0, [], rfl, rfl⟩
  | n + 1, _, e => by
    obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨len, m, q, a, b⟩ := draws_of e1
    have k := (retry_mem e2).1
    unfold retry at e2
    split at e2
    · rename_i ex
      obtain ⟨m', q', c, d⟩ := retry_draws (keep := keep) _ a b e2 fun r hr => by convert Nat.find_min ex (by convert hr)
      exact ⟨by simp [len], m', q', c, by rw [d, if_pos k]⟩
    · cases e2
theorem distinct_iff {n l} : distinct t keep n = some l ↔ ∃ j, picks t keep 0 n = some (l, j) := by
  have fwd {l} (e : distinct t keep n = some l) : ∃ j, picks t keep 0 n = some (l, j) := by
    unfold distinct at e
    split at e
    · rename_i c
      obtain ⟨p, a, len⟩ := Nat.find_spec c
      rw [show Argument.many (Nat.find c) t 0 = some p from a] at e
      cases e
      obtain ⟨j, b, -⟩ := picks_of (keep := keep) a
      exact ⟨j, len ▸ b⟩
    · cases e
  refine ⟨fwd, fun ⟨j, e⟩ => ?_⟩
  obtain ⟨len, m, q, a, b⟩ := draws_of e
  have c : ∃ m, ∃ p ∈ Argument.many m t 0, (fresh keep p.1).length = n := ⟨m, _, a, by rw [b]; exact len⟩
  obtain ⟨p, a', -⟩ := Nat.find_spec c
  have d : distinct t keep n = some (fresh keep p.1) := by rw [distinct, dif_pos c, show Argument.many (Nat.find c) t 0 = some p from a']; rfl
  obtain ⟨j', e'⟩ := fwd d
  rw [d, (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).1]
theorem picks_map (g : α → β) (inj : Injective g) (keep : β → Prop) : ∀ n, picks (fun j => (t j).map fun y => (g y.1, y.2)) keep 0 n =
    (picks t (keep ∘ g) 0 n).map fun y => (y.1.map g, y.2)
  | 0 => rfl
  | n + 1 => by
    rw [picks, picks, picks_map g inj keep n]
    cases picks t (keep ∘ g) 0 n with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, retry_map, List.mem_map_of_injective inj, Option.map_map]
      exact congrArg (Option.map · _) (funext fun z => by simp)

/-- The law of n new values. -/
def newLaw [Fintype α] [Nonempty α] (keep : α → Prop) : ℕ → PMF (List α)
  | 0 => .pure []
  | n + 1 => (newLaw keep n).bind fun l => (Common.given (unif α) fun x => keep x ∧ x ∉ l).map (l ++ [·])
variable [Fintype α] [Nonempty α]
def NewList (keep : α → Prop) (n : ℕ) (l : List α) : Prop := l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, keep x
omit [Nonempty α] in
theorem NewList.left {n l} (h : NewList keep n l) : (Finset.univ.filter fun x => keep x ∧ x ∉ l).card = (Finset.univ.filter keep).card - n := by
  rw [← h.1, ← List.toFinset_card_of_nodup h.2.1, ← Finset.card_sdiff_of_subset fun x hx => by simpa using h.2.2 x (List.mem_toFinset.1 hx)]
  congr 1; ext x; simp
omit [Nonempty α] in
theorem NewList.more {n l} (h : NewList keep n l) (hn : n < (Finset.univ.filter keep).card) : ∃ x, keep x ∧ x ∉ l := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun x => keep x ∧ x ∉ l).card by rw [h.left]; omega)
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩
theorem newLaw_apply : ∀ n ≤ (Finset.univ.filter keep).card, ∃ c, ∀ l, newLaw keep n l = if NewList keep n l then c else 0
  | 0, _ => ⟨1, fun l => by
    rw [newLaw, PMF.pure_apply]
    split
    · rename_i e; rw [if_pos (e ▸ ⟨rfl, .nil, nofun⟩)]
    · rename_i e; rw [if_neg fun g => e (List.length_eq_zero_iff.1 g.1)]⟩
  | n + 1, hn => by
    obtain ⟨c, ih⟩ := newLaw_apply n (by omega)
    refine ⟨c * (((Finset.univ.filter keep).card - n : ℕ) : ℝ≥0∞)⁻¹, fun l => ?_⟩
    have z (a : List α) (e : ∀ x, l ≠ a ++ [x]) : (Common.given (unif α) fun x => keep x ∧ x ∉ a).map (a ++ [·]) l = 0 := by
      rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun x => if_neg (e x)
    induction l using List.reverseRecOn with
    | nil => rw [newLaw, bind_at [] fun a _ => z a (by simp), z _ (by simp), mul_zero, if_neg fun e => by cases e.1]
    | append_singleton l x =>
      have both : NewList keep (n + 1) (l ++ [x]) ↔ NewList keep n l ∧ keep x ∧ x ∉ l := by
        simp only [NewList, List.length_append, List.length_singleton, Nat.add_right_cancel_iff, List.nodup_append, List.nodup_singleton,
          List.mem_append, List.mem_singleton, true_and, or_imp, forall_and, forall_eq]
        exact ⟨fun ⟨a, ⟨b, d⟩, e, f⟩ => ⟨⟨a, b, e⟩, f, fun m => d x m rfl⟩, fun ⟨⟨a, b, e⟩, f, d⟩ => ⟨a, ⟨b, fun y m r => d (r ▸ m)⟩, e, f⟩⟩
      rw [newLaw, bind_at l fun a n => z a fun y e => n (List.append_inj' e rfl).1.symm, ih, PMF.map_apply,
        tsum_eq_single x fun y ne => by rw [if_neg fun e => ne (by simpa using e.symm)], if_pos rfl, if_congr both rfl rfl]
      by_cases g : NewList keep n l
      · have := g.left
        rw [if_pos g, given_unif (g.more hn)]
        simp only [g, true_and, ← this]
        split <;> [congr; simp]
      · simp [g]
theorem Law.picks {S : Sampler α} (h : Law S (unif α)) (keep : α → Prop) :
    ∀ n ≤ (Finset.univ.filter keep).card, Law (fun f i => picks (S f) keep i n) (newLaw keep n)
  | 0, _ => (Law.ret []).congr (fun _ _ => rfl) rfl
  | n + 1, hn => ((h.picks keep n (by omega)).bind (q := fun l => (Common.given (unif α) fun x => keep x ∧ x ∉ l).map (l ++ [·]))
    (fun l => (h.near.again fun x => keep x ∧ x ∉ l).map (l ++ [·])) fun l m => by
    obtain ⟨c, e⟩ := newLaw_apply (keep := keep) n (by omega)
    have g : NewList keep n l := by_contra fun g => m (by rw [e, if_neg g])
    obtain ⟨x, hx⟩ := g.more hn
    exact (h.again _ ⟨x, PMF.mem_support_uniformOfFintype _, hx⟩).map (l ++ [·])).congr (fun _ _ => rfl) rfl
/-- As a tuple, the new values are uniform among those that are kept and distinct. -/
theorem newLaw_tuple {n : ℕ} (hn : n ≤ (Finset.univ.filter keep).card) (v : Fin n → α) :
    newLaw keep n (List.ofFn v) = Common.given (unif (Fin n → α)) (fun e => Injective e ∧ ∀ i, keep (e i)) v := by
  obtain ⟨c, e⟩ := newLaw_apply n hn
  have d : α := Classical.arbitrary α
  have good (w : Fin n → α) : NewList keep n (List.ofFn w) ↔ Injective w ∧ ∀ i, keep (w i) := by
    simp only [NewList, List.length_ofFn, List.nodup_ofFn, List.forall_mem_ofFn_iff, true_and]
  have ap (w : Fin n → α) : (newLaw keep n).map (fun l (k : Fin n) => l.getD k d) w = newLaw keep n (List.ofFn w) := by
    rw [PMF.map_apply, tsum_eq_single (List.ofFn w) fun l ne => ?_, if_pos (funext fun k => by simp)]
    split
    · rename_i r
      rw [e, if_neg fun g => ne (by rw [r]; exact List.ext_getElem (by simp [g.1]) fun k a _ => by simp [a])]
    · rfl
  rw [← ap, eq_given (p := (newLaw keep n).map fun l (k : Fin n) => l.getD k d) (T := fun e => Injective e ∧ ∀ i, keep (e i))
    (fun w r => by rw [ap, e, if_neg ((good w).not.2 r)]) fun w w' r r' => by rw [ap, ap, e, e, if_pos ((good w).2 r), if_pos ((good w').2 r')]]
/-- As a set, they are uniform among the sets of their number. -/
theorem newLaw_set [DecidableEq α] {n : ℕ} (hn : n ≤ Fintype.card α) :
    (newLaw (fun _ : α => True) n).map List.toFinset = Common.given (unif (Finset α)) fun s => s.card = n := by
  obtain ⟨c, e⟩ := newLaw_apply (keep := fun _ : α => True) n (by simpa using hn)
  refine eq_given (fun s r => ?_) fun s s' r r' => ?_
  · rw [PMF.map_apply]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    split
    · rename_i a
      rw [e, if_neg fun g => r (by rw [a, List.toFinset_card_of_nodup g.2.1, g.1])]
    · rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm α, ∀ x, x ∈ s ↔ σ x ∈ s' := by
    let q : {x // x ∈ s} ≃ {x // x ∈ s'} := Fintype.equivOfCardEq (by simp [r, r'])
    exact ⟨q.extendSubtype, fun x => ⟨q.extendSubtype_mem x, fun m => by_contra fun k => q.extendSubtype_not_mem x k m⟩⟩
  rw [PMF.map_apply, PMF.map_apply]
  refine Eq.trans (tsum_congr fun l => ?_) ((Equiv.listEquivOfEquiv σ).tsum_eq _)
  have a : s = l.toFinset ↔ s' = (l.map σ).toFinset := by
    simp only [Finset.ext_iff, List.mem_toFinset]
    exact ⟨fun h y => by rw [← σ.apply_symm_apply y, ← hσ, h, List.mem_map_of_injective σ.injective],
      fun h x => by rw [hσ, h, List.mem_map_of_injective σ.injective]⟩
  have b : NewList (fun _ => True) n l ↔ NewList (fun _ => True) n (l.map σ) := by
    simp only [NewList, List.length_map, List.nodup_map_iff σ.injective, implies_true]
  rw [e, e, show Equiv.listEquivOfEquiv σ l = l.map σ from rfl, ← propext b, ← propext a]

end Refine.Glaze.Play
