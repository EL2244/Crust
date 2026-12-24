import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.CountsMisses

/-! # The audit: rules for code that may end with an event, what stays, and the arithmetic -/
noncomputable section
namespace RobustTables.Luck.Audit
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal

section General
variable {Q α β ε σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
theorem mean_run_bind (x : ExceptT ε (Prog Q R) α) (f : α → ExceptT ε (Prog Q R) β) (s : σ) (φ : Except ε β × σ → ℝ≥0∞) :
    mean (lawWith h (x >>= f).run s) φ = mean (lawWith h x.run s) fun r =>
      match r.1 with | .ok a => mean (lawWith h (f a).run r.2) φ | .error e => φ (.error e, r.2) := by
  rw [ExceptT.run_bind, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨_ | _, t⟩
  · exact mean_lawWith_pure ..
  · rfl
theorem mean_run_draw (l : PMF α) (f : α → ExceptT ε (Prog Q R) β) (s : σ) (φ : Except ε β × σ → ℝ≥0∞) :
    mean (lawWith h ((ExceptT.lift (sample l) : ExceptT ε (Prog Q R) α) >>= f).run s) φ = mean l fun a => mean (lawWith h (f a).run s) φ :=
  mean_bind _ _ _
variable {h}
theorem mem_run_bind {x : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} {s : σ} {r : Except ε β × σ}
    (hr : r ∈ (lawWith h (x >>= f).run s).support) : (∃ e, r.1 = .error e ∧ (.error e, r.2) ∈ (lawWith h x.run s).support) ∨
      ∃ a t, (.ok a, t) ∈ (lawWith h x.run s).support ∧ r ∈ (lawWith h (f a).run t).support := by
  rw [ExceptT.run_bind, mem_lawWith_seq] at hr
  obtain ⟨⟨_ | a, t⟩, h1, h2⟩ := hr
  · obtain rfl := mem_lawWith_pure.1 h2; exact .inl ⟨_, rfl, h1⟩
  · exact .inr ⟨a, t, h1, h2⟩
/-- The table with one value set. -/
def put {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_ne {Z : Type} {V : Z → Type} (T : Tab V) {z z' : Z} (v : V z) (h : z' ≠ z) : put T z v z' = T z' := update_of_ne h ..
theorem put_self {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
end General

/-- The mean over the audited set, from the two cases. -/
theorem over_sets {A U : Finset ℕ} {a : ℕ} {ρ l : ℝ} {β : ℕ} {c S : ℝ≥0∞} (hU : U ⊆ A) (h : a ≤ #A) (h1 : #A = 0 ∨ 1 ≤ a) (hρ : 0 ≤ ρ) (hr : (#A - a : ℝ) ≤ ρ * a)
    (l0 : 0 ≤ l) (l1 : l < 1) (hc : c = .ofReal ((ρ + β * l) / (1 - l))) {F : Finset ℕ → ℝ≥0∞}
    (miss : ∀ K ∈ (subsets A a).support, F K ≤ S + (#U + c)) (hit : ∀ K ∈ (subsets A a).support, ¬ Disjoint K U → F K ≤ S + .ofReal l * (β + c)) :
    mean (subsets A a) F ≤ S + c := by
  rcases h1 with h1 | h1
  · obtain rfl : U = ∅ := subset_empty.1 (card_eq_zero.1 h1 ▸ hU)
    exact mean_le _ fun K hK => by simpa using miss K hK
  have key : ENNReal.ofReal ρ + .ofReal l * (β + c) = c := by
    have p : 0 ≤ (ρ + β * l) / (1 - l) := div_nonneg (by positivity) (by linarith)
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) p, ← ENNReal.ofReal_mul l0, ← ENNReal.ofReal_add hρ (by positivity)]
    congr 1
    have : (1 - l) ≠ 0 := by linarith
    field_simp; ring
  calc mean (subsets A a) F ≤ mean (subsets A a) fun K => S + ((#U + c) * ind (Disjoint K U) + .ofReal l * (β + c) * ind (¬ Disjoint K U)) :=
        mean_mono _ fun K hK => by
          by_cases d : Disjoint K U
          · simpa [ind_pos d, ind_neg (not_not.2 d)] using miss K hK
          · simpa [ind_pos d, ind_neg d] using hit K hK d
    _ = S + (#U * mean (subsets A a) (fun K => ind (Disjoint K U)) + c * mean (subsets A a) (fun K => ind (Disjoint K U)) +
          .ofReal l * (β + c) * mean (subsets A a) fun K => ind (¬ Disjoint K U)) := by
        rw [mean_add, mean_const, mean_add, mean_mul, mean_mul, add_mul]
    _ ≤ S + (.ofReal ρ * mean (subsets A a) (fun K => ind (¬ Disjoint K U)) + c * mean (subsets A a) (fun K => ind (Disjoint K U)) +
          .ofReal l * (β + c) * mean (subsets A a) fun K => ind (¬ Disjoint K U)) := by
        exact add_le_add_right (add_le_add_left (add_le_add_left (misses_mean hU h1 h hρ hr) _) _) _
    _ = S + c := by
        rw [add_right_comm, ← add_mul, key, ← mul_add, add_comm (mean _ _), mean_ind_add_not, mul_one]

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {Z : X.Cheats} {g : X.Fixed}

/-! ## What stays -/
theorem truth_later {s t : X.State} (l : Later s t) (sane : Sane C key s) {a : Name} (h : s.1.names (some (.attempt a)) ≠ none) :
    g.truth C' t.1 t.2.2 a = g.truth C' s.1 s.2.2 a := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 h
  funext j
  simp only [Fixed.truth, Front.at', hm, l.names _ _ hm, l.nonces a (sane.named _ h)]
theorem foul_later {σ σ' : St Z} (l : Later σ.2.1 σ'.2.1) (sane : Sane C key σ.2.1) {a : Name} (h : σ.2.1.1.names (some (.attempt a)) ≠ none)
    (r : σ'.1.roots (X.batch (.attempt a)) = σ.1.roots (X.batch (.attempt a))) : Foul C C' key g σ' a ↔ Foul C C' key g σ a := by
  have e : g.honest C' key σ'.2.1.1 σ'.2.1.2.2 a = g.honest C' key σ.2.1.1 σ.2.1.2.2 a := by
    funext j; simp only [Fixed.honest, truth_later l sane h]
  unfold Foul Clean
  rw [e]; dsimp only; rw [r]
theorem locked_later {b : Name} {slot roots} {σ σ' : St Z} (h : Locked C key b slot roots σ) (fit : Fit C key σ') (l : Later σ.2.1 σ'.2.1)
    (r : σ'.1.roots b = σ.1.roots b) : Locked C key b slot roots σ' :=
  { fit with
    named := fun a ha => let ⟨m, hm, e⟩ := h.named a ha; ⟨m, l.names _ _ hm, e⟩
    sent := fun j hj => r ▸ h.sent j hj }
theorem Locked.ne {b : Name} {slot roots} {σ : St Z} (h : Locked C key b slot roots σ) {a} (ha : a ∈ X.attempts b) :
    σ.2.1.1.names (some (.attempt a)) ≠ none := by obtain ⟨m, hm, -⟩ := h.named a ha; simp [hm]
theorem batch_of_mem {ε : ℝ} (ok : X.Ok ε) {a b : Name} (ha : a ∈ X.attempts b) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
  cases y <;> simp at e
  subst e; exact ((ok.items b).2 _).1 hy
theorem nodup_attempts {ε : ℝ} (ok : X.Ok ε) (b : Name) : (X.attempts b).Nodup :=
  (ok.items b).1.filterMap fun y y' a h h' => by cases y <;> cases y' <;> simp_all
/-- Weights that are set in the table leave the facts. -/
theorem locked_put {b : Name} {slot roots} {N : X.Net Z.σ} {s : X.State} {T : Tabs X} (h : Locked C key b slot roots (N, s, T)) {T' : Tabs X}
    (e : ∀ z, Mine C z → T' (fore z) = T (fore z)) : Locked C key b slot roots (N, s, T') :=
  { sane := h.sane, keyed := h.keyed, named := h.named, sent := h.sent
    asked := fun z v m a => (e z m).trans (h.asked z v m a)
    stood := fun b z v m a => (e z m).trans (h.stood b z v m a) }

/-! ## The bytes of (A2) -/
theorem stale_le {n : ℕ} {D D' : Set Name} {T T' : Tabs X} (hD : D ⊆ D') (hT : Grown T T') : staleCost n D' T' ≤ staleCost n D T := by
  have : filled (BlendCell D) T ≤ filled (BlendCell D') T' :=
    (hT.filled_le _).trans (Set.encard_le_encard fun z ⟨⟨a, K, s, e, m⟩, h⟩ => ⟨⟨a, K, s, e, hD m⟩, h⟩)
  unfold staleCost
  gcongr
/-- The chance that the bytes meet an earlier call is paid by the cells of the batch. -/
theorem stale_draw {n : ℕ} {D : Set Name} {T : Tabs X} {a b : Name} (K : Finset Name) (hb : b ∉ D) (ha : X.batch (.attempt a) = b)
    (hn : ¬ (n : ℕ∞) < filled (BlendCell Set.univ) T) :
    mean (unif Salt) (fun s => ind (T (fore (.blend a K s)) ≠ none)) + staleCost n (insert b D) T ≤ staleCost n D T := by
  have fin (E : Set Name) : filled (BlendCell E) T ≤ n := by
    refine le_trans ?_ (not_lt.1 hn)
    exact Set.encard_le_encard fun z ⟨⟨a, K, s, e, _⟩, h⟩ => ⟨⟨a, K, s, e, trivial⟩, h⟩
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (fin D))
  obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (fin {b}))
  have sum : filled (BlendCell (insert b D)) T = (u + v : ℕ) := by
    rw [Nat.cast_add, hu, hv, filled, filled, filled, ← Set.encard_union_eq]
    · congr 1; ext z; constructor
      · rintro ⟨⟨a, K, s, e, m | m⟩, h⟩
        exacts [.inr ⟨⟨a, K, s, e, m⟩, h⟩, .inl ⟨⟨a, K, s, e, m⟩, h⟩]
      · rintro (⟨⟨a, K, s, e, m⟩, h⟩ | ⟨⟨a, K, s, e, m⟩, h⟩)
        exacts [⟨⟨a, K, s, e, .inr m⟩, h⟩, ⟨⟨a, K, s, e, .inl m⟩, h⟩]
    · refine Set.disjoint_left.2 ?_
      rintro z ⟨⟨a, K, s, rfl, m⟩, -⟩ ⟨⟨a', K', s', e, m'⟩, -⟩
      obtain rfl : a = a' := by injection e with e; injection e with e; injection e
      exact hb (m' ▸ m)
  have le : u + v ≤ n := by have := fin (insert b D); rw [sum] at this; exact_mod_cast this
  have draw : mean (unif Salt) (fun s => ind (T (fore (.blend a K s)) ≠ none)) ≤ v / 2 ^ 256 := by
    have := mean_unif_set {s : Salt | T (fore (.blend a K s)) ≠ none} v (by
      rw [hv, ← Function.Injective.encard_image (f := fun s : Salt => (fore (.blend a K s) : Cell X))
        (fun s s' e => by injection e with e; injection e with e; injection e)]
      exact Set.encard_le_encard fun z ⟨s, hs, e⟩ => e ▸ ⟨⟨a, K, s, rfl, ha⟩, hs⟩)
    have c : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
      have : Fintype.card Salt = 256 ^ 32 := by simp [Salt]
      rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
    rwa [c] at this
  refine (add_le_add_left draw _).trans (le_of_eq ?_)
  rw [staleCost, staleCost, sum, ← hu, ← ENNReal.add_div]
  congr 1
  simp only [ENat.toENNReal_coe]
  rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub, ← Nat.cast_add]
  congr 1; omega

end RobustTables.Luck.Audit
