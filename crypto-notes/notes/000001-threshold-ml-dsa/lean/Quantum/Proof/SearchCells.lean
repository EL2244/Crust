import Quantum.Proof.HidePlan
import Quantum.Proof.BaseServe
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.AlikeLaw
import Common.OracleGames.Proof.SearchBase
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # The host of Hide for Search: three cells a point

For each point x of the oracle there is a bit, a value inside the rare set A x and a value outside it. World true reads
the bit and then the value that it names, which has the oracle's law (via_lazy). World false reads the value outside,
and only the test of a hit reads the bit (hidden). -/
noncomputable section
namespace Quantum.Hiding.Seek
open Classical Function Common
open scoped ENNReal
variable {X α β : Type} {Y : X → Type}

/-- The cells of a point: a bit, a value inside the rare set, and one outside. -/
inductive Cell (X : Type) | bit (x : X) | inside (x : X) | outside (x : X)
/-- The values of the cells. A value outside carries its proof. -/
abbrev Val (A : (x : X) → Set (Y x)) : Cell X → Type
  | .bit _ => Bool
  | .inside x => Y x
  | .outside x => {y : Y x // y ∉ A x}
variable (μ : (x : X) → PMF (Y x)) (A : (x : X) → Set (Y x))
/-- The chance of the rare set. -/
def share (x : X) : ℝ≥0∞ := (μ x).toOuterMeasure (A x)
theorem share_le_one (x : X) : share μ A x ≤ 1 := by
  rw [share, PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun y => Set.indicator_le_self _ _ y).trans_eq (μ x).tsum_coe
theorem tsum_outside (x : X) : ∑' v : {y : Y x // y ∉ A x}, μ x v.1 = 1 - share μ A x := by
  have e : ∑' v : {y : Y x // y ∉ A x}, μ x v.1 = ∑' y, (A x)ᶜ.indicator (μ x) y := tsum_subtype (A x)ᶜ (μ x)
  have s : ∑' y, (A x)ᶜ.indicator (μ x) y + share μ A x = 1 := by
    rw [share, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp only [add_comm ((A x)ᶜ.indicator _ _), Set.indicator_self_add_compl_apply]
    exact (μ x).tsum_coe
  rw [e]; exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one μ A x)) s

/-- The bit: true with the chance of the rare set. -/
def bitLaw (x : X) : PMF Bool := PMF.ofFintype (fun b => if b then share μ A x else 1 - share μ A x) (by
  rw [Fintype.sum_bool]; simp only [if_true, Bool.false_eq_true, if_false]
  exact add_tsub_cancel_of_le (share_le_one μ A x))
/-- The value inside: the oracle's law given the rare set, or the oracle's law if the set has chance 0. -/
def inLaw (x : X) : PMF (Y x) := if h : ∃ y ∈ A x, y ∈ (μ x).support then (μ x).filter (A x) h else μ x
/-- The value outside: the oracle's law given the complement of the rare set. -/
def outLaw (x : X) (h : share μ A x < 1) : PMF {y : Y x // y ∉ A x} :=
  PMF.normalize (fun v => μ x v.1) (by rw [tsum_outside]; exact (tsub_pos_of_lt h).ne')
    (by rw [tsum_outside]; exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
variable (h : ∀ x, share μ A x < 1)
/-- The laws of all cells. -/
def laws : (c : Cell X) → PMF (Val A c)
  | .bit x => bitLaw μ A x
  | .inside x => inLaw μ A x
  | .outside x => outLaw μ A x (h x)
/-- The value of the point x in world true: the bit names the cell that holds it. -/
def comp (x : X) : Prog (Cell X) (Val A) (Y x) :=
  .ask (.bit x) fun b => if b then .ask (.inside x) .ret else .ask (.outside x) fun v => .ret v.1

theorem share_zero {x : X} (hin : ¬ ∃ y ∈ A x, y ∈ (μ x).support) : share μ A x = 0 := by
  rw [share, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_eq_zero.2 fun a => ?_
  by_cases ha : a ∈ A x
  · rw [Set.indicator_of_mem ha]
    by_contra hne
    exact hin ⟨a, ha, (PMF.mem_support_iff _ _).2 hne⟩
  · exact Set.indicator_of_notMem ha _
theorem share_pos {x : X} (hin : ∃ y ∈ A x, y ∈ (μ x).support) : share μ A x ≠ 0 := by
  obtain ⟨a, ha, hs⟩ := hin
  rw [share, PMF.toOuterMeasure_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum a))
  rw [Set.indicator_of_mem ha]; exact pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 hs)
theorem map_val_apply (x : X) (y : Y x) :
    ((outLaw μ A x (h x)).map Subtype.val) y = if hy : y ∉ A x then outLaw μ A x (h x) ⟨y, hy⟩ else 0 := by
  rw [PMF.map_apply]
  by_cases hy : y ∈ A x
  · rw [dif_neg (not_not.2 hy)]
    exact ENNReal.tsum_eq_zero.2 fun v => if_neg fun (e : y = v.1) => v.2 (e ▸ hy)
  · rw [dif_pos hy, tsum_eq_single ⟨y, hy⟩ fun v hv => if_neg fun (e : y = v.1) => hv (Subtype.ext e.symm)]
    simp
/-- The bit, and then the value that it names, has the oracle's law. -/
theorem comp_law (x : X) :
    (bitLaw μ A x).bind (fun b => if b then inLaw μ A x else (outLaw μ A x (h x)).map Subtype.val) = μ x := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bitLaw, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
  rw [map_val_apply]
  have hlt := h x
  have h1 : 1 - share μ A x ≠ 0 := (tsub_pos_of_lt hlt).ne'
  have h2 : 1 - share μ A x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have ht : share μ A x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one μ A x)
  have hout (hy : y ∉ A x) : (1 - share μ A x) * outLaw μ A x (h x) ⟨y, hy⟩ = μ x y := by
    rw [outLaw, PMF.normalize_apply, tsum_outside, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h1 h2, mul_one]
  by_cases hin : ∃ y ∈ A x, y ∈ (μ x).support
  · have hs := share_pos μ A hin
    by_cases hy : y ∈ A x
    · rw [dif_neg (not_not.2 hy), mul_zero, add_zero, inLaw, dif_pos hin, PMF.filter_apply, Set.indicator_of_mem hy,
        ← PMF.toOuterMeasure_apply, ← share, mul_comm, mul_assoc, ENNReal.inv_mul_cancel hs ht, mul_one]
    · rw [dif_pos hy, hout hy, inLaw, dif_pos hin, PMF.filter_apply, Set.indicator_of_notMem hy, zero_mul, mul_zero, zero_add]
  · have hs := share_zero μ A hin
    by_cases hy : y ∈ A x
    · have hz : μ x y = 0 := by
        by_contra hne; exact hin ⟨y, hy, (PMF.mem_support_iff _ _).2 hne⟩
      rw [dif_neg (not_not.2 hy), hs, hz]; simp
    · rw [dif_pos hy, hout hy, hs, zero_mul, zero_add]

/-- A program on the oracle, with each call read through the cells of its point. -/
def via : Prog X Y α → Prog (Cell X) (Val A) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => via (k b)
  | .ask x k => (comp A x).bind fun y => via (k y)
/-- The cells of x hold the value y. -/
def Holds (T' : Tab (Val A)) (x : X) (y : Y x) : Prop :=
  (T' (.bit x) = some true ∧ T' (.inside x) = some y) ∨
    (T' (.bit x) = some false ∧ ∃ v : {y : Y x // y ∉ A x}, T' (.outside x) = some v ∧ v.1 = y)
/-- Each point is unread in both tables, or read, with its value held by its cells. -/
def Rel (T : Tab Y) (T' : Tab (Val A)) : Prop := ∀ x,
  (T x = none ∧ T' (.bit x) = none ∧ T' (.inside x) = none ∧ T' (.outside x) = none) ∨ ∃ y, T x = some y ∧ Holds A T' x y
theorem comp_holds {T' : Tab (Val A)} {x : X} {y : Y x} (hy : Holds A T' x y) :
    lazyT (laws μ A h) (comp A x) T' = .pure (y, T') := by
  rcases hy with ⟨hb, hi⟩ | ⟨hb, v, ho, rfl⟩
  · rw [comp, lazyT_ask_some _ hb]; simp only [↓reduceIte]; rw [lazyT_ask_some _ hi]; rfl
  · rw [comp, lazyT_ask_some _ hb]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [lazyT_ask_some _ ho]; rfl
theorem lazy_comp_fresh {T' : Tab (Val A)} {x : X} (f : Y x → Prog (Cell X) (Val A) α) (hb : T' (.bit x) = none)
    (hi : T' (.inside x) = none) (ho : T' (.outside x) = none) :
    lazy (laws μ A h) ((comp A x).bind f) T' = (bitLaw μ A x).bind fun b => if b then
      (inLaw μ A x).bind (fun y => lazy (laws μ A h) (f y) (update (update T' (.bit x) (some true)) (.inside x) (some y)))
      else (outLaw μ A x (h x)).bind fun v =>
        lazy (laws μ A h) (f v.1) (update (update T' (.bit x) (some false)) (.outside x) (some v)) := by
  rw [comp, Prog.bind, lazy_ask_none _ hb]
  congr 1; funext b
  cases b
  · have : update T' (.bit x) (some false) (.outside x) = none := by rw [update_of_ne (by simp)]; exact ho
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.bind]
    rw [lazy_ask_none _ this]; rfl
  · have : update T' (.bit x) (some true) (.inside x) = none := by rw [update_of_ne (by simp)]; exact hi
    simp only [↓reduceIte, Prog.bind]
    rw [lazy_ask_none _ this]; rfl
theorem rel_fresh {T : Tab Y} {T' : Tab (Val A)} (hr : Rel A T T') {x : X} (hT : T x = none)
    (hb : T' (.bit x) = none) (hi : T' (.inside x) = none) (ho : T' (.outside x) = none) (b : Bool) (c : Cell X)
    (hc : c = (if b then .inside x else .outside x)) (v : Val A c) (y : Y x)
    (hv : if b then HEq v y else ∃ w : {y : Y x // y ∉ A x}, HEq v w ∧ w.1 = y) :
    Rel A (update T x (some y)) (update (update T' (.bit x) (some b)) c (some v)) := by
  intro x'
  by_cases e : x' = x
  · subst e
    refine .inr ⟨y, update_self .., ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc hv
      subst hc
      obtain ⟨w, hw, rfl⟩ := hv
      exact .inr ⟨by rw [update_of_ne (by simp), update_self], v, update_self .., congrArg Subtype.val (eq_of_heq hw)⟩
    · simp only [↓reduceIte] at hc hv
      subst hc
      exact .inl ⟨by rw [update_of_ne (by simp), update_self], by rw [update_self]; exact congrArg some (eq_of_heq hv)⟩
  · have n1 : ∀ d : Cell X, (d = .bit x' ∨ d = .inside x' ∨ d = .outside x') → d ≠ c ∧ d ≠ .bit x := by
      rintro d (rfl | rfl | rfl) <;> constructor <;> (subst hc; cases b <;> simp [e])
    have u : ∀ d : Cell X, (d = .bit x' ∨ d = .inside x' ∨ d = .outside x') →
        update (update T' (.bit x) (some b)) c (some v) d = T' d := fun d hd => by
      rw [update_of_ne (n1 d hd).1, update_of_ne (n1 d hd).2]
    rw [update_of_ne e]
    rcases hr x' with ⟨h1, h2, h3, h4⟩ | ⟨y', h1, h2⟩
    · exact .inl ⟨h1, by rw [u _ (.inl rfl), h2], by rw [u _ (.inr (.inl rfl)), h3], by rw [u _ (.inr (.inr rfl)), h4]⟩
    · refine .inr ⟨y', h1, ?_⟩
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, w, a2, a3⟩
      · exact .inl ⟨by rw [u _ (.inl rfl), a1], by rw [u _ (.inr (.inl rfl)), a2]⟩
      · exact .inr ⟨by rw [u _ (.inl rfl), a1], w, by rw [u _ (.inr (.inr rfl)), a2], a3⟩
/-- Reading through the cells keeps the law of the program on the oracle. -/
theorem via_lazy (p : Prog X Y α) : ∀ T T', Rel A T T' → lazy (laws μ A h) (via A p) T' = lazy μ p T := by
  induction p with
  | ret a => intro T T' _; rfl
  | draw q k ih => intro T T' hr; simp only [via, lazy_draw, ih _ T T' hr]
  | ask x k ih =>
    intro T T' hr
    rcases hr x with ⟨hT, hb, hi, ho⟩ | ⟨y, hT, hy⟩
    · rw [via, lazy_comp_fresh μ A h _ hb hi ho, lazy_ask_none _ hT, ← comp_law μ A h x, PMF.bind_bind]
      congr 1; funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp]
        congr 1; funext w
        exact ih w.1 _ _ (rel_fresh A hr hT hb hi ho false _ rfl w w.1 ⟨w, HEq.rfl, rfl⟩)
      · simp only [↓reduceIte]
        congr 1; funext y
        exact ih y _ _ (rel_fresh A hr hT hb hi ho true _ rfl y y HEq.rfl)
    · change lazy _ (comp A x >>= fun y => via A (k y)) T' = _
      rw [lazy_bind, comp_holds μ A h hy, PMF.pure_bind, lazy_ask_some _ hT]
      exact ih y T T' hr
end Quantum.Hiding.Seek
