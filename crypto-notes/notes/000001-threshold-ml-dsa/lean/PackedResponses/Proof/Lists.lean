import PackedResponses.Statement.Lists
import PackedResponses.Proof.Graph
import PackedResponses.Proof.Tools
/-! # The coin of a list, and the histories of marks -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Polynomial Common ListKey

theorem coin_claim : Coin := by
  intro P F _ _ _ _ num inj ne f τ S
  have d U := divisors num 0 U fun u => (ne u).symm
  have ev (τ : {U : Finset P // #U = f} → F) l : (coin num τ).eval (num l) = ownPoint num τ l := by
    simp only [coin, ownPoint, eval_finsetSum, eval_mul, eval_C, sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with c
    exacts [by rw [phiZero, (d U.1).2.2 l c, mul_zero], rfl]
  have deg : (coin num τ).degree ≤ f := degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun U _ =>
    (natDegree_C_mul_le _ _).trans ((d U.1).1.trans U.2.le))
  refine ⟨deg, ev τ, fun hS pad => ?_, fun U₀ l hl => ?_, fun C known g hg => ?_⟩
  · simp only [terms, sum_add_distrib, sum_pairs, add_zero]
    funext r
    conv_rhs => rw [Lagrange.eq_interpolate (s := S) inj.injOn (deg.trans_lt (Nat.cast_lt.2 hS))]
    simp only [Finset.sum_apply, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, ev]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · have w : (phiZero num U₀.1).eval (num l) ≠ 0 := by
      rw [phiZero, eval_prod]
      refine prod_ne_zero_iff.2 fun u hu => ?_
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 (ne u).symm)) (sub_ne_zero.2 fun e => hl (inj e ▸ hu))
    have e x : ownPoint num (update τ U₀ x) l = x * (phiZero num U₀.1).eval (num l) +
        ∑ U ∈ ({U | l ∉ U.1} : Finset {U : Finset P // #U = f}).erase U₀, τ U * (phiZero num U.1).eval (num l) := by
      rw [ownPoint, ← add_sum_erase _ _ (a := U₀) (by simpa using hl), update_self,
        sum_congr rfl fun U hU => by rw [update_of_ne (mem_erase.1 hU).1]]
    simp only [e]
    exact (Equiv.addRight _).bijective.comp (Equiv.mulRight₀ _ w).bijective
  · refine Aff.onto (fun a b c => funext fun l => ?_) fun v => ?_
    · have : pair C (a + c - b) known = pair C a known + pair C c known - pair C b known := by
        funext i j; simp only [pair, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
      show terms num τ (pair C _ known) S l = terms num τ (pair C a known) S l + terms num τ (pair C c known) S l -
        terms num τ (pair C b known) S l
      simp only [terms, this, pairs_add, pairs_sub]
      abel
    · obtain ⟨t, ht⟩ := exists_pairs known hg fun l => (if h : l ∈ (S \ C).erase g then v ⟨l, h⟩ else 0) -
        fun r : Fin (f + 1) => (Lagrange.basis S num l).coeff r * ownPoint num τ l
      refine ⟨t, funext fun l => ?_⟩
      show _ + pairs (pair C t known) S l = _
      rw [ht l l.2, dif_pos l.2, add_sub_cancel]

variable {P F : Type} [Fintype P] [LinearOrder P] [Field F] {Λ : ListKey P F}
def stagings (h : List Λ.Event) (i : P) (x : Λ.Att) : ℕ := h.countP fun e => ∃ lb, e = .stage i lb ∧ lb.Names x
def replies (h : List Λ.Event) (i : P) (x : Λ.Att) : ℕ := h.countP fun e => ∃ lb a, e = .respond i lb a ∧ (Λ.att lb.d)[a]? = some x
theorem stagings_cons {h : List Λ.Event} {e i x} (ne : ∀ lb, e = .stage i lb → ¬ lb.Names x) : stagings (e :: h) i x = stagings h i x :=
  List.countP_cons_of_neg (by simpa using ne)
theorem replies_cons {h : List Λ.Event} {e i x} (ne : ∀ lb a, e = .respond i lb a → (Λ.att lb.d)[a]? ≠ some x) :
    replies (e :: h) i x = replies h i x := List.countP_cons_of_neg (by simpa using ne)
theorem count_le (p : Λ.Event → Bool) (e : Λ.Event) (h : List Λ.Event) : (e :: h).countP p ≤ h.countP p + 1 := by
  rw [List.countP_cons]; split_ifs <;> simp
/-- What the history says of one party and its memory. -/
structure Kept (h : List Λ.Event) (i : P) (m : Λ.Memory) : Prop where
  count : ∀ x, {d | x ∈ Λ.att d ∧ i ∈ Λ.W d ∧ .list i d ∈ h}.encard ≤ m.count x ∧ m.count x ≤ Λ.J
  stages : ∀ x, stagings h i x ≤ 1 ∧ (m.mark x ≠ .spent → stagings h i x = 0)
  held : ∀ d, m.held d ≠ none → i ∈ Λ.W d ∧ .list i d ∈ h
  coin : ∀ d κ, m.held d = some (some κ) → Meets i d κ
  staged : ∀ d a lb, m.staged d a = some lb → lb.d = d ∧ a ∈ lb.places ∧ .stage i lb ∈ h ∧ ∃ x, (Λ.att d)[a]? = some x ∧
    m.mark x = .spent ∧ replies h i x = 0 ∧ ∀ d' a', m.staged d' a' ≠ none → (Λ.att d')[a']? = some x → d' = d ∧ a' = a
  answers : ∀ x, replies h i x ≤ 1 ∧ (m.mark x ≠ .spent → replies h i x = 0)
/-- What an event of the history shows. -/
def Shows (h : List Λ.Event) : Λ.Event → Prop
  | .list i d => i ∉ Λ.C ∧ (Λ.V d ⊆ Λ.S d ∧ #(Λ.V d) = Λ.T₀) ∧ (i ∈ Λ.V d → Λ.approves i d) ∧ Λ.Sets (Λ.S d) (Λ.W d) ∧
      (i ∈ Λ.W d → (Λ.att d).Nodup ∧ ∀ x ∈ Λ.att d, Λ.holds i x ∧ Λ.home x = (Λ.S d, Λ.W d))
  | .stage i lb => Meets i lb.d lb.κ ∧ .list i lb.d ∈ h
  | .tag i d κ => Meets i d κ
  | .respond i lb a => a ∈ lb.places ∧ .stage i lb ∈ h ∧
      (#(Λ.W lb.d) < 2 * Λ.f + 1 → ∀ l ∈ Λ.S lb.d \ Λ.W lb.d, l ∈ Λ.C ∨ .tag l lb.d lb.κ ∈ h)
  | .close .. => True
theorem Shows.cons {h : List Λ.Event} {e e' : Λ.Event} (s : Shows h e) : Shows (e' :: h) e := by
  cases e with
  | stage i lb => exact ⟨s.1, .tail _ s.2⟩
  | respond i lb a => exact ⟨s.1, .tail _ s.2.1, fun c l hl => (s.2.2 c l hl).imp_right (.tail _)⟩
  | _ => exact s
theorem lists_cons {h : List Λ.Event} {e i x} (ne : ∀ d, e = .list i d → x ∈ Λ.att d → i ∉ Λ.W d) :
    {d | x ∈ Λ.att d ∧ i ∈ Λ.W d ∧ Event.list i d ∈ e :: h} = {d | x ∈ Λ.att d ∧ i ∈ Λ.W d ∧ Event.list i d ∈ h} :=
  Set.ext fun d => and_congr_right fun a => and_congr_right fun w =>
    ⟨fun t => (List.mem_cons.1 t).resolve_left fun z => ne d z.symm a w, .tail _⟩
/-- An event that stages nothing, answers nothing and keeps the spent marks. -/
theorem Kept.quiet {h : List Λ.Event} {i : P} {m m' : Λ.Memory} (k : Kept h i m) {e : Λ.Event} (s : ∀ lb, e ≠ .stage i lb)
    (r : ∀ lb a, e ≠ .respond i lb a) (mark : ∀ x, m'.mark x = .spent ↔ m.mark x = .spent)
    (count : ∀ x, {d | x ∈ Λ.att d ∧ i ∈ Λ.W d ∧ .list i d ∈ e :: h}.encard ≤ m'.count x ∧ m'.count x ≤ Λ.J)
    (held : ∀ d, m'.held d = m.held d ∨ m'.held d = none ∨ m'.held d = some none ∧ i ∈ Λ.W d ∧ e = .list i d)
    (staged : ∀ d a, m'.staged d a = m.staged d a ∨ m'.staged d a = none) : Kept (e :: h) i m' := by
  have a x : stagings (e :: h) i x = stagings h i x := stagings_cons fun lb t => absurd t (s lb)
  have b x : replies (e :: h) i x = replies h i x := replies_cons fun lb a t => absurd t (r lb a)
  refine ⟨count, fun x => by rw [a, ne_eq, mark]; exact k.stages x, fun d c => ?_, fun d κ c => ?_, fun d a lb c => ?_,
    fun x => by rw [b, ne_eq, mark]; exact k.answers x⟩
  · rcases held d with z | z | ⟨-, w, z⟩
    exacts [(k.held d (z ▸ c)).imp_right (.tail _), absurd z c, ⟨w, z ▸ .head _⟩]
  · rcases held d with z | z | ⟨z, -⟩
    exacts [k.coin d κ (z ▸ c), by simp [z] at c, by simp [z] at c]
  · obtain ⟨u, v, w, x, y⟩ := k.staged d a lb (((staged d a).resolve_right (by simp [c])).symm.trans c)
    exact ⟨u, v, .tail _ w, x, y.1, (mark x).2 y.2.1, (b x).trans y.2.2.1,
      fun d' a' n => y.2.2.2 d' a' (((staged d' a').resolve_right n) ▸ n)⟩
theorem Kept.other {h : List Λ.Event} {i : P} {m} (k : Kept h i m) {e : Λ.Event} (ne : e.party ≠ i) : Kept (e :: h) i m :=
  k.quiet (fun _ t => ne (t ▸ rfl)) (fun _ _ t => ne (t ▸ rfl)) (fun _ => .rfl)
    (fun x => by rw [lists_cons]; exacts [k.count x, fun d t => absurd (by rw [t]; rfl) ne]) (fun _ => .inl rfl) fun _ _ => .inl rfl

theorem Kept.own {h : List Λ.Event} {m} {e : Λ.Event} (k : Kept h e.party m) (all : ∀ e ∈ h, Shows h e) (t : Tests h m e) :
    Kept (e :: h) e.party (after m e) := by
  cases e with
  | tag i d κ =>
    exact k.quiet (fun _ => nofun) (fun _ _ => nofun) (fun _ => .rfl) (fun x => by rw [lists_cons]; exacts [k.count x, fun _ e => by cases e])
      (fun _ => .inl rfl) fun _ _ => .inl rfl
  | list i d =>
    simp only [Event.party] at k ⊢
    by_cases w : i ∈ Λ.W d
    · have t := ((if_pos w).mp t.2.2).2.2
      rw [after, if_pos w]
      refine k.quiet (fun _ => nofun) (fun _ _ => nofun) (fun x => ?_) (fun x => ?_) (fun d' => ?_) fun _ _ => .inl rfl <;> dsimp only
      · split_ifs with c
        exacts [by simp [(t x c).2.2.1], .rfl]
      · split_ifs with c
        · refine ⟨le_trans (Set.encard_le_encard (t := insert d {d | x ∈ Λ.att d ∧ i ∈ Λ.W d ∧ Event.list i d ∈ h}) fun d' hd => ?_)
            ((Set.encard_insert_le _ d).trans (by push_cast; exact add_le_add_left (k.count x).1 _)), (t x c).2.2.2⟩
          rcases List.mem_cons.1 hd.2.2 with e | e
          exacts [by cases e; exact .inl rfl, .inr ⟨hd.1, hd.2.1, e⟩]
        · rw [lists_cons]; exacts [k.count x, fun d' e a => by cases e; exact absurd a c]
      · by_cases e : d' = d
        exacts [by subst e; exact .inr (.inr ⟨update_self .., w, rfl⟩), .inl (update_of_ne e ..)]
    · rw [after, if_neg w]
      exact k.quiet (fun _ => nofun) (fun _ _ => nofun) (fun _ => .rfl)
        (fun x => by rw [lists_cons]; exacts [k.count x, fun d' e _ => by cases e; exact w]) (fun _ => .inl rfl) fun _ _ => .inl rfl
  | close i d =>
    refine k.quiet (fun _ => nofun) (fun _ _ => nofun) (fun x => ?_) (fun x => by rw [lists_cons]; exacts [k.count x, fun _ e => by cases e])
      (fun d' => ?_) fun d' a => ?_ <;> dsimp only [after]
    · split_ifs with c
      exacts [by simp [c.2], .rfl]
    · by_cases e : d' = d
      exacts [by subst e; exact .inr (.inl (update_self ..)), .inl (update_of_ne e ..)]
    · by_cases e : d' = d
      exacts [by subst e; exact .inr (by rw [update_self]), .inl (by rw [update_of_ne e])]
  | respond i lb a =>
    simp only [Event.party] at k ⊢
    obtain ⟨-, -, -, x₀, hx₀, sp, zero, uniq⟩ := k.staged _ _ _ t.1
    have old d' a' (c : (after m (.respond i lb a)).staged d' a' ≠ none) :
        (after m (.respond i lb a)).staged d' a' = m.staged d' a' ∧ ¬ (d' = lb.d ∧ a' = a) := by
      dsimp only [after] at c ⊢
      by_cases e : d' = lb.d
      · subst e
        rw [update_self] at c ⊢
        by_cases e' : a' = a
        · subst e'; simp at c
        · exact ⟨update_of_ne e' .., fun t => e' t.2⟩
      · exact ⟨congrFun (update_of_ne e ..) a', fun t => e t.1⟩
    have cnt x (ne : x ≠ x₀) : replies (.respond i lb a :: h) i x = replies h i x :=
      replies_cons fun lb' a' e z => by cases e; exact ne (Option.some.inj (z.symm.trans hx₀))
    refine ⟨fun x => by rw [lists_cons]; exacts [k.count x, fun _ e => by cases e], fun x => by rw [stagings_cons]; exacts [k.stages x, fun _ e => by cases e],
      fun d c => (k.held d c).imp_right (.tail _), k.coin, fun d' a' lb' c => ?_, fun x => ?_⟩
    · obtain ⟨e, ne⟩ := old d' a' (by simp [c])
      obtain ⟨u, v, w, x, y⟩ := k.staged d' a' lb' (e.symm.trans c)
      exact ⟨u, v, .tail _ w, x, y.1, y.2.1, (cnt x fun z => ne (uniq d' a' (by simp [← e, c]) (z ▸ y.1))).trans y.2.2.1,
        fun d'' a'' n => y.2.2.2 d'' a'' ((old d'' a'' n).1 ▸ n)⟩
    · by_cases e : x = x₀
      · subst e; exact ⟨(count_le ..).trans (add_le_add_left zero.le 1), fun n => absurd sp n⟩
      · rw [cnt x e]; exact k.answers x
  | stage i lb =>
    simp only [Event.party] at k ⊢
    have hd : m.held lb.d ≠ none := by rcases t.1 with c | c <;> simp [c]
    have nd : (Λ.att lb.d).Nodup := ((all _ (k.held _ hd).2).2.2.2.2 (k.held _ hd).1).1
    have listed x (hx : lb.Names x) : m.mark x = .listed := by
      obtain ⟨a, ha, e⟩ := hx
      obtain ⟨x', e', l⟩ := t.2 a ha
      cases e.symm.trans e'; exact l
    have new d' a' : d' = lb.d ∧ a' ∈ lb.places ∧ (after m (.stage i lb)).staged d' a' = some lb ∨
        (after m (.stage i lb)).staged d' a' = m.staged d' a' := by
      dsimp only [after]
      by_cases e : d' = lb.d
      · subst e; by_cases e' : a' ∈ lb.places <;> simp [e']
      · exact .inr (congrFun (update_of_ne e ..) a')
    have spent d' a' x (n : m.staged d' a' ≠ none) (e : (Λ.att d')[a']? = some x) : m.mark x = .spent := by
      obtain ⟨lb', c⟩ := Option.ne_none_iff_exists'.1 n
      obtain ⟨-, -, -, x', e', s, -⟩ := k.staged d' a' lb' c
      cases e.symm.trans e'; exact s
    have yes x (c : lb.Names x) : (after m (.stage i lb)).mark x = .spent := if_pos c
    have no x (c : ¬ lb.Names x) : (after m (.stage i lb)).mark x = m.mark x := if_neg c
    have rep x : replies (.stage i lb :: h) i x = replies h i x := replies_cons fun _ _ => nofun
    have hold d' (e : d' ≠ lb.d) : (after m (.stage i lb)).held d' = m.held d' := update_of_ne e ..
    refine ⟨fun x => by rw [lists_cons]; exacts [k.count x, fun _ e => by cases e], fun x => ?_, fun d' c => ?_, fun d' κ c => ?_,
      fun d' a' lb' c => ?_, fun x => ?_⟩
    · by_cases c : lb.Names x
      · exact ⟨(count_le ..).trans (add_le_add_left ((k.stages x).2 (by simp [listed x c])).le 1), fun n => absurd (yes x c) n⟩
      · rw [no x c]; rw [stagings_cons]; exacts [k.stages x, fun lb' e => by cases e; exact c]
    · by_cases e : d' = lb.d
      exacts [e ▸ (k.held _ hd).imp_right (.tail _), (k.held d' (hold d' e ▸ c)).imp_right (.tail _)]
    · by_cases e : d' = lb.d
      · subst e
        cases (show (after m (.stage i lb)).held lb.d = some (some lb.κ) by simp [after]).symm.trans c
        exact t.1.elim And.right (k.coin _ _)
      · exact k.coin d' κ (hold d' e ▸ c)
    · rcases new d' a' with ⟨rfl, ha, e⟩ | e
      · cases c.symm.trans e
        obtain ⟨x, hx, l⟩ := t.2 a' ha
        refine ⟨rfl, ha, .head _, x, hx, yes x ⟨a', ha, hx⟩, (rep x).trans ((k.answers x).2 (by simp [l])), fun d'' a'' n e' => ?_⟩
        rcases new d'' a'' with ⟨rfl, -, -⟩ | e''
        · exact ⟨rfl, (List.getElem?_inj (List.getElem?_eq_some_iff.1 e').1 nd).1 (e'.trans hx.symm)⟩
        · cases l.symm.trans (spent d'' a'' x (e'' ▸ n) e')
      · obtain ⟨u, v, w, x, y⟩ := k.staged d' a' lb' (e.symm.trans c)
        have nn : ¬ lb.Names x := fun z => by cases (listed x z).symm.trans y.2.1
        refine ⟨u, v, .tail _ w, x, y.1, (no x nn).trans y.2.1, (rep x).trans y.2.2.1, fun d'' a'' n e' => ?_⟩
        rcases new d'' a'' with ⟨rfl, ha, -⟩ | e''
        exacts [absurd ⟨a'', ha, e'⟩ nn, y.2.2.2 d'' a'' (e'' ▸ n) e']
    · rw [rep]
      by_cases c : lb.Names x
      exacts [⟨(k.answers x).1, fun n => absurd (yes x c) n⟩, no x c ▸ k.answers x]

theorem run_facts (fit : Λ.Fits) {h m} (r : Run (Λ := Λ) h m) : (∀ i, Kept h i (m i)) ∧ ∀ e ∈ h, Shows h e := by
  induction r with
  | start => exact ⟨fun i => ⟨by simp, by simp [stagings], by simp, by simp, by simp, by simp [replies]⟩, by simp⟩
  | @step h m e _ honest t ih =>
    have k := ih.1 e.party
    refine ⟨fun i => ?_, fun e' he => (List.mem_cons.1 he).elim (fun z => z.symm ▸ Shows.cons (e := e) (e' := e) ?_) fun z => (ih.2 e' z).cons⟩
    · by_cases c : i = e.party
      · subst c; rw [update_self]; exact k.own ih.2 t
      · rw [update_of_ne c]; exact (ih.1 i).other (Ne.symm c)
    · cases e with
      | list i d =>
        refine ⟨honest, t.1, t.2.1, ?_, fun w => ((if_pos w).mp t.2.2).2.imp_right fun a x hx => ⟨(a x hx).1, (a x hx).2.1⟩⟩
        by_cases w : i ∈ Λ.W d
        · obtain ⟨ne, -, a⟩ := (if_pos w).mp t.2.2
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
          simpa only [(a x hx).2.1] using (fit.bound i x (a x hx).1).2
        · exact ((if_neg w).mp t.2.2).2
      | stage i lb => exact ⟨t.1.elim And.right (k.coin _ _), (k.held _ (by rcases t.1 with c | c <;> simp [c])).2⟩
      | tag i d κ => exact t.2.2
      | respond i lb a => exact ⟨(k.staged _ _ _ t.1).2.1, (k.staged _ _ _ t.1).2.2.1, t.2⟩
      | close i d => trivial

theorem marks : Marks := by
  intro P F _ _ _ Λ fit h m r
  obtain ⟨k, s⟩ := run_facts fit r
  have work d (o : Opened h d) g (hg : g ∈ Λ.W d \ Λ.C) : .list g d ∈ h := o.1.elim fun l hl =>
    o.2 g (sdiff_subset_sdiff (s _ hl).2.2.2.1.2.1 Subset.rfl hg)
  refine ⟨fun i x hi hx => le_trans (Set.encard_le_encard fun d hd => ?_) (((k i).count x).1.trans (Nat.cast_le.2 ((k i).count x).2)),
    fun d o x hx g hg => (((s _ (work d o g hg)).2.2.2.2 (mem_sdiff.1 hg).1).2 x hx).1,
    fun i x => ((k i).stages x).1, fun i x => ((k i).answers x).1,
    fun lb a rel => ?_⟩
  · obtain ⟨l, hl⟩ := hd.2.1
    obtain ⟨g, hg⟩ := sdiff_nonempty_of_card_lt_card (fit.few.trans_lt (s _ hl).2.2.2.1.2.2)
    have e := (((s _ (work d hd.2 g hg)).2.2.2.2 (mem_sdiff.1 hg).1).2 x hd.1).2
    have w : i ∈ Λ.W d := by simpa only [e] using (fit.bound i x hx).1
    exact ⟨hd.1, w, work d hd.2 i (mem_sdiff.2 ⟨w, hi⟩)⟩
  · obtain ⟨i, hi⟩ := rel.1
    have si := s _ hi
    have li := s _ (s _ si.2.1).2
    have st g (hg : g ∈ Λ.W lb.d \ Λ.C) : .stage g lb ∈ h := (s _ (rel.2 g hg)).2.1
    have same : lb.κ = Λ.coin lb.d := by
      obtain ⟨H, card, meets⟩ : ∃ H : Finset P, Λ.f < #H ∧ ∀ g ∈ H, Meets g lb.d lb.κ := by
        have f := fit.few; have t := fit.majority; have z := li.2.2.2.1.1
        by_cases c : #(Λ.W lb.d) < 2 * Λ.f + 1
        · refine ⟨Λ.S lb.d \ Λ.C, by have := le_card_sdiff Λ.C (Λ.S lb.d); omega, fun g hg => ?_⟩
          by_cases w : g ∈ Λ.W lb.d
          · exact (s _ (st g (mem_sdiff.2 ⟨w, (mem_sdiff.1 hg).2⟩))).1
          · exact s _ ((si.2.2 c g (mem_sdiff.2 ⟨(mem_sdiff.1 hg).1, w⟩)).resolve_left (mem_sdiff.1 hg).2)
        · exact ⟨Λ.W lb.d \ Λ.C, by have := le_card_sdiff Λ.C (Λ.W lb.d); omega, fun g hg => (s _ (st g hg)).1⟩
      exact eq_of_degrees_lt_of_eval_index_eq H fit.apart.injOn ((s _ si.2.1).1.1.trans_lt (Nat.cast_lt.2 card))
        ((fit.degree _).trans_lt (Nat.cast_lt.2 card)) fun g hg => (meets g hg).2
    refine ⟨same, si.1, st, fun u => ?_⟩
    obtain ⟨h₁, h₂, e⟩ := List.append_of_mem si.2.1
    have o := u i lb h₂ ⟨h₁, e.symm⟩ same
    have sub : h₂ ⊆ h := fun z hz => e ▸ List.mem_append_right _ (.tail _ hz)
    have o' : Opened h lb.d := ⟨o.1.imp fun _ => @sub _, fun l hl => sub (o.2 l hl)⟩
    exact ⟨o', sdiff_nonempty_of_card_lt_card (li.2.1.2 ▸ fit.few.trans_lt fit.approvers), fun v hv =>
      (s _ (o'.2 v (sdiff_subset_sdiff li.2.1.1 Subset.rfl hv))).2.2.1 (mem_sdiff.1 hv).1⟩
end PackedResponses.Proof
