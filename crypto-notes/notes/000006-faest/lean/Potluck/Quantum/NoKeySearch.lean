import Faest.QProof.Rec
import Faest.QProof.Run
import Faest.QProof.HopFSLog
/-! The paper's search lemma: a classical first phase is charged linearly. -/
namespace Faest.Quantum.NoKey
variable {m d : Nat} {α β : Type}

/-- The expected value of `f` on the output and the log of the classical queries. -/
noncomputable def lrun (H : Fn m) (f : α → Cache m → Rat) : QProg (RO m) m d α → Cache m → QState d → Rat
  | .pure a, c, ψ => f a c * qnorm ψ
  | .unif _ k, c, ψ => avg fun i => lrun H f (k i) c ψ
  | .query q k, c, ψ => lrun H f (k (H q)) ((q, H q) :: c) ψ
  | .gate U _ k, c, ψ => lrun H f k c (applyGate U ψ)
  | .measure b k, c, ψ => lrun H f (k true) c (cut b true ψ) + lrun H f (k false) c (cut b false ψ)
  | .qquery x put _ k, c, ψ => lrun H f k c fun w => ψ (put (H (x w)) w)

theorem lrun_out (H : Fn m) (f : α → Rat) (p : QProg (RO m) m d α) (c ψ) :
    lrun H (fun a _ => f a) p c ψ = p.run H ψ f := by
  unfold QProg.run
  induction p generalizing c ψ <;> simp only [lrun, QProg.runK, *]

theorem lrun_add (H : Fn m) (f g : α → Cache m → Rat) (p : QProg (RO m) m d α) (c ψ) :
    lrun H (fun a c => f a c + g a c) p c ψ = lrun H f p c ψ + lrun H g p c ψ := by
  induction p generalizing c ψ <;> simp only [lrun, avg_add, *] <;> grind

/-- `x` is a possible output when the classical queries are answered from `D`. -/
def QRuns (D : Cache m) (x : α) : QProg (RO m) m d α → Prop
  | .pure a => a = x
  | .unif _ k => ∃ i, QRuns D x (k i)
  | .query q k => ∃ a, D.lookup q = some a ∧ QRuns D x (k a)
  | .gate _ _ k => QRuns D x k
  | .measure _ k => ∃ r, QRuns D x (k r)
  | .qquery _ _ _ k => QRuns D x k

theorem lrun_mono {H : Fn m} {f g : α → Cache m → Rat} (p : QProg (RO m) m d α) {c0} (h0 : LogOK H c0)
    (h : ∀ x c D, LogOK H D → KeysNodup D → c0 ⊆ D → D ⊆ c → QRuns D x p → f x c ≤ g x c) (ψ) :
    lrun H f p c0 ψ ≤ lrun H g p c0 ψ := by
  induction p generalizing c0 ψ with
  | pure a =>
    obtain ⟨D, k, s, t⟩ := exists_dedup (fun _ => true) h0
    exact Rat.mul_le_mul_of_nonneg_right
      (h a c0 D (fun e he => h0 e (s e he).1) k (fun e he => t e he rfl) (fun e he => (s e he).1) rfl) (qnorm_nonneg ψ)
  | unif n k ih => exact avg_mono fun i => ih i h0 (fun x c D a b s t r => h x c D a b s t ⟨i, r⟩) ψ
  | query q k ih =>
    exact ih _ (h0.cons q) (fun x c D a b s t r => h x c D a b (fun _ e => s (List.mem_cons_of_mem _ e)) t
      ⟨_, b.lookup_of_mem (s List.mem_cons_self), r⟩) ψ
  | gate U _ k ih => exact ih h0 h _
  | measure b k ih =>
    have := fun i => ih i h0 (fun x c D a b s t r => h x c D a b s t ⟨i, r⟩) (cut b i ψ)
    have h1 := this true
    have h2 := this false
    simp only [lrun]; grind
  | qquery x put _ k ih => exact ih h0 h _

open Classical in
/-- Run against the overwritten oracle and test the log. -/
noncomputable def test (ov : Query → Option (BitVec m)) (E : Cache m → Prop) :
    QProg (RO m) m d α → Cache m → QProg (RO m) m d Bool
  | .pure _, c => .pure (decide (E c))
  | .unif n k, c => .unif n fun i => test ov E (k i) c
  | .query q k, c => .query q fun r => test ov E (k ((ov q).getD r)) ((q, (ov q).getD r) :: c)
  | .gate U h k, c => .gate U h (test ov E k c)
  | .measure b k, c => .measure b fun r => test ov E (k r) c
  | .qquery x put hk k, c => .qquery x (fun y w => put ((ov (x w)).getD y) w)
      (fun y w => ⟨(hk _ w).1, by simp only [(hk _ w).1, (hk _ w).2]⟩) (test ov E k c)

variable {ov : Query → Option (BitVec m)} {E : Cache m → Prop} {L : List Query}

theorem test_run (H : Fn m) (p : QProg (RO m) m d α) (c ψ) :
    (test ov E p c).run H ψ b2r = lrun (ovr ov H) (fun _ c => ind (E c)) p c ψ := by
  unfold QProg.run
  induction p generalizing c ψ with
  | pure a => simp only [test, lrun, QProg.runK, b2r_eq, decide_eq_true_eq]
  | _ => simp only [test, lrun, QProg.runK, ovr, *]

theorem test_within {p : QProg (RO m) m d α} (h : p.Within L) (c) : (test ov E p c).Within L := by
  induction p generalizing c with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i) c
  | query q k ih => exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
  | gate U _ k ih => exact ih h c
  | measure b k ih => exact fun i => ih i (h i) c
  | qquery x put _ k ih => exact ⟨h.1, ih h.2 c⟩

theorem test_atMost {a b n} {p : QProg (RO m) m d α} (h : p.AtMost a b n) (c) : (test ov E p c).AtMost a b n := by
  induction p generalizing c n with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i) c
  | query q k ih =>
    simp only [test, QProg.AtMost] at h ⊢
    split <;> rename_i e
    · rw [ite_eq_left e] at h; exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
    · rw [ite_eq_right e] at h; exact fun r => ih _ (h _) _
  | gate U _ k ih => exact ih h c
  | measure b k ih => exact fun i => ih i (h i) c
  | qquery x put _ k ih =>
    simp only [test, QProg.AtMost] at h ⊢
    split <;> rename_i e
    · rw [ite_eq_left e] at h; exact ⟨h.1, ih h.2 _⟩
    · rw [ite_eq_right e] at h; exact ih h _

theorem test_prob {p : QProg (RO m) m d α} (h : p.Within L) (c) :
    (E0 L fun H => lrun (ovr ov H) (fun _ c => ind (E c)) p c (qinit d)) = probQROM (test ov E p c) := by
  rw [probQROM_eq (test_within h c)]; simp only [test_run]

/-- The other oracles are fixed to `F`, and the points of `D` to their values. -/
def given (tags : List Tag) (F : Fn m) (D : Cache m) (q : Query) : Option (BitVec m) :=
  if q.tag ∈ tags then D.lookup q else some (F q)

def onTop (D c : Cache m) : Cache m := c.filter (fun e => (D.lookup e.1).isNone) ++ D

theorem mem_onTop {D c : Cache m} {e} : e ∈ onTop D c ↔ (e ∈ c ∧ D.lookup e.1 = none) ∨ e ∈ D := by
  simp only [onTop, List.mem_append, List.mem_filter, Option.isNone_iff_eq_none]

theorem not_key {D : Cache m} {x} : D.lookup x = none ↔ x ∉ D.map (·.1) := by
  rw [lookup_eq_none_iff']
  exact ⟨fun h k => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 k; exact h e.2 he,
    fun h a k => h (List.mem_map.2 ⟨_, k, rfl⟩)⟩

variable {tags : List Tag} {P : Fn m → Cache m → Prop} {n : Nat} {δ : Tag → Rat}

theorem recP_given (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t) {F D nq} (hD : KeysNodup D)
    (hT : ∀ e ∈ D, e.1.tag ∈ tags) (hl : D.length + nq ≤ n) (h0 : ¬ P F D) :
    RecP tags (fun _ c => P F (onTop D c)) nq δ where
  off _ _ _ _ h := h
  mono _ c c' s h := hP.mono F _ _
    (fun e he ht => mem_onTop.2 ((mem_onTop.1 he).imp_left fun k => ⟨s e k.1 ht, k.2⟩)) h
  nil _ := h0
  step _ c x hx hn ht hc hf hp := by
    cases e : D.lookup x with
    | some b =>
      have this (a) : onTop D ((x, a) :: c) = onTop D c := by
        simp only [onTop, List.filter_cons, e, Option.isNone_some, Bool.false_eq_true, ite_false]
      simp only [this, ind_false hp, avg_zero]; exact hδ _
    | none =>
      have this (a) : onTop D ((x, a) :: c) = (x, a) :: onTop D c := by
        simp only [onTop, List.filter_cons, e, Option.isNone_none, ite_true, List.cons_append]
      simp only [this]
      refine hP.step F _ x hx ?_ (fun e he => (mem_onTop.1 he).elim (ht e ·.1) (hT e)) ?_ ?_ hp
      · rw [onTop, List.map_append, List.nodup_append]
        refine ⟨hn.sublist (List.filter_sublist.map _), hD, fun a ha b hb k => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact not_key.1 (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hy).2) (k ▸ hb)
      · have := List.length_filter_le (fun e : Query × BitVec m => (D.lookup e.1).isNone) c
        rw [onTop, List.length_append]; omega
      · intro k
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 k
        rcases mem_onTop.1 hy with k | k
        · exact hf (List.mem_map.2 ⟨y, k.1, rfl⟩)
        · exact not_key.1 e (List.mem_map.2 ⟨y, k, rfl⟩)

theorem test_leaf (hP : RecP tags P n δ) (F H : Fn m) (D) (p : QProg (RO m) m d α) {c c' : Cache m}
    (h : ∀ e ∈ c, e.1.tag ∈ tags → e ∈ onTop D c') :
    (test (given tags F D) (P F) p c).AllLog H c' fun b c' => b = true → P F (onTop D c') := by
  induction p generalizing c c' with
  | pure a => exact fun k => hP.mono F _ _ h (by simpa using k)
  | unif n k ih => exact fun i => ih i h
  | query q k ih =>
    refine ih _ fun e he ht => mem_onTop.2 ?_
    rcases List.mem_cons.1 he with rfl | he
    · rw [given, ite_eq_left ht]
      cases e : D.lookup q with
      | none => exact .inl ⟨List.mem_cons_self, rfl⟩
      | some b => exact .inr (mem_of_lookup e)
    · exact (mem_onTop.1 (h e he ht)).imp_left fun k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i h
  | qquery x put _ k ih => exact ih h

theorem first_phase (hP : RecP tags P n δ) {δm B : Rat} (hm0 : 0 ≤ δm) (hB : 0 ≤ B) (hm : ∀ t, δ t ≤ δm) {nq : Nat}
    (F : Fn m) {k : α → QProg (RO m) m d β}
    (hk : ∀ a (D c : Cache m), KeysNodup D → (∀ e ∈ D, e.1.tag ∈ tags) → D.length + nq ≤ n → ¬ P F D →
      (∀ e ∈ c, e.1.tag ∈ tags → e ∈ D) → probQROM (test (given tags F D) (P F) (k a) c) ≤ B)
    (p : Prog (RO m) α) {g : Nat} {D c : Cache m} (hw : ((QProg.ofProg p).bind k).Within L)
    (hg : (QProg.ofProg p : QProg (RO m) m d α).AtMost (fun q : Query => q.tag ∈ tags) (·.tag ∈ tags) g)
    (hD : KeysNodup D) (hT : ∀ e ∈ D, e.1.tag ∈ tags) (hl : D.length + g + nq ≤ n) (h0 : ¬ P F D)
    (hc : ∀ e ∈ c, e.1.tag ∈ tags → e ∈ D) :
    (E0 L fun H => lrun (ovr (given tags F D) H) (fun _ c => ind (P F c)) ((QProg.ofProg p).bind k) c (qinit d))
      ≤ g * δm + B := by
  have nn (g : Nat) : 0 ≤ (g : Rat) * δm := Rat.mul_nonneg Rat.natCast_nonneg hm0
  induction p generalizing g D c with
  | pure a =>
    rw [test_prob hw]
    exact Rat.le_trans (hk a D c hD hT (by omega) h0 hc) (by have := nn g; grind)
  | unif j f ih =>
    simp only [QProg.ofProg, QProg.bind, lrun, E0]
    rw [Es_avg]
    exact avg_le fun i => ih i (hw i) (hg i) hD hT hl h0 hc
  | query q f ih =>
    simp only [QProg.ofProg, QProg.bind, lrun]
    simp only [QProg.ofProg, QProg.AtMost, decide_eq_true_eq] at hg
    by_cases ht : q.tag ∈ tags
    case neg =>
      rw [ite_eq_right ht] at hg
      have this (H) : ovr (given tags F D) H q = F q := by simp only [ovr, given, ite_eq_right ht, Option.getD_some]
      simp only [this]
      exact ih _ (hw.2 _) (hg _) hD hT hl h0 (List.forall_mem_cons.2 ⟨fun k => absurd k ht, hc⟩)
    rw [ite_eq_left ht] at hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have eg : ((g + 1 : Nat) : Rat) * δm + B = δm + (g * δm + B) := by rw [Rat.natCast_add]; grind
    rw [eg]
    cases e : D.lookup q with
    | some b =>
      have this (H) : ovr (given tags F D) H q = b := by simp only [ovr, given, ite_eq_left ht, e, Option.getD_some]
      simp only [this]
      exact Rat.le_trans (ih (g := g) _ (hw.2 _) (hg.2 _) hD hT (by omega) h0
        (List.forall_mem_cons.2 ⟨fun _ => mem_of_lookup e, hc⟩)) (by clear ih hk; grind)
    | none =>
      have this (H) : ovr (given tags F D) H q = H q := by simp only [ovr, given, ite_eq_left ht, e, Option.getD_none]
      simp only [this, E0]
      rw [Es_read hw.1 fun a H => lrun (ovr (given tags F D) H) (fun _ c => ind (P F c))
        ((QProg.ofProg (f a)).bind k) ((q, a) :: c) (qinit d)]
      have this (H a) : ovr (given tags F D) (upd H q a) = ovr (given tags F ((q, a) :: D)) H := by
        funext y
        by_cases k : y = q
        · subst k; simp only [ovr, given, ite_eq_left ht, e, lookup_cons_self, upd_same, Option.getD_none, Option.getD_some]
        · simp only [ovr, given, lookup_cons_ne k, upd_ne _ _ k]
      simp only [this]
      refine Rat.le_trans (avg_mono (g := fun a => ind (P F ((q, a) :: D)) + (g * δm + B)) fun a => ?_) ?_
      · by_cases hp : P F ((q, a) :: D)
        · rw [ind_true hp]
          show E0 _ _ ≤ _
          rw [test_prob (hw.2 a)]
          exact Rat.le_trans (probQROM_le_one _) (by have := nn g; clear ih hk; grind)
        · rw [ind_false hp, Rat.zero_add]
          exact ih a (hw.2 a) (hg.2 a) (hD.cons e a) (List.forall_mem_cons.2 ⟨ht, hT⟩)
            (by rw [List.length_cons]; omega) hp
            (List.forall_mem_cons.2 ⟨fun _ => List.mem_cons_self, fun e a b => List.mem_cons_of_mem _ (hc e a b)⟩)
      · rw [avg_add, avg_const]
        exact Rat.add_le_add_right.2 (Rat.le_trans (hP.step F D q ht hD hT (by omega) (not_key.1 e) h0) (hm _))

theorem given_nil (F H : Fn m) (q) : ovr (given tags F []) H q = if q.tag ∈ tags then H q else F q := by
  unfold ovr given; split <;> rfl

theorem Es_given (F : Fn m) (f : Fn m → Rat) (L : List Query) (H0) :
    Es L (fun H => f (ovr (given tags F []) H)) H0 = Es (L.filter (·.tag ∈ tags)) f (ovr (given tags F []) H0) := by
  induction L generalizing H0 with
  | nil => rfl
  | cons x L ih =>
    by_cases h : x.tag ∈ tags
    · rw [List.filter_cons_of_pos (by simpa using h)]
      refine avg_congr fun a => (ih _).trans (congrArg _ (funext fun y => ?_))
      by_cases k : y = x
      · subst k; simp only [given_nil, ite_eq_left h, upd_same]
      · simp only [given_nil, upd_ne _ _ k]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      refine Eq.trans (avg_congr fun a => (ih _).trans (congrArg _ (funext fun y => ?_))) (avg_const _)
      by_cases k : y = x
      · subst k; simp only [given_nil, ite_eq_right h]
      · simp only [given_nil, upd_ne _ _ k]

/-- The probability that the log of the classical queries satisfies `P`. -/
noncomputable def logProb (L : List Query) (P : Fn m → Cache m → Prop) (p : QProg (RO m) m d α) : Rat :=
  E0 L fun H => lrun H (fun _ c => ind (P H c)) p [] (qinit d)

theorem search (hn : tags.Nodup) (hP : RecP tags P n δ) {δm r0 : Rat} {r : Tag → Rat} (hδ : ∀ t, 0 ≤ δ t ∧ δ t ≤ δm)
    (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t) {gt nt : Tag → Nat}
    (hr0 : 0 < r0 ∧ ((tags.map nt).sum : Nat) / (2 : Rat) ^ m ≤ r0 * r0)
    {p : Prog (RO m) α} {k : α → QProg (RO m) m d β} (hw : ((QProg.ofProg p).bind k).Within L)
    (hg : ∀ t, (QProg.ofProg p : QProg (RO m) m d α).AtMost (fun q : Query => q.tag = t) (·.tag = t) (gt t))
    (hk : ∀ a t, (k a).AtMost (fun q : Query => q.tag = t) (·.tag = t) (nt t))
    (hs : (tags.map gt).sum + (tags.map nt).sum ≤ n) :
    logProb L P ((QProg.ofProg p).bind k) ≤
      ((tags.map gt).sum : Nat) * δm + (lsum tags (fun t => nt t * r t) + r0) ^ 2 := by
  unfold logProb E0
  rw [← Es_tower (S := L.filter (·.tag ∈ tags)) fun x h => (List.mem_filter.1 h).1]
  refine Es_le_on fun F hF => ?_
  have same : Same (L.filter (·.tag ∈ tags)) F (ovr (given tags F []) fun _ => 0) := fun q hq => by
    rw [given_nil]; split
    · rename_i h; exact (hF q fun k => hq (List.mem_filter.2 ⟨k, by simpa using h⟩)).symm
    · rfl
  rw [← Es_inv _ same, ← Es_given]
  have e (H c) : ind (P (ovr (given tags F []) H) c) = ind (P F c) := ind_congr
    ⟨hP.off _ _ _ fun q h => by rw [given_nil, ite_eq_right h], hP.off _ _ _ fun q h => by rw [given_nil, ite_eq_right h]⟩
  simp only [e]
  refine first_phase (nq := (tags.map nt).sum) hP (Rat.le_trans (hδ .H0).1 (hδ .H0).2) (pow_two_nonneg _) (hδ · |>.2) F
    (fun a D c hD hT hl h0 hc => ?_) p hw (QProg.atMost_tags _ gt _ (fun t _ => hg t) (Nat.le_refl _))
    List.nodup_nil (by simp) (by simpa using hs) (hP.nil F) (by simp)
  exact record hn (recP_given hP (hδ · |>.1) hD hT hl h0) hr hr0 _ nt (fun t _ => test_atMost (hk a t) c)
    (Nat.le_refl _) fun H => test_leaf hP F H D _ hc

end Faest.Quantum.NoKey
