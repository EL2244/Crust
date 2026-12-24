import Mathlib
/-! The policy LEX (Theorem 7). -/
set_option linter.deprecated false
namespace SlotLex
abbrev Srt (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

/-- phi(w) = sum_i C(d_i+k-i+1, k-i+1); letters past position k count 1 each -/
def phi : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, d :: w => (d+k).choose k + phi (k-1) w

lemma ch_mono (d k : ℕ) : (d+(k-1)).choose (k-1) ≤ (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k => rw [← add_assoc, Nat.choose_succ_succ']; simp
lemma phi_pred (w : List ℕ) : ∀ k, phi (k-1) w ≤ phi k w := by
  induction w with
  | nil => simp [phi]
  | cons d w ih => intro k; exact Nat.add_le_add (ch_mono d k) (ih _)
lemma phi_merge (s : ℕ → ℕ → Bool) : ∀ (a b : List ℕ) (k : ℕ), phi k (a.merge b s) ≤ phi k a + phi k b
  | [], b, k => by simp
  | x :: a, [], k => by simp
  | x :: a, y :: b, k => by
    rw [List.cons_merge_cons]
    split_ifs
    · have := phi_merge s a (y :: b) (k-1)
      have := phi_pred (y :: b) k
      simp only [phi] at *; omega
    · have := phi_merge s (x :: a) b (k-1)
      have := phi_pred (x :: a) k
      simp only [phi] at *; omega
lemma phi_lt (w : List ℕ) : ∀ k d, Srt w → w.length ≤ k → (∀ x ∈ w, x ≤ d) → phi k w < (d+1+k).choose k := by
  induction w with
  | nil => intro k d _ _ _; exact Nat.choose_pos (by omega)
  | cons x w ih =>
    intro k d hs hl hd
    obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by simp at hl; omega⟩
    have h1 := ih k d (List.pairwise_cons.1 hs).2 (by simpa using hl) (fun y hy => hd y (by simp [hy]))
    have h2 : (x+(k+1)).choose (k+1) ≤ (d+1+k).choose (k+1) :=
      Nat.choose_le_choose _ (by have := hd x (by simp); omega)
    rw [← add_assoc, Nat.choose_succ_succ']
    simp only [phi, Nat.add_sub_cancel]; omega
lemma phi_ge {w : List ℕ} (hs : Srt w) {x : ℕ} (hx : x ∈ w) (k : ℕ) : (x+k).choose k ≤ phi k w := by
  cases w with
  | nil => simp at hx
  | cons d w =>
    have : x ≤ d := by
      rcases List.mem_cons.1 hx with rfl | h
      · rfl
      · exact (List.pairwise_cons.1 hs).1 x h
    exact (Nat.choose_le_choose k (by omega)).trans (Nat.le_add_right _ _)
/-- phi k is strictly monotone for the lexicographic order (prefix first), when the smaller word a is sorted and of length <= k -/
theorem phi_strict : ∀ (a b : List ℕ) (k : ℕ), Srt a → a.length ≤ k → a < b → phi k a < phi k b
  | [], [], _ => by simp
  | _ :: _, [], _ => by simp
  | [], y :: b, k => fun _ _ _ => Nat.add_pos_left (Nat.choose_pos (by omega)) _
  | x :: a, y :: b, k => by
    intro hs hl h
    rcases List.cons_lt_cons_iff.1 h with h | ⟨rfl, h'⟩
    · have h1 := phi_lt (x :: a) k x hs hl (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | h
        · rfl
        · exact (List.pairwise_cons.1 hs).1 z h)
      have h2 : (x+1+k).choose k ≤ (y+k).choose k := Nat.choose_le_choose _ (by omega)
      exact lt_of_lt_of_le h1 (h2.trans (Nat.le_add_right _ _))
    · exact Nat.add_lt_add_left
        (phi_strict a b (k-1) (List.pairwise_cons.1 hs).2 (by simp at hl; omega) h') _
lemma phi_mono {a b : List ℕ} {k : ℕ} (hs : Srt a) (hl : a.length ≤ k) (h : a ≤ b) : phi k a ≤ phi k b := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · exact (phi_strict a b k hs hl h).le
lemma take_lt : ∀ (l : List ℕ) (k : ℕ), k < l.length → l.take k < l
  | [], _ => by simp
  | x :: l, 0 => by simp
  | x :: l, k+1 => fun h => List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, take_lt l k (by simpa using h)⟩)

lemma fold (r : ℕ) : ∀ (l : List ℕ) (k : ℕ), Srt l → l[k]? = some r →
    phi (k+1) (l.filter (r < ·) ++ [r+1]) = phi (k+1) (l.take (k+1)) + 1 ∧ (l.filter (r < ·)).length ≤ k
  | [], _ => by simp
  | x :: l, k => by
    intro hs h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    have hnil : x ≤ r → l.filter (r < ·) = [] := fun hx =>
      List.filter_eq_nil_iff.2 (fun y hy => by have := h1 y hy; simp; omega)
    cases k with
    | zero =>
      obtain rfl : x = r := by simpa using h
      simp [hnil le_rfl, phi]
    | succ k =>
      have h' : l[k]? = some r := by simpa using h
      obtain ⟨ih, il⟩ := fold r l k h2 h'
      by_cases hx : r < x
      · simp [hx, phi, ih, il, add_assoc]
      · have := h1 r (List.mem_of_getElem? h')
        obtain rfl : x = r := by omega
        rw [hnil le_rfl] at ih
        simp only [List.filter_cons, lt_irrefl, decide_false, hnil le_rfl, List.take_succ_cons]
        simp only [phi, List.nil_append, add_zero] at ih
        simp only [phi, Bool.false_eq_true, if_false, List.nil_append, Nat.add_sub_cancel, add_zero]
        rw [show x+1+(k+1+1) = (x+1+(k+1))+1 by ring, Nat.choose_succ_succ', ih,
          show x+(k+1+1) = x+1+(k+1) by ring]
        simp; omega

/-- the word of a multiset of class maxima -/
def wd (m : Multiset ℕ) : List ℕ := m.sort (· ≥ ·)
lemma wd_srt (m) : Srt (wd m) := Multiset.pairwise_sort _ _
lemma wd_coe (m) : (wd m : Multiset ℕ) = m := Multiset.sort_eq _ _
lemma wd_len (m) : (wd m).length = m.card := Multiset.length_sort _
lemma mem_wd {m x} : x ∈ wd m ↔ x ∈ m := Multiset.mem_sort _
lemma wd_eq {l : List ℕ} {m} (hs : Srt l) (h : (l : Multiset ℕ) = m) : wd m = l :=
  List.Perm.eq_of_pairwise' (wd_srt m) hs (Multiset.coe_eq_coe.1 ((wd_coe m).trans h.symm))
theorem phi_union (k : ℕ) (a b : Multiset ℕ) : phi k (wd (a+b)) ≤ phi k (wd a) + phi k (wd b) := by
  rw [wd_eq ((wd_srt a).merge (wd_srt b))]
  · exact phi_merge _ _ _ _
  · rw [Multiset.coe_eq_coe.2 (List.merge_perm_append _), ← Multiset.coe_add, wd_coe, wd_coe]

/-- LEX with k+1 slots: fold all items of depth <= r = u_(k+1) into one item of depth r+1 -/
def LEX (k : ℕ) (u : Multiset ℕ) : Multiset ℕ :=
  if u.card ≤ k+1 then u else ((wd u).getD k 0 + 1) ::ₘ u.filter ((wd u).getD k 0 < ·)

lemma get_r {k : ℕ} {u : Multiset ℕ} (h : k+1 < u.card) : (wd u)[k]? = some ((wd u).getD k 0) := by
  have : k < (wd u).length := by rw [wd_len]; omega
  simp [List.getD, List.getElem?_eq_getElem this]
lemma wd_fold (u : Multiset ℕ) (r : ℕ) :
    wd ((r+1) ::ₘ u.filter (r < ·)) = (wd u).filter (r < ·) ++ [r+1] := by
  apply wd_eq
  · refine List.pairwise_append.2 ⟨(wd_srt u).filter _, by simp, ?_⟩
    intro a ha b hb; simp at ha hb; omega
  · rw [← Multiset.coe_add, ← Multiset.filter_coe, wd_coe, add_comm]; rfl
theorem phi_LEX {k : ℕ} {u : Multiset ℕ} (h : k+1 < u.card) :
    phi (k+1) (wd (LEX k u)) = phi (k+1) ((wd u).take (k+1)) + 1 := by
  rw [LEX, if_neg (by omega), wd_fold]; exact (fold _ _ _ (wd_srt u) (get_r h)).1
theorem card_LEX (k : ℕ) (u : Multiset ℕ) : (LEX k u).card ≤ k+1 := by
  unfold LEX; split_ifs with h
  · exact h
  · rw [← wd_len, wd_fold]
    simpa using (fold _ _ _ (wd_srt u) (get_r (k := k) (by omega))).2
lemma phi_LEX_le {k : ℕ} {u : Multiset ℕ} {w : List ℕ} (h : wd u ≤ w) (hc : k+1 < u.card) :
    phi (k+1) (wd (LEX k u)) ≤ phi (k+1) w := by
  rw [phi_LEX hc]
  exact phi_strict _ _ _ ((wd_srt u).sublist (List.take_sublist _ _)) (by simp)
    (lt_of_lt_of_le (take_lt _ _ (by rw [wd_len]; exact hc)) h)
/-- LEX(u) is below every word of length <= k+1 that is >= u (le_LEX: it is itself >= u) -/
theorem LEX_least {k : ℕ} {u : Multiset ℕ} {w : List ℕ} (hs : Srt w) (hl : w.length ≤ k+1) (h : wd u ≤ w) :
    wd (LEX k u) ≤ w := by
  by_cases hc : u.card ≤ k+1
  · rwa [LEX, if_pos hc]
  · by_contra hn
    exact absurd (phi_strict _ _ _ hs hl (not_le.1 hn)) (not_lt.2 (phi_LEX_le h (by omega)))

/-- the order compares multiplicities from the largest value down -/
def ML (a b : Multiset ℕ) : Prop := ∃ v, (∀ x, v < x → a.count x = b.count x) ∧ a.count v < b.count v
lemma ML_of_lt : ∀ (a b : List ℕ), Srt a → Srt b → a < b → ML a b
  | [], [] => by simp
  | _ :: _, [] => by simp
  | [], y :: b => by
    intro _ hb _
    refine ⟨y, fun x hx => ?_, by simp⟩
    rw [Multiset.count_eq_zero.2 (by simp), Multiset.count_eq_zero.2]
    intro h; simp at h
    rcases h with h | h
    · omega
    · have := (List.pairwise_cons.1 hb).1 x h; omega
  | x :: a, y :: b => by
    intro ha hb h
    have key : ∀ (x : ℕ) (a : List ℕ) z, Srt (x :: a) → x < z → Multiset.count z (↑(x :: a)) = 0 := by
      intro x a z ha hz
      rw [Multiset.count_eq_zero]
      intro h; simp at h
      rcases h with h | h
      · omega
      · have := (List.pairwise_cons.1 ha).1 z h; omega
    rcases List.cons_lt_cons_iff.1 h with h | ⟨rfl, h'⟩
    · refine ⟨y, fun z hz => by rw [key x a z ha (by omega), key y b z hb hz], ?_⟩
      rw [key x a y ha h]; simp
    · obtain ⟨v, h1, h2⟩ := ML_of_lt a b (List.pairwise_cons.1 ha).2 (List.pairwise_cons.1 hb).2 h'
      refine ⟨v, fun z hz => ?_, ?_⟩
      · simp only [← Multiset.cons_coe, Multiset.count_cons, h1 z hz]
      · simp only [← Multiset.cons_coe, Multiset.count_cons]; omega
theorem lt_iff (a b : Multiset ℕ) : wd a < wd b ↔ ML a b := by
  have f : ∀ a b, wd a < wd b → ML a b := fun a b h => by
    simpa only [wd_coe] using ML_of_lt _ _ (wd_srt a) (wd_srt b) h
  refine ⟨f a b, fun ⟨v, h1, h2⟩ => ?_⟩
  rcases lt_trichotomy (wd a) (wd b) with h | h | h
  · exact h
  · have : a = b := by rw [← wd_coe a, h, wd_coe]
    subst this; omega
  · obtain ⟨v', h3, h4⟩ := f _ _ h
    rcases lt_trichotomy v v' with h | rfl | h
    · have := h1 _ h; omega
    · omega
    · have := h3 _ h; omega
lemma wd_add_right_le {a b : Multiset ℕ} (c : Multiset ℕ) (h : wd a ≤ wd b) : wd (a+c) ≤ wd (b+c) := by
  by_contra hn
  obtain ⟨v, h1, h2⟩ := (lt_iff _ _).1 (not_le.1 hn)
  refine absurd ((lt_iff _ _).2 ⟨v, fun x hx => ?_, ?_⟩) (not_lt.2 h)
  · simpa using h1 x hx
  · simpa using h2
theorem union_mono {a b a' b' : Multiset ℕ} (h : wd a ≤ wd a') (h' : wd b ≤ wd b') :
    wd (a+b) ≤ wd (a'+b') := by
  refine (wd_add_right_le b h).trans ?_
  rw [add_comm a' b, add_comm a' b']; exact wd_add_right_le _ h'
theorem le_LEX (k : ℕ) (u : Multiset ℕ) : wd u ≤ wd (LEX k u) := by
  unfold LEX; split_ifs
  · rfl
  · generalize (wd u).getD k 0 = r
    refine ((lt_iff _ _).2 ⟨r+1, fun x hx => ?_, ?_⟩).le
    · rw [Multiset.count_cons_of_ne (by omega), Multiset.count_filter_of_pos (by omega)]
    · rw [Multiset.count_cons_self, Multiset.count_filter_of_pos (by omega)]; omega

/-- LEX histories on tree scripts: leaves, unions (any arity), LEX, cuts (any step that does not raise the word) -/
inductive Hist (k : ℕ) : Multiset ℕ → ℕ → Prop
  | leaf : Hist k {0} 1
  | un {a b n m} : Hist k a n → Hist k b m → Hist k (a+b) (n+m)
  | lex {a n} : Hist k a n → Hist k (LEX k a) n
  | cut {a b n} : Hist k a n → wd b ≤ wd a → b.card ≤ k+1 → Hist k b n
lemma wd_single (x : ℕ) : wd {x} = [x] := wd_eq (by simp) rfl
theorem phi_le {k a n} (h : Hist k a n) : phi (k+1) (wd a) ≤ n := by
  induction h with
  | leaf => simp [wd_single, phi]
  | un _ _ h1 h2 => exact (phi_union _ _ _).trans (Nat.add_le_add h1 h2)
  | @lex a n _ h1 =>
    by_cases hc : a.card ≤ k+1
    · rwa [LEX, if_pos hc]
    · exact (phi_LEX_le le_rfl (by omega)).trans h1
  | cut _ h hc h1 => exact (phi_mono (wd_srt _) (by rwa [wd_len]) h).trans h1
/-- Bound: C(D+1+K,K) > n gives depth <= D (K = k+1) -/
theorem bound {k a n D} (h : Hist k a n) (hD : n < (D+1+(k+1)).choose (k+1)) : ∀ x ∈ a, x ≤ D := by
  intro x hx
  by_contra hn
  have h1 := (phi_ge (wd_srt a) (mem_wd.2 hx) (k+1)).trans (phi_le h)
  have h2 : (D+1+(k+1)).choose (k+1) ≤ (x+(k+1)).choose (k+1) := Nat.choose_le_choose _ (by omega)
  omega

/-! policies: a state is a multiset of classes, a class is the multiset of depths of its leaves -/
abbrev St := Multiset (Multiset ℕ)
def word (s : St) : Multiset ℕ := s.map Multiset.sup
abbrev Split := Multiset (Multiset ℕ × Multiset ℕ)
def whole (p : Split) : St := p.map (fun c => c.1 + c.2)
def kept (p : Split) : St := (p.map Prod.fst).filter (· ≠ 0)
def taken (p : Split) : Multiset ℕ := (p.map Prod.snd).sum
/-- a touch takes any part of every class, raises it by 1 and makes it one class -/
def Tch (s s' : St) : Prop :=
  ∃ p : Split, taken p ≠ 0 ∧ s = whole p ∧ s' = (taken p).map (· + 1) ::ₘ kept p
lemma sup_succ (m : Multiset ℕ) (h : m ≠ 0) : (m.map (· + 1)).sup = m.sup + 1 := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons a m ih =>
    by_cases h0 : m = 0
    · simp [h0]
    · simp only [Multiset.map_cons, Multiset.sup_cons, ih h0]; omega
lemma cnt_kept (p : Split) (x : ℕ) (h : (taken p).sup < x) :
    (word (whole p)).count x = (word (kept p)).count x := by
  induction p using Multiset.induction_on with
  | empty => simp [whole, kept]
  | cons c p ih =>
    simp only [taken, Multiset.map_cons, Multiset.sum_cons, Multiset.sup_add] at h
    have h1 := ih (by unfold taken; omega)
    simp only [word, whole, kept, Multiset.map_cons, Multiset.filter_cons, Multiset.map_add,
      Multiset.count_add, Multiset.count_cons, Multiset.sup_add] at h1 ⊢
    rw [h1]
    by_cases h0 : c.1 = 0
    · simp [h0]; omega
    · simp only [ne_eq, h0, not_false_eq_true, if_true, Multiset.map_singleton, Multiset.count_singleton]
      split_ifs <;> omega
theorem touch_lt {s s'} (h : Tch s s') : wd (word s) < wd (word s') := by
  obtain ⟨p, h0, rfl, rfl⟩ := h
  have e : word ((taken p).map (· + 1) ::ₘ kept p) = ((taken p).sup + 1) ::ₘ word (kept p) := by
    simp [word, sup_succ _ h0]
  rw [e]
  refine (lt_iff _ _).2 ⟨(taken p).sup + 1, fun x hx => ?_, ?_⟩
  · rw [Multiset.count_cons_of_ne (by omega), cnt_kept p x (by omega)]
  · rw [Multiset.count_cons_self, cnt_kept p _ (by omega)]; omega
/-- deleting leaves (a cut, on active depths) does not raise the word: an instance of Hist.cut -/
theorem cut_le (p : Split) : wd (word (kept p)) ≤ wd (word (whole p)) := by
  induction p using Multiset.induction_on with
  | empty => simp [whole, kept]
  | cons c p ih =>
    simp only [word, whole, kept, Multiset.map_cons, Multiset.filter_cons, Multiset.map_add] at ih ⊢
    rw [← Multiset.singleton_add]
    refine union_mono ?_ ih
    split_ifs
    · rw [Multiset.map_singleton, wd_single, wd_single, Multiset.sup_add, ← not_lt, List.cons_lt_cons_iff]
      simp
    · rw [← not_lt]; simp [wd]

/-- cut-free tree scripts; a merge of any arity is close (un .. (un ..)) -/
inductive Scr | leaf | un (a b : Scr) | close (a : Scr)
def Scr.n : Scr → ℕ | leaf => 1 | un a b => a.n + b.n | close a => a.n
def lexW (k : ℕ) : Scr → Multiset ℕ
  | .leaf => {0} | .un a b => lexW k a + lexW k b | .close a => LEX k (lexW k a)
inductive Pol (k : ℕ) : Scr → St → Prop
  | leaf : Pol k .leaf {{0}}
  | un {a b s t} : Pol k a s → Pol k b t → Pol k (.un a b) (s+t)
  | close {a s t} : Pol k a s → Relation.ReflTransGen Tch s t → t.card ≤ k+1 → Pol k (.close a) t
theorem opt_word {k t s} (h : Pol k t s) : wd (lexW k t) ≤ wd (word s) := by
  induction h with
  | leaf => simp [lexW, word]
  | un _ _ h1 h2 => simpa only [lexW, word, Multiset.map_add] using union_mono h1 h2
  | close _ hT hc h1 =>
    refine LEX_least (wd_srt _) (by simpa [wd_len, word] using hc) (h1.trans ?_)
    clear hc
    induction hT with
    | refl => rfl
    | tail _ h ih => exact ih.trans (touch_lt h).le
def Dep (s : St) (D : ℕ) : Prop := ∀ c ∈ s, ∀ x ∈ c, x ≤ D
lemma dep_iff (s D) : Dep s D ↔ ∀ x ∈ word s, x ≤ D := by
  simp [Dep, word, Multiset.sup_le]
lemma le_depth {a b : Multiset ℕ} {D} (h : wd a ≤ wd b) (hb : ∀ x ∈ b, x ≤ D) : ∀ x ∈ a, x ≤ D := by
  intro x hx
  by_contra hn
  rcases h.eq_or_lt with h | h
  · exact hn (hb x (mem_wd.1 (h ▸ mem_wd.2 hx)))
  · obtain ⟨v, h1, h2⟩ := (lt_iff _ _).1 h
    have hv := hb v (Multiset.count_pos.1 (by omega))
    have := h1 x (by omega)
    exact hn (hb x (Multiset.count_pos.1 (this ▸ Multiset.count_pos.2 hx)))

def spl (r : ℕ) (s : St) : Split := s.map (fun c => if r < c.sup then (c, 0) else (0, c))
lemma spl_spec (r : ℕ) (s : St) : whole (spl r s) = s ∧ word (kept (spl r s)) = (word s).filter (r < ·) ∧
    (taken (spl r s)).sup ≤ r ∧ ∀ c ∈ s, c.sup = r → c ≤ taken (spl r s) := by
  induction s using Multiset.induction_on with
  | empty => simp [spl, whole, kept, taken, word]
  | cons c s ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [spl, whole, kept, taken, word, Multiset.map_cons, Multiset.filter_cons, Multiset.map_add,
      Multiset.sum_cons, Multiset.sup_add, Multiset.mem_cons] at *
    rw [h1, h2]
    by_cases h : r < c.sup
    · have h0 : c ≠ 0 := by rintro rfl; simp at h
      simp only [h, if_true]
      refine ⟨by simp, by simp [h0], by simpa using h3, ?_⟩
      rintro c' (rfl | hc) he
      · omega
      · simpa using h4 c' hc he
    · simp only [h, if_false]
      refine ⟨by simp, by simp, by omega, ?_⟩
      rintro c' (rfl | hc) he
      · exact Multiset.le_add_right _ _
      · exact (h4 c' hc he).trans (Multiset.le_add_left _ _)
/-- LEX is a policy -/
theorem realise (k : ℕ) (t : Scr) : ∃ s, Pol k t s ∧ word s = lexW k t ∧ ∀ c ∈ s, c ≠ 0 := by
  induction t with
  | leaf => exact ⟨_, .leaf, by simp [word, lexW], by simp⟩
  | un a b ia ib =>
    obtain ⟨s, h1, h2, h3⟩ := ia
    obtain ⟨t, g1, g2, g3⟩ := ib
    refine ⟨s+t, .un h1 g1, by rw [lexW, ← h2, ← g2]; simp [word], fun c hc => ?_⟩
    rcases Multiset.mem_add.1 hc with h | h
    exacts [h3 c h, g3 c h]
  | close a ia =>
    obtain ⟨s, h1, h2, h3⟩ := ia
    by_cases hc : (lexW k a).card ≤ k+1
    · exact ⟨s, .close h1 .refl (by rw [← h2] at hc; simpa [word] using hc), by rw [lexW, LEX, if_pos hc, h2], h3⟩
    · have hr := mem_wd.1 (List.mem_of_getElem? (get_r (k := k) (u := lexW k a) (by omega)))
      have hcard := card_LEX k (lexW k a)
      rw [lexW]
      rw [LEX, if_neg hc] at hcard ⊢
      generalize (wd (lexW k a)).getD k 0 = r at *
      rw [← h2] at hr hcard ⊢
      obtain ⟨c, hcs, hcr⟩ := Multiset.mem_map.1 hr
      obtain ⟨e1, e2, e3, e4⟩ := spl_spec r s
      have hle := e4 c hcs hcr
      have h0 : taken (spl r s) ≠ 0 := fun h => h3 c hcs (Multiset.le_zero.1 (h ▸ hle))
      have hs : (taken (spl r s)).sup = r :=
        le_antisymm e3 (hcr.ge.trans (Multiset.sup_mono (Multiset.subset_of_le hle)))
      have e : word ((taken (spl r s)).map (· + 1) ::ₘ kept (spl r s)) = (r+1) ::ₘ (word s).filter (r < ·) := by
        rw [← e2]; simp [word, sup_succ _ h0, hs]
      refine ⟨_, .close h1 (.single ⟨_, h0, e1.symm, rfl⟩) ?_, e, ?_⟩
      · rw [← e, word, Multiset.card_map] at hcard; exact hcard
      · intro c hc
        rcases Multiset.mem_cons.1 hc with rfl | h
        · simpa using h0
        · exact (Multiset.mem_filter.1 h).2
/-- Optimality: some (k+1)-class policy has depth <= D on t iff LEX has -/
theorem optimal (k : ℕ) (t : Scr) (D : ℕ) : (∃ s, Pol k t s ∧ Dep s D) ↔ ∀ x ∈ lexW k t, x ≤ D := by
  constructor
  · rintro ⟨s, h, hd⟩; exact le_depth (opt_word h) ((dep_iff _ _).1 hd)
  · intro h
    obtain ⟨s, h1, h2, _⟩ := realise k t
    exact ⟨s, h1, (dep_iff _ _).2 (h2 ▸ h)⟩

/-- the words of LEX on a script form a history -/
theorem hist_lexW (k : ℕ) (t : Scr) : Hist k (lexW k t) t.n := by
  induction t with
  | leaf => exact .leaf
  | un _ _ a b => exact .un a b
  | close _ a => exact .lex a
/-- sanity: a policy state holds exactly the script's leaves -/
theorem leaves {k t s} (h : Pol k t s) : s.sum.card = t.n := by
  have key : ∀ p : Split, (taken p).card + (kept p).sum.card = (whole p).sum.card := by
    intro p
    induction p using Multiset.induction_on with
    | empty => simp [whole, kept, taken]
    | cons c p ih =>
      simp only [whole, kept, taken, Multiset.map_cons, Multiset.filter_cons, Multiset.sum_cons,
        Multiset.sum_add, Multiset.card_add] at ih ⊢
      rw [← ih]
      by_cases h0 : c.1 = 0 <;> simp [h0] <;> omega
  induction h with
  | leaf => simp [Scr.n]
  | un _ _ a b => simp [Scr.n, a, b]
  | close _ hT hc a =>
    clear hc
    induction hT with
    | refl => exact a
    | tail _ h ih =>
      obtain ⟨p, _, rfl, rfl⟩ := h
      rw [← ih, ← key]; simp

/-- n+1 arrivals, one at a time -/
def chain : ℕ → Scr | 0 => .close .leaf | n+1 => .close (.un (chain n) .leaf)
lemma phi_zero (w : List ℕ) : ∀ k, phi k (w ++ [0]) = phi k w + 1 := by
  induction w with
  | nil => simp [phi]
  | cons d w ih => intro k; simp [phi, ih, add_assoc]
lemma chain_card (k n) : (lexW k (chain n)).card ≤ k+1 := by cases n <;> exact card_LEX _ _
theorem phi_chain (k n : ℕ) : phi (k+1) (wd (lexW k (chain n))) = n+1 := by
  induction n with
  | zero => simp [chain, lexW, LEX, wd_single, phi]
  | succ n ih =>
    have hc := chain_card k n
    simp only [chain, lexW]
    generalize lexW k (chain n) = a at *
    have e : wd (a + {0}) = wd a ++ [0] := wd_eq
      (List.pairwise_append.2 ⟨wd_srt a, by simp, by simp⟩) (by rw [← Multiset.coe_add, wd_coe]; rfl)
    by_cases h : (a + {0}).card ≤ k+1
    · rw [LEX, if_pos h, e, phi_zero, ih]
    · rw [phi_LEX (by omega), e, List.take_left' (by rw [wd_len]; simp at h; omega), ih]
/-- With equality: n+1 arrivals at depth <= D are possible iff n+1 <= C(D+1+K,K)-1 -/
theorem N_eq (k n D : ℕ) : (∃ s, Pol k (chain n) s ∧ Dep s D) ↔ n+1 < (D+1+(k+1)).choose (k+1) := by
  rw [optimal, ← phi_chain k n]
  constructor
  · intro h; exact phi_lt _ _ _ (wd_srt _) (by rw [wd_len]; exact chain_card k n) (fun x hx => h x (mem_wd.1 hx))
  · intro h x hx
    by_contra hn
    have h1 := phi_ge (wd_srt _) (mem_wd.2 hx) (k+1)
    have h2 : (D+1+(k+1)).choose (k+1) ≤ (x+(k+1)).choose (k+1) := Nat.choose_le_choose _ (by omega)
    omega
/-- phi (k+1) w is the number of sorted words of length <= k+1 below w -/
theorem index (k : ℕ) (w : List ℕ) (hs : Srt w) (hl : w.length ≤ k+1) :
    {v | Srt v ∧ v.length ≤ k+1 ∧ v < w}.ncard = phi (k+1) w := by
  have hb : Set.BijOn (phi (k+1)) {v | Srt v ∧ v.length ≤ k+1 ∧ v < w} (Finset.range (phi (k+1) w)) := by
    refine ⟨fun v hv => by simpa using phi_strict _ _ _ hv.1 hv.2.1 hv.2.2, fun a ha b hb h => ?_, fun n hn => ?_⟩
    · rcases lt_trichotomy a b with h' | h' | h'
      · exact absurd h (phi_strict _ _ _ ha.1 ha.2.1 h').ne
      · exact h'
      · exact absurd h (phi_strict _ _ _ hb.1 hb.2.1 h').ne'
    · have hn : n < phi (k+1) w := by simpa using hn
      obtain ⟨v, h1, h2, h3⟩ : ∃ v, Srt v ∧ v.length ≤ k+1 ∧ phi (k+1) v = n := by
        cases n with
        | zero => exact ⟨[], by simp, by simp, rfl⟩
        | succ n => exact ⟨_, wd_srt _, by rw [wd_len]; exact chain_card k n, phi_chain k n⟩
      refine ⟨v, ⟨h1, h2, ?_⟩, h3⟩
      by_contra hc
      have := phi_mono hs hl (not_lt.1 hc)
      omega
  rw [← hb.injOn.ncard_image, hb.image_eq, Set.ncard_coe_finset, Finset.card_range]
end SlotLex
#print axioms SlotLex.phi_strict
#print axioms SlotLex.index
#print axioms SlotLex.phi_union
#print axioms SlotLex.phi_LEX
#print axioms SlotLex.LEX_least
#print axioms SlotLex.union_mono
#print axioms SlotLex.bound
#print axioms SlotLex.touch_lt
#print axioms SlotLex.cut_le
#print axioms SlotLex.realise
#print axioms SlotLex.optimal
#print axioms SlotLex.N_eq
#print axioms SlotLex.leaves
