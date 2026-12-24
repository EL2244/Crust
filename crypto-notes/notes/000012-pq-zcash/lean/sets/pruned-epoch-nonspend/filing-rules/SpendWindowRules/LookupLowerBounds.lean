import SpendWindowRules.TwoWordRule
/-! Theorem 2(1) to (3): lower bounds in the lookup model, for a note born at height b and deterministic public schedules.
A version is its anchor h, and sh h lists the words that it shows. A second spend is stopped by a shared word or by a read. -/
namespace SpendWindowRules

structure Look where
  sh : Nat → List Nat
  exp : Nat → Nat
  word : Nat → Nat
  cl : Nat → Nat
  mem : Nat → Nat → Nat → Prop     -- tree, anchor, height of filing
  reads : Nat → List Nat

def Look.Meet (M : Look) (a b : Nat) : Prop := ∃ w, w ∈ M.sh a ∧ w ∈ M.sh b

structure Look.Sound (M : Look) (L b : Nat) : Prop where
  live : ∀ h, h < M.exp h
  mono : ∀ {a b}, a ≤ b → M.exp a ≤ M.exp b
  safe : ∀ h t h', b ≤ h → h < t → t ≤ M.exp h → t ≤ M.exp h' →
    M.Meet h h' ∨ ∃ k ∈ M.reads h', M.mem k h t ∧ M.word k ∈ M.sh h ∧ t ≤ M.cl k
  lag : ∀ h k, k ∈ M.reads h → M.cl k + L < h

/-- Theorem 2(1): anchors h ≤ h' ≤ last(h) + L share a word. -/
theorem heal_ge {M : Look} {L b : Nat} (S : M.Sound L b) {h h' : Nat} (z : b ≤ h) (a : h ≤ h') (c : h' ≤ M.exp h + L) : M.Meet h h' := by
  rcases S.safe h (M.exp h) h' z (S.live h) (Nat.le_refl _) (S.mono a) with m | ⟨k, hk, _, _, c⟩
  · exact m
  · have := S.lag _ _ hk; omega

/-- Theorem 2(1): a life of 2E - 1 blocks and no shared word 2E blocks apart force lag 0. -/
theorem long_life_lag_zero {M : Look} {L b E h : Nat} (S : M.Sound L b) (z : b ≤ h) (E0 : 0 < E) (life : h + (2*E - 1) ≤ M.exp h)
    (far : ¬ M.Meet h (h + 2*E)) : L = 0 := by
  rcases Nat.eq_zero_or_pos L with l | l
  · exact l
  · exact absurd (heal_ge S z (Nat.le_add_right _ _) (by omega)) far

theorem two_of_three {l : List Nat} (h : l.length ≤ 2) {a b c : Nat} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    a = b ∨ a = c ∨ b = c := by
  match l, h with
  | [], _ => simp at ha
  | [x], _ => simp at *; omega
  | [x, y], _ => simp at *; omega

/-- If every anchor shows at most two words, and anchors from z on meet within D and never meet H apart, then H ≥ 2D. -/
theorem two_tags (M : Look) (z D H : Nat) (two : ∀ h, (M.sh h).length ≤ 2)
    (near : ∀ a b, z ≤ a → a ≤ b → b ≤ a + D → M.Meet a b) (far : ∀ a b, z ≤ a → a + H ≤ b → ¬ M.Meet a b) : 2*D ≤ H := by
  rcases Nat.lt_or_ge H (2*D) with lt | ge
  · exfalso
    have st : ∀ m w, z + D ≤ m → w ∈ M.sh m → w ∈ M.sh (m+D) → w ∈ M.sh (m+1) ∧ w ∈ M.sh (m+1+D) := by
      intro m w hm w0 w1
      obtain ⟨c, c0, c1⟩ := near (m+D) (m+D+D) (by omega) (by omega) (by omega)
      obtain ⟨v, v0, v1⟩ := near (m+1) (m+D) (by omega) (by omega) (by omega)
      have wc : w ≠ c := fun e => far m (m+D+D) (by omega) (by omega) ⟨w, w0, e ▸ c1⟩
      have vc : v ≠ c := fun e => far (m+1) (m+D+D) (by omega) (by omega) ⟨v, v0, e ▸ c1⟩
      have e : w = v := by have := two_of_three (two _) w1 v1 c0; omega
      subst e
      obtain ⟨a, a0, a1⟩ := near (m+1-D) (m+1) (by omega) (by omega) (by omega)
      obtain ⟨b, b0, b1⟩ := near (m+1) (m+1+D) (by omega) (by omega) (by omega)
      have wa : w ≠ a := fun e => far (m+1-D) (m+D) (by omega) (by omega) ⟨w, e ▸ a0, w1⟩
      have ab : b ≠ a := fun e => far (m+1-D) (m+1+D) (by omega) (by omega) ⟨b, e ▸ a0, b1⟩
      have e : w = b := by have := two_of_three (two _) v0 b0 a1; omega
      exact ⟨v0, e ▸ b1⟩
    obtain ⟨w, w0, w1⟩ := near (z+D) (z+D+D) (by omega) (by omega) (by omega)
    have all : ∀ n, w ∈ M.sh (z+D+n) ∧ w ∈ M.sh (z+D+n+D) := by
      intro n
      induction n with
      | zero => exact ⟨w0, w1⟩
      | succ n ih => exact st (z+D+n) w (by omega) ih.1 ih.2
    exact far (z+D) (z+D+H) (by omega) (Nat.le_refl _) ⟨w, w0, (all H).1⟩
  · exact ge

/-- Theorem 2(2): with two words, D ≥ 2(τ + L). -/
theorem two_words {M : Look} {L b τ D : Nat} (S : M.Sound L b) (two : ∀ h, (M.sh h).length ≤ 2) (life : ∀ h, b ≤ h → h + τ ≤ M.exp h)
    (far : ∀ a c, b ≤ a → a + D ≤ c → ¬ M.Meet a c) : 2 * (τ + L) ≤ D :=
  two_tags M b _ D two (fun a _ z l u => heal_ge S z l (by have := life a z; omega)) far

theorem length_ge_of_inj : ∀ (n : Nat) (l : List Nat) (P : Nat → Nat → Prop), (∀ i, i < n → ∃ k ∈ l, P i k) →
    (∀ i j k, P i k → P j k → i = j) → n ≤ l.length
  | 0, _, _, _, _ => Nat.zero_le _
  | n+1, l, P, ex, inj => by
    obtain ⟨k, hk, pk⟩ := ex n (by omega)
    have := length_ge_of_inj n (l.erase k) P (fun i hi => by
      obtain ⟨k', hk', p⟩ := ex i (by omega)
      exact ⟨k', (List.mem_erase_of_ne (fun e => by have := inj i n k (e ▸ p) pk; omega)).2 hk', p⟩) inj
    rw [List.length_erase_of_mem hk] at this
    have := List.length_pos_of_mem hk
    omega

/-- Theorem 2(3): if anchors from b on that lie H apart share no word, the anchor h' ≥ b + n H makes n reads. -/
theorem reads_ge {M : Look} {L b : Nat} (S : M.Sound L b) {H : Nat} (far : ∀ a c, b ≤ a → a + H ≤ c → ¬ M.Meet a c)
    {n h' : Nat} (h : b + n * H ≤ h') : n ≤ (M.reads h').length := by
  refine length_ge_of_inj n _ (fun i k => M.word k ∈ M.sh (b + i*H)) ?_ ?_
  · intro i hi
    have : (i+1) * H ≤ n * H := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this
    rcases S.safe (b + i*H) _ h' (by omega) (S.live _) (Nat.le_refl _) (S.mono (by omega)) with m | ⟨k, hk, _, w, _⟩
    · exact absurd m (far _ _ (by omega) (by omega))
    · exact ⟨k, hk, w⟩
  · intro i j k pi pj
    rcases Nat.lt_trichotomy i j with c | c | c
    · have : (i+1) * H ≤ j * H := Nat.mul_le_mul_right _ c
      rw [Nat.add_mul] at this
      exact absurd ⟨_, pi, pj⟩ (far _ _ (by omega) (by omega))
    · exact c
    · have : (j+1) * H ≤ i * H := Nat.mul_le_mul_right _ c
      rw [Nat.add_mul] at this
      exact absurd ⟨_, pj, pi⟩ (far _ _ (by omega) (by omega))

/-- A rule in the lookup model, for a note born at height b. A word and a tree are named by their date,
and a spend reads the owed trees from the birth epoch on. -/
def Rule.look (S : Rule) (E b : Nat) : Look where
  sh h := [S.idx h, S.idx h + 1]
  exp h := S.exp (S.idx h)
  word k := k
  cl := S.cl
  mem k h t := S.low k ≤ S.pos (S.idx h) t ∧ S.pos (S.idx h) t < S.high k
  reads h := (S.req (S.idx h)).filter (b / E ≤ ·)

theorem Rule.look_sound {S : Rule} (ok : S.OK) {E L b : Nat} (live : ∀ h, h < S.exp (S.idx h))
    (mono : ∀ {a c}, a ≤ c → S.exp (S.idx a) ≤ S.exp (S.idx c)) (lag : ∀ h k, k ∈ S.req (S.idx h) → S.cl k + L < h)
    (born : ∀ k, S.born b < S.high k → b / E ≤ k) : (S.look E b).Sound L b where
  live := live
  mono := mono
  lag h k m := lag h k (List.mem_filter.1 m).1
  safe h t h' z a c d := by
    have v : S.Val (S.idx h) t := ⟨⟨h, a, rfl⟩, c⟩
    rcases Nat.lt_or_ge (S.pos (S.idx h) t) (S.need (S.idx h')) with l | l
    · obtain ⟨k, m, u, w⟩ := ok.cover l
      refine .inr ⟨k, List.mem_filter.2 ⟨m, decide_eq_true (born k (Nat.lt_of_le_of_lt (ok.born_le z a c) w))⟩, ⟨u, w⟩, ?_, ok.shut v w⟩
      rcases ok.file v u w with e | e <;> simp [Rule.look, e.1]
    · refine .inl ?_
      rcases ok.win v ⟨⟨h', live h', rfl⟩, Nat.le_refl _⟩ d l with ⟨e | e, _⟩ | ⟨e | e, _⟩
      · exact ⟨S.idx h, by simp [Rule.look], by simp [Rule.look, e]⟩
      · exact ⟨S.idx h, by simp [Rule.look], by simp [Rule.look, e]⟩
      · exact ⟨S.idx h + 1, by simp [Rule.look], by simp [Rule.look, e]⟩
      · exact ⟨S.idx h, by simp [Rule.look], by simp [Rule.look, e]⟩

variable {E L : Nat}
theorem oneWord_look (h : 1 < E) (l : L < E) (b : Nat) : ((oneWord E L).look E b).Sound L b :=
  Rule.look_sound (oneWord_ok h l)
    (fun a => by have := div_bounds (E := E) (by omega) (a - L); simp only [oneWord, oneWordOn, uniClock, Nat.add_mul]; omega)
    (fun u => Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right u _)) _)) _)
    (fun _ _ => oneWord_lag l) fun k u => by simp only [oneWord, oneWordOn, uniClock] at u; omega
theorem twoWord_look (l : L < E) (b : Nat) : ((twoWord E L).look E b).Sound L b :=
  Rule.look_sound (twoWord_ok l) (fun a => by have := (twoWord_life l a).1; omega)
    (fun u => Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right u) _)) _) _)
    (fun _ _ => twoWord_lag l) fun k u => Nat.le_of_lt_succ u

/-- Both rules have D = 2E, the one-word rule for anchors from L up. -/
theorem oneWord_far (E0 : 0 < E) (b a c : Nat) (ha : L ≤ a) (hc : a + 2 * E ≤ c) : ¬ ((oneWord E L).look E b).Meet a c := by
  rintro ⟨w, w0, w1⟩
  have : (a - L + 2 * E) / E ≤ (c - L) / E := Nat.div_le_div_right (by omega)
  rw [Nat.add_mul_div_right _ _ E0] at this
  simp only [Rule.look, oneWord, oneWordOn, uniClock, List.mem_cons, List.not_mem_nil, or_false] at w0 w1
  generalize (a - L) / E = x at *; generalize (c - L) / E = y at *; omega
theorem twoWord_far (E0 : 0 < E) (b a c : Nat) (hc : a + 2 * E ≤ c) : ¬ ((twoWord E L).look E b).Meet a c := by
  rintro ⟨w, w0, w1⟩
  have : (a + 2 * E) / E ≤ c / E := Nat.div_le_div_right hc
  rw [Nat.add_mul_div_right _ _ E0] at this
  simp only [Rule.look, twoWord, List.mem_cons, List.not_mem_nil, or_false] at w0 w1
  generalize a / E = x at *; generalize c / E = y at *; omega

/-- A rule with D = 2 · 4,096 makes 51 reads for a note that is 420,480 blocks (a year) old. -/
theorem reads_year {M : Look} {L b : Nat} (S : M.Sound L b) (far : ∀ a c, b ≤ a → a + 2 * 4096 ≤ c → ¬ M.Meet a c) :
    51 ≤ (M.reads (b + 420480)).length := reads_ge S far (by omega)

end SpendWindowRules
