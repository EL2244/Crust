import LowerBounds.Signer.Proof.Spoiled
/-! # Witnesses for the bound on spoiled batches

Plain interpolation, with a replay that names each false answer, meets the premises. It loses eight waves at 25 parties,
and no strategy in which named parties are ignored spoils more waves than there are corrupt parties, so the bound is
exact. The controls escape by a proof on each answer, two more points, a check that tests candidates, a degree that falls
as parties are named, `5f + 1` parties, or a rule that may name honest parties. -/
noncomputable section
namespace LowerBounds.Signer.Spoiled.Witness
open Classical Finset Function Polynomial

variable {P J F : Type} [Fintype P] [Field F] (place : P ↪ Fˣ)

/-- The parties whose answers to product `i` have come. -/
def answered (a : Answers P J F) (i : J) : Finset P := univ.filter fun p => (a p i).isSome

/-- The value at zero of the polynomial of least degree through the answers. -/
def through (a : Answers P J F) (i : J) : F :=
  (Lagrange.interpolate (answered a i) (fun p => (place p : F)) fun p => (a p i).getD 0).eval 0

/-- The parties with a false answer in an opened batch. -/
def liars (E : List (Opened P J F)) : Finset P :=
  univ.filter fun p => ∃ o ∈ E, ∃ i v, o.sent p i = some v ∧ v ≠ o.owed p i

/-- Interpolation, and a replay that names each false answer. -/
def plain : Design P J F := ⟨place, fun _ a => some (through place a), liars⟩

omit [Fintype P] in
theorem injOn (R : Finset P) : Set.InjOn (fun p => (place p : F)) R := fun _ _ _ _ e => place.injective (Units.ext e)

theorem through_true {a : Answers P J F} {i : J} {Q : F[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (hd : d < #(answered a i))
    (ha : ∀ p v, a p i = some v → v = Q.eval (place p : F)) : through place a i = Q.eval 0 := by
  rw [through, ← Lagrange.eq_interpolate_of_eval_eq (f := Q) _ (injOn place _)
    (degree_le_natDegree.trans_lt (by exact_mod_cast hQ.trans_lt hd))]
  intro p hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hp).2
  simp [hv, ha p v hv]

omit [Field F] in
theorem answered_come (R : Finset P) (a : P → J → F) (i : J) : answered (come R a) i = R := by
  ext p; by_cases hp : p ∈ R <;> simp [answered, come, hp]

omit [Fintype P] [Field F] in
theorem come_some {R : Finset P} {a : P → J → F} {p : P} {i : J} {v : F} (h : come R a p i = some v) :
    p ∈ R ∧ v = a p i := by
  unfold come at h
  split_ifs at h with hp
  exact ⟨hp, (Option.some.inj h).symm⟩

/-- True points of more than `d` parties open the products. -/
theorem through_come {D : Design P J F} {R : Finset P} {Q : J → F[X]} {d : ℕ} (hQ : ∀ i, (Q i).natDegree ≤ d)
    (hd : d < #R) {ch : P → J → F} (hc : ∀ p ∈ R, ch p = 0) :
    through D.place (come R (D.points Q + ch)) = values Q := funext fun i =>
  through_true _ (hQ i) (by rwa [answered_come]) fun p v hv => by
    obtain ⟨hp, rfl⟩ := come_some hv
    simp [hc p hp, Design.points]

theorem through_opensAt {D : Design P J F} (hD : D.opens = fun _ a => some (through D.place a)) {d n : ℕ} (h : d < n) :
    D.OpensAt d n := fun E R Q hR _ hQ v hv => by
  have := through_come (D := D) hQ (hR ▸ h) (ch := 0) fun _ _ => rfl
  rw [add_zero] at this
  rw [hD] at hv
  exact (Option.some.inj hv).symm.trans this

/-- The plain design meets the premises. -/
theorem plain_premises {d n : ℕ} (h : d < n) (f : ℕ) : (plain place : Design P J F).OpensAt d n ∧
    (plain place : Design P J F).NamesNoHonest f ∧ (plain place : Design P J F).NamesEachCheater := by
  refine ⟨through_opensAt rfl h, fun K E _ hE p hp => ?_, fun E o ho p i v hv hne => ?_⟩
  · obtain ⟨o, ho, i, v, hv, hne⟩ := (mem_filter.1 hp).2
    by_contra hK
    exact hne (hE o ho p hK i v hv)
  · exact mem_filter.2 ⟨mem_univ _, o, ho, i, v, hv, hne⟩

/-- The bound is exact. Against the plain design, a strategy in which named parties are ignored spoils batches in no more
waves than there are corrupt parties. -/
theorem plain_exact {A : Strategy P J F} {C : Finset P} {d n : ℕ} (h : d < n) (hA : A.Legal C n)
    {W : ℕ → List (J → F[X])} (hW : ∀ k, ∀ Q ∈ W k, ∀ i, (Q i).natDegree ≤ d)
    (hE : Ignores (plain place) A W) :
    {k | ∃ Q ∈ W k, Spoils (plain place) A (evidence (plain place) A W k) k Q}.encard ≤ #C := by
  have pick : ∀ k, (∃ Q ∈ W k, Spoils (plain place) A (evidence (plain place) A W k) k Q) →
      ∃ p ∈ C, p ∈ A.first k ∧ ∀ k' > k, p ∈ liars (evidence (plain place) A W k') := by
    rintro k ⟨Q, hQ, hs⟩
    have : ∃ p ∈ A.first k, A.change k p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hs (congrArg some (through_come (D := plain place) (hW k Q hQ) ((hA k).1 ▸ h) hn))
    obtain ⟨p, hp, hc⟩ := this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    refine ⟨p, by_contra fun hC => hc ((hA k).2 p hC), hp, fun k' hk => mem_filter.2 ⟨mem_univ _, _,
      Proof.mem_evidence.2 ⟨k, hk, Q, hQ, hs, rfl⟩, i, (plain place : Design P J F).points Q p i + A.change k p i, ?_, ?_⟩⟩
    · simp [batch, come, hp]
    · simpa [batch] using hi
  rw [← Set.encard_coe_eq_coe_finsetCard]
  choose g g1 g2 g3 using pick
  refine Function.Embedding.encard_le ⟨fun k => ⟨g k k.2, g1 k k.2⟩, fun k k' e => Subtype.ext ?_⟩
  have e' : g k k.2 = g k' k'.2 := congrArg Subtype.val e
  rcases lt_trichotomy k.1 k'.1 with hk | hk | hk
  · exact absurd (e' ▸ g3 k k.2 _ hk) (disjoint_left.1 (hE k') (g2 k' k'.2))
  · exact hk
  · exact absurd (e' ▸ g3 k' k'.2 _ hk) (disjoint_left.1 (hE k) (g2 k k.2))

/-- If the answers of named parties still count, one corrupt party spoils every wave of the plain design. -/
theorem one_spoils_all {d : ℕ} {R : Finset P} (hR : #R = d + 1) {c : P} (hc : c ∈ R) (j : J) :
    let A : Strategy P J F := ⟨fun _ => R, fun _ p i => if c = p ∧ i = j then 1 else 0⟩
    A.Legal {c} (d + 1) ∧ ∀ E k Q, (∀ i, (Q i).natDegree ≤ d) → Spoils (plain place) A E k Q := by
  intro A
  refine ⟨fun k => ⟨hR, fun p hp => funext fun i => if_neg fun h => hp (by simp [h.1])⟩, fun E k Q hQ hs => ?_⟩
  obtain ⟨Q', h1, h2, h3⟩ := Proof.other_fit (plain place : Design P J F) hR hQ hc j (ch := A.change k) fun _ _ => rfl
  have := through_come (D := (plain place : Design P J F)) (R := R) h1 (by omega) (ch := 0) fun _ _ => rfl
  rw [add_zero, ← Proof.come_congr h2] at this
  exact h3 ((Option.some.inj hs).symm.trans this)

instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- The places `1, .., 25` modulo the prime of ML-DSA. -/
def place25 : Fin 25 ↪ (ZMod 8380417)ˣ where
  toFun p := Units.mk0 ((p.val + 1 : ℕ) : ZMod 8380417) fun e => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  inj' p q e := by
    have e' : ((p.val + 1 : ℕ) : ZMod 8380417) = ((q.val + 1 : ℕ) : ZMod 8380417) := congrArg Units.val e
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e'
    exact Fin.ext (by omega)

/-- The first 8 of 25 parties. -/
def first8 (i : Fin 8) : Fin 25 := ⟨i, by omega⟩

theorem first8_inj : Injective first8 := fun _ _ e => Fin.ext (congrArg Fin.val e :)

theorem last_honest : (24 : Fin 25) ∉ univ.image first8 := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  exact fun i e => by have := congrArg Fin.val e; simp only [first8] at this; omega

/-- At 25 parties with the first 8 corrupt, the plain design loses every batch of eight waves, and names the corrupt
parties one by one. -/
theorem at_25 [Inhabited J] (W : ℕ → List (J → (ZMod 8380417)[X])) (hW : ∀ k, ∀ Q ∈ W k, ∀ i, (Q i).natDegree ≤ 16) :
    let A : Strategy (Fin 25) J (ZMod 8380417) := attack first8 24 default (spent W)
    (∀ k, spent W k < 8 → ∀ Q ∈ W k, Spoils (plain place25) A (evidence (plain place25) A W k) k Q) ∧
      ∀ k, liars (evidence (plain place25) A W k) = cheated first8 (spent W k) := by
  intro A
  have pre := plain_premises (J := J) place25 (d := 2 * 8) (n := Fintype.card (Fin 25) - 8) (by simp) 8
  have := Proof.spoiled (Fin 25) J _ (plain place25) 8 first8 24 default W (by simp) first8_inj (by convert last_honest)
    pre.1 pre.2.1 hW
  exact ⟨this.2.2.2.1, this.2.2.2.2.2 pre.2.2⟩

/-! ## Controls -/

/-- A proof on each answer sets the false ones aside. -/
def tested (o : Opened P J F) : Answers P J F := fun p i => (o.sent p i).filter fun v => v = o.owed p i

/-- The rule waits for more than `d` proved answers to each product. -/
def opensProved (d : ℕ) (a : Answers P J F) : Option (J → F) :=
  if ∀ i, d < #(answered a i) then some (through place a) else none

/-- Control: with a proof on each answer no batch is lost. Whatever the parties of `C` change, the rule never opens a
false value, and it opens the products once the answers of all other parties have come. -/
theorem control_proofs {D : Design P J F} {A : Strategy P J F} {C : Finset P} {f k : ℕ} {Q : J → F[X]}
    (hP : Fintype.card P = 3 * f + 1) (hC : #C = f) (hA : ∀ p ∉ C, A.change k p = 0)
    (hQ : ∀ i, (Q i).natDegree ≤ 2 * f) :
    (∀ v, opensProved D.place (2 * f) (tested (batch D A k Q)) = some v → v = values Q) ∧
      (Cᶜ ⊆ A.first k → opensProved D.place (2 * f) (tested (batch D A k Q)) = some (values Q)) := by
  have ok : (∀ i, 2 * f < #(answered (tested (batch D A k Q)) i)) →
      through D.place (tested (batch D A k Q)) = values Q := fun h => funext fun i =>
    through_true _ (hQ i) (h i) fun p v hv => of_decide_eq_true (Option.filter_eq_some_iff.1 hv).2
  refine ⟨fun v hv => ?_, fun hR => ?_⟩
  · unfold opensProved at hv
    split_ifs at hv with h
    exact (Option.some.inj hv).symm.trans (ok h)
  · have h : ∀ i, 2 * f < #(answered (tested (batch D A k Q)) i) := fun i => by
      refine lt_of_lt_of_le (by rw [card_compl]; omega : 2 * f < #Cᶜ) (card_le_card fun p hp => ?_)
      simp [answered, tested, batch, come, hR hp, hA p (mem_compl.1 hp)]
    rw [opensProved, if_pos h, ok h]

/-- The parties whose answers to product `i` miss the polynomial `T`. -/
def misses (a : Answers P J F) (i : J) (T : F[X]) : Finset P :=
  univ.filter fun p => ∃ v, a p i = some v ∧ v ≠ T.eval (place p : F)

/-- The rule takes polynomials of degree `d` that at most `e` answers miss, if there are any. -/
def nearest (d e : ℕ) (a : Answers P J F) : Option (J → F) :=
  if ∀ i, ∃ T : F[X], T.natDegree ≤ d ∧ #(misses place a i T) ≤ e then
    some fun i => (epsilon fun T : F[X] => T.natDegree ≤ d ∧ #(misses place a i T) ≤ e).eval 0
  else none

theorem nearest_sound {D : Design P J F} {d e : ℕ} {R C : Finset P} (hR : d + e + #C < #R) {Q : J → F[X]}
    (hQ : ∀ i, (Q i).natDegree ≤ d) {a : P → J → F} (ha : ∀ p ∉ C, a p = D.points Q p) {v : J → F}
    (hv : nearest D.place d e (come R a) = some v) : v = values Q := by
  unfold nearest at hv
  split_ifs at hv with h
  refine (Option.some.inj hv).symm.trans (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := epsilon_spec (h i)
  set T := epsilon fun T : F[X] => T.natDegree ≤ d ∧ #(misses D.place (come R a) i T) ≤ e
  have hcard : d < #(R \ (C ∪ misses D.place (come R a) i T)) := by
    have := le_card_sdiff (C ∪ misses D.place (come R a) i T) R
    have := card_union_le C (misses D.place (come R a) i T)
    omega
  have : T = Q i := eq_of_degrees_lt_of_eval_index_eq _ (injOn D.place _)
    (degree_le_natDegree.trans_lt (by exact_mod_cast h1.trans_lt hcard))
    (degree_le_natDegree.trans_lt (by exact_mod_cast (hQ i).trans_lt hcard)) fun p hp => by
      obtain ⟨hp, hn⟩ := mem_sdiff.1 hp
      rw [mem_union, not_or] at hn
      by_contra hne
      refine hn.2 (mem_filter.2 ⟨mem_univ _, (Q i).eval (D.place p : F), ?_, fun e => hne e.symm⟩)
      simp [come, hp, ha p hn.1, Design.points]
  rw [this, values]

theorem nearest_opens {D : Design P J F} {d e : ℕ} {R C : Finset P} (hR : d + e + #C < #R) (hC : #C ≤ e) {Q : J → F[X]}
    (hQ : ∀ i, (Q i).natDegree ≤ d) {a : P → J → F} (ha : ∀ p ∉ C, a p = D.points Q p) :
    nearest D.place d e (come R a) = some (values Q) := by
  have h : ∀ i, ∃ T : F[X], T.natDegree ≤ d ∧ #(misses D.place (come R a) i T) ≤ e := fun i =>
    ⟨Q i, hQ i, (card_le_card fun p hp => by
      obtain ⟨v, hv, hne⟩ := (mem_filter.1 hp).2
      by_contra hC
      exact hne (by rw [(come_some hv).2, ha p hC, Design.points])).trans hC⟩
  have hs : ∃ v, nearest D.place d e (come R a) = some v := ⟨_, if_pos h⟩
  obtain ⟨v, hv⟩ := hs
  rw [hv, nearest_sound hR hQ ha hv]

/-- The premise on one more point can be met. The rule that asks all `d + 2` answers to fit never gives a false value when
one party's answers are false, and it opens true points. -/
theorem late_premise (D : Design P J F) {d : ℕ} {R : Finset P} (hR : #R = d + 2) {Q : J → F[X]}
    (hQ : ∀ i, (Q i).natDegree ≤ d) :
    (∀ p a, (∀ q ≠ p, a q = D.points Q q) → ∀ v, nearest D.place d 0 (come R a) = some v → v = values Q) ∧
      nearest D.place d 0 (come R (D.points Q)) = some (values Q) :=
  ⟨fun p _ ha _ => nearest_sound (C := {p}) (by simp [hR]) hQ fun q hq => ha q (by simpa using hq),
    nearest_opens (C := ∅) (by simp [hR]) (by simp) hQ fun _ _ => rfl⟩

/-- Control: two more points repair the batch, whatever one party answers. -/
theorem control_two_more (D : Design P J F) {d : ℕ} {R : Finset P} (hR : #R = d + 3) {Q : J → F[X]}
    (hQ : ∀ i, (Q i).natDegree ≤ d) (p : P) {a : P → J → F} (ha : ∀ q ≠ p, a q = D.points Q q) :
    nearest D.place d 1 (come R a) = some (values Q) :=
  nearest_opens (C := {p}) (by simp [hR]) (by simp) hQ fun q hq => ha q (by simpa using hq)

/-- Control: a check that can test candidates repairs the batch from `d + 2` answers. Leaving out one party gives the true
values exactly when it is the cheater. -/
theorem control_candidates (D : Design P J F) {d : ℕ} {R : Finset P} (hR : #R = d + 2) {c : P} (hc : c ∈ R) (j : J)
    {Q : J → F[X]} (hQ : ∀ i, (Q i).natDegree ≤ d) (p : P) (hp : p ∈ R) :
    through D.place (come (R.erase p) (D.points Q + fun p i => if c = p ∧ i = j then 1 else 0)) = values Q ↔ p = c := by
  have hcard : #(R.erase p) = d + 1 := by rw [card_erase_of_mem hp]; omega
  constructor
  · intro h
    by_contra hpc
    obtain ⟨Q', h1, h2, h3⟩ := Proof.other_fit D (R := R.erase p) hcard hQ (mem_erase.2 ⟨Ne.symm hpc, hc⟩) j
      (ch := fun p i => if c = p ∧ i = j then 1 else 0) fun _ _ => rfl
    have := through_come (D := D) (R := R.erase p) h1 (by omega) (ch := 0) fun _ _ => rfl
    rw [add_zero, ← Proof.come_congr h2] at this
    exact h3 (h.symm.trans this)
  · rintro rfl
    refine through_come (D := D) hQ (by omega) fun q hq => funext fun i => ?_
    simp [(mem_erase.1 hq).1.symm]

/-- With `u` parties named, products have degree `2(f - u)`, and the rule corrects `u` false points. -/
def falling (f : ℕ) : Design P J F :=
  ⟨place, fun E => nearest place (2 * (f - #(liars E))) #(liars E), liars⟩

/-- That design names no honest party. -/
theorem falling_honest (f : ℕ) : (falling place f : Design P J F).NamesNoHonest f :=
  (plain_premises place Nat.one_pos f).2.1

/-- Control: if the degree falls as parties are named, each spoiled wave more than doubles their number. So at most
`log₂ (f + 1)` waves are lost, which is 3 at `f = 8`. -/
theorem control_falling {f : ℕ} {A : Strategy P J F} {C : Finset P} (hC : #C ≤ f) (hA : A.Legal C (2 * f + 1))
    {W : ℕ → List (J → F[X])} (hE : Ignores (falling place f) A W)
    (hW : ∀ k, ∀ Q ∈ W k, ∀ i, (Q i).natDegree ≤ 2 * (f - #(liars (evidence (falling place f) A W k)))) (k : ℕ) :
    2 ^ #((range k).filter fun n => ∃ Q ∈ W n, Spoils (falling place f) A (evidence (falling place f) A W n) n Q) ≤
      f + 1 := by
  have sub : ∀ k, liars (evidence (falling place f) A W k) ⊆ C := fun k p hp => by
    obtain ⟨o, ho, i, v, hv, hne⟩ := (mem_filter.1 hp).2
    obtain ⟨n, -, Q, -, -, rfl⟩ := Proof.mem_evidence.1 ho
    by_contra hp
    exact hne (by rw [(come_some hv).2]; simp [batch, (hA n).2 p hp])
  refine le_trans ?_ (Nat.succ_le_succ ((card_le_card (sub k)).trans hC))
  induction k with
  | zero => simp
  | succ k ih =>
    have mono : liars (evidence (falling place f) A W k) ⊆ liars (evidence (falling place f) A W (k + 1)) := fun p hp => by
      obtain ⟨o, ho, h⟩ := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, o, List.mem_append_left _ ho, h⟩
    rw [range_add_one, filter_insert]
    split_ifs with hs
    · obtain ⟨Q, hQ, hs⟩ := hs
      set B := (A.first k).filter fun p => A.change k p ≠ 0
      have hu := (card_le_card (sub k)).trans hC
      have big : #(liars (evidence (falling place f) A W k)) < #B := by
        by_contra hB
        refine hs ?_
        have : (batch (falling place f) A k Q).sent = come (A.first k)
            fun p => if p ∈ B then ((falling place f).points Q + A.change k) p else (falling place f).points Q p :=
          Proof.come_congr fun p hp => by
            split_ifs with h
            · rfl
            · simpa [B, hp] using h
        rw [this]
        exact nearest_opens (D := falling place f) (C := B) (by rw [(hA k).1]; omega) (not_lt.1 hB) (hW k Q hQ)
          fun p hp => if_neg hp
      have new : B ⊆ liars (evidence (falling place f) A W (k + 1)) := fun p hp => by
        obtain ⟨hp, hc⟩ := mem_filter.1 hp
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
        refine mem_filter.2 ⟨mem_univ _, _, Proof.mem_evidence.2 ⟨k, Nat.lt_succ_self k, Q, hQ, hs, rfl⟩, i,
          (falling place f : Design P J F).points Q p i + A.change k p i, ?_, ?_⟩
        · simp [batch, come, hp]
        · simpa [batch] using hi
      have := card_le_card (union_subset new mono)
      rw [card_union_of_disjoint (show Disjoint B (liars _) from (hE k).mono_left (filter_subset _ _))] at this
      rw [card_insert_of_notMem (by simp), pow_succ]
      omega
    · exact ih.trans (Nat.succ_le_succ (card_le_card mono))

/-- The rule corrects `f` false points, and nobody is ever named. -/
def correcting (f : ℕ) : Design P J F := ⟨place, fun _ => nearest place (2 * f) f, fun _ => ∅⟩

/-- Control: at `N = 5f + 1` the other premises hold for a design that corrects false points, and no legal strategy spoils
a batch. -/
theorem control_wide {f : ℕ} (hP : Fintype.card P = 5 * f + 1) :
    (correcting place f : Design P J F).OpensAt (2 * f) (Fintype.card P - f) ∧
    (correcting place f : Design P J F).NamesNoHonest f ∧
    ∀ (A : Strategy P J F) (C : Finset P), #C = f → A.Legal C (Fintype.card P - f) →
      ∀ E k Q, (∀ i, (Q i).natDegree ≤ 2 * f) → ¬ Spoils (correcting place f) A E k Q :=
  ⟨fun _ _ _ hR _ hQ _ => nearest_sound (D := correcting place f) (C := ∅) (by simp; omega) hQ fun _ _ => rfl,
    fun _ _ _ _ => empty_subset _, fun A C hC hA _ k _ hQ hs =>
      hs (nearest_opens (D := correcting place f) (by rw [(hA k).1]; omega) hC.le hQ fun p hp => by simp [(hA k).2 p hp])⟩

/-- After one failed batch the rule names all of a fixed set `C`, with no evidence against them. -/
def wary (C : Finset P) : Design P J F := ⟨place, fun _ a => some (through place a), fun E => if E = [] then ∅ else C⟩

/-- Control: a rule that may name honest parties. If the set that it distrusts is the corrupt one, no batch is spoiled
after the first failure. -/
theorem control_framing {C : Finset P} {d n : ℕ} (h : d < n) : (wary place C : Design P J F).OpensAt d n ∧
    ∀ A : Strategy P J F, A.Legal C n → ∀ E k Q, E ≠ [] → Disjoint (A.first k) ((wary place C).names E) →
      (∀ i, (Q i).natDegree ≤ d) → ¬ Spoils (wary place C) A E k Q := by
  refine ⟨through_opensAt rfl h, fun A hA E k Q hE hd hQ hs => hs (congrArg some ?_)⟩
  refine through_come (D := wary place C) hQ ((hA k).1 ▸ h) fun p hp => (hA k).2 p ?_
  simpa [wary, hE] using disjoint_left.1 hd hp

/-- Control: against that rule the written attack fails, since its second cheater is named before it has cheated. -/
theorem control_framing_attack {f : ℕ} {c : Fin f → P} {h : P} (j : J) (hP : Fintype.card P = 3 * f + 1) (hf : 2 ≤ f)
    (hi : Injective c) (hh : h ∉ univ.image c) {W : ℕ → List (J → F[X])} {Q : J → F[X]} (hQ : Q ∈ W 0)
    (hd : ∀ i, (Q i).natDegree ≤ 2 * f) : ¬ Ignores (wary place (univ.image c)) (attack c h j (spent W)) W := fun H => by
  have h0 : spent W 0 = 0 := by simp [spent]
  have h1 : spent W 1 = 1 := by rw [Proof.spent_succ, h0, if_pos (List.ne_nil_of_mem hQ)]
  have hs : Spoils (wary place (univ.image c)) (attack c h j (spent W)) [] 0 Q :=
    Proof.one_change (through_opensAt rfl (Nat.lt_succ_self _)) (by rw [Proof.card_first hi hh]; omega) (by simp [wary]) hd
      ((Proof.mem_first hi hh ⟨0, by omega⟩ 0).2 h0.symm) j (Proof.change_eq (n := ⟨0, by omega⟩) h0.symm)
  have hE : evidence (wary place (univ.image c)) (attack c h j (spent W)) W 1 ≠ [] :=
    List.ne_nil_of_mem (Proof.mem_evidence.2 ⟨0, Nat.one_pos, Q, hQ, hs, rfl⟩)
  refine disjoint_left.1 (H 1) ((Proof.mem_first hi hh ⟨1, by omega⟩ 1).2 h1.symm) ?_
  change _ ∈ if _ = [] then ∅ else univ.image c
  rw [if_neg hE]
  exact mem_image_of_mem c (mem_univ _)

end LowerBounds.Signer.Spoiled.Witness
