import Aggregate.Circuit.Proof.Fidelity.GadgetSel
import Aggregate.Circuit.Statement.Fidelity.PathMeaning

open Finset

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem wordAt_of_evs {a b : List (Lc R)} {i j : ℕ} (h : evs σ a i = evs σ b j) :
    wordAt σ a i = wordAt σ b j := by
  unfold wordAt vk; exact congrArg _ h

theorem step_mod {e s x y : ℕ} (h : x % 2 ^ (e + s) = y % 2 ^ (e + s)) :
    x % 2 ^ e = y % 2 ^ e ∧ x / 2 ^ e % 2 ^ s = y / 2 ^ e % 2 ^ s := by
  constructor
  · have := congrArg (· % 2 ^ e) h
    simpa [pow_add, Nat.mod_mul_right_mod] using this
  · have := congrArg (· / 2 ^ e) h
    simpa [pow_add, Nat.mod_mul_right_div_self] using this

theorem ClimbsBy.congr {node : List K → ℕ → K} {top top' : ℕ → K} (ht : ∀ i < 7, top i = top' i) :
    ∀ {l : List ℕ} {ks : List (List K)} {x y : ℕ} {cur cur' : ℕ → K}, x % 2 ^ l.sum = y % 2 ^ l.sum →
      (∀ i < 7, cur' i = cur i) → ClimbsBy node top l x cur ks → ClimbsBy node top' l y cur' ks
  | [], [], _, _, _, _, _, hc, h => fun i hi => (hc i hi).trans ((h i hi).trans (ht i hi))
  | [], _ :: _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, h => h.elim
  | _ :: _, _ :: _, _, _, _, _, e, hc, ⟨hl, hk, hr⟩ => by
    rw [List.sum_cons] at e
    obtain ⟨a, b⟩ := step_mod e
    exact ⟨hl, fun i hi => by rw [hc i hi, hk i hi, a], ClimbsBy.congr ht b (fun _ _ => rfl) hr⟩

theorem spelled_eq (b : List (Lc R)) (e x : ℕ) (hx : x < 2 ^ e) (h : Spells σ b e x) :
    spelled σ b = x := by
  have : ∀ n, ∑ i ∈ range n, (if x.testBit i then 2 ^ i else 0) = x % 2 ^ n := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with c | c <;> simp [c]
  rw [spelled, h.1, ← Nat.mod_eq_of_lt hx, ← this]
  exact sum_congr rfl fun i hi => by rw [h.2 i (mem_range.1 hi)]; by_cases c : x.testBit i <;> simp [c]

theorem Sels.congr : ∀ {g : List (List (Lc R))} {l : List ℕ} {x y : ℕ},
    x % 2 ^ l.sum = y % 2 ^ l.sum → Sels σ g l x → Sels σ g l y
  | _, [], _, _, _, _ => by cases ‹List (List (Lc R))› <;> trivial
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, _ :: _, _, _, e, h => by
    rw [List.sum_cons] at e
    obtain ⟨a, b⟩ := step_mod e
    exact ⟨a ▸ h.1, Sels.congr b h.2⟩

theorem Spells.append {a b : List (Lc R)} {e s n x : ℕ} (ha : Spells σ a e n) (hn : n < 2 ^ e)
    (hb : Spells σ b s x) : Spells σ (a ++ b) (e + s) (n + 2 ^ e * x) := by
  refine ⟨by rw [List.length_append, ha.1, hb.1], fun i hi => ?_⟩
  beta_reduce
  rw [add_comm n, Nat.testBit_two_pow_mul_add _ hn]
  split_ifs with c d d
  · rw [evs_append_left (by rw [ha.1]; exact c), ha.2 i c]; simp [d]
  · rw [evs_append_left (by rw [ha.1]; exact c), ha.2 i c]; simp [d]
  all_goals
    obtain ⟨j, rfl⟩ : ∃ j, i = e + j := ⟨i - e, by omega⟩
    have := evs_append_right (σ := σ) a b j
    rw [ha.1] at this
    rw [this, hb.2 j (by omega)]
    simp only [Nat.add_sub_cancel_left] at d
    simp [d]

theorem evs_digests (n : ℕ) (w : List (Lc R)) {j i : ℕ} (hj : j < n) (hi : i < 7) :
    evs σ ((digestsOf n w).getD j []) i = evs σ w (7 * j + i) := by
  have : (digestsOf n w).getD j [] = (w.drop (7 * j)).take 7 := by
    simp [digestsOf, List.getD_eq_getElem?_getD, hj]
  rw [this, evs_take hi, evs_drop]

theorem hash_words (H : Hashes X σ) {β : Type} (salt : ℕ → Lc R) (tag : Lc R) (dom n : ℕ)
    (f : ℕ → List (Lc R) → β → M R β) (Φ : ℕ → List (Lc R) → β → β → Prop) (b : β)
    (hf : ∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) :
    Spec X σ (hashWith X.O salt dom tag (List.replicate n none) f b) fun r =>
      r.1.length = n ∧ (∀ a ∈ r.1, IsWord σ a) ∧ After Φ ((n - 1) / 16) 0 r.1 b r.2.2 ∧
      ∀ i < 7, wordAt σ r.2.1 i =
        hashT X (fun l => vk σ (salt l)) dom (vk σ tag) (r.1.map (vk σ)) i :=
  (H salt dom tag _ f Φ b hf).mono fun r _ ⟨_, _, h2, h3, _, h5, h6⟩ =>
    ⟨by simpa using h2.length_eq.symm, h3, by simpa using h6, fun i hi => by
      rw [wordAt, ← getD_vk, h5]; simp [List.getD_eq_getElem?_getD, hi]⟩

def Node (X : Model K R) (σ : ℕ → K) (salt : ℕ → Lc R) (tag : Lc R) (dom e n : ℕ)
    (cur out ws : List (Lc R)) : Prop :=
  (ws.map (vk σ)).length = 7 * 2 ^ e ∧
    (∀ i < 7, wordAt σ cur i = (ws.map (vk σ)).getD (7 * n + i) 0) ∧
    ∀ i < 7, wordAt σ out i = hashT X (fun l => vk σ (salt l)) dom (vk σ tag) (ws.map (vk σ)) i

theorem spec_hashRow (H : Hashes X σ) (salt : ℕ → Lc R) (tag : Lc R) (dom e : ℕ) :
    Spec X σ (hashRow X.O salt tag dom (7 * 2 ^ e)) fun h => ∀ cur, ∀ n < 2 ^ e,
      (∀ i < 7, evs σ cur i = evs σ ((digestsOf (2 ^ e) h.1).getD n []) i) →
      Node X σ salt tag dom e n cur h.2 h.1 :=
  (hash_words H salt tag dom _ _ (fun _ _ _ _ => True) () fun _ _ _ => .pure fun _ => trivial).bind
    fun h => .pure fun _ ⟨h1, _, _, h4⟩ cur n hn hc => ⟨by simpa using h1,
      fun i hi => by
        rw [getD_vk]; exact wordAt_of_evs ((hc i hi).trans (evs_digests _ _ hn hi)), h4⟩

theorem spec_climbNew (H : Hashes X σ) (L : Laws X lb) (salt : ℕ → Lc R) (tag : Lc R) (dom : ℕ)
    (cur : List (Lc R)) (e : ℕ) : Spec X σ (climbSel X.O salt tag dom cur e none) fun c =>
      ∃ n < 2 ^ e, Spells σ c.2.1 e n ∧ Sel σ c.2.2.1 e n ∧
        Node X σ salt tag dom e n cur c.1 c.2.2.2 :=
  (spec_hashRow H salt tag dom e).bind fun _ => (spec_selectNew L _ _ _).bind fun _ =>
    .pure fun _ ⟨_, n, hn, a, b, c⟩ h => ⟨n, hn, a, b, h cur n hn c⟩

theorem spec_climbGiven (H : Hashes X σ) (salt : ℕ → Lc R) (tag : Lc R) (dom : ℕ)
    (cur : List (Lc R)) (e : ℕ) (sel : List (Lc R)) :
    Spec X σ (climbSel X.O salt tag dom cur e (some sel)) fun c =>
      ∀ n < 2 ^ e, Sel σ sel e n → Node X σ salt tag dom e n cur c.1 c.2.2.2 :=
  (spec_hashRow H salt tag dom e).bind fun _ => (spec_selected _ _ _ _).bind fun _ =>
    .pure fun _ c h n hn hs => h cur n hn (c n hn hs (by simp [digestsOf]))

def stepTurn {β : Type} (O : Ops R) (salt : ℕ → Lc R) (tag : Lc R) (dn : ℕ)
    (given : Option (List (List (Lc R)))) (p : Path R β) (e : ℕ × ℕ) : M R (Path R β) := do
  flush O
  let c ← climbSel O salt tag dn p.cur e.1 (given.map fun g => g.getD e.2 [])
  pure { p with
    bits := p.bits ++ c.2.1, sels := p.sels ++ [c.2.2.1], cur := c.1, kids := p.kids ++ [c.2.2.2] }

theorem join_index {e n x : ℕ} (hn : n < 2 ^ e) :
    (n + 2 ^ e * x) % 2 ^ e = n ∧ (n + 2 ^ e * x) / 2 ^ e = x :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn],
    by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hn, zero_add]⟩

theorem join_lt {e s n x : ℕ} (hn : n < 2 ^ e) (hx : x < 2 ^ s) : n + 2 ^ e * x < 2 ^ (e + s) := by
  rw [pow_add]
  calc n + 2 ^ e * x < 2 ^ e * (x + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hx

theorem spec_stepsNew (H : Hashes X σ) (L : Laws X lb) {β : Type} (salt : ℕ → Lc R) (tag : Lc R)
    (dn : ℕ) (l : List ℕ) (k : ℕ) (p : Path R β) :
    Spec X σ (turns (stepTurn X.O salt tag dn none) (l.zipIdx k) p) fun r =>
      r.row = p.row ∧ r.out = p.out ∧ ∃ x < 2 ^ l.sum, ∃ nb ns nk, r.bits = p.bits ++ nb ∧
        r.sels = p.sels ++ ns ∧ r.kids = p.kids ++ nk ∧ Spells σ nb l.sum x ∧ Sels σ ns l x ∧
        ClimbsBy (hashT X (fun l => vk σ (salt l)) dn (vk σ tag)) (wordAt σ r.cur) l x
          (wordAt σ p.cur) (nk.map (List.map (vk σ))) := by
  induction l generalizing k p with
  | nil => exact .pure fun _ => ⟨rfl, rfl, 0, by simp, [], [], [], by simp, by simp, by simp,
      ⟨rfl, by simp⟩,
      trivial, fun _ _ => rfl⟩
  | cons e l ih =>
    refine Spec.bind (Φ := fun q : Path R β => q.row = p.row ∧ q.out = p.out ∧ ∃ n < 2 ^ e, ∃ b s w,
      q.bits = p.bits ++ b ∧ q.sels = p.sels ++ [s] ∧ q.kids = p.kids ++ [w] ∧ Spells σ b e n ∧
        Sel σ s e n ∧ Node X σ salt tag dn e n p.cur q.cur w)
      (spec_flush.bind fun _ => (spec_climbNew H L salt tag dn p.cur e).bind fun c =>
        .pure fun _ ⟨n, hn, a, b, d⟩ _ => ⟨rfl, rfl, n, hn, _, _, _, rfl, rfl, rfl, a, b, d⟩) fun q =>
      (ih (k + 1) q).mono fun r _ ⟨r1, r2, x, hx, nb, ns, nk, r3, r4, r8, r5, r6, r7⟩
        ⟨q1, q2, n, hn, b, s, w, q3, q4, q8, q5, q6, k1, k2, k3⟩ => ?_
    obtain ⟨j1, j2⟩ := join_index (x := x) hn
    refine ⟨r1.trans q1, r2.trans q2, n + 2 ^ e * x, by simpa using join_lt hn hx, b ++ nb, s :: ns,
      w :: nk, by rw [r3, q3, List.append_assoc], by rw [r4, q4]; simp, by rw [r8, q8]; simp,
      by simpa using Spells.append q5 hn r5,
      ⟨by rwa [j1], by rwa [j2]⟩, k1, by rwa [j1], ?_⟩
    rw [j2]
    exact r7.congr (fun _ _ => rfl) rfl fun i hi => (k3 i hi).symm

theorem spec_stepsGiven (H : Hashes X σ) {β : Type} (salt : ℕ → Lc R) (tag : Lc R) (dn : ℕ)
    (g : List (List (Lc R))) (l : List ℕ) (k : ℕ) (p : Path R β) :
    Spec X σ (turns (stepTurn X.O salt tag dn (some g)) (l.zipIdx k) p) fun r =>
      r.row = p.row ∧ r.out = p.out ∧ ∃ nk, r.kids = p.kids ++ nk ∧ ∀ x, Sels σ (g.drop k) l x →
        ClimbsBy (hashT X (fun l => vk σ (salt l)) dn (vk σ tag)) (wordAt σ r.cur) l x
          (wordAt σ p.cur) (nk.map (List.map (vk σ))) := by
  induction l generalizing k p with
  | nil => exact .pure fun _ => ⟨rfl, rfl, [], by simp, fun _ _ _ _ => rfl⟩
  | cons e l ih =>
    refine Spec.bind (Φ := fun q : Path R β => q.row = p.row ∧ q.out = p.out ∧ ∃ w,
      q.kids = p.kids ++ [w] ∧ ∀ n < 2 ^ e,
      Sel σ (g.getD k []) e n → Node X σ salt tag dn e n p.cur q.cur w)
      (spec_flush.bind fun _ => (spec_climbGiven H salt tag dn p.cur e _).bind fun c =>
        .pure fun _ d _ => ⟨rfl, rfl, _, rfl, d⟩) fun q =>
      (ih (k + 1) q).mono fun r _ ⟨r1, r2, nk, r8, r3⟩ ⟨q1, q2, w, q8, q3⟩ =>
        ⟨r1.trans q1, r2.trans q2, w :: nk, by rw [r8, q8]; simp, fun x hx => ?_⟩
    by_cases hk : k < g.length
    · rw [List.drop_eq_getElem_cons hk] at hx
      obtain ⟨k1, k2, k3⟩ := q3 _ (Nat.mod_lt _ (by positivity))
        (by rw [List.getD_eq_getElem _ _ hk]; exact hx.1)
      exact ⟨k1, k2, (r3 _ hx.2).congr (fun _ _ => rfl) rfl fun i hi => (k3 i hi).symm⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at hx; exact hx.elim

theorem spec_first (H : Hashes X σ) (L : Laws X lb) (β : Type) (salt : ℕ → Lc R) (tag : Lc R)
    (dl dn wd : ℕ) (steps : List ℕ) (f : ℕ → List (Lc R) → β → M R β)
    (Φ : ℕ → List (Lc R) → β → β → Prop) (b : β) (hf : ∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) :
    Spec X σ (climbPathSel X.O salt tag dl dn wd steps none f b) fun p => PathBase σ wd Φ b p ∧
      ∃ x < 2 ^ steps.sum, Spells σ p.bits steps.sum x ∧ Sels σ p.sels steps x ∧
        PathAt X σ salt tag dl dn steps p x :=
  (spec_scope (hash_words H salt tag dl wd f Φ b hf)).bind fun h =>
    (spec_stepsNew H L salt tag dn steps 0 ⟨h.1, [], [], h.2.1, h.2.2, []⟩).bind fun r =>
      spec_flush.bind fun _ => .pure fun _ _ ⟨r1, r2, x, hx, nb, ns, nk, r3, r4, r8, r5, r6, r7⟩
        ⟨h1, h2, h3, h4⟩ => by
      simp only [List.nil_append] at r1 r2 r3 r4 r8
      refine ⟨⟨r1 ▸ h1, r1 ▸ h2, by rw [r1, r2]; exact h3⟩, x, hx, r3 ▸ r5, r4 ▸ r6, ?_⟩
      rw [← r8] at r7
      exact r7.congr (fun _ _ => rfl) rfl fun i hi => by rw [r1]; exact (h4 i hi).symm

theorem spec_second (H : Hashes X σ) (β : Type) (salt : ℕ → Lc R) (tag : Lc R)
    (dl dn wd : ℕ) (steps : List ℕ) (g : List (List (Lc R))) (f : ℕ → List (Lc R) → β → M R β)
    (Φ : ℕ → List (Lc R) → β → β → Prop) (b : β) (hf : ∀ k ws b, Spec X σ (f k ws b) (Φ k ws b)) :
    Spec X σ (climbPathSel X.O salt tag dl dn wd steps (some g) f b) fun p => PathBase σ wd Φ b p ∧
      ∀ x, Sels σ g steps x → PathAt X σ salt tag dl dn steps p x :=
  (spec_scope (hash_words H salt tag dl wd f Φ b hf)).bind fun h =>
    (spec_stepsGiven H salt tag dn g steps 0 ⟨h.1, [], [], h.2.1, h.2.2, []⟩).bind fun r =>
      spec_flush.bind fun _ => .pure fun _ _ ⟨r1, r2, nk, r8, r3⟩ ⟨h1, h2, h3, h4⟩ => by
      simp only [List.nil_append] at r1 r2 r8
      rw [← r8] at r3
      refine ⟨⟨r1 ▸ h1, r1 ▸ h2, by rw [r1, r2]; exact h3⟩, fun x hx => ?_⟩
      exact (r3 x hx).congr (fun _ _ => rfl) rfl fun i hi => by rw [r1]; exact (h4 i hi).symm

theorem spec_climbPath (H : Hashes X σ) (L : Laws X lb) (salt : ℕ → Lc R) (tag : Lc R)
    (dl dn wd : ℕ) (steps : List ℕ) : Spec X σ (climbPath X.O salt tag dl dn wd steps) fun p =>
    p.row.length = wd ∧ (∀ a ∈ p.row, IsWord σ a) ∧
      ∃ x < 2 ^ steps.sum, Spells σ p.bits steps.sum x ∧ PathAt X σ salt tag dl dn steps p x :=
  (spec_first H L Unit salt tag dl dn wd steps _ (fun _ _ _ _ => True) ()
    fun _ _ _ => .pure fun _ => trivial).mono fun _ _ ⟨a, x, hx, b, _, c⟩ => ⟨a.1, a.2.1, x, hx, b, c⟩

theorem spec_selectCap (L : Laws X lb) (group : List (List (Lc R))) (cur : List (Lc R)) :
    Spec X σ (selectCap X.O group cur) fun b => ∃ s, group.length = 2 ^ s ∧
    ∃ n < 2 ^ s, Spells σ b s n ∧ ∀ i < 7, wordAt σ cur i = wordAt σ (group.getD n []) i :=
  (spec_selectNew L _ _ _).bind fun _ => .pure fun _ ⟨a, n, hn, b, _, c⟩ =>
    ⟨_, a, n, hn, b, fun i hi => wordAt_of_evs (c i hi)⟩

theorem opens_at {β : Type} {salt : ℕ → Lc R} {tag : Lc R} {dl dn : ℕ} {steps : List ℕ}
    {p : Path R β} {cap : List (List (Lc R))} {x : ℕ} (h : PathAt X σ salt tag dl dn steps p x)
    (he : x / 2 ^ steps.sum < cap.length)
    (hc : ∀ i < 7, wordAt σ p.cur i = wordAt σ (cap.getD (x / 2 ^ steps.sum) []) i) :
    Opens X (fun l => vk σ (salt l)) (vk σ tag) dl dn steps (cap.map (List.map (vk σ))) x
      (p.row.map (vk σ)) (p.kids.map (List.map (vk σ))) := by
  refine ⟨by simpa using he, ClimbsBy.congr (fun i hi => ?_) rfl (fun _ _ => rfl) h⟩
  rw [hc i hi, wordAt, ← getD_vk]
  simp [List.getD_eq_getElem?_getD, he]

theorem path_claims (H : Hashes X σ) (L : Laws X lb) : PathClaims X σ :=
  ⟨spec_first H L, spec_second H, spec_climbPath H L, spec_selectCap L,
    fun _ _ _ _ _ _ _ _ x e h hx he hc => by
      obtain ⟨j1, j2⟩ := join_index (x := e) hx
      exact opens_at (ClimbsBy.congr (fun _ _ => rfl) (by rw [j1, Nat.mod_eq_of_lt hx]) (fun _ _ => rfl) h)
        (by rwa [j2]) (by rwa [j2]), spelled_eq⟩

end Aggregate.Iop.Fidelity.Paths
