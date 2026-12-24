import LowerBounds.Cheaters.Proof.Threshold
/-! # A refusal is named exactly from `3f + 1` key holders on -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset

variable {ι St Msg Out : Type}

/-- Two copies of all parties outside `Z`, one for each request. A party of `Z` hears copy `ρ y` of party `y`. -/
def twin (P : ι → Code ι St Msg Out) (s₀ : Bool → ι → St) (Z : ι → Prop) (ρ : ι → Bool) : ℕ → Bool → ι → St
  | 0 => s₀
  | t + 1 => fun r x => (P x).recv (twin P s₀ Z ρ t r x) fun y =>
      (P y).send (twin P s₀ Z ρ t (if Z x then ρ y else r) y) x

theorem refusal_needs (P : ι → Code ι St Msg Out) (s₀ : Bool → ι → St) (n : ℕ) (J : (ι → Out) → Option ι)
    (corruptible : (ι → Prop) → Prop) (c d : ι) (Ans : Bool → ι → Msg → Prop) (Z : ι → Prop) (ρ : ι → Bool)
    (hd : Z d) (hc : ¬ Z c) (hZ : corruptible Z) (hρ : ∀ r, corruptible fun y => ¬ Z y ∧ ρ y ≠ r) :
    ¬ NamesRefusal P s₀ n J corruptible c Ans := by
  rintro ⟨h0, hs, hn, ho⟩
  have same : ∀ t x, Z x → ∀ r r', twin P s₀ Z ρ t r x = twin P s₀ Z ρ t r' x := by
    intro t
    induction t with
    | zero =>
      intro x hx r r'
      have := h0 x fun e => hc (e ▸ hx)
      cases r <;> cases r' <;> simp [twin, this]
    | succ t ih => intro x hx r r'; simp only [twin, if_pos hx, ih x hx r r']
  let out : Bool → ι → Out := fun r x => (P x).hand (twin P s₀ Z ρ n r x)
  let α : Bool → Trace ι St Msg Out := fun r => ⟨fun t => twin P s₀ Z ρ t r,
    fun t y x => (P y).send (twin P s₀ Z ρ t (if Z x then ρ y else r) y) x, out r⟩
  let δ : Bool → Trace ι St Msg Out := fun r => ⟨fun t => twin P s₀ Z ρ t r,
    fun t y x => (P y).send (twin P s₀ Z ρ t r y) x, out r⟩
  have hα : ∀ r, (α r).Follows P (fun y => ¬ Z y ∧ ρ y ≠ r) (s₀ r) n := by
    intro r y hy
    refine ⟨rfl, fun t x => ?_, fun t => rfl, rfl⟩
    show (P y).send (twin P s₀ Z ρ t (if Z x then ρ y else r) y) x = (P y).send (twin P s₀ Z ρ t r y) x
    by_cases hzy : Z y
    · rw [same t y hzy _ r]
    · have : ρ y = r := by by_contra e; exact hy ⟨hzy, e⟩
      rw [this, ite_self]
  have hδ : ∀ r, (δ r).Follows P Z (s₀ r) n := by
    intro r y hy
    refine ⟨rfl, fun t x => rfl, fun t => ?_, rfl⟩
    show twin P s₀ Z ρ (t + 1) r y = _
    simp only [twin, if_neg hy]
    rfl
  have ans : ∀ r, ∃ t j a, (α true).msg t d j = some a ∧ Ans r d a := by
    intro r
    by_contra hno
    obtain ⟨i, hJ⟩ := hn r Z (δ r) d hZ hc hd (hδ r) fun t j a _ hm ha => hno ⟨t, j, a, by
      show (P d).send (twin P s₀ Z ρ t (if Z j then ρ d else true) d) j = some a
      rw [same t d hd _ r]; exact hm, ha⟩
    exact (hs r _ (α r) (hρ r) (hα r) i hJ).1 (hs r Z (δ r) hZ (hδ r) i hJ)
  exact ho true _ (α true) d (hρ true) (fun h => h.1 hd) (hα true) ⟨ans true, ans false⟩

theorem refusal_below (N f : ℕ) (hN0 : 0 < N) (hN : N ≤ 3 * f) {St Msg Out : Type}
    (P : Option (Fin N) → Code (Option (Fin N)) St Msg Out) (s₀ : Bool → Option (Fin N) → St) (n : ℕ)
    (J : (Option (Fin N) → Out) → Option (Option (Fin N))) (Ans : Bool → Option (Fin N) → Msg → Prop) :
    ¬ NamesRefusal P s₀ n J (Threshold N f) none Ans := by
  have band : ∀ (a : ℕ) (C : Option (Fin N) → Prop), (∀ k : Fin N, C (some k) → a ≤ k ∧ (k : ℕ) < a + f) →
      Threshold N f C := by
    intro a C hC
    unfold Threshold
    refine le_trans (card_le_card_of_injOn (t := Finset.Ico a (a + f)) (fun k : Fin N => (k : ℕ))
      (fun k hk => by simpa using hC k (by simpa using hk)) (fun x _ y _ e => Fin.ext e)) (by simp)
  refine refusal_needs P s₀ n J _ none (some ⟨0, hN0⟩) Ans (fun x => ∃ k : Fin N, x = some k ∧ (k : ℕ) < f)
    (fun x => decide (¬ ∃ k : Fin N, x = some k ∧ 2 * f ≤ (k : ℕ))) ⟨_, rfl, by show 0 < f; omega⟩ (by simp)
    (band 0 _ fun k hk => by simpa using hk) fun r => ?_
  cases r
  · exact band f _ fun k hk => by simp at hk; omega
  · exact band (2 * f) _ fun k hk => by have := k.2; simp at hk; omega

/-! ## From `3f + 1` on: echo, ready, answer -/

/-- A state: the request (at the coordinator), the messages of each round, and the round. -/
abbrev ES (N : ℕ) := Bool × (ℕ → Option (Fin N) → Option (Bool × Bool)) × ℕ

/-- The number of key holders that sent the content `r`. -/
def cnt {N : ℕ} (m : Option (Fin N) → Option (Bool × Bool)) (r : Bool) : ℕ :=
  (univ.filter fun k : Fin N => m (some k) = some (false, r)).card

/-- The content that `q` key holders sent, if any. -/
def gate {N : ℕ} (q : ℕ) (m : Option (Fin N) → Option (Bool × Bool)) : Option Bool :=
  if q ≤ cnt m true then some true else if q ≤ cnt m false then some false else none

/-- The coordinator sends the request. Key holders echo it, send ready on `N - f` echoes, and answer on `f + 1` readies. One
that sent ready reports each key holder whose answer it lacks. -/
def echo (N f : ℕ) : Option (Fin N) → Code (Option (Fin N)) (ES N) (Bool × Bool) (Option (Fin N) → Prop) := fun x =>
  ⟨fun s _ => if x = none then (if s.2.2 = 0 then some (false, s.1) else none)
      else if s.2.2 = 1 then (s.2.1 0 none).map fun a => (false, a.2)
      else if s.2.2 = 2 then (gate (N - f) (s.2.1 1)).map fun r => (false, r)
      else if s.2.2 = 3 then (gate (f + 1) (s.2.1 2)).map fun r => (true, r) else none,
    fun s m => (s.1, fun u => if u = s.2.2 then m else s.2.1 u, s.2.2 + 1),
    fun s d => d ≠ none ∧ ∃ r, gate (N - f) (s.2.1 1) = some r ∧ s.2.1 3 d ≠ some (true, r)⟩

/-- Only the coordinator knows the request. -/
def echoStart (N : ℕ) (r : Bool) : Option (Fin N) → ES N := fun x => (if x = none then r else false, fun _ _ => none, 0)

theorem gate_le {N q : ℕ} {m : Option (Fin N) → Option (Bool × Bool)} {r : Bool} (h : gate q m = some r) : q ≤ cnt m r := by
  unfold gate at h; split_ifs at h with h1 h2 <;> cases h <;> assumption

theorem gate_eq {N q : ℕ} {m : Option (Fin N) → Option (Bool × Bool)} {r : Bool} (h : q ≤ cnt m r)
    (h' : ¬ q ≤ cnt m (!r)) : gate q m = some r := by
  unfold gate; cases r <;> simp_all

section
variable {N f : ℕ} {C : Option (Fin N) → Prop} {r₀ : Bool}
  {tr : Trace (Option (Fin N)) (ES N) (Bool × Bool) (Option (Fin N) → Prop)}

theorem echo_st (h : tr.Follows (echo N f) C (echoStart N r₀) 4) {x} (hx : ¬ C x) : ∀ t, tr.st t x =
    (if x = none then r₀ else false, fun u => if u < t then fun j => tr.msg u j x else fun _ => none, t)
  | 0 => by rw [(h x hx).1]; simp [echoStart]
  | t + 1 => by
    rw [(h x hx).2.2.1 t, echo_st h hx t]
    simp only [echo, Prod.mk.injEq, true_and, and_true]
    funext u
    by_cases e : u = t
    · simp [e]
    · have : (u < t + 1) = (u < t) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp [e, this]

theorem echo_msg (h : tr.Follows (echo N f) C (echoStart N r₀) 4) {k : Fin N} (hk : ¬ C (some k)) (t j) :
    tr.msg t (some k) j = if t = 1 then (tr.msg 0 none (some k)).map fun a => (false, a.2)
      else if t = 2 then (gate (N - f) fun y => tr.msg 1 y (some k)).map fun r => (false, r)
      else if t = 3 then (gate (f + 1) fun y => tr.msg 2 y (some k)).map fun r => (true, r) else none := by
  rw [(h _ hk).2.1 t j, echo_st h hk t]
  simp only [echo, reduceCtorEq, if_false]
  split_ifs with h1 h2 h3 <;> simp_all

theorem echo_out (h : tr.Follows (echo N f) C (echoStart N r₀) 4) {k : Fin N} (hk : ¬ C (some k)) (d) :
    tr.out (some k) d ↔ d ≠ none ∧ ∃ r, (gate (N - f) fun y => tr.msg 1 y (some k)) = some r ∧
      tr.msg 3 d (some k) ≠ some (true, r) := by
  rw [(h _ hk).2.2.2, echo_st h hk 4]; simp [echo]

theorem echo_uniq (hN : 3 * f + 1 ≤ N) (hC : Threshold N f C) (h : tr.Follows (echo N f) C (echoStart N r₀) 4)
    (k k' : Fin N) (r : Bool) (h1 : N - f ≤ cnt (fun y => tr.msg 1 y (some k)) r) :
    ¬ N - f ≤ cnt (fun y => tr.msg 1 y (some k')) (!r) := by
  intro h2
  unfold cnt at h1 h2
  beta_reduce at h1 h2
  unfold Threshold at hC
  have hu := card_union_add_card_inter (univ.filter fun a : Fin N => tr.msg 1 (some a) (some k) = some (false, r))
    (univ.filter fun a : Fin N => tr.msg 1 (some a) (some k') = some (false, !r))
  have h3 := card_le_univ ((univ.filter fun a : Fin N => tr.msg 1 (some a) (some k) = some (false, r)) ∪
    (univ.filter fun a : Fin N => tr.msg 1 (some a) (some k') = some (false, !r)))
  rw [Fintype.card_fin] at h3
  have h4 : ((univ.filter fun a : Fin N => tr.msg 1 (some a) (some k) = some (false, r)) ∩
      (univ.filter fun a : Fin N => tr.msg 1 (some a) (some k') = some (false, !r))) ⊆
      univ.filter fun a : Fin N => C (some a) := by
    intro a ha
    simp only [mem_inter, mem_filter, mem_univ, true_and] at ha ⊢
    by_contra hca
    have e : tr.msg 1 (some a) (some k) = tr.msg 1 (some a) (some k') := by rw [echo_msg h hca, echo_msg h hca]
    rw [ha.1, ha.2] at e
    cases r <;> simp at e
  have := card_le_card h4
  omega

end

theorem echo_names (N f : ℕ) (hN : 3 * f + 1 ≤ N) :
    NamesRefusal (echo N f) (echoStart N) 4 (reported N (2 * f)) (Threshold N f) none fun r _ a => a = (true, r) := by
  refine ⟨fun x hx => by simp [echoStart, hx], ?_, ?_, ?_⟩
  · intro r₀ C tr hC h i hi
    have hcount := reported_spec hi
    by_contra hd
    have hC' := hC
    unfold Threshold at hC'
    have hH : f + 1 ≤ (univ.filter fun k : Fin N => tr.out (some k) i ∧ ¬ C (some k)).card := by
      have : (univ.filter fun k : Fin N => tr.out (some k) i) ⊆
          (univ.filter fun k : Fin N => tr.out (some k) i ∧ ¬ C (some k)) ∪ univ.filter fun k : Fin N => C (some k) := by
        intro k hk
        simp only [mem_union, mem_filter, mem_univ, true_and] at hk ⊢
        tauto
      have := (card_le_card this).trans (card_union_le _ _)
      omega
    obtain ⟨k₀, hk₀⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos f) hH)
    simp only [mem_filter, mem_univ, true_and] at hk₀
    obtain ⟨hi0, r, hr, hno⟩ := (echo_out h hk₀.2 i).1 hk₀.1
    obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 hi0
    have hnot : ∀ k : Fin N, (gate (N - f) fun y => tr.msg 1 y (some k)) ≠ some (!r) := fun k e =>
      echo_uniq hN hC h k₀ k r (gate_le hr) (gate_le e)
    have hg : (gate (f + 1) fun y => tr.msg 2 y (some d)) = some r := by
      refine gate_eq (hH.trans (card_le_card fun k hk => ?_)) fun hle => ?_
      · simp only [mem_filter, mem_univ, true_and] at hk ⊢
        obtain ⟨-, r', hr', -⟩ := (echo_out h hk.2 _).1 hk.1
        have : r' = r := by
          by_contra e
          exact hnot k (by rw [hr']; cases r <;> cases r' <;> simp_all)
        rw [echo_msg h hk.2]; simp [hr', this]
      · have : (univ.filter fun k : Fin N => tr.msg 2 (some k) (some d) = some (false, !r)) ⊆
            univ.filter fun k : Fin N => C (some k) := by
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          by_contra hck
          rw [echo_msg h hck] at hk
          exact hnot k (by simpa using hk)
        have := card_le_card this
        unfold cnt at hle
        beta_reduce at hle
        omega
    exact hno (by rw [echo_msg h hd]; simp [hg])
  · intro r C tr d hC hc hd h hs
    refine ⟨_, dif_pos ⟨d, ?_⟩⟩
    have hC' := hC
    unfold Threshold at hC'
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun k : Fin N => C (some k)
    rw [card_univ, Fintype.card_fin] at hsplit
    have h0 : ∀ j, tr.msg 0 none j = some (false, r) := fun j => by
      rw [(h _ hc).2.1 0 j, echo_st h hc 0]; simp [echo]
    have hsub : (univ.filter fun k : Fin N => ¬ C (some k)) ⊆ univ.filter fun k : Fin N => tr.out (some k) d := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      have hle : N - f ≤ cnt (fun y => tr.msg 1 y (some k)) r := by
        have : (univ.filter fun a : Fin N => ¬ C (some a)) ⊆
            univ.filter fun a : Fin N => tr.msg 1 (some a) (some k) = some (false, r) := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          rw [echo_msg h ha]; simp [h0]
        have := card_le_card this
        unfold cnt
        beta_reduce
        omega
      exact (echo_out h hk d).2 ⟨fun e => hc (e ▸ hd), r, gate_eq hle (echo_uniq hN hC h k k r hle), fun e => hs 3 _ _ hk e rfl⟩
    have := card_le_card hsub
    omega
  · rintro r C tr (_ | d) hC hd h ⟨⟨t, j, a, hm, rfl⟩, t', j', a', hm', rfl⟩
    · rw [(h _ hd).2.1 t j] at hm
      simp [echo] at hm
    have key : ∀ t j b, tr.msg t (some d) j = some (true, b) →
        (gate (f + 1) fun y => tr.msg 2 y (some d)) = some b := by
      intro t j b e
      rw [echo_msg h hd] at e
      split_ifs at e <;> simpa using e
    have := (key _ _ _ hm).symm.trans (key _ _ _ hm')
    simp at this

theorem refusalThreshold_holds : RefusalThreshold := fun N f h0 =>
  ⟨fun ⟨_, _, _, P, s₀, n, J, Ans, h⟩ => by_contra fun hN => refusal_below N f h0 (by omega) P s₀ n J Ans h,
    fun hN => ⟨_, _, _, _, _, _, _, _, echo_names N f hN⟩⟩

end LowerBounds.Cheaters
