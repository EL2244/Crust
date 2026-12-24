import SeedEngine.Keyed.Proof.Eager
/-! One solver for each key. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal

theorem samePrf : SamePrf := by
  intro O L K Y RO _ _ _ _ E F D
  unfold prf Common.prf
  congr 4

section
variable {O L N K α : Type} {RO : O → Type} {Y : L → Type}

theorem fetch_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (ν : (l : L) → PMF (Y l)) (l : L) (T : (l : L) → Option (Y l))
    (g : (x : Q) → Prog Q' R' (R x)) : (fetch ν l T).via g = fetch ν l T := by
  unfold fetch
  cases T l <;> simp only [via_pure, via_map, via_sample]

theorem fetch_calls {Q : Type} {R : Q → Type} (ν : (l : L) → PMF (Y l)) (l : L) (T : (l : L) → Option (Y l)) (o : Q → Bool)
    (n : ℕ) : (fetch (R := R) ν l T).Calls o n := by
  unfold fetch
  cases T l
  · exact (Prog.Calls.sample _ _).map
  · trivial

variable [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N)

theorem rank_inj {a b : N} (h : rank a = rank b) : a = b := (Fintype.equivFin N).injective (Fin.ext h)

theorem rank_lt (a : N) : rank a < Fintype.card N := (Fintype.equivFin N a).2

/-- The keys that are random functions before the number j. -/
def upTo (j : ℕ) : Finset N := T ∪ S.filter fun b => rank b < j

theorem mem_upTo {j : ℕ} {b : N} : b ∈ upTo T S j ↔ b ∈ T ∨ (b ∈ S ∧ rank b < j) := by simp [upTo]

variable {T S}

/-- With the challenge answered by the function under a key, the host is the mix before the key. -/
theorem around_real {a : N} (ha : a ∉ T) (k : N → K) (κ : K) (c : O ⊕ L) (t : (l : L) → Option (Y l)) :
    (around (RO := RO) F key T S a k c t).via (answering (F κ)) = mixing F key (upTo T S (rank a)) (update k a κ) c t := by
  rcases c with y | l
  · simp only [around, mixing, via_map, via_call, answering]
  · simp only [around, mixing, mem_upTo]
    by_cases e : key l = a
    · subst e
      simp only [if_pos, ha, lt_irrefl, and_false, or_false, if_false, via_map, via_call, answering, map_pure, update_self]
    · rw [if_neg e, via_ite, fetch_via, via_pure, update_of_ne e]

/-- The two tables as one. -/
def joined (a : N) (u : ((l : L) → Option (Y l)) × ((l : L) → Option (Y l))) : (l : L) → Option (Y l) :=
  fun l => if key l = a then u.2 l else u.1 l

/-- With the challenge answered by a random function, the host is the mix after the key. -/
theorem around_ideal {a : N} (ha : a ∈ S) (k : N → K) (c : O ⊕ L) (u : ((l : L) → Option (Y l)) × ((l : L) → Option (Y l))) :
    (fun r => (r.1, joined key a r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (around (RO := RO) F key T S a k c u.1).serve (keeps fun l => unif (Y l)) u.2) =
      mixing F key (upTo T S (rank a + 1)) k c (joined key a u) := by
  rcases c with y | l
  · simp only [around, mixing, serve_map, serve_call, keeps, Functor.map_map]
  · simp only [around, mixing, mem_upTo]
    by_cases e : key l = a
    · have e' : joined key a u l = u.2 l := if_pos e
      rw [if_pos e, if_pos (.inr ⟨e ▸ ha, e ▸ Nat.lt_succ_self _⟩)]
      simp only [serve_map, serve_call, keeps, fetch, e', Functor.map_map]
      cases u.2 l with
      | some v => simp only [map_pure]
      | none =>
        simp only [Functor.map_map]
        congr 1
        funext v
        congr 1
        funext x
        by_cases hx : x = l
        · subst hx; simp [joined, e]
        · simp [joined, hx]
    · have e' : joined key a u l = u.1 l := if_neg e
      have i : (key l ∈ T ∨ key l ∈ S ∧ rank (key l) < rank a + 1) ↔ (key l ∈ T ∨ key l ∈ S ∧ rank (key l) < rank a) := by
        have : rank (key l) ≠ rank a := fun h => e (rank_inj h)
        rw [show rank (key l) < rank a + 1 ↔ rank (key l) < rank a by omega]
      simp only [if_neg e, i]
      split_ifs
      · simp only [fetch, e']
        cases u.1 l with
        | some v => simp only [serve_pure, map_pure]
        | none =>
          simp only [serve_map, serve_sample, Functor.map_map]
          congr 1
          funext v
          congr 1
          funext x
          by_cases hx : x = l
          · subst hx; simp [joined, e]
          · simp [joined, hx]
      · simp only [serve_pure, map_pure]

variable [Fintype K] [Nonempty K]

theorem toKey_real {a : N} (ha : a ∉ T) (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    (sample (unif K) >>= fun κ => (toKey F key T S a D).via (answering (F κ))).Same (mixed F key (upTo T S (rank a)) D) := by
  intro σ h s
  refine ext_mean fun φ => ?_
  simp only [toKey, mixed, via_bind, via_sample, via_map, via_serve, around_real F key ha, mean_lawWith_sample_seq]
  exact (mean_unif_update (Y := fun _ : N => K) a fun k =>
    mean (lawWith h (Prod.fst <$> D.serve (mixing F key (upTo T S (rank a)) k) fun _ => none) s) φ).symm

theorem toKey_ideal {a : N} (ha : a ∈ S) (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    aside (fun l => unif (Y l)) (toKey F key T S a D) = mixed F key (upTo T S (rank a + 1)) D := by
  simp only [aside, toKey, mixed, serve_seq, serve_sample, bind_map_left, map_bind, serve_map, serve_serve_pair, Functor.map_map]
  congr 1
  funext k
  have e := serve_abs (joined key a) (around_ideal (RO := RO) (T := T) F key ha k) D (fun _ => none, fun _ => none)
  have z : joined (Y := Y) key a (fun _ => none, fun _ => none) = fun _ => none := by funext l; simp [joined]
  rw [z] at e
  rw [← e, Functor.map_map]
end

theorem eachKey : EachKey := by
  intro O L N K RO Y _ _ _ _ _ E F key T S D hT
  set p : ℕ → ℝ := fun j => E.Pr (mixed F key (upTo T S j) D) with hp
  have first : upTo T S 0 = T := by ext b; simp [mem_upTo]
  have last : upTo T S (Fintype.card N) = S := by
    ext b
    simp only [mem_upTo, rank_lt, and_true]
    exact ⟨fun h => h.elim (hT ·) id, .inr⟩
  have step (a : N) (ha : a ∈ S \ T) : prf E F (toKey F key T S a D) = p (rank a) - p (rank a + 1) := by
    rw [mem_sdiff] at ha
    rw [prf, (toKey_real F key ha.2 D).pr, toKey_ideal F key ha.1]
  have still (a : N) (ha : a ∉ S \ T) : p (rank a) - p (rank a + 1) = 0 := by
    have : upTo T S (rank a) = upTo T S (rank a + 1) := by
      ext b
      simp only [mem_upTo]
      by_cases e : b = a
      · subst e
        rw [mem_sdiff, not_and, not_not] at ha
        exact ⟨fun h => h.imp_right fun h => ⟨h.1, by omega⟩, fun h => .inl (h.elim id fun h => ha h.1)⟩
      · have : rank b ≠ rank a := fun h => e (rank_inj h)
        rw [show rank b < rank a + 1 ↔ rank b < rank a by omega]
    simp only [hp, this, sub_self]
  rw [sum_congr rfl step, sum_subset (subset_univ _) fun a _ ha => still a ha]
  have : ∑ a : N, (p (rank a) - p (rank a + 1)) = ∑ j ∈ range (Fintype.card N), (p j - p (j + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range fun j => p j - p (j + 1)]
    exact Fintype.sum_equiv (Fintype.equivFin N) _ _ fun _ => rfl
  rw [this, sum_range_sub', hp]
  simp only [first, last]

theorem keyCalls : KeyCalls := by
  intro O L N K RO Y _ _ _ _ _ F key T S a D n
  have host (o o' : O ⊕ L → Bool) (h₁ : ∀ y, o' (.inl y) → o (.inl y)) (h₂ : ∀ l, key l = a → o' (.inr l) → o (.inr l))
      {m : ℕ} (hD : D.Calls o m) : (toKey F key T S a D).Calls o' m := by
    refine Prog.Calls.sample_bind fun k => Prog.Calls.map ?_
    rw [← one_mul m]
    refine Prog.Calls.serve (fun c t => ?_) hD _
    have le {b b' : Bool} (h : b' → b) : b'.toNat ≤ 1 * b.toNat := by cases b <;> cases b' <;> simp_all
    rcases c with y | l
    · exact ((Prog.Calls.call _).mono (le (h₁ y))).map
    · simp only [around]
      split_ifs with e
      · exact ((Prog.Calls.call _).mono (le (h₂ l e))).map
      · exact fetch_calls _ _ _ _ _
      · trivial
  exact ⟨host (fun _ => false) _ (by simp) (by simp +contextual) (Prog.Calls.none D 0),
    host _ _ (by simp) (by simp +contextual), host _ _ (by simp) (by simp)⟩

/-- The solver for a key asks for no more distinct long labels than the program asks under this key. -/
theorem distinct_toKey {O L N K : Type} {RO : O → Type} {Y : L → Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)]
    [∀ l, Nonempty (Y l)] [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N) (a : N) (long : L → Prop)
    {D : Prog (O ⊕ L) (Two RO Y) Prop} {n : ℕ} (h : Distinct (fun l => long l ∧ key l = a) n D ∅) :
    Distinct long n (toKey F key T S a D) ∅ := by
  intro k
  show Distinct long n (Prod.fst <$> D.serve (around F key T S a k) fun _ => none) ∅
  generalize (fun _ => none : (l : L) → Option (Y l)) = t
  generalize (∅ : Finset L) = s at h ⊢
  induction D generalizing t s with
  | ret x => trivial
  | draw p f ih => exact fun b => ih b t s (h b)
  | ask c f ih =>
    rcases c with y | l
    · exact fun r => ih r t s (h r)
    · rw [Prog.ask_eq, serve_seq, serve_call, map_bind]
      simp only [around]
      by_cases e : key l = a
      · rw [if_pos e]
        simp only [Distinct, e, and_true] at h
        exact ⟨h.1, fun r => ih r t _ (h.2 r)⟩
      · simp only [Distinct, e, and_false, if_false] at h
        rw [if_neg e]
        split_ifs
        · unfold fetch
          cases t l with
          | some v => exact ih v t s (h.2 v)
          | none => exact fun v => ih v _ s (h.2 v)
        · exact ih _ t s (h.2 _)

end SeedEngine.Keyed.Proof
