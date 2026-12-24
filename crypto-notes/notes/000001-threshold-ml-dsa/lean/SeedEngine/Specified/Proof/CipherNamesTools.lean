import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Specified.Proof.JoinUse
/-! The set of long labels at the end of each path, and the table of answers. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Names
open Finset Function Classical Common
open SeedEngine.Setting (Few)
open Keyed (Parts every toKey around fetch)
open Keyed.Proof (Ends.bind Ends.map Ends.mono)

variable {O L α β : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop} {ok ok' : Finset L → Prop}

/-- At the end of each path, the long labels in s and those that the program has asked meet ok. -/
def Lands (long : L → Prop) (ok : Finset L → Prop) : Prog (O ⊕ L) (Two RO Y) α → Finset L → Prop
  | .ret _, s => ok s
  | .draw _ k, s => ∀ b, Lands long ok (k b) s
  | .ask (.inl _) k, s => ∀ r, Lands long ok (k r) s
  | .ask (.inr l) k, s => ∀ r, Lands long ok (k r) (if long l then insert l s else s)

theorem asked_eq (s : Finset L) (l : L) (r : Y l) :
    s ∪ (longAsked (RO := RO) long (.inr l) r).toFinset = if long l then insert l s else s := by
  unfold longAsked
  by_cases h : long l <;> ext <;> simp [h, or_comm, eq_comm]

theorem Lands.few {D : Prog (O ⊕ L) (Two RO Y) α} {s} (h : Lands long ok D s) {m : ℕ} (e : ∀ s, ok s → #s ≤ m) :
    Few (longAsked long) m D s := by
  induction D generalizing s with
  | ret a => exact e s h
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with y | l
    · intro r; simpa [longAsked] using ih r (h r)
    · intro r; rw [asked_eq]; exact ih r (h r)

theorem Lands.sums {D : Prog (O ⊕ L) (Two RO Y) α} {s} (h : Lands long ok D s) {w : L → ℝ} {W : ℝ} (e : ∀ s, ok s → ∑ b ∈ s, w b ≤ W) :
    Sums (longAsked long) w W D s := by
  induction D generalizing s with
  | ret a => exact e s h
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with y | l
    · intro r; simpa [longAsked] using ih r (h r)
    · intro r; rw [asked_eq]; exact ih r (h r)

theorem Lands.map {D : Prog (O ⊕ L) (Two RO Y) α} {s} (h : Lands long ok D s) (f : α → β) : Lands long ok (f <$> D) s := by
  induction D generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih => rcases c with y | l <;> exact fun r => ih r (h r)

/-- A first part that asks for long labels in B only. -/
theorem lands_bind {p : Prog (O ⊕ L) (Two RO Y) α} {f : α → Prog (O ⊕ L) (Two RO Y) β} {B : Finset L} {Z : α → Prop}
    (hp : p.Calls (Sum.elim (fun _ => false) fun l => long l ∧ l ∉ B) 0) (hZ : Common.Leaves Z p)
    (hf : ∀ a, Z a → ∀ t ⊆ B, Lands long ok (f a) t) {t : Finset L} (ht : t ⊆ B) : Lands long ok (p >>= f) t := by
  induction p generalizing t with
  | ret a => exact hf a hZ t ht
  | draw l k ih => exact fun b => ih b (hp b) (hZ b) ht
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r (hp.2 r) (hZ r) ht
    · have z := hp.1
      have sub : (if long l then insert l t else t) ⊆ B := by
        split_ifs with e
        · refine insert_subset ?_ ht
          by_contra k
          simp [e, k] at z
        · exact ht
      exact fun r => ih r (by simpa using hp.2 r) (hZ r) sub

/-- A program that asks for no long label. -/
theorem lands_none {p : Prog (O ⊕ L) (Two RO Y) α} (hp : p.Calls (Sum.elim (fun _ => false) fun l => long l) 0) :
    Lands long (· = ∅) p ∅ := by
  have := lands_bind (long := long) (ok := (· = ∅)) (f := pure) (B := ∅) (Z := fun _ => True) (p := p)
    (hp.of_le fun x => by cases x <;> simp) (by simpa using Ends.map (f := id) p fun _ => trivial)
    (fun _ _ _ h => subset_empty.1 h) Subset.rfl
  rwa [bind_pure] at this

theorem lands_toKey {N K : Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype N]
    (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N) (a : N) {D : Prog (O ⊕ L) (Two RO Y) Prop}
    (h : Lands (fun l => long l ∧ key l = a) ok D ∅) : Lands long ok (toKey F key T S a D) ∅ := by
  intro k
  show Lands long ok (Prod.fst <$> D.serve (around F key T S a k) fun _ => none) ∅
  generalize (fun _ => none : (l : L) → Option (Y l)) = t
  generalize (∅ : Finset L) = s at h ⊢
  induction D generalizing t s with
  | ret x => exact h
  | draw p f ih => exact fun b => ih b t s (h b)
  | ask c f ih =>
    rcases c with y | l
    · exact fun r => ih r t s (h r)
    · rw [Prog.ask_eq, serve_seq, serve_call, _root_.map_bind]
      simp only [around]
      by_cases e : key l = a
      · rw [if_pos e]
        simp only [Lands, e, and_true] at h
        exact fun r => ih r t _ (h r)
      · simp only [Lands, e, and_false, if_false] at h
        rw [if_neg e]
        split_ifs
        · unfold fetch
          cases t l with
          | some v => exact ih v t s (h v)
          | none => exact fun v => ih v _ s (h v)
        · exact ih _ t s (h _)

/-! ## Parts -/
section Parts
variable (π : Parts L Y)

/-- The parts of the labels in s. -/
def partsOf (s : Finset L) : Finset π.B := s.biUnion fun l => univ.image (π.part l)

theorem lands_every {B : Type} {Z : B → Type} {long : B → Prop} {ok : Finset B → Prop} {t : Finset B} (n : ℕ) (b : Fin n → B)
    (hb : ∀ i, long (b i) → b i ∈ t) {k : ((i : Fin n) → Z (b i)) → Prog (O ⊕ B) (Two RO Z) α}
    (hk : ∀ v, ∀ s ⊆ t, Lands long ok (k v) s) {s} (hs : s ⊆ t) :
    Lands long ok ((every n fun i => call (R := Two RO Z) (.inr (b i))) >>= k) s := by
  induction n generalizing s with
  | zero => exact hk _ s hs
  | succ n ih =>
    simp only [every, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine fun r => ih (k := fun v => k (Fin.cons r v)) (fun i => b i.succ) (fun i => hb i.succ) (fun v => hk _) ?_
    split_ifs with h
    exacts [insert_subset (hb 0 h) hs, hs]

theorem lands_asking {long' : π.B → Prop} (h₁ : ∀ l i, long' (π.part l i) → long l) {D : Prog (O ⊕ L) (Two RO Y) α} {s : Finset L}
    (h : Lands long ok D s) {t} (ht : t ⊆ partsOf π s) : Lands long' (fun t => ∃ s, ok s ∧ t ⊆ partsOf π s) (D.via π.asking) t := by
  induction D generalizing s t with
  | ret a => exact ⟨s, h, ht⟩
  | draw l k ih => exact fun b => ih b (h b) ht
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r (h r) ht
    · have sub : s ⊆ if long l then insert l s else s := by split_ifs; exacts [subset_insert _ _, Subset.rfl]
      show Lands long' _ ((π.join l <$> every _ _) >>= fun r => (k r).via π.asking) _
      rw [bind_map_left]
      refine lands_every _ _ (fun i hi => ?_) (fun v s' hs' => ih _ (h _) hs') (ht.trans (biUnion_subset_biUnion_of_subset_left _ sub))
      rw [if_pos (h₁ l i hi)]
      exact mem_biUnion.2 ⟨l, mem_insert_self _ _, mem_image_of_mem _ (mem_univ i)⟩

theorem card_partsOf {c : ℕ} (h : ∀ l, π.count l ≤ c) (s : Finset L) : #(partsOf π s) ≤ c * #s :=
  (card_biUnion_le_card_mul _ _ c fun l _ => card_image_le.trans (by simpa using h l)).trans_eq (mul_comm ..)

theorem sum_partsOf (w : π.B → ℝ) (s : Finset L) : ∑ b ∈ partsOf π s, w b = ∑ l ∈ s, ∑ i, w (π.part l i) := by
  have e : partsOf π s = (s.sigma fun l => (univ : Finset (Fin (π.count l)))).image fun x => π.part x.1 x.2 := by
    ext b; simp [partsOf]
  rw [e, sum_image fun x _ y _ h => π.apart h, sum_sigma]
end Parts

/-! ## The table -/

/-- The second table holds all entries of the first. -/
def Grows (T T' : (y : O) → Option (RO y)) : Prop := ∀ y v, T y = some v → T' y = some v

theorem noting_grows (c : O ⊕ L) (T : (y : O) → Option (RO y)) : Common.Leaves (fun r => Grows T r.2) (noting (Y := Y) c T) := by
  rcases c with y | l
  · simp only [noting]
    rcases e : T y with _ | v
    · refine fun r z v h => ?_
      have : z ≠ y := by rintro rfl; cases e.symm.trans h
      exact (update_of_ne this ..).trans h
    · exact fun _ _ => id
  · exact fun _ _ _ => id

theorem served_grows (p : Prog (O ⊕ L) (Two RO Y) α) (T : (y : O) → Option (RO y)) :
    Common.Leaves (fun r => Grows T r.2) (p.serve noting T) :=
  Setup.Proof.Sets.leaves_state (I := Grows T) (fun c s hs => Ends.mono (noting_grows c s) fun _ h _ _ e => h _ _ (hs _ _ e)) p fun _ _ => id

/-- After a first call the table holds its answer. -/
theorem served_first {y : O} {k : RO y → Prog (O ⊕ L) (Two RO Y) α} {Z : RO y → α → Prop} (h : ∀ r, Common.Leaves (Z r) (k r))
    (T : (y : O) → Option (RO y)) :
    Common.Leaves (fun o => ∃ r, Z r o.1 ∧ o.2 y = some r) ((Prog.ask (.inl y) k).serve noting T) := by
  have one : Common.Leaves (fun r => r.2 y = some r.1) (noting (Y := Y) (.inl y) T) := by
    simp only [noting]
    rcases e : T y with _ | v
    · exact Ends.map _ fun r => by simp
    · exact e
  exact Ends.bind one fun r e => Ends.mono (Keyed.Proof.Ends.and (Setup.Proof.Sets.leaves_result (h r.1) r.2) (served_grows (k r.1) r.2))
    fun o ho => ⟨r.1, ho.1, ho.2 _ _ e⟩

theorem served_none {p : Prog (O ⊕ L) (Two RO Y) α} {o : L → Bool} (h : p.Calls (Sum.elim (fun _ => false) o) 0)
    (T : (y : O) → Option (RO y)) : (p.serve noting T).Calls (Sum.elim (fun _ => false) o) 0 := by
  refine Setup.Proof.Sets.serve_none (fun x w e => ?_) h T
  rcases x with y | l
  · simp only [noting]
    split
    · trivial
    · exact (Prog.Calls.call_zero rfl 0).map
  · exact (Prog.Calls.call_zero e 0).map

end SeedEngine.Specified.Proof.Names
