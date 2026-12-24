import SeedEngine.Specified.Proof.CipherOwned
/-! The labels that a program asks for, each with the table of answers at the time of its call. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Names
open Finset Function Classical Common
open Keyed (every around fetch)

variable {O L H α β : Type} {RO : O → Type} {Y : L → Type}

/-- On each path whose answers agree with the table, the labels under key, each with the table at its call, meet ok at the end. -/
def Walks (key : L → Prop) (ok : Set (L × ((y : O) → Option (RO y))) → Prop) :
    Prog (O ⊕ L) (Two RO Y) α → ((y : O) → Option (RO y)) → Set (L × ((y : O) → Option (RO y))) → Prop
  | .ret _, _, s => ok s
  | .draw _ k, u, s => ∀ b, Walks key ok (k b) u s
  | .ask (.inl y) k, u, s => ∀ r, (∀ v, u y = some v → v = r) → Walks key ok (k r) (update u y (some r)) s
  | .ask (.inr l) k, u, s => ∀ r, Walks key ok (k r) u (if key l then insert (l, u) s else s)

variable {key : L → Prop} {ok : Set (L × ((y : O) → Option (RO y))) → Prop}

theorem Walks.map {D : Prog (O ⊕ L) (Two RO Y) α} {u s} (h : Walks key ok D u s) (f : α → β) : Walks key ok (f <$> D) u s := by
  induction D generalizing u s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with y | l
    exacts [fun r e => ih r (h r e), fun r => ih r (h r)]

theorem noting_step {y : O} {k : RO y → Prog (O ⊕ L) (Two RO Y) α} {u : (y : O) → Option (RO y)} {r : RO y} (e : ∀ v, u y = some v → v = r)
    {M : Prog (O ⊕ L) (Two RO Y) (α × ((y : O) → Option (RO y))) → Prop} (h : M ((Prog.ask (.inl y) k).serve noting u))
    (ask : ∀ q, M (.ask (.inl y) q) → M (q r)) : M ((k r).serve noting (update u y (some r))) ∧ Grows u (update u y (some r)) := by
  refine ⟨?_, fun z v hz => ?_⟩
  · rcases c : u y with _ | v
    · simp only [Prog.serve, noting, c] at h
      exact ask _ h
    · obtain rfl := e v c
      simp only [Prog.serve, noting, c] at h
      rw [← c, update_eq_self]
      exact h
  · by_cases a : z = y
    · subst a; rw [update_self, e v hz]
    · rwa [update_of_ne a]

theorem walks_bind {p : Prog (O ⊕ L) (Two RO Y) α} {f : α → Prog (O ⊕ L) (Two RO Y) β} {B : Finset L} {J : Set (L × ((y : O) → Option (RO y)))}
    {Z : α × ((y : O) → Option (RO y)) → Prop} {u₀ u} (g : Grows u₀ u) (hJ : ∀ l ∈ B, ∀ u', Grows u₀ u' → (l, u') ∈ J)
    (hp : (p.serve noting u).Calls (Sum.elim (fun _ => false) fun l => key l ∧ l ∉ B) 0) (hZ : Common.Leaves Z (p.serve noting u))
    (hf : ∀ r, Z r → ∀ t ⊆ J, Walks key ok (f r.1) r.2 t) {s} (hs : s ⊆ J) : Walks key ok (p >>= f) u s := by
  induction p generalizing u s with
  | ret a => exact hf (a, u) hZ s hs
  | draw l k ih => exact fun b => ih b g (hp b) (hZ b) hs
  | ask x k ih =>
    rcases x with y | l
    · intro r e
      have a := noting_step e (M := fun q => q.Calls (Sum.elim (fun _ => false) fun l => key l ∧ l ∉ B) 0) hp fun q h => h.2 r
      have b := noting_step e (M := Common.Leaves Z) hZ fun q h => h r
      exact ih r (fun z v hz => a.2 _ _ (g z v hz)) a.1 b.1 hs
    · have z := hp.1
      refine fun r => ih r g ((hp.2 r).mono (Nat.sub_le _ _)) (hZ r) ?_
      split_ifs with e
      · refine Set.insert_subset (hJ l ?_ u g) hs
        by_contra k
        simp [e, k] at z
      · exact hs

theorem walks_around {N K : Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N)
    (a : N) (k : N → K) {D : Prog (O ⊕ L) (Two RO Y) α} {u s} (h : Walks (key · = a) ok D u s) (t) :
    Walks (fun _ => True) ok (D.serve (around F key T S a k) t) u s := by
  induction D generalizing t u s with
  | ret x => exact h
  | draw p f ih => exact fun b => ih b (h b) t
  | ask c f ih =>
    rcases c with y | l
    · exact fun r e => ih r (h r e) t
    · rw [Prog.ask_eq, serve_seq, serve_call]
      simp only [around]
      by_cases e : key l = a
      · rw [if_pos e]
        simp only [Walks, e, if_true] at h
        intro r
        rw [if_pos trivial]
        exact ih r (h r) t
      · simp only [Walks, e, if_false] at h
        rw [if_neg e]
        split_ifs
        · unfold fetch
          cases t l with
          | some v => exact ih v (h v) t
          | none => exact fun v => ih v (h v) _
        · exact ih _ (h _) t

/-! ## From all labels to long labels and marks -/
section Ends
variable {ok : Finset L → Prop}

theorem Lands.weaken {long : L → Prop} {D : Prog (O ⊕ L) (Two RO Y) α} {s t} (h : Lands (fun _ => True) ok D s) (e : t ⊆ s) :
    Lands long (fun t => ∃ s, ok s ∧ t ⊆ s) D t := by
  induction D generalizing s t with
  | ret a => exact ⟨s, h, e⟩
  | draw p k ih => exact fun b => ih b (h b) e
  | ask c k ih =>
    rcases c with y | l
    · exact fun r => ih r (h r) e
    · refine fun r => ih r (h r) ?_
      rw [if_pos trivial]
      split_ifs
      exacts [insert_subset_insert _ e, e.trans (subset_insert _ _)]

theorem Lands.reach [∀ y, Nonempty (RO y)] [∀ l, Nonempty (Y l)] {D : Prog (O ⊕ L) (Two RO Y) α} {s} (h : Lands (fun _ => True) ok D s) :
    ∃ t, s ⊆ t ∧ ok t := by
  induction D generalizing s with
  | ret a => exact ⟨s, Subset.rfl, h⟩
  | draw p k ih => obtain ⟨b, -⟩ := p.support_nonempty; exact ih b (h b)
  | ask c k ih =>
    rcases c with y | l
    · exact ih (Classical.arbitrary (RO y)) (h _)
    · obtain ⟨t, a, b⟩ := ih (Classical.arbitrary (Y l)) (h _)
      exact ⟨t, (subset_insert l s).trans (by simpa using a), b⟩

theorem lands_all {J : Set L} (n : ℕ) (b : Fin n → L) (hb : ∀ i, b i ∈ J) {k : ((i : Fin n) → Y (b i)) → Prog (O ⊕ L) (Two RO Y) α}
    (hk : ∀ v, ∀ s : Finset L, ↑s ⊆ J → Lands (fun _ => True) ok (k v) s) {s : Finset L} (hs : ↑s ⊆ J) :
    Lands (fun _ => True) ok ((every n fun i => call (R := Two RO Y) (.inr (b i))) >>= k) s := by
  induction n generalizing s with
  | zero => exact hk _ s hs
  | succ n ih =>
    simp only [every, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine fun r => ih (k := fun v => k (Fin.cons r v)) (fun i => b i.succ) (fun i => hb i.succ) (fun v => hk _) ?_
    rw [if_pos trivial, coe_insert]
    exact Set.insert_subset (hb 0) hs
end Ends

theorem ins_self {ι : Type} (a : ι) (s : Finset ι) : a ∈ insert a s := mem_insert_self _ _
theorem ins_of {ι : Type} {a b : ι} {s : Finset ι} (h : a ∈ s) : a ∈ insert b s := mem_insert_of_mem h

theorem Lands.stable [∀ y, Nonempty (RO y)] [∀ l, Nonempty (Y l)] {ok : Finset (L × H) → Prop}
    {D : Prog (O ⊕ L × H) (Two RO fun l => Y l.1) α} {s} (h : Lands (fun _ => True) ok D s)
    (one : ∀ s, ok s → ∀ l a b, (l, a) ∈ s → (l, b) ∈ s → a = b) {f : L → Option H} (hf : ∀ l a, f l = some a → (l, a) ∈ s) :
    Stable D f := by
  induction D generalizing s f with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) hf
  | ask c k ih =>
    rcases c with y | ⟨l, a⟩
    · exact fun r => ih r (h r) hf
    · simp only [Lands, if_true] at h
      refine ⟨fun b e => ?_, fun r => ih r (h r) fun l' b e => ?_⟩
      · obtain ⟨t, x, y⟩ := (h (Classical.arbitrary (Y l))).reach
        exact one t y l _ _ (x (ins_of (hf l b e))) (x (ins_self _ _))
      · by_cases n : l' = l
        · subst n
          obtain rfl : a = b := by simpa using e
          exact ins_self _ _
        · exact ins_of (hf l' b (by rwa [update_of_ne n] at e))

end SeedEngine.Specified.Proof.Names
