import Model.AM.UProj
namespace E2E.AD.UB
open MM Fields Classical Skel Skel.Dist
attribute [local irreducible] Par.step unifT

noncomputable def nxt (s : ES) (x : RunIn) : ES := (s.1, s.2.1, (s.1.step s.2.1 s.2.2 x).2)
noncomputable def hit (Bd : ES → RunIn → Prop) {α : Type} : Prog EQ EA α → ES → Rat
  | .ret _, _ => 0
  | .coin d k, s => d.E fun b => hit Bd (k b) s
  | .ask (.run (.init _)) _, _ => 0
  | .ask (.run (.act x)) k, s => if Bd s x then 1 else hit Bd (k (.out (s.1.step s.2.1 s.2.2 x).1)) (nxt s x)
  | .ask (.expose i) k, s => hit Bd (k (.opened (slice s.1.C i s.2.1))) (expo s i)
variable {Bd : ES → RunIn → Prop} {α : Type}
theorem hit_test (T : Prog EQ EA α) (s : ES) : 0 ≤ hit Bd T s ∧ hit Bd T s ≤ 1 := by
  induction T generalizing s with
  | ret x => exact ⟨Rat.le_refl, zero_le_one'⟩
  | coin d k ih => exact ⟨E_test_nonneg d fun b => ih b s, E_test_le_one d fun b => ih b s⟩
  | ask q k ih =>
    match q with
    | .run (.init _) => exact ⟨Rat.le_refl, zero_le_one'⟩
    | .run (.act x) => simp only [hit]; split; exact ⟨zero_le_one', Rat.le_refl⟩; exact ih _ _
    | .expose i => exact ih _ _
structure Keeps (I : ES → Prop) : Prop where
  act : ∀ s x, I s → I (nxt s x)
  exp : ∀ s i, I s → I (expo s i)
theorem hit_union {ι : Type} (L : List ι) (Bs : ι → ES → RunIn → Prop) {I : ES → Prop} (K : Keeps I)
    (h : ∀ s x, I s → Bd s x → ∃ D ∈ L, Bs D s x) (T : Prog EQ EA α) (s : ES) (hs : I s) :
    hit Bd T s ≤ Skel.lsum L fun D => hit (Bs D) T s := by
  induction T generalizing s with
  | ret x => exact lsum_nonneg fun D _ => (hit_test _ _).1
  | coin d k ih => simp only [hit]; rw [← E_lsum]; exact E_mono _ fun b => ih b s hs
  | ask q k ih =>
    match q with
    | .run (.init _) => exact lsum_nonneg fun D _ => (hit_test _ _).1
    | .run (.act x) =>
      by_cases b : Bd s x
      · obtain ⟨D, hD, e⟩ := h s x hs b
        refine Rat.le_trans ?_ (le_lsum_of_mem (fun D _ => (hit_test _ _).1) hD)
        simp only [hit, if_pos b, if_pos e]; exact Rat.le_refl
      · simp only [hit, if_neg b]
        refine Rat.le_trans (ih _ _ (K.act s x hs)) (lsum_le fun D _ => ?_)
        split
        · exact (hit_test _ _).2
        · exact Rat.le_refl
    | .expose i => exact ih _ _ (K.exp s i hs)
theorem hit_never {I : ES → Prop} (K : Keeps I) (h : ∀ s x, I s → ¬ Bd s x) (T : Prog EQ EA α) (s : ES) (hs : I s) :
    hit Bd T s ≤ 0 :=
  hit_union ([] : List Unit) (fun _ => Bd) K (fun s x a b => absurd b (h s x a)) T s hs

variable {C D : Id → Bool} {R : Par} {ω ω' : Om} {t : RunSt} {i : Id}
theorem sub_upd : Sub C (upd C i true) := fun j h => by by_cases e : j = i <;> simp [upd, e, h]
theorem upd_sub (h : Sub C D) (hi : D i = true) : Sub (upd C i true) D := fun j x => by
  by_cases e : j = i
  · rw [e]; exact hi
  · exact h j (by simpa [upd, e] using x)
theorem wipe_wipe (h : Sub C D) : wipe D (wipe C ω) = wipe D ω := by
  have a : ∀ x : Ix, ¬ (D x.2.2.1 || D x.2.2.2.1) = true → ¬ (C x.2.2.1 || C x.2.2.2.1) = true := fun x n z => by
    rw [Bool.or_eq_true] at n z; exact n (z.imp (h _) (h _))
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun b => ?_)) <;> simp only [wipe] <;> split
  · rfl
  · exact if_neg (a x ‹_›)
  · rfl
  · exact if_neg (a x ‹_›)
  · rfl
  · rename_i n; exact if_neg fun z => n (h _ z)
theorem slice_congr (h1 : ∀ x : Ix, touches C i x = true → ω.1 x = ω'.1 x ∧ ω.2.1 x = ω'.2.1 x)
    (h2 : ∀ b : Bx, b.1 = i → ω.2.2 b = ω'.2.2 b) : slice C i ω = slice C i ω' := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun b => ?_)) <;> simp only [slice] <;> split
  · exact (h1 x ‹_›).1
  · rfl
  · exact (h1 x ‹_›).2
  · rfl
  · exact h2 b ‹_›
  · rfl
theorem slice_wipe (hi : C i = false) : slice C i (wipe C ω) = slice C i ω :=
  slice_congr (fun x h => by
    have : (C x.2.2.1 || C x.2.2.2.1) = false := by
      simp only [touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, hi, b] <;> rfl
    simp only [wipe, this, Bool.false_eq_true, if_false, and_self]) fun b h => by
      simp only [wipe, h, hi, Bool.false_eq_true, if_false]
theorem slice_agree (h : Agree D ω ω') (hi : D i = true) : slice C i ω = slice C i ω' :=
  slice_congr (fun x z => h.1 x (by
    simp only [touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at z
    rcases z with ⟨a, _⟩ | ⟨a, _⟩ <;> simp [a, hi])) fun b z => h.2 b (z ▸ hi)
theorem release_wipe (H : Hon R t) : release R.C (wipe R.C ω) t i = release R.C ω t i := by
  refine st_ext (funext fun j => ?_) rfl rfl rfl
  simp only [release]; split
  · rfl
  · cases e : t.join j with
    | none => rfl
    | some J => simp only [Option.map_some, freeze, view_wipe (H j J e)]
theorem release_agree (h : Agree D ω ω') (hi : D i = true) : release C ω t i = release C ω' t i := by
  refine st_ext (funext fun j => ?_) rfl rfl rfl
  have o : ∀ {a b : Id}, a = i ∨ b = i → (D a || D b) = true := fun z => by rcases z with rfl | rfl <;> simp [hi]
  have : freeze C ω i j = freeze C ω' i j := funext fun J => by
    unfold freeze
    congr 2 <;> funext l a b n <;> split
    · exact mix_agree (fun x hx => (h.1 x hx).1) (o ‹_›)
    · rfl
    · exact mix_agree (fun x hx => (h.1 x hx).2) (o ‹_›)
    · rfl
  simp only [release, this]
theorem hon_release (H : Hon R t) : Hon (R.addC i) (release R.C ω t i) := fun j J e => by
  simp only [release] at e
  split at e
  · cases e
  · rename_i n
    obtain ⟨J', a, _⟩ := Option.map_eq_some_iff.1 e
    simp only [Par.addC, upd, if_neg n]; exact H j J' a
theorem view_freeze {k : Id} (hk : C k = false) (ne : k ≠ i) (J : Join) :
    view (upd C i true) (wipe (upd C i true) ω) k (freeze C ω i k J) = view C ω k J := by
  have o : ∀ {a b : Id}, ¬ (a = i ∨ b = i) → upd C i true (if a = k then b else a) = true → C (if a = k then b else a) = true :=
    fun {a b} n z => by
      have : (if a = k then b else a) ≠ i := fun e => n (by split at e; exact .inr e; exact .inl e)
      simpa [upd, this] using z
  refine view_over sub_upd (by simp [upd, ne, hk]) ω J _ (fun u hu => funext fun _ => by
    have : ¬ (k = i ∨ u = i) := fun z => z.elim ne fun e => by simp [e, upd] at hu
    simp only [altOf, this, if_false]) (fun l a b n x d => ?_) fun l a b n x d => ?_ <;> dsimp only <;> split
  · rfl
  · exact (mix_known x (o ‹_› d)).symm
  · rfl
  · exact (mix_known x (o ‹_› d)).symm
theorem pT_expo (hs : Sub R.C D) (hi : D i = true) :
    pT D (R.addC i) (wipe (R.addC i).C ω) (release R.C ω t i) = pT D R ω t := by
  have ne : ∀ {k}, ¬ D k = true → k ≠ i := fun n e => n (e ▸ hi)
  refine st_ext (funext fun k => ?_) (funext fun k => ?_) (funext fun k => ?_) ?_
  · rw [pT_join, pT_join]; split
    · rfl
    · rename_i n
      simp only [release, if_neg (ne n), Option.map_map]
      congr 1; funext J
      simp only [Function.comp, frz, Par.addC, view_freeze (hs.false (by simpa using n)) (ne n)]
      simp only [freeze]
      congr 2 <;> funext l a b m <;> split <;> first | rfl | skip
      all_goals
        rename_i z
        exact if_neg fun y => z (by rcases y with rfl | rfl <;> simp [hi])
  · rw [pT_tr, pT_tr]; split
    · rfl
    · simp only [release, upd, if_neg (ne ‹_›)]
  · rw [pT_dead, pT_dead]
    by_cases e : k = i <;> simp [release, upd, e, hi]
  · rw [pT_tags, pT_tags]
    simp only [release, List.filter_filter]
    exact List.filter_congr fun g _ => by by_cases e : g.i = i <;> simp [e, hi]

end E2E.AD.UB
