import Rime.Proof.OpenSessions.OnceStep
noncomputable section
namespace Rime.Sess.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n}
abbrev Links (ℓ : Line) (W : World ℓ.n) := Parties ℓ × ℕ × ℕ → Link ℓ W
abbrev Notes (ℓ : Line) (W : World ℓ.n) := List (Parties ℓ × Note (setting ℓ W))
structure Ghost (k : Links ℓ W) (n : ℕ) (L : Log ℓ W) (fs xs : List Seed) (X : Parties ℓ × ℕ × ℕ → Seed) : Prop where
  few : fs.length ≤ n
  few' : xs.length ≤ n
  made : ∀ l o, (k l).offer = some o → X l ∈ xs ∧ Made L l.1 o.u (X l)
  apart : ∀ l l', l ≠ l' → (k l).offer.isSome → (k l').offer.isSome → X l ≠ X l'
def Inv (k : Links ℓ W) (n : ℕ) (K : Kept ℓ W) (T : Tab (VL ℓ W)) : Prop :=
  ∃ fs xs X, Ghost k n K.log fs xs X ∧ Cells fs xs (fun y => ∃ l, (k l).offer.isSome ∧ X l = y) K T
variable {k : Links ℓ W} {n : ℕ} {L : Log ℓ W} {fs xs : List Seed} {X : Parties ℓ × ℕ × ℕ → Seed} {K K' : Kept ℓ W}
  {T T' : Tab (VL ℓ W)} {Live : Seed → Prop} {l : Parties ℓ × ℕ × ℕ} {s' : Link ℓ W}
theorem Inv.grow (h : Inv k n K T) (e : K.log ⊆ K'.log) (s : Same T T') : Inv k n K' T' :=
  let ⟨fs, xs, X, a, b⟩ := h
  ⟨fs, xs, X, ⟨a.few, a.few', fun l o i => ⟨(a.made l o i).1, (a.made l o i).2.mono e⟩, a.apart⟩, b.grow e s⟩
theorem Inv.still (h : Inv k n K T) (e : s'.offer = (k l).offer) : Inv (update k l s') n K T := by
  have z (j) : (update k l s' j).offer = (k j).offer := by
    by_cases c : j = l
    · rw [c, update_self, e]
    · rw [update_of_ne c]
  obtain ⟨fs, xs, X, a, b⟩ := h
  exact ⟨fs, xs, X, ⟨a.few, a.few', fun j o i => a.made j o (z j ▸ i), by simpa only [z] using a.apart⟩, by simpa only [z] using b⟩
theorem inv_gone (a : Ghost k n L fs xs X) (e : L ⊆ K.log) (b : Cells fs xs Live K T)
    (live : ∀ j, j ≠ l → (k j).offer.isSome → Live (X j)) (o : s'.offer = none) : Inv (update k l s') n K T := by
  have z (j) (h : (update k l s' j).offer.isSome) : j ≠ l := by rintro rfl; rw [update_self, o] at h; cases h
  refine ⟨fs, xs, X, ⟨a.few, a.few', fun j o i => ?_, fun j j' d h h' => ?_⟩,
    b.mono (List.Subset.refl _) (fun _ _ => rfl) (List.Subset.refl _) (List.Subset.refl _) ?_⟩
  · rw [update_of_ne (z j (by rw [i]; rfl))] at i; exact ⟨(a.made j o i).1, (a.made j o i).2.mono e⟩
  · exact a.apart j j' d (by rwa [update_of_ne (z j h)] at h) (by rwa [update_of_ne (z j' h')] at h')
  · rintro _ - ⟨j, h, rfl⟩; exact live j (z j h) (by rwa [update_of_ne (z j h)] at h)
theorem inv_new (a : Ghost k n L fs xs X) (e : L ⊆ K.log) {f x o} (b : Cells (f :: fs) xs Live K T) (new : x ∉ xs)
    (m : Made K.log l.1 o.u x) (live : ∀ j, j ≠ l → (k j).offer.isSome → Live (X j)) (ho : s'.offer = some o) :
    Inv (update k l s') (n + 1) K T := by
  have old (j) (h : (k j).offer.isSome) : X j ∈ xs := let ⟨o, i⟩ := Option.isSome_iff_exists.1 h; (a.made j o i).1
  refine ⟨f :: fs, x :: xs, update X l x, ⟨Nat.succ_le_succ a.few, Nat.succ_le_succ a.few', fun j o' i => ?_, fun j j' d h h' => ?_⟩,
    b.mono (List.Subset.refl _) (fun _ _ => rfl) (List.Subset.refl _) (List.subset_cons_self ..) ?_⟩
  · by_cases c : j = l
    · subst c; rw [update_self, ho] at i; cases i; rw [update_self]; exact ⟨List.mem_cons_self, m⟩
    · rw [update_of_ne c] at i ⊢; exact ⟨List.mem_cons_of_mem _ (a.made j o' i).1, (a.made j o' i).2.mono e⟩
  · by_cases c : j = l <;> by_cases c' : j' = l
    · exact (d (c.trans c'.symm)).elim
    · subst c; rw [update_of_ne c'] at h' ⊢; rw [update_self]; exact fun z => new (z ▸ old j' h')
    · subst c'; rw [update_of_ne c] at h ⊢; rw [update_self]; exact fun z => new (z ▸ old j h)
    · rw [update_of_ne c] at h ⊢; rw [update_of_ne c'] at h' ⊢; exact a.apart j j' d h h'
  · rintro y hy ⟨j, h, rfl⟩
    by_cases c : j = l
    · subst c; rw [update_self] at hy; exact (new hy).elim
    · rw [update_of_ne c] at h ⊢; exact live j c h
theorem made_cons (i : Parties ℓ) (y) (t : Notes ℓ W) : made ((i, y) :: t) = made t + if y = .offer then 1 else 0 := by
  simp [made, List.countP_cons]
theorem made_one (i : Parties ℓ) (t : Notes ℓ W) : made ((i, .offer) :: t) = made t + 1 := by rw [made_cons, if_pos rfl]
theorem made_two (i : Parties ℓ) (t : Notes ℓ W) : made ((i, .offer) :: (i, .commit) :: t) = made t + 1 := by
  rw [made_one, made_cons, if_neg (by simp)]
theorem made_still (i : Parties ℓ) {y : List (Note (setting ℓ W))} (h : .offer ∉ y) (t : Notes ℓ W) : made (y.map (i, ·) ++ t) = made t := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.map_cons, List.cons_append, made_cons, ih fun e => h (List.mem_cons_of_mem _ e), if_neg fun e : b = .offer => h (e ▸ List.mem_cons_self)]
    rfl
def owed (W : World ℓ.n) (j : ℕ) : ℝ≥0∞ := (W.qOff ^ 2 - j ^ 2 : ℕ) * eps
theorem owed_step {j a : ℕ} (h : j < W.qOff) (l : a ≤ 2 * j) : owed W (j + 1) + (a : ℕ) * eps ≤ owed W j := by
  rw [owed, owed, ← add_mul, ← Nat.cast_add]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  have : (j + 1) ^ 2 ≤ W.qOff ^ 2 := Nat.pow_le_pow_left h 2
  have : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  omega
variable (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem step_pot (few : ℓ.K + 4 ≤ 160) (hl : l.1 = a.i) (t : Notes ℓ W) {room : Room} (hr : room.offer → made t < W.qOff) (x) :
    Pot (Inv k (made t)) (step real C' g a room x (k l)) (step (fresh ℓ W) C' g a room x (k l))
    (fun r => Inv (update k l r.1.2.1) (made (r.1.2.2.map (a.i, ·) ++ t))) (fun r => owed W (made (r.1.2.2.map (a.i, ·) ++ t)))
    (owed W (made t)) := by
  have still {x : Req ℓ W} {p p'} (h : KeepM p p') (gr : Grows p p) (e : Ends (Still (x := x) (k l)) p) : Pot (Inv k (made t)) p p'
      (fun r => Inv (update k l r.1.2.1) (made (r.1.2.2.map (a.i, ·) ++ t))) (fun r => owed W (made (r.1.2.2.map (a.i, ·) ++ t)))
      (owed W (made t)) :=
    (Trip.keep (P' := fun r K T => Still (k l) r ∧ Inv k (made t) K T) h fun K T i => leaves_mono (leaves_and (gr K) (e K))
      fun _ z _ s => ⟨z.2, i.grow z.1 s⟩).pot _ (fun r K T z => by rw [made_still _ z.1.2]; exact ⟨z.2.still z.1.1, le_rfl⟩) (add_zero _).le
  have idle {x : Req ℓ W} := still (x := x) (closed_keep.pure ((none, k l, []), false)) (closed_grows.pure _) (.pure ⟨rfl, List.not_mem_nil⟩)
  have new {x : Req ℓ W} {L fs xs X Live} (h : Ghost k (made t) L fs xs X) (lt : made t < W.qOff)
      (live : ∀ j, j ≠ l → (k j).offer.isSome → Live (X j)) (out : Off ℓ → Result x)
      (ho : ∀ o, (out o).1.2.1.offer = some o ∧ made ((out o).1.2.2.map (a.i, ·) ++ t) = made t + 1) :
      Pot (fun K T => L ⊆ K.log ∧ Cells fs xs Live K T) (offer real g a >>= fun o => pure (out o))
      (offer (fresh ℓ W) g a >>= fun o => pure (out o)) (fun r => Inv (update k l r.1.2.1) (made (r.1.2.2.map (a.i, ·) ++ t)))
      (fun r => owed W (made (r.1.2.2.map (a.i, ·) ++ t))) (owed W (made t)) := by
    refine (((offer_trip g a few).bind (P'' := fun r K T => ∃ o, r = out o ∧ Inv (update k l r.1.2.1) (made t + 1) K T) (fun o =>
      (Trip.pure (out o)).mono (fun _ _ => id) ?_ le_rfl) fun _ => closed_grows.pure _)).pot (owed W (made t + 1)) ?_ ?_
    · rintro _ K T ⟨rfl, e, f, x, nx, m, c⟩; exact ⟨o, rfl, inv_new h e c nx (hl ▸ m) live (ho o).1⟩
    · rintro _ K T ⟨o, rfl, i⟩; rw [(ho o).2]; exact ⟨i, le_rfl⟩
    · rw [add_zero]; exact owed_step lt (by have := h.few; have := h.few'; omega)
  cases x with
  | offer =>
    simp only [step]; split
    · rename_i c
      exact fun K T T' F F' ⟨fs, xs, X, h, b⟩ => new (x := .offer) h (hr c.2) (fun j _ i => ⟨j, i, rfl⟩)
        (fun o => ((some o.u, { k l with offer := o }, [.offer]), false))
        (fun o => ⟨rfl, made_one _ t⟩) K T T' F F' ⟨List.Subset.refl _, b⟩
    · exact idle
  | commit u salt S =>
    simp only [step]; split
    · rename_i o ho; split
      · rename_i c
        intro K T T' F F' ⟨fs, xs, X, h, b⟩
        have live (j) (d : j ≠ l) (i : (k j).offer.isSome) : (∃ j', (k j').offer.isSome ∧ X j' = X j) ∧ X j ≠ X l :=
          ⟨⟨j, i, rfl⟩, h.apart j l d i (by rw [ho]; rfl)⟩
        refine Trip.andThen (commit_trip (L := K.log) C' g a salt S ⟨l, by rw [ho]; rfl, rfl⟩ (h.made l o ho).1) (fun y => ?_)
          (fun y => ?_) K T T' F F' ⟨⟨List.Subset.refl _, hl ▸ (h.made l o ho).2⟩, b⟩
        · rcases y with _ | y
          · refine (Trip.pure _).pot (owed W (made t)) ?_ (add_zero _).le
            rintro _ K T ⟨rfl, e, b⟩
            rw [made_still _ (by simp)]; exact ⟨inv_gone h e b live rfl, le_rfl⟩
          · exact new h (hr c.2.2.1) live _ fun o => ⟨rfl, made_two _ t⟩
        · rcases y with _ | y
          · exact closed_grows.pure _
          · exact closed_grows.bind (closed_grows.offer _ _ (grows_seeds _ _)) fun _ => closed_grows.pure _
      · exact idle
    · exact idle
  | reveal => exact still (closed_keep.reveal _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => .pure rfl) (grows_step _ _ _ _ _ _) (still_reveal _ _ _ _ _ _ _ _ _ _ _ _)
  | sign => exact still (closed_keep.sign _ _ _ _ _ _ _ _ fun _ _ => .pure rfl) (grows_step _ _ _ _ _ _) (still_sign _ _ _ _ _ _ _ _ _)
end Rime.Sess.Once
