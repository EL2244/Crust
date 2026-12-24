import KeyMoves.Proof.KeyFacts

/-! # The move of the keys: seeds and pair keys of an admitted set-up -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}
variable {su : T.Name} {x : Setup T}

theorem delta_zero (hH : Injective D.H) {key w} (h : (signOf (st :: tr)).amount D C κ t key w = 0) :
    (signOf (st :: tr)).delta D C κ t (some key, D.H w) = 0 := (delta_eq hH fun _ => h).trans h
theorem delta_or (hH : Injective D.H) (key w) : (signOf (st :: tr)).delta D C κ t (some key, D.H w) = 0 ∨
    (signOf (st :: tr)).delta D C κ t (some key, D.H w) = (signOf (st :: tr)).amount D C κ t key w := by
  by_cases h : st.Knows D key
  exacts [.inl (delta_known h), .inr (delta_eq hH fun e => absurd e h)]
theorem amount_seed {sg : Sign T} {key U} (use : Use T) (h : U ≠ starOf D C su) : sg.amount D C κ t key (.seed su U use) = 0 := by
  cases use <;> simp [Sign.amount, h]
theorem list_single {X M : Type} [AddCommMonoid M] {l : List X} (hl : l.Nodup) (f : X → M) (a : X) (h : ∀ b ∈ l, b ≠ a → f b = 0) (h' : a ∉ l → f a = 0) :
    (l.map f).sum = f a := by
  rw [← List.sum_toFinset f hl]
  exact sum_eq_single a (fun b hb => h b (List.mem_toFinset.1 hb)) fun n => h' fun m => n (List.mem_toFinset.2 m)
theorem list_filter {X M : Type} [AddCommMonoid M] (l : List X) (P : X → Bool) (f g : X → M) (h : ∀ b ∈ l, if P b then f b = g b else g b = 0) :
    ((l.filter P).map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    cases e : P a <;> simp_all

variable (D st su x K j) in
/-- What line `j` of `K` holds under an admitted name. -/
structure Held : Prop where
  com : x.K = K
  frame : (D.frame su).K = K ∧ (D.frame su).kind = x.kind ∧ (D.frame su).L = x.L
  adm : K.Admissible D
  fits : (D.forest K x.kind x.L).Fits D x.L K x.kind
  lines : x.L ⊆ K.all
  named : ∀ U ∈ (D.forest K x.kind x.L).family, j ∉ U → x.node U = namedSeeds D st su (D.frame su) U
  seeds : ∀ U ∈ (D.forest K x.kind x.L).family, j ∉ U → K.bad D ∩ x.L ⊆ U → ¬ st.Knows D (x.node U)
  pairs : ∀ l ∈ (x.L \ K.bad D).erase j, ¬ st.Knows D (x.pair l)
theorem Trace.held (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).setups su = some x) (ha : x.admitted = true)
    (hK : (s.place p).seat = some (K, j)) : Held D st j K su x := by
  have ad := (h.earlier hH hs).admitted (h.admitted hs e ha)
  obtain ⟨x₀, pair, A⟩ := h.agreed hH ad
  obtain ⟨rfl, a, b, c, d, node, pr⟩ := A.holds s hs p x K j e hK
  obtain ⟨heard, list, nm⟩ := A.name
  have fr : (D.frame su).K = x₀.K ∧ (D.frame su).kind = x₀.kind ∧ (D.frame su).L = x₀.L := by
    simp [nm, suOf, Design.frame, Design.taskOf, Design.word_H hH]
  refine ⟨a, by rwa [b, c], A.adm, by rw [b, c]; exact A.fits, c ▸ A.lines, ?_, ?_, ?_⟩ <;> rw [c]
  · rw [b]; intro U hU hj; rw [node U hU hj, A.named st (by simp) ad _ fr.1 fr.2.2 U hU]
  · rw [b]; intro U hU hj hb; rw [node U hU hj]; exact A.seeds U hU hb
  · intro l hl
    have ne := ne_of_mem_erase hl
    have hl' := mem_of_mem_erase hl
    rw [pr l hl]
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [min_eq_right lt.le, max_eq_left lt.le]; exact A.pairs l hl' j d lt
    · rw [min_eq_left lt.le, max_eq_right lt.le]; exact A.pairs j d l hl' lt
theorem Held.star (H : Held D st j K su x) : starOf D C su = C.star D K x.kind x.L := by rw [starOf, H.frame.1, H.frame.2.1, H.frame.2.2]
/-- With seeds, `C⁺` of the set-up is a member over `C ∩ L`, and all members have the degree as their size. -/
theorem Held.family (hC : C.Ok D) (H : Held D st j K su x) (hk : x.kind ≠ .pairs) : let y := D.forest K x.kind x.L
    starOf D C su ∈ y.family ∧ K.bad D ∩ x.L ⊆ starOf D C su ∧ K.f ≤ y.degree ∧ ∀ U ∈ y.family, U ⊆ K.all ∧ #U = y.degree := by
  have f := H.fits
  rw [H.star]
  generalize x.kind = kind at *
  cases kind
  · obtain ⟨a, b, -⟩ := f.2.1 rfl
    obtain ⟨c, d, e⟩ := hC.plus K H.adm
    refine ⟨a ▸ mem_powersetCard.2 ⟨d, e⟩, inter_subset_left.trans c, b.ge, fun U hU => ?_⟩
    rw [b]; exact mem_powersetCard.1 (a ▸ hU)
  · obtain ⟨a, b, -⟩ := f.2.2.1 rfl
    exact ⟨(hC.own K _ H.adm f).1, (hC.own K _ H.adm f).2, a, b⟩
  · exact absurd rfl hk
theorem mem_members {y : Layout} {U} (h : U ∈ y.members) : U ∈ y.family := by simpa using (List.mem_filter.1 h).2

/-- The point of a mask moves through the piece of `C⁺` alone. -/
theorem Held.drawn (hH : Injective D.H) (hC : C.Ok D) (H : Held D st j K su x) (hk : x.kind ≠ .pairs) (R : Rings T) {use : Use T}
    (hu : (∃ a, use = .shift a) ∨ ∃ a, use = .mask a) : x.drawnV D ((signOf (st :: tr)).delta D C κ t) R su (D.forest K x.kind x.L) j use (·.1.1) =
      R.off (starOf D C su) j • (signOf (st :: tr)).kappa κ K := by
  obtain ⟨a, b, -⟩ := H.family hC hk
  have mem : starOf D C su ∈ (D.forest K x.kind x.L).members := List.mem_filter.2 ⟨H.fits.2.2.2.2.2.1 _ a, by simpa using a⟩
  have z : starOf D C su ∉ (D.forest K x.kind x.L).members.filter (j ∉ ·) → R.off (starOf D C su) j = 0 := fun n =>
    R.off_mem (by_contra fun hj => n (List.mem_filter.2 ⟨mem, by simpa using hj⟩))
  unfold Setup.drawnV
  have nd : (D.forest K x.kind x.L).members.Nodup := H.fits.2.2.2.2.1.filter _
  rw [list_single (nd.filter _) _ (starOf D C su) (fun U _ ne => by rw [delta_zero hH (amount_seed use ne)]; simp)
    fun n => by rw [z n, zero_smul]]
  by_cases hj : j ∈ starOf D C su
  · rw [R.off_mem hj, zero_smul, zero_smul]
  · rw [delta_eq hH fun e => absurd e (H.seeds _ a hj b), ← H.frame.1]
    obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := hu <;> simp [Sign.amount, ofVec]
/-- Pads among the preparers outside `C` take up amounts that sum to zero. -/
theorem Held.padding (hH : Injective D.H) (H : Held D st j K su x) {M : Type} [AddCommGroup M] {P : List ℕ} (hP : P.Nodup) (hL : ∀ l ∈ P, l ∈ x.L)
    (hj : j ∈ P.toFinset \ K.bad D) {use : PairUse T} {part : Val T → M} (h0 : part 0 = 0) {z : ℕ → M}
    (ha : ∀ key a b, part ((signOf (st :: tr)).amount D C κ t key (.link su a b use)) = absorb (P.toFinset \ K.bad D) z a b)
    (hz : ∑ l ∈ P.toFinset \ K.bad D, z l = 0) : z j + x.paddingV D ((signOf (st :: tr)).delta D C κ t) su P j use part = 0 := by
  rw [← absorb_spec hz hj, Setup.paddingV, ← List.sum_toFinset _ (hP.filter _)]
  refine congrArg _ (Eq.symm ?_)
  refine (sum_congr rfl fun l hl => ?_).trans (sum_subset (fun l hl => ?_) fun l hl hn => ?_)
  · have hl' := mem_sdiff.1 (mem_of_mem_erase hl)
    rw [delta_eq hH fun e => absurd e (H.pairs l (mem_erase.2 ⟨ne_of_mem_erase hl, mem_sdiff.2 ⟨hL l (List.mem_toFinset.1 hl'.1), hl'.2⟩⟩)), ha]
  · simp only [mem_erase, mem_sdiff, List.mem_toFinset, List.mem_filter] at hl ⊢
    exact ⟨hl.2.1, by simpa using hl.1⟩
  · have : l ∉ P.toFinset \ K.bad D := fun m => hn (mem_erase.2 ⟨by simpa using (List.mem_filter.1 (List.mem_toFinset.1 hl)).2, m⟩)
    have e : part ((signOf (st :: tr)).delta D C κ t (some (x.pair l), D.H (.link su (min j l) (max j l) use))) = 0 := by
      rcases delta_or (st := st) (tr := tr) (C := C) (κ := κ) (t := t) hH (x.pair l) (.link su (min j l) (max j l) use) with e | e <;> rw [e]
      · exact h0
      · rw [ha, absorb, if_neg]
        rcases le_total j l with c | c
        · rw [max_eq_right c]; exact fun m => this m.2
        · rw [min_eq_right c]; exact fun m => this m.1
    simp [e]

end KeyMoves
