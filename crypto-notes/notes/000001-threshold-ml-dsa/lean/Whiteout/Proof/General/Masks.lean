import Whiteout.Proof.General.Games
/-! # Removing the masks between honest parties -/

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Masks

theorem run_inter {A B : Type} (sa : A → PMF A) (sb : B → PMF B) (φ : B → PMF A) (Inv : B → Prop)
    (ia : PMF A) (ib : PMF B) (h0 : ia = ib.bind φ) (hi : ∀ b ∈ ib.support, Inv b)
    (hp : ∀ b, Inv b → ∀ b' ∈ (sb b).support, Inv b')
    (hs : ∀ b, Inv b → (φ b).bind sa = (sb b).bind φ) (n : ℕ) :
    run sa ia n = (run sb ib n).bind φ ∧ ∀ b ∈ (run sb ib n).support, Inv b := by
  induction n with
  | zero => exact ⟨h0, hi⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [run]
      rw [ih.1, PMF.bind_bind, PMF.bind_bind]
      ext x
      simp only [PMF.bind_apply (run sb ib n)]
      refine tsum_congr fun b => ?_
      by_cases hb : b ∈ (run sb ib n).support
      · rw [hs b (ih.2 b hb)]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hb]; simp
    · intro b' hb'
      simp only [run, PMF.mem_support_bind_iff] at hb'
      obtain ⟨b, hb, hb'⟩ := hb'
      exact hp b (ih.2 b hb) b' hb'

theorem bind_congr_support {A B : Type} (p : PMF A) (f g : A → PMF B)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha]; simp

noncomputable def unifOn {α : Type} [Fintype α] [Nonempty α] (X : Finset α) : PMF α :=
  if h : X.Nonempty then PMF.uniformOfFinset X h else unif α

theorem unifOn_apply {α : Type} [Fintype α] [Nonempty α] {X : Finset α} (h : X.Nonempty) (u : α) :
    unifOn X u = if u ∈ X then (X.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [unifOn, dif_pos h, PMF.uniformOfFinset_apply]

theorem unifOn_univ {α : Type} [Fintype α] [Nonempty α] : unifOn (Finset.univ : Finset α) = unif α := by
  ext u
  rw [unifOn_apply Finset.univ_nonempty]
  simp [unif, PMF.uniformOfFintype_apply]

theorem mem_of_support {α : Type} [Fintype α] [Nonempty α] {X : Finset α} (h : X.Nonempty) {u : α}
    (hu : u ∈ (unifOn X).support) : u ∈ X := by
  by_contra hn
  exact (PMF.mem_support_iff _ _).1 hu (by rw [unifOn_apply h, if_neg hn])

theorem map_pair_apply {α V : Type} (p : PMF α) (g : α → V) (w : V) (u : α) :
    (p.map fun a => (g a, a)) (w, u) = if g u = w then p u else 0 := by
  rw [PMF.map_apply, tsum_eq_single u]
  · by_cases h : g u = w
    · simp [h]
    · rw [if_neg h, if_neg]; intro e; exact h (Prod.ext_iff.1 e).1.symm
  · intro a ha; rw [if_neg]; intro e; exact ha (Prod.ext_iff.1 e).2.symm

section
variable {α V : Type} [Fintype α] [AddCommGroup α] [Fintype V] [AddCommGroup V]

theorem fibre_card (X : Finset α) (g : α → V) (δ : V → α) (hX : ∀ d, ∀ u ∈ X, u + δ d ∈ X)
    (hg : ∀ d u, g (u + δ d) = g u + d) (w w' : V) :
    (X.filter fun u => g u = w).card = (X.filter fun u => g u = w').card := by
  have key : ∀ w w' : V, (X.filter fun u => g u = w).card ≤ (X.filter fun u => g u = w').card := by
    intro w w'
    refine Finset.card_le_card_of_injOn (fun u => u + δ (w' - w)) ?_ ?_
    · intro u hu
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu ⊢
      exact ⟨hX _ _ hu.1, by rw [hg, hu.2]; abel⟩
    · intro a _ b _ e; exact add_right_cancel e
  exact le_antisymm (key w w') (key w' w)

theorem fibre_nonempty {X : Finset α} (hne : X.Nonempty) (g : α → V) (δ : V → α)
    (hX : ∀ d, ∀ u ∈ X, u + δ d ∈ X) (hg : ∀ d u, g (u + δ d) = g u + d) (w : V) :
    (X.filter fun u => g u = w).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  exact ⟨u + δ (w - g u), Finset.mem_filter.2 ⟨hX _ _ hu, by rw [hg]; abel⟩⟩

theorem disintegrate {β : Type} {X : Finset α} (hne : X.Nonempty) (g : α → V) (δ : V → α)
    (hX : ∀ d, ∀ u ∈ X, u + δ d ∈ X) (hg : ∀ d u, g (u + δ d) = g u + d) (F : V → α → PMF β) :
    ((unifOn X).bind fun u => F (g u) u)
      = (unif V).bind fun w => (unifOn (X.filter fun u => g u = w)).bind (F w) := by
  have pair : ((unifOn X).map fun a => (g a, a))
      = (unif V).bind fun w => (unifOn (X.filter fun u => g u = w)).map fun a => (w, a) := by
    ext ⟨w, u⟩
    rw [map_pair_apply, PMF.bind_apply, tsum_eq_single w]
    · have h1 := map_pair_apply (unifOn (X.filter fun u => g u = w)) (fun _ => w) w u
      rw [h1, if_pos rfl, unifOn_apply hne, unifOn_apply (fibre_nonempty hne g δ hX hg w)]
      have hc : X.card = Fintype.card V * (X.filter fun u => g u = w).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ => by simp),
          Finset.sum_congr rfl fun w' _ => fibre_card X g δ hX hg w' w]
        simp
      by_cases hu : u ∈ X <;> by_cases hw : g u = w <;> simp [hu, hw, unif, hc]
      rw [ENNReal.mul_inv] <;> simp
    · intro w' hw'
      have h1 := map_pair_apply (unifOn (X.filter fun u => g u = w')) (fun _ => w') w u
      rw [h1, if_neg hw', mul_zero]
  have := congrArg (fun p : PMF (V × α) => p.bind fun x => F x.1 x.2) pair
  simpa [PMF.bind_map, PMF.bind_bind, Function.comp_def] using this

end
section
variable {τ : Ty}

theorem mask_add (S : Finset τ.Pa) (m m' : τ.Pa × τ.Pa → τ.V) (i : τ.Pa) :
    mask S (m + m') i = mask S m i + mask S m' i := by
  simp only [mask, Pi.add_apply, Finset.sum_add_distrib]; abel

theorem mask_zero (S : Finset τ.Pa) (i : τ.Pa) : mask S (0 : τ.Pa × τ.Pa → τ.V) i = 0 := by
  simp [mask]

theorem mask_sum (S : Finset τ.Pa) (m : τ.Pa × τ.Pa → τ.V) : ∑ i ∈ S, mask S m i = 0 := by
  simp only [mask, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => if j < i then m (j, i) else 0), sub_self]

theorem mask_single {S : Finset τ.Pa} {a b : τ.Pa} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (d : τ.V)
    (k : τ.Pa) : mask S (Pi.single (a, b) d) k = (if k = a then d else 0) - (if k = b then d else 0) := by
  unfold mask
  congr 1
  · rw [Finset.sum_eq_single b]
    · by_cases h : k = a <;> simp [h, Pi.single_apply]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · intro h
      by_cases hk : k = a
      · exact absurd (Finset.mem_filter.2 ⟨hb, hk ▸ hab⟩) h
      · simp [Pi.single_apply, hk]
  · rw [Finset.sum_eq_single a]
    · by_cases h : k = b <;> simp [h, Pi.single_apply]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · intro h
      by_cases hk : k = b
      · exact absurd (Finset.mem_filter.2 ⟨ha, hk ▸ hab⟩) h
      · simp [Pi.single_apply, hk]

theorem exists_shift {S : Finset τ.Pa} {i j : τ.Pa} (hi : i ∈ S) (hj : j ∈ S) (hij : j ≠ i) :
    ∃ e : τ.V → τ.Pa × τ.Pa → τ.V, ∀ d, mask S (e d) i = d ∧ ∀ k, k ≠ i → k ≠ j → mask S (e d) k = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨fun d => Pi.single (j, i) (-d), fun d => ⟨?_, fun k h1 h2 => ?_⟩⟩
    · rw [mask_single hj hi h]; simp [hij.symm]
    · rw [mask_single hj hi h]; simp [h1, h2]
  · refine ⟨fun d => Pi.single (i, j) d, fun d => ⟨?_, fun k h1 h2 => ?_⟩⟩
    · rw [mask_single hi hj h]; simp [hij.symm]
    · rw [mask_single hi hj h]; simp [h1, h2]

end
end Whiteout.General.Masks
end

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Masks
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

theorem upd2_apply {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) (a' : A) (b' : B) :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h1 : a' = a
  · subst h1; by_cases h2 : b' = b <;> simp [h2]
  · simp [h1]
abbrev U (τ : Ty) := τ.Ct → τ.Pa × τ.Pa → τ.V

noncomputable def Cons (a : Ans τ) : Finset (U τ) :=
  Finset.univ.filter fun u => ∀ ct i v, a.ans ct i = some v → mask (P.HS ct) (u ct) i = v - a.con ct i

theorem mem_Cons {a : Ans τ} {u : U τ} : u ∈ Cons P a ↔
    ∀ ct i v, a.ans ct i = some v → mask (P.HS ct) (u ct) i = v - a.con ct i := by
  simp [Cons]

theorem Cons_put (a : Ans τ) {ct : τ.Ct} {i : τ.Pa} (hn : a.ans ct i = none) (x v : τ.V) :
    Cons P (a.put ct i x v) = (Cons P a).filter fun u => x + mask (P.HS ct) (u ct) i = v := by
  ext u
  rw [Finset.mem_filter, mem_Cons, mem_Cons]
  simp only [Ans.put, upd2_apply]
  constructor
  · intro h
    refine ⟨fun ct' i' v' hv => ?_, ?_⟩
    · have hne : ¬ (ct' = ct ∧ i' = i) := by
        rintro ⟨rfl, rfl⟩; rw [hn] at hv; cases hv
      have := h ct' i' v' (by rw [if_neg hne]; exact hv)
      rwa [if_neg hne] at this
    · have := h ct i v (by simp)
      simp only [and_self, if_true] at this
      rw [this]; abel
  · rintro ⟨h, hx⟩ ct' i' v' hv
    by_cases e : ct' = ct ∧ i' = i
    · rw [if_pos e] at hv ⊢
      obtain ⟨rfl, rfl⟩ := e
      cases hv; rw [← hx]; abel
    · rw [if_neg e] at hv ⊢; exact h _ _ _ hv

theorem last_mask {a : Ans τ} {ct : τ.Ct} {i : τ.Pa} (hi : i ∈ P.HS ct) (hl : a.last P ct i)
    (x : τ.V) {u : U τ} (hu : u ∈ Cons P a) : x + mask (P.HS ct) (u ct) i = a.total P ct i x := by
  have h0 := mask_sum (P.HS ct) (u ct)
  rw [← Finset.add_sum_erase _ _ hi] at h0
  have h1 : ∑ j ∈ (P.HS ct).erase i, (a.con ct j - (a.ans ct j).getD 0)
      = - ∑ j ∈ (P.HS ct).erase i, mask (P.HS ct) (u ct) j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
      (hl j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    rw [(mem_Cons P).1 hu ct j v hv, hv]; simp
  rw [Ans.total, h1, eq_neg_of_add_eq_zero_left h0]

theorem shift_of_not_last {a : Ans τ} {ct : τ.Ct} {i : τ.Pa} (hi : i ∈ P.HS ct)
    (hn : a.ans ct i = none) (hl : ¬ a.last P ct i) (x : τ.V) :
    ∃ δ : τ.V → U τ, (∀ d, ∀ u ∈ Cons P a, u + δ d ∈ Cons P a) ∧
      ∀ d u, x + mask (P.HS ct) ((u + δ d) ct) i = x + mask (P.HS ct) (u ct) i + d := by
  simp only [Ans.last, not_forall] at hl
  obtain ⟨j, hj, hji, hjn⟩ := hl
  obtain ⟨e, he⟩ := exists_shift hi hj hji
  refine ⟨fun d => Function.update 0 ct (e d), fun d u hu => (mem_Cons P).2 fun ct' k v hv => ?_,
    fun d u => ?_⟩
  · rw [Pi.add_apply, mask_add, (mem_Cons P).1 hu ct' k v hv]
    beta_reduce
    by_cases h : ct' = ct
    · subst h
      rw [Function.update_self, (he d).2 k, add_zero]
      · rintro rfl; rw [hn] at hv; cases hv
      · rintro rfl; exact hjn (by rw [hv]; rfl)
    · rw [Function.update_of_ne h, Pi.zero_apply, mask_zero, add_zero]
  · beta_reduce
    rw [Pi.add_apply, mask_add, Function.update_self, (he d).1, add_assoc]

theorem answer_step {β : Type} {a : Ans τ} (hne : (Cons P a).Nonempty) {ct : τ.Ct} {i : τ.Pa}
    (hi : i ∈ P.HS ct) (hn : a.ans ct i = none) (x : τ.V) (F : τ.V → U τ → PMF β) :
    ((unifOn (Cons P a)).bind fun u => F (x + mask (P.HS ct) (u ct) i) u)
      = (a.answer P ct i x).bind fun v => (unifOn (Cons P (a.put ct i x v))).bind (F v) := by
  unfold Ans.answer
  by_cases hl : a.last P ct i
  · rw [if_pos hl, PMF.pure_bind, Cons_put P a hn,
      Finset.filter_true_of_mem fun u hu => last_mask P hi hl x hu]
    exact bind_congr_support _ _ _ fun u hu => by rw [last_mask P hi hl x (mem_of_support hne hu)]
  · rw [if_neg hl]
    obtain ⟨δ, h1, h2⟩ := shift_of_not_last P hi hn hl x
    simp only [Cons_put P a hn]
    exact disintegrate hne (fun u : U τ => x + mask (P.HS ct) (u ct) i) δ h1 h2 F

theorem answer_nonempty {a : Ans τ} (hne : (Cons P a).Nonempty) {ct : τ.Ct} {i : τ.Pa}
    (hi : i ∈ P.HS ct) (hn : a.ans ct i = none) (x : τ.V) {v : τ.V}
    (hv : v ∈ (a.answer P ct i x).support) : (Cons P (a.put ct i x v)).Nonempty := by
  rw [Cons_put P a hn]
  unfold Ans.answer at hv
  by_cases hl : a.last P ct i
  · rw [if_pos hl, PMF.mem_support_pure_iff] at hv
    rw [hv, Finset.filter_true_of_mem fun u hu => last_mask P hi hl x hu]; exact hne
  · obtain ⟨δ, h1, h2⟩ := shift_of_not_last P hi hn hl x
    exact fibre_nonempty hne (fun u : U τ => x + mask (P.HS ct) (u ct) i) δ h1 h2 v

noncomputable def phi (s : S2 τ) : PMF (S1 τ) :=
  (unifOn (Cons P s.a)).map fun u => ⟨s.b, s.sh, s.H, u⟩
def Spent (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Prop := b.fr i (ct.2.2 i) = none ∧ ct.2.2 i ∈ b.seen

structure Inv (s : S2 τ) : Prop where
  opn : ∀ i ct, (s.b.opn i ct).isSome → i ∈ P.HS ct ∧ s.a.ans ct i = none ∧ Spent s.b i ct
  ans : ∀ i ct, (s.a.ans ct i).isSome → Spent s.b i ct
  ne : (Cons P s.a).Nonempty

theorem Inv.base {s : S2 τ} (h : Inv P s) {b : Base τ}
    (ho : ∀ i ct, (b.opn i ct).isSome → (s.b.opn i ct).isSome)
    (hs : ∀ i ct, Spent s.b i ct → Spent b i ct) : Inv P { s with b := b } :=
  ⟨fun i ct hb => let ⟨x, y, z⟩ := h.opn i ct (ho i ct hb); ⟨x, y, hs i ct z⟩,
    fun i ct ha => hs i ct (h.ans i ct ha), h.ne⟩

theorem Inv.say {s : S2 τ} (h : Inv P s) (q : Qry τ) (r : Rsp τ) :
    Inv P { s with b := s.b.say q r } := h.base P (fun _ _ x => x) (fun _ _ x => x)

theorem opn_none {b : Base τ} {i : τ.Pa} {ct : τ.Ct} {j : τ.Pa} {ct' : τ.Ct}
    (h : (upd2 b.opn i ct none j ct').isSome) : (b.opn j ct').isSome ∧ ¬ (j = i ∧ ct' = ct) := by
  rw [upd2_apply] at h
  by_cases e : j = i ∧ ct' = ct
  · rw [if_pos e] at h; cases h
  · rw [if_neg e] at h; exact ⟨h, e⟩

theorem inv_step (s : S2 τ) (h : Inv P s) (s' : S2 τ) (hs' : s' ∈ (step2 P 𝒜 s).support) :
    Inv P s' := by
  unfold step2 at hs'
  simp only at hs'
  split at hs'
  · rename_i i wh _
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs'
    unfold Base.hcm at hb
    split at hb
    · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact h.say P _ _
    · obtain ⟨cm, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      split
      · exact h.say P _ _
      · exact h.base P (fun _ _ x => x) fun _ _ x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  · rw [PMF.mem_support_pure_iff] at hs'; subst hs'; exact h.say P _ _
  · rename_i i kc _
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs'
    unfold Base.s1 at hb
    split at hb
    · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact h.say P _ _
    · obtain ⟨cm, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      split
      · exact h.say P _ _
      · rename_i hcm
        refine h.base P (fun _ _ x => x) fun j ct x => ⟨?_, Finset.mem_insert_of_mem x.2⟩
        show upd2 s.b.fr i cm (some kc) j (ct.2.2 j) = none
        rw [upd2_apply, if_neg]
        · exact x.1
        · rintro ⟨_, e⟩; exact hcm (e ▸ x.2)
  · rename_i i ct _
    split at hs'
    · rename_i hc
      obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs'
      have hsp : ∀ j ct', Spent s.b j ct' →
          Spent (s.b.bind2 P i ct (P.Trunc ct.kc (P.Abar r)) r) j ct' := by
        intro j ct' x
        refine ⟨?_, Finset.mem_union_left _ x.2⟩
        show upd2 s.b.fr i (ct.2.2 i) none j (ct'.2.2 j) = none
        rw [upd2_apply]; split
        · rfl
        · exact x.1
      refine ⟨fun j ct' ho => ?_, fun j ct' ha => hsp j ct' (h.ans j ct' ha), h.ne⟩
      by_cases e : j = i ∧ ct' = ct
      · obtain ⟨rfl, rfl⟩ := e
        refine ⟨Finset.mem_sdiff.2 ⟨hc.2.2.1, hc.2.1⟩, ?_, ?_,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc.2.2.1)⟩
        · by_contra hn
          have := (h.ans j ct' (Option.isSome_iff_ne_none.2 hn)).1.symm.trans hc.1
          cases this
        · show upd2 s.b.fr j (ct'.2.2 j) none j (ct'.2.2 j) = none
          rw [upd2_apply]; simp
      · have ho' : (upd2 s.b.opn i ct (some r) j ct').isSome := ho
        rw [upd2_apply, if_neg e] at ho'
        obtain ⟨x, y, z⟩ := h.opn j ct' ho'
        exact ⟨x, y, hsp j ct' z⟩
    · rw [PMF.mem_support_pure_iff] at hs'; subst hs'; exact h.say P _ _
  · rename_i i ct whs _
    split at hs'
    · rw [PMF.mem_support_pure_iff] at hs'; subst hs'; exact h.say P _ _
    · rename_i r hr
      obtain ⟨hi, hn, hsp⟩ := h.opn i ct (by rw [hr]; rfl)
      split at hs'
      · split at hs'
        · rw [PMF.mem_support_pure_iff] at hs'; subst hs'
          exact h.base P (fun _ _ x => (opn_none x).1) fun _ _ x => x
        · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs'
          refine ⟨fun j ct' ho => ?_, fun j ct' ha => ?_, answer_nonempty P h.ne hi hn _ hv⟩
          · obtain ⟨ho', e⟩ := opn_none ho
            obtain ⟨x, y, z⟩ := h.opn j ct' ho'
            refine ⟨x, ?_, z⟩
            simp only [Ans.put]
            rw [upd2_apply, if_neg fun f => e ⟨f.2, f.1⟩]; exact y
          · simp only [Ans.put] at ha
            rw [upd2_apply] at ha
            by_cases e : ct' = ct ∧ j = i
            · obtain ⟨rfl, rfl⟩ := e; exact hsp
            · rw [if_neg e] at ha; exact h.ans j ct' ha
      · rw [PMF.mem_support_pure_iff] at hs'; subst hs'; exact h.say P _ _
  · rename_i i ct _
    rw [PMF.mem_support_pure_iff] at hs'; subst hs'
    unfold Base.ex
    split
    · exact h.say P _ _
    · exact h.base P (fun _ _ x => (opn_none x).1) fun _ _ x => x

theorem comm {β : Type} (s : S2 τ) (K : PMF β) (f : β → Base τ) :
    ((unifOn (Cons P s.a)).bind fun u => K.map fun y => (⟨f y, s.sh, s.H, u⟩ : S1 τ))
      = (K.map fun y => ({ s with b := f y } : S2 τ)).bind (phi P) := by
  rw [PMF.bind_map]
  simp only [PMF.map, Function.comp_def, phi]
  rw [PMF.bind_comm]

theorem comm_pure (s : S2 τ) (b : Base τ) :
    ((unifOn (Cons P s.a)).bind fun u => PMF.pure (⟨b, s.sh, s.H, u⟩ : S1 τ))
      = (PMF.pure ({ s with b := b } : S2 τ)).bind (phi P) := by
  rw [PMF.pure_bind]; rfl

theorem step_comm (s : S2 τ) (h : Inv P s) :
    (phi P s).bind (step1 P 𝒜) = (step2 P 𝒜 s).bind (phi P) := by
  rw [phi, PMF.bind_map]
  simp only [Function.comp_def]
  unfold step1 step2
  simp only
  cases hq : 𝒜.next s.b.view with
  | hcm i wh => exact comm P s _ id
  | h p => exact comm_pure P s _
  | s1 i kc => exact comm P s _ id
  | s2 i ct =>
    simp only
    by_cases hc : s.b.can2 P i ct
    · simp only [if_pos hc]; exact comm P s _ _
    · simp only [if_neg hc]; exact comm_pure P s _
  | s3 i ct whs =>
    simp only
    cases hr : s.b.opn i ct with
    | none => exact comm_pure P s _
    | some r =>
      obtain ⟨hi, hn, _⟩ := h.opn i ct (by rw [hr]; rfl)
      simp only
      by_cases hc : s.b.chk3 P ct whs
      · simp only [if_pos hc]
        cases P.chosen ct s.b.view.1.1 (P.W ct whs)
            fun j => s.H (P.pts s.b.view.1.1 ct (P.W ct whs) j) with
        | none => exact comm_pure P s (s.b.close P i ct whs none .bot)
        | some c =>
          simp only
          rw [PMF.bind_map]
          exact answer_step P h.ne hi hn (P.con s.sh ct i r c) fun v u =>
            PMF.pure (⟨s.b.close P i ct whs (some c) (.z v), s.sh, s.H, u⟩ : S1 τ)
      · simp only [if_neg hc]; exact comm_pure P s _
  | ex i ct => exact comm_pure P s _

theorem Cons_start : Cons P (Ans.start : Ans τ) = Finset.univ := by
  ext u; simp [mem_Cons, Ans.start]

theorem init_comm : init1 P = (init2 P).bind (phi P) := by
  simp only [init1, init2, PMF.bind_bind, PMF.bind_map, Function.comp_def, phi, Cons_start,
    unifOn_univ]

theorem inv_init (s : S2 τ) (hs : s ∈ (init2 P).support) : Inv P s := by
  simp only [init2, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
  obtain ⟨ks, _, H, _, rfl⟩ := hs
  exact ⟨fun _ _ x => by simp [Base.start] at x, fun _ _ x => by simp [Ans.start] at x,
    by rw [Cons_start]; exact Finset.univ_nonempty⟩

theorem view_eq (n : ℕ) : (run (step1 P 𝒜) (init1 P) n).map (fun s => s.b.view)
    = (run (step2 P 𝒜) (init2 P) n).map fun s => s.b.view := by
  rw [(run_inter (step1 P 𝒜) (step2 P 𝒜) (phi P) (Inv P) _ _ (init_comm P) (inv_init P)
    (inv_step P 𝒜) (step_comm P 𝒜) n).1, PMF.map_bind]
  simp only [phi, PMF.map_comp, Function.comp_def]
  rw [PMF.map]
  congr 1
  funext s
  exact PMF.map_const _ _

end Whiteout.General.Masks
namespace Whiteout.General
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

theorem win1_eq_win2 (n : ℕ) : win1 P 𝒜 n = win2 P 𝒜 n := by
  have h := congrArg (fun p : PMF (View τ) => p.toOuterMeasure {v | Win P 𝒜 v}) (Masks.view_eq P 𝒜 n)
  simp only [PMF.toOuterMeasure_map_apply] at h
  exact h
theorem hop12 : Hop12 P 𝒜 := fun n => (win1_eq_win2 P 𝒜 n).le

end Whiteout.General
end
