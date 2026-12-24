import LowerBounds.Certificates.Proof.Shares
import LowerBounds.Certificates.Proof.Images
/-! # Signed shares and images: witnesses and controls -/
noncomputable section
namespace LowerBounds.Certificates.Witness
open Classical Common Finset Function
open scoped ENNReal

variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]

theorem chance_zero {α : Type} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, ¬ E a) : chance p E = 0 := by
  rw [chance_eq, (mean_ind_eq_zero p E).2 h]; rfl

theorem chance_one {α : Type} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, E a) : chance p E = 1 := by
  rw [chance_eq, mean_congr p (g' := fun _ => 1) fun a ha => ind_pos (h a ha), mean_const]; rfl

/-- The judge that names some party for which `R` holds, if there is one. -/
def pick (R : ι → Prop) : PMF (Option ι) := pure (if h : ∃ j, R j then some h.choose else none)

theorem pick_sound {R : ι → Prop} {j : ι} (h : some j ∈ (pick R).support) : R j := by
  have := (PMF.mem_support_pure_iff _ _).1 h
  split_ifs at this with c
  exact Option.some.inj this ▸ c.choose_spec

theorem pick_names {R : ι → Prop} (h : ∃ j, R j) : none ∉ (pick R).support := fun c => by
  have := (PMF.mem_support_pure_iff _ _).1 c
  rw [dif_pos h] at this
  cases this

/-- **Control: fewer than `N - 2f` liars are named.** The judge of certificates never frames, and it names a party after each
lie that leaves `2f + 1` parties honest. -/
theorem enough_honest [Fintype ι] (x : ι → F) (hx : Injective x) (f : ℕ) :
    (∀ (C : Finset ι) (shift : ι → V), C.card ≤ f → (∀ i ∉ C, shift i = 0) →
      chance (verdict x f (fun y => pick (Convicts x f y)) shift) (fun v => ∃ j ∉ C, v = some j) = 0) ∧
    ∀ (A : Finset ι) (lie : ι → V), A.card ≤ f → 2 * f + 1 + A.card ≤ Fintype.card ι → (∀ i ∉ A, lie i = 0) → lie ≠ 0 →
      chance (verdict x f (fun y => pick (Convicts x f y)) lie) (fun v => v ≠ none) = 1 := by
  refine ⟨fun C shift hC h0 => chance_zero fun v hv ⟨j, hj, e⟩ => ?_, fun A lie hA hN h0 hne => chance_one fun v hv e => ?_⟩
  · obtain ⟨p, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    exact (sharesConvict F V ι x hx f p C _ hC fun i hi => by simp [h0 i hi]).1 j (pick_sound (e ▸ hp)) (by simp [h0 j hj])
  · obtain ⟨p, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact pick_names ⟨j, (sharesConvict F V ι x hx f p A _ hA fun i hi => by simp [h0 i hi]).2 hN j (by simpa using hj)⟩
      (e ▸ hp)

/-- The points 1 to `N` modulo `q`. -/
def points (N : ℕ) (i : Fin N) : Fq := ((i.val + 1 : ℕ) : Fq)

theorem points_inj {N : ℕ} (hN : N < q) : Injective (points N) := fun i j h => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext (by omega)

theorem points_ne {N : ℕ} (hN : N < q) (i : Fin N) : points N i ≠ 0 := fun h =>
  absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)

/-- **Both sides of the threshold**, for vectors of the size of `s₁` and `f = 8`: 25 holders have a sound and complete rule,
and 24 have none. -/
theorem threshold_met :
    (∃ names : (Fin 25 → Vec 5 Fq) → Fin 25 → Prop, Sound (points 25) 8 names ∧ Complete (points 25) 8 names) ∧
    ¬ ∃ names : (Fin 24 → Vec 5 Fq) → Fin 24 → Prop, Sound (points 24) 8 names ∧ Complete (points 24) 8 names :=
  ⟨(exactThreshold _ _ _ _ (points_inj (by norm_num [q])) 8).2 (by simp),
    fun h => absurd ((exactThreshold _ _ _ _ (points_inj (by norm_num [q])) 8).1 h) (by simp)⟩

/-- **Control: an image with no kernel binds**, as in FROST. The judge that compares each used share with its image never
frames and names each cheater. -/
theorem injective_binds (M : V → W) (hM : Injective M) (x : ι → F) (d : ℕ) (s : V) (S : Finset ι) (k : ι) (hk : k ∈ S)
    (δ : V) :
    chance (imageVerdict M x d s S (fun im u => pick fun i => ∃ h : i ∈ S, M (u ⟨i, h⟩) ≠ im i) k δ)
      (fun v => ∃ i ≠ k, v = some i) = 0 ∧
    (δ ≠ 0 → chance (imageVerdict M x d s S (fun im u => pick fun i => ∃ h : i ∈ S, M (u ⟨i, h⟩) ≠ im i) k δ)
      (fun v => v ≠ none) = 1) := by
  refine ⟨chance_zero fun v hv ⟨i, hi, e⟩ => ?_, fun hδ => chance_one fun v hv e => ?_⟩
  · obtain ⟨p, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨_, h⟩ := pick_sound (e ▸ hp)
    exact h (by simp [used, hi])
  · obtain ⟨p, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    exact pick_names ⟨k, hk, fun h => hδ (by simpa [used] using hM h)⟩ (e ▸ hp)

/-- **The premises hold at 17 of 25** for ML-DSA-65, for each matrix and key. -/
theorem images_met (A : Mat) (s : Vec 5 Fq × Vec 6 Fq) : ∃ (S : Finset (Fin 25)) (j : Fin 25) (e : Vec 5 Fq),
    S.card = 17 ∧ j ∈ S ∧
      Unnamed (fun u : Vec 5 Fq × Vec 6 Fq => A.app u.1 + u.2) (points 25) 16 s S j (e, -A.app e) :=
  ⟨Iio 17, 0, 1, by simp, by simp, longImages65 _ A _ (points_inj (by norm_num [q])) (points_ne (by norm_num [q])) 16 s _
    (by norm_num) (by simp) 0 (by simp) 1 one_ne_zero⟩

/-- A judge for two signers: if the used shares are no sharing of the key, it names one of them by a fair coin. -/
def coinJudge (x : Bool → F) (s : V) (u : {i // i ∈ (univ : Finset Bool)} → V) : PMF (Option Bool) :=
  if ∃ p : Curve V 1, p 0 = s ∧ ∀ i, u i = p.val (x i) then pure none else some <$> unif Bool

/-- **The factor 2 is tight.** With two signers this judge frames with chance at most 1/2, and names a party after each lie. -/
theorem coin_tight [AddCommGroup W] [Module F W] (M : V → W) (hM : IsLinearMap F M) (x : Bool → F) (hx : Injective x)
    (hx0 : ∀ i, x i ≠ 0) (s : V) (k : Bool) (δ : V) :
    chance (imageVerdict M x 1 s univ (fun _ u => coinJudge x s u) k δ) (fun v => ∃ i ≠ k, v = some i) ≤ 1 / 2 ∧
    (δ ≠ 0 → M δ = 0 → chance (imageVerdict M x 1 s univ (fun _ u => coinJudge x s u) k δ) (fun v => v ≠ none) = 1) := by
  refine ⟨?_, fun hδ hMδ => chance_one fun v hv e => ?_⟩
  · rw [chance_eq, imageVerdict, mean_bind']
    refine (ENNReal.toReal_mono (b := 1 / 2) (by simp) (mean_le _ fun p _ => ?_)).trans (by simp)
    unfold coinJudge
    split_ifs
    · simp [ind]
    · rw [mean_map']
      refine (mean_ind_mono _ (E' := fun a => a = !k) fun a _ ⟨j, hj, e⟩ => ?_).trans (by simp [mean_ind_eq])
      obtain rfl := Option.some.inj e
      exact Bool.eq_not_of_ne hj
  · obtain ⟨p, hp0, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp0
    have no := (longImages F V W Bool M hM x hx hx0 1 s univ le_rfl (by simp) k (mem_univ _) δ hδ hMδ).2.1
    replace hp : v ∈ (coinJudge x s fun i => used x (Fin.cons s r : Curve V 1) k δ i).support := hp
    unfold coinJudge at hp
    rw [if_neg fun ⟨p', h0, h⟩ => by
      obtain ⟨i, hi, hne⟩ := no (Fin.cons s r) p' rfl h0
      exact hne (h ⟨i, hi⟩)] at hp
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    rw [e] at hb
    cases hb

/-- **Control: one more holder.** With the used shares of `T + 1` holders, a judge never frames and names each single cheater,
under any image. -/
theorem one_more (M : V → W) (x : ι → F)
    (hx : Injective x) (hx0 : ∀ i, x i ≠ 0) (d : ℕ) (s : V) (S : Finset ι) (hS : S.card = d + 2) :
    ∃ judge : (ι → W) → (S → V) → PMF (Option ι), ∀ k ∈ S, ∀ δ : V,
      chance (imageVerdict M x d s S judge k δ) (fun v => ∃ i ≠ k, v = some i) = 0 ∧
      (δ ≠ 0 → chance (imageVerdict M x d s S judge k δ) (fun v => v ≠ none) = 1) := by
  refine ⟨fun _ u => pick fun i => ∃ h : i ∈ S, ∃ g : Curve V d, g 0 = s ∧ (∀ a : S, a.1 ≠ i → u a = g.val (x a)) ∧
    u ⟨i, h⟩ ≠ g.val (x i), fun k hk δ => ⟨chance_zero fun v hv ⟨i, hi, e⟩ => ?_, fun hδ => chance_one fun v hv e => ?_⟩⟩
  · obtain ⟨p, hp0, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp0
    obtain ⟨hiS, g, g0, hg, hne⟩ := pick_sound (e ▸ hp)
    have : g = (Fin.cons s r : Curve V d) := by
      refine Curve.ext_points (F := F) _ _ (insert 0 (((S.erase i).erase k).image x)) ?_ fun a ha => ?_
      · rw [card_insert_of_notMem (by simp [hx0]), card_image_of_injective _ hx,
          card_erase_of_mem (mem_erase.2 ⟨hi.symm, hk⟩), card_erase_of_mem hiS]
        omega
      · rcases mem_insert.1 ha with rfl | ha
        · rw [Curve.val_zero, Curve.val_zero, g0]; rfl
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
          have hb' := mem_erase.1 hb
          have hb'' := mem_erase.1 hb'.2
          have := hg ⟨b, hb''.2⟩ hb''.1
          simpa [used, hb'.1] using this.symm
    exact hne (by simp [used, hi, this])
  · obtain ⟨p, hp0, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp0
    exact pick_names ⟨k, hk, Fin.cons s r, rfl, fun a ha => by simp [used, ha], by simpa [used] using hδ⟩ (e ▸ hp)

omit [Fintype V] in
/-- **Control: a known value.** If the rule may read the shared value, `N = 3f` parties have a sound and complete rule. -/
theorem known_value [Fintype ι]
    (x : ι → F) (hx : Injective x) (hx0 : ∀ i, x i ≠ 0) (f : ℕ) (hN : 3 * f ≤ Fintype.card ι) (s : V) :
    ∃ names : (ι → V) → ι → Prop, ∀ (p : Curve V f) (C : Finset ι) (y : ι → V), p 0 = s → C.card ≤ f →
      TrueOutside x p C y → (∀ j, names y j → j ∈ C) ∧ ∀ j, y j ≠ p.val (x j) → names y j := by
  let x' : Option ι → F := fun o => o.elim 0 x
  have hx' : Injective x' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (hx0 b)
    · exact absurd h (hx0 a)
    · exact congrArg some (hx h)
  refine ⟨fun y j => Convicts x' f (fun o => o.elim s y) (some j), fun p C y hs hC hy => ?_⟩
  have hy' : TrueOutside x' p (C.map Embedding.some) (fun o => o.elim s y) := by
    rintro (_ | i) hi
    · simp [x', Curve.val_zero, hs]
    · exact hy i (by simpa using hi)
  have H := sharesConvict F V (Option ι) x' hx' f p (C.map Embedding.some) _ (by simpa using hC) hy'
  refine ⟨fun j hj => ?_, fun j hj => H.2 (by simp; omega) (some j) hj⟩
  by_contra c
  exact H.1 (some j) hj (hy j c)

end LowerBounds.Certificates.Witness
