import MoulinUnaided.Proof.Active.ChainCut
/-! # Streams under keys from an active network are a random function of side and input -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite
open KeyChain (Plan Context Inner InnerAns sided_serve ask_serve keeps_inr pr_unless Marks Among)
open scoped ENNReal
variable {O K₀ K X Y Z α β τ : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K]
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (D : Reader π κ σ O RO Z K Y) [Fintype K₀] [Inhabited K₀]

def worlds (u : Use π κ σ → τ → Prog O RO (Y × τ)) (t : τ) : Prog O RO Prop := sample drawAll >>= fun w => world party F₀ w D u t
theorem session_keys : Prod.fst <$> (toSession party F₀ F hashed D).serve (underKeys F) (fun _ => none) =
    worlds party F₀ D (byKeys F hashed) fun _ => none := by
  rw [toSession, serve_via]
  refine sided_serve F₀ _ (fun _ _ => rfl) ?_ _ _
  rintro ⟨⟨s, b⟩, p, _ | _, x⟩ T <;> exact (ask_serve ..).trans (Functor.map_map ..)
theorem session_random : aside (fun _ => unif (Y × K)) (toSession party F₀ F hashed D) = worlds party F₀ D (byWide F hashed) fun _ => none := by
  rw [aside, toSession, serve_via]
  refine sided_serve F₀ _ (fun _ _ => rfl) ?_ _ _
  rintro ⟨⟨s, b⟩, p, _ | _, x⟩ T <;> exact (ask_serve ..).trans (congrArg _ (keeps_inr ..))
theorem stored_by {k : (y : O ⊕ (Key π κ × π.Lab) × (X ⊕ π.Lab)) → τ → Prog O RO (Two RO (fun _ => Y × K) y × τ)} (u) (t : τ)
    (hk : ∀ y t, k (.inl y) t = .ask y fun r => .ret (r, t))
    (h₁ : ∀ s b p x T, u ((s, b), p, false, x) T = (fun r => (r.1, r.2, T.2)) <$> lookup T.1 ((π.origin s, p.both), hashed x))
    (h₂ : ∀ s b p x T, u ((s, b), p, true, x) T =
      (fun r => (r.1.1, T.1, r.2)) <$> k (.inr (((π.origin s, p.both), π.label s), .inl (hashed x))) T.2) :
    Prod.fst <$> (toStored party F₀ hashed D).serve k t = worlds party F₀ D u (fun _ => none, t) := by
  rw [toStored, aside, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  refine sided_serve F₀ _ (fun y T => ?_) ?_ _ _
  · simp only [Prog.serve, keeps, serve_map, serve_call, hk]; rfl
  · rintro ⟨⟨s, b⟩, p, _ | _, x⟩ T
    · rw [h₁]
      exact (ask_serve _ _ id _).trans (by rw [keeps_inr, lookup_serve]; simp only [Functor.map_map]; rfl)
    · rw [h₂]
      exact (ask_serve ..).trans (by simp only [keeps, serve_map, serve_call, Functor.map_map])
omit [Fintype K₀] [Inhabited K₀] in
variable (κ σ) in
theorem failures : ((drawAll (κ := κ) (σ := σ)).map (fun w => ∃ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2) True).toReal ≤ σ.n * κ.failure := by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  rw [← mean_ind_true, mean_map]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind_mono _ (E' := fun w => ∃ a ∈ Finset.univ,
    κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2) fun _ _ ⟨a, h⟩ => ⟨a, Finset.mem_univ _, h⟩).trans ((mean_ind_exists_le ..).trans_eq ?_))
  simp only [fails, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
omit [Fintype K] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem clash_le (E : Env O RO) (p : Prog (O ⊕ Option Bool × π.H) (Two RO fun _ => Y) Prop) (x₀) :
    E.Pr ((fun r => r.1 ∨ Clash hashed r.2) <$> p.serve (keeps fun _ => unif Y) fun _ => none) ≤
      E.Pr (aside (fun _ => unif Y) p) + collision E (fun x => pure (hashed x)) (toClash hashed p x₀) := by
  rw [collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [mean_lawWith_map]
  refine (mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [aside, mean_lawWith_map]
  · simp only [toClash, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono fun ex => ?_
    unfold Clash at ex
    rw [dif_pos ex]
    exact ex.choose_spec.2.2
theorem claim_of (pair : PairKeys) : Claim := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E inj x₀ p
  have z : E.Pr (real party F₀ F hashed D) ≤ E.Pr (realKeys F₀ (network party F hashed D)) + σ.n * κ.failure := by
    rw [real_eq, realKeys_eq]
    exact (pr_unless E drawAll _ fun w ok => own_le F hashed party F₀ w D fun a => not_not.1 fun n => ok ⟨a, n⟩).trans
      (add_le_add_right (failures κ σ) _)
  have a := pair _ K₀ K _ _ κ σ E F₀ (network party F hashed D)
  have b : E.Pr (idealKeys F₀ (network party F hashed D)) ≤ E.Pr (worlds party F₀ D (byKeys F hashed) fun _ => none) + _ :=
    pr_unless E drawAll _ fun w once => keys_le F hashed party F₀ w D inj once
  have d : E.Pr (worlds party F₀ D (byWide F hashed) fun _ => none) ≤ E.Pr (worlds party F₀ D (byStored F hashed) (fun _ => none, fun _ => none)) :=
    Prog.Le.pr E (.draw _ fun w => wide_le F hashed party F₀ w D)
  have f : E.Pr (worlds party F₀ D (byBoth (K := K) hashed) (fun _ => none, fun _ => none)) ≤
      E.Pr ((fun r => r.1 ∨ Clash hashed r.2) <$> p.serve (keeps fun _ => unif Y) fun _ => none) := by
    rw [apart_serve, _root_.map_bind]
    refine Prog.Le.pr E (.draw _ fun w => ((both_le hashed party F₀ w D).trans (spot_le hashed party F₀ w D)).trans ?_)
    show Prog.Le _ (_ <$> _ <$> _)
    rw [Functor.map_map]; exact .refl _
  have g := clash_le hashed E p x₀
  have c : prfMany E F (toSession party F₀ F hashed D) = prfMany E F (toSession party F₀ F hashed D) := rfl
  have e : prfMany E F (toStored party F₀ hashed D) = prfMany E F (toStored party F₀ hashed D) := rfl
  conv_rhs at c => rw [prfMany, session_keys, session_random]
  conv_rhs at e =>
    rw [prfMany, stored_by hashed party F₀ D (byStored F hashed) _ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => by simp only [byStored, underKeys, Functor.map_map]),
      aside, stored_by hashed party F₀ D (byBoth (K := K) hashed) _ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by rw [keeps_inr]; rfl]
  unfold chance terms faults KeyChain.faults
  linarith

/-! ## Keys are at most as many as slots -/
section
variable {H : Type} (g : π.S → Held κ σ → H)
def markOf : Inner κ σ O Z (Use π κ σ) → Finset H | .inr (s, p, _) => {g s.1 p} | _ => ∅
omit [Fintype K] [Fintype Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem gate_marks (T : Holds π κ σ × Prop) {S : Finset H} (φ : Fin σ.n → Option H) (a : ∀ s p, T.1 s = some p → φ p.slot = some (g s.1 p))
    (b : ∀ t, φ t ≠ none → ∃ s, ∃ p ∈ T.1 s, p.slot = t) (c : ∀ h ∈ S, ∃ t, φ t = some h) : Marks (markOf g) σ.n (D.serve (gate party) T) S := by
  induction D generalizing T S φ with
  | ret => trivial
  | draw d k ih => exact fun r => ih r T φ a b c
  | ask y k ih =>
    have same {i} (y : Inner κ σ O Z (Use π κ σ)) (e : ∀ h ∈ markOf g y, ∃ t, φ t = some h) :
        (@Union.union _ (@Finset.instUnion _ i) S (markOf g y)).card ≤ σ.n ∧
          ∀ h ∈ @Union.union _ (@Finset.instUnion _ i) S (markOf g y), ∃ t, φ t = some h := by
      have all : ∀ h ∈ @Union.union _ (@Finset.instUnion _ i) S (markOf g y), ∃ t, φ t = some h :=
        fun h m => ((@Finset.mem_union _ i _ _ _).1 m).elim (c h) (e h)
      refine ⟨?_, all⟩
      refine (Finset.card_map (Function.Embedding.some)).symm.trans_le ((Finset.card_le_card (t := Finset.univ.image φ) fun o m => ?_).trans
        (Finset.card_image_le.trans_eq (Finset.card_fin _)))
      obtain ⟨h, m', e'⟩ := Finset.mem_map.1 m
      obtain ⟨t, q⟩ := all h m'
      exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, q.trans e'⟩
    have no (h : H) (m : h ∈ (∅ : Finset H)) : ∃ t, φ t = some h := absurd m (Finset.notMem_empty h)
    rcases y with (y | y | ⟨s, t, u, e⟩) | ⟨d, x⟩
    · exact ⟨(same (.inl _) no).1, fun r => ih r T φ a b (same (.inl _) no).2⟩
    · exact ⟨(same (.inl _) no).1, fun r => ih r T φ a b (same (.inl _) no).2⟩
    · simp only [Prog.serve, gate]; split_ifs with f
      swap; · exact ih () T φ a b c
      have free : φ t = none := by_contra fun n => let ⟨s', p, m, q⟩ := b t n; f.2.2.2.2 s' p m q
      refine ⟨(same (.inl _) no).1, fun r => ih () _ (update φ t (g s.1 (held s t u r e))) (fun s' p q => ?_) (fun t' q => ?_) fun h m => ?_⟩
      · rcases held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
        exacts [update_self .., (update_of_ne (f.2.2.2.2 _ _ q) ..).trans (a _ _ q)]
      · by_cases z : t' = t
        · exact ⟨s, _, update_self .., z.symm⟩
        · obtain ⟨s', p, m, q⟩ := b t' fun n => q ((update_of_ne z ..).trans n)
          exact ⟨s', p, (update_of_ne (fun z : s' = s => nomatch (z ▸ m).symm.trans f.1) ..).trans m, q⟩
      · obtain ⟨t', q⟩ := (same (.inl (.inr (.send t))) no).2 h m
        exact ⟨t', (update_of_ne (fun z : t' = t => nomatch (z ▸ q).symm.trans free) ..).trans q⟩
    · simp only [Prog.serve]
      rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T d x with e | ⟨z, p, -, e', e⟩ <;> rw [e]
      · exact ih _ _ φ a b c
      · have : ∀ h ∈ markOf (O := O) (Z := Z) g (.inr ((z.1, d), p, z.2, x)), ∃ t, φ t = some h :=
          fun h m => ⟨_, Finset.mem_singleton.1 m ▸ a _ _ e'⟩
        exact ⟨(same _ this).1, fun r => ih r _ φ a b (same _ this).2⟩
omit [Fintype Y] in
theorem sided_marks : Marks (Sum.elim (fun _ => ∅) fun y => {g y.1.1 y.2.1}) σ.n (KeyChain.sided F₀ (gated party D)) ∅ :=
  fun w => Marks.map (((gate_marks party D g (fun _ => none, False) (S := ∅) (fun _ => none) nofun (fun _ => (absurd rfl ·)) fun h m => absurd m (Finset.notMem_empty h)).map _).serve
    (fun y U => by
      rcases y with (y | _ | _ | ⟨j, c, z⟩) | y
      · exact ⟨subset_rfl, fun _ => trivial⟩
      · trivial
      · trivial
      · simp only [KeyChain.siding, KeyChain.publicSide, byOrigin, lookup]
        cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
        simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
      · exact ⟨subset_rfl, fun _ => trivial⟩) subset_rfl _) _
end
omit [Fintype Y] in
theorem session_handles : Handles σ.n (toSession party F₀ F hashed D) ∅ := by
  refine Marks.handles ((sided_marks party F₀ D fun s p => (π.origin s, p.both)).via fun y => ?_) subset_rfl
  rcases y with y | ⟨⟨s, b⟩, p, _ | _, x⟩ <;> exact ⟨subset_rfl, fun _ => trivial⟩
theorem stored_handles : Handles σ.n (toStored (K := K) party F₀ hashed D) ∅ := by
  refine Marks.handles (Marks.map (Marks.serve (f := Sum.elim (Sum.elim (fun _ => ∅) fun y => {y.1}) fun _ => ∅) (fun y U => ?_)
    ((sided_marks party F₀ D fun s p => ((π.origin s, p.both), π.label s)).via fun y => ?_) subset_rfl _) _) subset_rfl
  · rcases y with y | y
    · exact ⟨subset_rfl, fun _ => trivial⟩
    · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  · rcases y with y | ⟨⟨s, b⟩, p, _ | _, x⟩ <;> first | exact ⟨subset_rfl, fun _ => trivial⟩ | exact ⟨Finset.empty_subset _, fun _ => trivial⟩
theorem counts_of (many : ManyKeys) : Counts := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E
  have one : prfMany E F₀ (toPrfOfSlots F₀ (network party F hashed D)) = oneKey E F₀ (toPrfOfSlots F₀ (network party F hashed D)) σ.n := by
    rw [many _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin]; rfl
  simp only [terms, one, many _ _ _ _ _ _ E F _ _ (session_handles F hashed party F₀ D), many _ _ _ _ _ _ E F _ _ (stored_handles hashed party F₀ D)]
  rfl
theorem priced_of (h : Counts) : Priced := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E ε ε' ⟨a, b⟩
  have sum {f : ℕ → ℝ} (q : ∀ m, f m ≤ ε') : ∑ m ∈ Finset.range σ.n, f m ≤ σ.n * ε' :=
    (Finset.sum_le_card_nsmul _ _ _ fun m _ => q m).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  have c := (Finset.sum_le_card_nsmul Finset.univ _ _ fun m _ => a m).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have := h O K₀ K X Y Z RO π κ σ party F₀ F hashed D E
  simp only [oneKey] at this
  linarith [sum fun m => (b m).1, sum fun m => (b m).2.1, sum fun m => (b m).2.2]

/-! ## The faults in numbers -/
omit [Fintype K₀] [Inhabited K₀] in
theorem same_secret {γ} (h : Spread κ γ) {a a' : Fin σ.n} (ne : a ≠ a') :
    mean (drawAll (κ := κ) (σ := σ)) (fun w => ind ((w.2 a).2 = (w.2 a').2)) ≤ .ofReal γ := by
  rw [mean_drawAll]
  refine mean_le _ fun keys _ => ?_
  rw [mean_each_update _ a, mean_comm]
  refine mean_le _ fun v _ => ?_
  simp only [update_self, update_of_ne ne.symm]
  rw [← mean_map (f := Prod.snd) (g := fun k => ind (k = (v a').2)), mean_ind_eq]
  exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (h _ _))
set_option exponentiation.threshold 600 in
theorem numbers : Numbers := fun K₀ κ σ γ h => by
  obtain ⟨k, -⟩ := κ.keygen.support_nonempty
  obtain ⟨c, -⟩ := (κ.encaps k.1).support_nonempty
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (h k.1 c.2)
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have a := failures κ σ
  rw [← mean_ind_true, mean_map] at a
  have b : mean (drawAll (κ := κ) (σ := σ)) (fun w => ind (∃ y ∈ (Finset.univ : Finset (Fin σ.n)).offDiag, (w.2 y.1).2 = (w.2 y.2).2)) ≤
      .ofReal (σ.n ^ 2 * γ) := by
    refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun y m => same_secret h (Finset.mem_offDiag.1 m).2.2).trans ?_)
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), Finset.offDiag_card, Finset.card_fin, sq, ← Nat.cast_mul, ENNReal.ofReal_natCast]
    gcongr; exact Nat.sub_le ..
  have c : faults κ σ ≤ 3 * σ.n * κ.failure + σ.n ^ 2 * γ := by
    have := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) ENNReal.ofReal_ne_top ((mean_ind_mono (drawAll (κ := κ) (σ := σ))
      (E := fun w => ∃ a a', a ≠ a' ∧ σ.host a = σ.host a' ∧ (w.2 a).1 = (w.2 a').1) fun w _ ⟨x, y, ne, e, e'⟩ => by
        by_cases q : ∃ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2
        · exact .inl q
        · push Not at q
          exact .inr ⟨(x, y), by simp [ne], by rw [← q x, ← q y, e, e']⟩).trans ((mean_ind_or_le ..).trans (add_le_add_right b _)))
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    rw [faults, KeyChain.faults, ← mean_ind_true, mean_map]
    linarith
  refine ⟨c, fun n f g => c.trans ?_⟩
  have n' : (σ.n : ℝ) ≤ 2 ^ 38 := by exact_mod_cast n
  exact le_trans (b := 3 * 2 ^ 38 * (1 / 2 ^ 174) + (2 ^ 38) ^ 2 * (1 / 2 ^ 240)) (by gcongr) (by norm_num)
end MoulinUnaided.Crossed
