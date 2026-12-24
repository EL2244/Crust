import Codes
/-! Masks that sum to zero (Lemma 4). -/
namespace MaskedSum
open Finset BigOperators

section Play
variable {I Q K R Out : Type*} [DecidableEq I] (who : Q → I)

/-- For each party, the query that it was asked and the masked value that it computed. -/
abbrev History (I Q K : Type*) := I → Option (Q × K)

/-- The adversary asks each party at most once, and none in done. -/
def Once : Alg Q R Out → Finset I → Prop
  | .out _, _ => True
  | .ask q k, done => who q ∉ done ∧ ∀ r, Once (k r) (insert (who q) done)

/-- Once holds exactly when no sequence of answers leads to a party that was asked before. -/
theorem once_iff [Nonempty R] (t : Alg Q R Out) : ∀ done, Once who t done ↔
    ∀ rs, ((t.path rs).map who).Nodup ∧ ∀ q ∈ t.path rs, who q ∉ done := by
  induction t with
  | out o => simp [Once, Alg.path]
  | ask x k ih =>
    intro done
    simp only [Once, ih, Alg.path, List.map_cons, List.nodup_cons, List.forall_mem_cons, mem_insert, not_or,
      List.mem_map, not_exists, not_and]
    exact ⟨fun h rs => ⟨⟨fun q m => ((h.2 _ _).2 q m).1, (h.2 _ _).1⟩, h.1, fun q m => ((h.2 _ _).2 q m).2⟩,
      fun h => ⟨(h (Classical.arbitrary _)).2.1, fun r rs => have := h fun n => n.casesOn r rs
        ⟨this.1.2, fun q m => ⟨this.1.1 q m, this.2.2 q m⟩⟩⟩⟩

/-- The adversary's output when ans computes the masked values and the adversary receives see of them. -/
def play (ans : History I Q K → Q → K) (see : History I Q K → Q → K → R) : Alg Q R Out → History I Q K → Out
  | .out o, _ => o
  | .ask q k, h => play ans see (k (see h q (ans h q))) (Function.update h (who q) (some (q, ans h q)))

theorem play_congr (see : History I Q K → Q → K → R) (a a' : History I Q K → Q → K) (t : Alg Q R Out) :
    ∀ done h, Once who t done → (∀ h q, who q ∉ done → a h q = a' h q) → play who a see t h = play who a' see t h := by
  induction t with
  | out o => intros; rfl
  | ask q k ih =>
    intro done h ho e
    simp only [play, e h q ho.1]
    exact ih _ _ _ (ho.2 _) fun h q hq => e h q fun m => hq (mem_insert_of_mem m)
end Play

variable {I S Q K M Γ R Out : Type*} [Fintype I] [DecidableEq I] [DecidableEq S] [AddCommGroup K] [AddCommGroup M]

/-- Party i belongs to the session sess i. The masks sum to zero in every session that is tied, and are free in the
others. -/
def zeroSum (M : Type*) [AddCommGroup M] (sess : I → S) (tied : S → Prop) : AddSubgroup (I → M) where
  carrier := {μ | ∀ s, tied s → ∑ i with sess i = s, μ i = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb s hs => by simp [sum_add_distrib, ha s hs, hb s hs]
  neg_mem' := fun {a} ha s hs => by simp [sum_neg_distrib, ha s hs]

noncomputable instance (sess : I → S) (tied : S → Prop) [Finite M] : Fintype (zeroSum M sess tied) := Fintype.ofFinite _

section Sampler
variable (sess : I → S) (tied : S → Prop) (who : Q → I) (chal : Q → Γ) (rest : Q → K)

/-- The query q is the last of a tied session. -/
def Last (h : History I Q K) (q : Q) : Prop :=
  tied (sess (who q)) ∧ ∀ j, sess j = sess (who q) → j ≠ who q → (h j).isSome

/-- The challenges of the session of q, that of q included. -/
def challenges (h : History I Q K) (q : Q) : Set Γ :=
  {γ | γ = chal q ∨ ∃ j q' z, sess j = sess (who q) ∧ j ≠ who q ∧ h j = some (q', z) ∧ γ = chal q'}

/-- The sum of e over the earlier entries of the session of q. -/
def earlier {N : Type*} [AddCommMonoid N] (h : History I Q K) (q : Q) (e : Q × K → N) : N :=
  ∑ j with sess j = sess (who q) ∧ j ≠ who q, (h j).elim 0 e

open Classical in
/-- The sampler, with a uniform u i for each party i. An answer is u i, except the last of a tied session, which close
makes from the session's challenges, from Σ g_i minus the earlier answers, and from u i. -/
noncomputable def sampler (close : Set Γ → K → K → K) (u : I → K) (h : History I Q K) (q : Q) : K :=
  if Last sess tied who h q then
    close (challenges sess who chal h q)
      (rest q + earlier sess who h q (fun e => rest e.1) - earlier sess who h q (·.2)) (u (who q))
  else u (who q)
end Sampler

/-- One mask: the last answer is the sum s. -/
def close₁ : Set Γ → K → K → K := fun _ s _ => s

open Classical in
/-- Two masks over a field: the sum s if all the challenges are equal, and uniform otherwise. -/
noncomputable def close₂ : Set Γ → K → K → K := fun C s u => if C.Subsingleton then s else u

open Classical in
/-- Two masks over a product of fields: the same, coordinate by coordinate. -/
noncomputable def closeVec {L F : Type*} : Set (L → F) → (L → F) → (L → F) → L → F :=
  fun C s u l => if ((· l) '' C).Subsingleton then s l else u l

/-! ### The proof -/

/-- What the proof needs of a form of mask: every w is λ_γ(w, 0), and close adds to s a uniform element of the set of
sums Σ λ_{γ_j}(ν_j) over zero-sum masks ν. -/
structure Closes (I : Type*) (lam : Γ → M →+ K) (close : Set Γ → K → K → K) : Prop where
  first : ∃ ι : K →+ M, ∀ γ w, lam γ (ι w) = w
  last : ∀ (J : Finset I) (γ : I → Γ), J.Nonempty → ∃ ρ : K →+ K, (∀ s u, close (γ '' J) s u = s - ρ s + ρ u) ∧
    ∀ x, x ∈ ρ.range ↔ ∃ ν : I → M, ∑ j ∈ J, ν j = 0 ∧ ∑ j ∈ J, lam (γ j) (ν j) = x

theorem ex_sub {Z : Type*} [AddCommGroup Z] (N N' : AddSubgroup Z) [Fintype N] [Fintype N'] (h : N' ≤ N) (F : Z → ℝ) :
    𝔼 ν : N, F ν = 𝔼 ν : N, 𝔼 ν' : N', F (ν + ν') := by
  rw [ex_comm]
  refine ((ex_const (α := N') _).symm.trans (congrArg _ (funext fun ν' => ?_)))
  rw [← ex_shift (⟨ν', h ν'.2⟩ : N) fun ν => F ν]
  simp [add_comm]

section
variable [Fintype K] [Fintype M] (sess : I → S) (tied : S → Prop) (who : Q → I) (chal : Q → Γ) (rest : Q → K)
  (lam : Γ → M →+ K) (close : Set Γ → K → K → K)

/-- The zero-sum masks that leave the answers in h unchanged. -/
def quiet (h : History I Q K) : AddSubgroup (I → M) where
  carrier := {ν | ν ∈ zeroSum M sess tied ∧ ∀ j q z, h j = some (q, z) → lam (chal q) (ν j) = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun j q z e => by simp [ha.2 j q z e, hb.2 j q z e]⟩
  neg_mem' := fun {a} ha => ⟨neg_mem ha.1, fun j q z e => by simp [ha.2 j q z e]⟩

noncomputable instance (h : History I Q K) : Fintype (quiet sess tied chal lam h) := Fintype.ofFinite _

omit [Fintype K] [Fintype M] in
theorem single_mem {i j : I} (e : sess j = sess i) (m : M) :
    (Pi.single i m - Pi.single j m : I → M) ∈ zeroSum M sess tied := fun s _ => by
  simp [sum_sub_distrib, Pi.single_apply, e]

/-- The next answer, given the history. -/
theorem next_answer (hc : Closes I lam close) (h : History I Q K) (q : Q) (hq : h (who q) = none) (μ : I → M)
    (hμ : μ ∈ zeroSum M sess tied) (hh : ∀ j q z, h j = some (q, z) → lam (chal q) (μ j) + rest q = z) (F : K → ℝ) :
    𝔼 ν : quiet sess tied chal lam h, F (lam (chal q) ((μ + ν : I → M) (who q)) + rest q) =
      𝔼 r, F (sampler sess tied who chal rest close (fun _ => r) h q) := by
  classical
  obtain ⟨ι, hι⟩ := hc.first
  let L : quiet sess tied chal lam h →+ K :=
    (lam (chal q)).comp ((Pi.evalAddMonoidHom (fun _ => M) (who q)).comp (AddSubgroup.subtype _))
  have e : ∀ ν : quiet sess tied chal lam h, lam (chal q) ((μ + ν : I → M) (who q)) + rest q =
      (lam (chal q) (μ (who q)) + rest q) + L ν := fun ν => by simp [L]; abel
  simp only [e]
  by_cases hl : Last sess tied who h q
  · let J : Finset I := {j | sess j = sess (who q)}
    let γ : I → Γ := fun j => (h j).elim (chal q) fun e => chal e.1
    have hi : who q ∈ J := by simp [J]
    have γi : γ (who q) = chal q := by simp [γ, hq]
    have hJ : J.erase (who q) = univ.filter fun j => sess j = sess (who q) ∧ j ≠ who q := by ext; simp [J, and_comm]
    have get : ∀ j ∈ J.erase (who q), ∃ q' z, h j = some (q', z) ∧ γ j = chal q' := fun j hj => by
      obtain ⟨⟨q', z⟩, e⟩ := Option.isSome_iff_exists.1 (hl.2 j (by simpa [J] using (mem_erase.1 hj).2) (mem_erase.1 hj).1)
      exact ⟨q', z, e, by simp [γ, e]⟩
    obtain ⟨ρ, h1, h2⟩ := hc.last J γ ⟨_, hi⟩
    have hC : challenges sess who chal h q = γ '' J := by
      ext c; constructor
      · rintro (rfl | ⟨j, q', z, a, _, b, rfl⟩)
        · exact ⟨_, hi, γi⟩
        · exact ⟨j, by simp [J, a], by simp [γ, b]⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases e : j = who q
        · exact .inl (e ▸ γi)
        · obtain ⟨q', z, a, b⟩ := get j (mem_erase.2 ⟨e, hj⟩)
          exact .inr ⟨j, q', z, by simpa [J] using hj, e, a, b⟩
    simp only [sampler, if_pos hl, hC, h1]
    refine ex_hom L ρ (AddSubgroup.ext fun x => ?_) _ _ ?_ F
    · rw [h2]; constructor
      · rintro ⟨ν, rfl⟩
        refine ⟨ν, ν.2.1 _ hl.1, ?_⟩
        rw [← add_sum_erase _ _ hi, γi, sum_eq_zero, add_zero]; · rfl
        intro j hj
        obtain ⟨q', z, a, b⟩ := get j hj
        rw [b]; exact ν.2.2 j q' z a
      · rintro ⟨ν, a, rfl⟩
        let ν' : I → M := fun j => if j ∈ J then ν j else 0
        have m' : ν' ∈ zeroSum M sess tied := fun s _ => by
          by_cases e : s = sess (who q)
          · subst e; rw [← a]; exact sum_congr rfl fun j hj => if_pos hj
          · exact sum_eq_zero fun j hj => if_neg (by simp_all [J])
        let c : I → I → M := fun j => Pi.single (who q) (ι (lam (γ j) (ν j))) - Pi.single j (ι (lam (γ j) (ν j)))
        refine ⟨⟨ν' + ∑ j ∈ J.erase (who q), c j, add_mem m' (sum_mem fun j hj =>
          single_mem sess tied (by simpa [J] using (mem_erase.1 hj).2) _), fun j q' z b => ?_⟩, ?_⟩
        · have n : j ≠ who q := by rintro rfl; rw [hq] at b; cases b
          have g : γ j = chal q' := by simp [γ, b]
          by_cases hj : j ∈ J <;>
            simp [ν', c, Finset.sum_apply, Pi.single_apply, n, hj, hι, g, apply_ite (lam (chal q'))]
        · have : ∀ j ∈ J.erase (who q), lam (chal q) (c j (who q)) = lam (γ j) (ν j) := fun j hj => by
            simp [c, Pi.single_eq_of_ne (mem_erase.1 hj).1.symm, hι]
          rw [← add_sum_erase _ _ hi, γi, ← sum_congr rfl this]
          simp [L, ν', hi, Finset.sum_apply]
    · have : lam (chal q) (μ (who q)) + rest q -
          (rest q + earlier sess who h q (fun e => rest e.1) - earlier sess who h q (·.2)) ∈ ρ.range := by
        refine (h2 _).2 ⟨μ, hμ _ hl.1, ?_⟩
        have : ∀ j ∈ J.erase (who q), lam (γ j) (μ j) = (h j).elim 0 (·.2) - (h j).elim 0 fun e => rest e.1 :=
          fun j hj => by
            obtain ⟨q', z, a, b⟩ := get j hj
            simp [a, b, ← hh j q' z a]
        rw [← add_sum_erase _ _ hi, γi, sum_congr rfl this, sum_sub_distrib, hJ]
        simp only [earlier]; abel
      convert add_mem this ⟨_, rfl⟩ using 1
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
  · simp only [sampler, if_neg hl]
    refine (ex_hom L (.id K) ?_ _ 0 (by simp) F).trans (by simp)
    rw [(AddMonoidHom.range_eq_top (f := .id K)).2 Function.surjective_id, AddMonoidHom.range_eq_top]
    intro x
    have qi : ∀ j q' z, h j = some (q', z) → j ≠ who q := by rintro j q' z b rfl; rw [hq] at b; cases b
    by_cases ht : tied (sess (who q))
    · obtain ⟨j, a, b, c⟩ : ∃ j, sess j = sess (who q) ∧ j ≠ who q ∧ h j = none := by
        by_contra n
        exact hl ⟨ht, fun j a b => Option.isSome_iff_ne_none.2 fun c => n ⟨j, a, b, c⟩⟩
      refine ⟨⟨_, single_mem sess tied a (ι x), fun j' q' z e => ?_⟩, by simp [L, Pi.single_eq_of_ne b.symm, hι]⟩
      have : j' ≠ j := by rintro rfl; rw [c] at e; cases e
      simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne (qi j' q' z e)]
    · refine ⟨⟨Pi.single (who q) (ι x), fun s hs => sum_eq_zero fun j hj => Pi.single_eq_of_ne ?_ _,
        fun j q' z e => by simp [Pi.single_eq_of_ne (qi j q' z e)]⟩, by simp [L, hι]⟩
      rintro rfl
      exact ht ((mem_filter.1 hj).2 ▸ hs)

theorem masks_from (hc : Closes I lam close) (see : History I Q K → Q → K → R) (F : Out → ℝ) (t : Alg Q R Out) :
    ∀ done (h : History I Q K) (μ : I → M), Once who t done → (∀ j, j ∉ done → h j = none) →
      μ ∈ zeroSum M sess tied → (∀ j q z, h j = some (q, z) → lam (chal q) (μ j) + rest q = z) →
      𝔼 ν : quiet sess tied chal lam h,
        F (play who (fun _ q => lam (chal q) ((μ + ν : I → M) (who q)) + rest q) see t h) =
      𝔼 u, F (play who (sampler sess tied who chal rest close u) see t h) := by
  induction t with
  | out o => intros; simp only [play, ex_const]
  | ask q k ih =>
    intro done h μ ho hd hμ hh
    have hq := hd _ ho.1
    let h' := fun z => Function.update h (who q) (some (q, z))
    let T := fun z => 𝔼 u, F (play who (sampler sess tied who chal rest close u) see (k (see h q z)) (h' z))
    have hN : ∀ z, quiet sess tied chal lam (h' z) = quiet sess tied chal lam (h' 0) := fun z => by
      ext ν
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      by_cases e : j = who q
      · subst e; simp [h']
      · simp [h', e]
    have le : quiet sess tied chal lam (h' 0) ≤ quiet sess tied chal lam h := fun ν m =>
      ⟨m.1, fun j q' z e => m.2 j q' z (by
        rwa [show h' 0 j = h j from Function.update_of_ne (by rintro rfl; rw [hq] at e; cases e) _ _])⟩
    rw [ex_sub _ _ le fun ν => F (play who (fun _ q => lam (chal q) ((μ + ν : I → M) (who q)) + rest q) see (.ask q k) h),
      ex_resample (who q)]
    refine Eq.trans (congrArg _ (funext fun ν => ?_))
      ((next_answer sess tied who chal rest lam close hc h q hq μ hμ hh T).trans (congrArg _ (funext fun r => ?_)))
    · set z := lam (chal q) ((μ + ν : I → M) (who q)) + rest q with hz
      have := ih (see h q z) _ (h' z) (μ + ν) (ho.2 _) (fun j hj => by
        rw [mem_insert, not_or] at hj; simp [h', hj.1, hd j hj.2]) (add_mem hμ ν.2.1) fun j q' z' e => by
          by_cases a : j = who q
          · subst a; simp only [h', Function.update_self, Option.some.injEq, Prod.mk.injEq] at e
            rw [← e.1, ← e.2]
          · simp only [h', Function.update_of_ne a] at e
            simp [ν.2.2 j q' z' e, hh j q' z' e]
      refine Eq.trans ?_ this
      rw [← ex_equiv (AddEquiv.addSubgroupCongr (hN z)).toEquiv]
      refine congrArg _ (funext fun ν' => ?_)
      have a : lam (chal q) (ν'.1 (who q)) = 0 := ν'.2.2 _ q z (by simp [h'])
      have b : lam (chal q) ((μ + (ν + ν'.1) : I → M) (who q)) + rest q = z := by simp [hz, a]
      simp only [play, ← add_assoc] at b ⊢
      exact congrArg (fun z => F (play who _ see (k (see h q z)) (h' z))) b
    · refine expect_congr rfl fun u _ => congrArg F (Eq.symm ?_)
      have a : sampler sess tied who chal rest close (Function.update u (who q) r) h q =
          sampler sess tied who chal rest close (fun _ => r) h q := by simp [sampler]
      simp only [play, a]
      refine play_congr who see _ _ _ _ _ (ho.2 _) fun h q' n => ?_
      have : who q' ≠ who q := fun e => n (e ▸ mem_insert_self _ _)
      simp [sampler, this]

theorem masks_general (hc : Closes I lam close) (see : History I Q K → Q → K → R) (t : Alg Q R Out)
    (ho : Once who t ∅) (p : Out → Prop) :
    pr (fun μ : zeroSum M sess tied => p (play who (fun _ q => lam (chal q) (μ.1 (who q)) + rest q) see t fun _ => none)) =
    pr (fun u => p (play who (sampler sess tied who chal rest close u) see t fun _ => none)) := by
  rw [pr_eq, pr_eq, ← masks_from sess tied who chal rest lam close hc see (fun o => ind (p o)) t ∅ _ 0 ho (fun _ _ => rfl)
    (zero_mem _) (by simp)]
  have : quiet sess tied chal lam (fun _ => none : History I Q K) = zeroSum M sess tied := by
    ext ν; exact ⟨fun m => m.1, fun m => ⟨m, by simp⟩⟩
  rw [← ex_equiv (AddEquiv.addSubgroupCongr this).toEquiv]
  simp
end

theorem closes₁ : Closes I (oneMask : Γ → K →+ K) close₁ :=
  ⟨⟨.id K, fun _ _ => rfl⟩, fun J γ _ => ⟨0, by simp [close₁], fun x => by
    simp only [AddMonoidHom.range_zero, AddSubgroup.mem_bot, oneMask_apply]
    exact ⟨fun e => ⟨0, by simp, by simp [e]⟩, fun ⟨ν, a, b⟩ => b ▸ a⟩⟩⟩

theorem sum_field {F : Type*} [Field F] (J : Finset I) (γ : I → F) (x : F) :
    (∃ ν : I → F × F, ∑ j ∈ J, ν j = 0 ∧ ∑ j ∈ J, ((ν j).1 + γ j * (ν j).2) = x) ↔
      ((γ '' J).Subsingleton → x = 0) := by
  constructor
  · rintro ⟨ν, a, rfl⟩ hs
    rcases J.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    rw [sum_congr rfl fun j hj => by rw [hs ⟨j, hj, rfl⟩ ⟨i, hi, rfl⟩], sum_add_distrib, ← mul_sum, ← Prod.fst_sum,
      ← Prod.snd_sum, a]
    simp
  · intro h
    by_cases hs : (γ '' J).Subsingleton
    · exact ⟨0, by simp, by simp [h hs]⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, n⟩ := Set.not_subsingleton_iff.1 hs
    have := sub_ne_zero.2 n
    refine ⟨Pi.single i (0, x / (γ i - γ j)) - Pi.single j (0, x / (γ i - γ j)), ?_, ?_⟩
    · simp [sum_sub_distrib, Pi.single_apply, mem_coe.1 hi, mem_coe.1 hj]
    · simp [sum_sub_distrib, mul_sub, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd, mem_coe.1 hi,
        mem_coe.1 hj]
      field_simp

theorem closes₂ {F : Type*} [Field F] (val : Γ → F) (hv : val.Injective) : Closes I (twoMasks val) close₂ := by
  classical
  refine ⟨⟨.inl F F, by simp⟩, fun J γ _ => ⟨if (γ '' J).Subsingleton then 0 else .id F, fun s u => ?_, fun x => ?_⟩⟩
  · unfold close₂; split_ifs <;> simp
  · have : (val ∘ γ '' J).Subsingleton ↔ (γ '' J).Subsingleton := by
      rw [Set.image_comp]; exact ⟨fun h => Set.subsingleton_of_image hv _ h, fun h => h.image _⟩
    refine Iff.trans ?_ (sum_field J (val ∘ γ) x).symm
    rw [this]; split_ifs with h <;> simp [h]

theorem closesVec {L F : Type*} [Field F] : Closes I (twoMasks (id : (L → F) → L → F)) closeVec := by
  classical
  refine ⟨⟨.inl _ _, by simp⟩, fun J γ _ =>
    ⟨⟨⟨fun u l => if ((· l) '' (γ '' J)).Subsingleton then 0 else u l, by ext; simp⟩,
      fun a b => by ext; simp only [Pi.add_apply]; split_ifs <;> simp⟩, fun s u => ?_, fun x => ?_⟩⟩
  · ext l; simp only [closeVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
  · refine Iff.trans (b := ∀ l, ((fun j => γ j l) '' J).Subsingleton → x l = 0) ?_ ?_
    · simp only [Set.image_image]
      exact ⟨fun ⟨u, e⟩ l h => by rw [← e]; exact if_pos h,
        fun h => ⟨x, funext fun l => ite_eq_right_iff.2 fun c => (h l c).symm⟩⟩
    · simp only [← sum_field J]
      constructor
      · intro h
        choose ν a b using h
        refine ⟨fun j => (fun l => (ν l j).1, fun l => (ν l j).2), ?_, funext fun l => by simpa [Finset.sum_apply] using b l⟩
        ext l
        · simpa [Prod.fst_sum, Finset.sum_apply] using congrArg Prod.fst (a l)
        · simpa [Prod.snd_sum, Finset.sum_apply] using congrArg Prod.snd (a l)
      · rintro ⟨ν, a, rfl⟩ l
        refine ⟨fun j => ((ν j).1 l, (ν j).2 l), ?_, by simp [Finset.sum_apply]⟩
        ext
        · simpa [Prod.fst_sum, Finset.sum_apply] using congrArg (·.1 l) a
        · simpa [Prod.snd_sum, Finset.sum_apply] using congrArg (·.2 l) a

/-! ### Lemma 4

A query is (i, γ_i, g_i). The adversary t is adaptive and unbounded, and p is any property of its output, which may be
its whole view. Sessions are independent, and one session is the case in which sess is constant. -/

variable (sess : I → S) (tied : S → Prop)

/-- The adversary's output when the sampler answers. -/
noncomputable def sampled (close : Set Γ → K → K → K) (u : I → K) (t : Alg (I × Γ × K) K Out) : Out :=
  play (·.1) (sampler sess tied (·.1) (·.2.1) (·.2.2) close u) (fun _ _ z => z) t fun _ => none

omit [Fintype I] in
theorem play_run (O : Q → K) (who : Q → I) (t : Alg Q K Out) :
    ∀ h, play who (fun _ q => O q) (fun _ _ z => z) t h = t.run O := by
  induction t with
  | out o => intro; rfl
  | ask q k ih => intro h; exact ih _ _

theorem masks_one [Fintype K] (t : Alg (I × Γ × K) K Out) (ho : Once (·.1) t ∅) (p : Out → Prop) :
    pr (fun w : zeroSum K sess tied => p (t.run fun (i, _, g) => w.1 i + g)) =
    pr (fun u => p (sampled sess tied close₁ u t)) := by
  simpa only [play_run, sampled, oneMask_apply, twoMasks_apply, id] using masks_general sess tied _ (·.2.1) (·.2.2) _ _ closes₁ (fun _ _ z => z) t ho p

theorem masks_two {F : Type*} [Field F] [Fintype F] (t : Alg (I × F × F) F Out) (ho : Once (·.1) t ∅)
    (p : Out → Prop) :
    pr (fun μ : zeroSum (F × F) sess tied => p (t.run fun (i, γ, g) => (μ.1 i).1 + γ * (μ.1 i).2 + g)) =
    pr (fun u => p (sampled sess tied close₂ u t)) := by
  simpa only [play_run, sampled, oneMask_apply, twoMasks_apply, id] using masks_general sess tied _ (·.2.1) (·.2.2) _ _ (closes₂ id Function.injective_id)
    (fun _ _ z => z) t ho p

theorem masks_vector {L F : Type*} [Fintype L] [DecidableEq L] [Field F] [Fintype F]
    (t : Alg (I × (L → F) × (L → F)) (L → F) Out) (ho : Once (·.1) t ∅) (p : Out → Prop) :
    pr (fun μ : zeroSum ((L → F) × (L → F)) sess tied =>
      p (t.run fun (i, γ, g) => (μ.1 i).1 + γ * (μ.1 i).2 + g)) =
    pr (fun u => p (sampled sess tied closeVec u t)) := by
  simpa only [play_run, sampled, oneMask_apply, twoMasks_apply, id] using masks_general sess tied _ (·.2.1) (·.2.2) _ _ closesVec (fun _ _ z => z) t ho p

#print axioms once_iff
#print axioms masks_one
#print axioms masks_two
#print axioms masks_vector
end MaskedSum
