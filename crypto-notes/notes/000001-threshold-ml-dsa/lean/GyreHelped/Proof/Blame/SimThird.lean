import GyreHelped.Proof.Blame.SimSendBat
import GyreHelped.Proof.Blame.SimInv
/-! # Public blame, simulation: round 3

In round 3 a signer tests the sums of the nonce and of the rounding. The tests read only what `kappa1` keeps, so the true
run and the reduction's decide alike: the signer does nothing, drops, rejects, or sends the mask row. A signer whose view
passes finds the mask opened, so its mask message has the reduction's law. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Third
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- The signer takes the sums of the nonce and of the rounding. -/
def takeTwo (i : Fin N) (M₂ M₃ : Vec 6 Fq) (u : Attempt N r) : Attempt N r := (u.take i .nonce M₂).take i .rounding M₃

theorem chalOf_takeTwo (u : Attempt N r) (i j : Fin N) (M₂ M₃ : Vec 6 Fq) :
    (takeTwo i M₂ M₃ u).chalOf Γ j = u.chalOf Γ j := by
  unfold takeTwo Attempt.chalOf
  rw [take_took, take_took]
  simp only [reduceCtorEq, and_false, if_false]
  rfl

theorem kBat_takeTwo (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) (a : ℕ) (i : Fin N) (M₂ M₃ : Vec 6 Fq) :
    kBat Γ sh (modA a (takeTwo i M₂ M₃) B) Xb = (kBat Γ sh B Xb).map (modA a (takeTwo i M₂ M₃)) :=
  kBat_modA Γ sh a _ B _ fun B' u X => kAtt_map Γ (takeTwo i M₂ M₃) B' u X
    (rowDraw_congr Γ B' rfl rfl rfl rfl fun j => chalOf_takeTwo Γ u i j M₂ M₃) fun _ => rfl

theorem modA_modA (a : ℕ) (g g' : Attempt N r → Attempt N r) (B : Batch N r) :
    modA a g' (modA a g B) = modA a (g' ∘ g) B := by
  unfold modA
  simp only [List.modify_modify_eq]

theorem modA_get {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) (g : Attempt N r → Attempt N r) :
    (modA a g B).attempts[a]? = some (g t) := by
  simp [modA, ha]

/-- **Round 3 with a view that passes**: the signer sends the mask row. -/
theorem batchOK_third_sends (hN : N < q) (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r}
    (hb : z.1[b]? = some B) {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t)
    (hA : AttH Γ s₁ B.S t (z.2.1 (b, a)) (z.2.2 (b, a))) {i : Fin N} {s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E₁ : Vec 6 Fq} {s₂' s₃' : Vec 6 Fq × Tag r} (hu : t.under i = some β) (hE : t.took i .digits = some E₁)
    (hr₂ : received B t .nonce i s₂ = some s₂') (hr₃ : received B t .rounding i s₃ = some s₃')
    (hc : B.cert (some i) = none ∧ t.took i .nonce = none)
    (hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1 ∧
      z.2.2 (b, a) .nonce = some s₂'.1 ∧ z.2.2 (b, a) .rounding = some s₃'.1)
    (hv : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E₁ s₂'.1 s₃'.1)) :
    BatchOK1 H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) z b B := by
  have hbl : b < z.1.length := (List.getElem?_eq_some_iff.1 hb).1
  have hi : i ∈ B.S \ Γ.C := hA.under i (by simp [hu])
  have hs : t.sent i .mask = none := by
    by_contra h
    have := hA.sentMask i (Option.isSome_iff_ne_none.2 h)
    rw [hc.2] at this; cases this
  have ho : z.2.2 (b, a) .mask = some (z.2.1 (b, a) .mask) := hA.mask_open hE hp.2.2.1 hp.2.2.2 hv
  -- the reduction's step
  have eH : hostH H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) z =
      (hLaw Γ B (takeTwo i s₂'.1 s₃'.1 t) i .mask (t.chalOf Γ i) (z.2.1 (b, a) .mask)).map fun m =>
        (Step.sends [m], z.1.set b (modA a (·.send i .mask m) (modA a (takeTwo i s₂'.1 s₃'.1) B)), z.2) := by
    have hs := law_hEngine_send Γ sh Γ.a.2 s₁ (b, a) B (takeTwo i s₂'.1 s₃'.1 t) i .mask β.msg (t.chalOf Γ i) z.2
    simp only [openRow, ite_self, ho, Option.getD_some] at hs
    unfold hostH
    simp only [parties, find_at hb, ha, Option.map_some, hu, hE, hr₂, hr₃]
    rw [if_pos hc, if_pos (by exact hp), if_pos (by exact hv)]
    refine (LowerBounds.Exact.law_bind _ _).trans ?_
    refine (congrArg (PMF.bind · _) hs).trans ?_
    rw [PMF.bind_map]
    refine congrArg _ (funext fun m => ?_)
    refine (LowerBounds.Exact.law_pure _).trans ?_
    show PMF.pure _ = PMF.pure (Step.sends [m], z.1.set b (modA a (·.send i .mask m) (modA a (takeTwo i s₂'.1 s₃'.1) B)), z.2)
    rw [modA_modA, ← put_eq_modA ha]
    rfl
  -- the true step
  have eO : ∀ B' ∈ (kBat Γ sh B (rowsOfB z b)).support,
      (hostO H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) (z.1.set b B', z.2)).map
        (fun q => (q.1, (q.2.1[b]?.getD B', q.2.2))) =
      PMF.pure (Step.sends [message (modA a (takeTwo i s₂'.1 s₃'.1) B') ((modA a (takeTwo i s₂'.1 s₃'.1) B').attempts[a]?.getD
          (takeTwo i s₂'.1 s₃'.1 t)) i .mask (t.chalOf Γ i)],
        modA a (·.send i .mask (message (modA a (takeTwo i s₂'.1 s₃'.1) B')
          ((modA a (takeTwo i s₂'.1 s₃'.1) B').attempts[a]?.getD (takeTwo i s₂'.1 s₃'.1 t)) i .mask (t.chalOf Γ i)))
          (modA a (takeTwo i s₂'.1 s₃'.1) B'), z.2) := fun B' hB' => by
    have h := kBat_same Γ sh B' hB'
    obtain ⟨t', ha', h'⟩ := h.get ha
    have hst : (z.1.set b B')[b]? = some B' := List.getElem?_set_self hbl
    have e : hostO H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) (z.1.set b B', z.2) =
        PMF.pure (Step.sends [message B' (takeTwo i s₂'.1 s₃'.1 t') i .mask (t.chalOf Γ i)], (z.1.set b B').set b
          (B'.put a ((takeTwo i s₂'.1 s₃'.1 t').send i .mask (message B' (takeTwo i s₂'.1 s₃'.1 t') i .mask (t.chalOf Γ i)))),
          z.2) := by
      unfold hostO
      simp only [parties, find_at hst, ha', Option.map_some, show t'.under i = some β by rw [h'.2.2.2.2.1]; exact hu,
        show t'.took i .digits = some E₁ by rw [h'.2.2.2.2.2.2.1]; exact hE,
        show received B' t' .nonce i s₂ = some s₂' by rw [received_same h h']; exact hr₂,
        show received B' t' .rounding i s₃ = some s₃' by rw [received_same h h']; exact hr₃]
      rw [if_pos (show B'.cert (some i) = none ∧ t'.took i .nonce = none by
          rw [h.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.1]; exact hc), h'.chalOf,
        if_pos (by rw [sumTag_same h h', sumTag_same h h']; exact hp),
        if_pos (by exact (show Passes t'.d Γ.t (t.chalOf Γ i) (Γ.view t'.d (t.chalOf Γ i) E₁ s₂'.1 s₃'.1) by
          rw [h'.1]; exact hv))]
      simp only [oEngine, openRow, ite_self]
      exact LowerBounds.Exact.law_pure _
    rw [e, PMF.pure_map, modA_get ha', modA_modA]
    simp only [set_get hst, Option.getD_some]
    exact congrArg (fun B'' => PMF.pure (_, B'', z.2)) (put_eq_modA ha' ((fun u : Attempt N r => u.send i .mask
      (message B' (takeTwo i s₂'.1 s₃'.1 t') i .mask (t.chalOf Γ i))) ∘ takeTwo i s₂'.1 s₃'.1))
  unfold BatchOK1
  rw [bind_congr_supp _ eO, eH, PMF.bind_map]
  refine ext_mean fun F => ?_
  simp only [mean_bind, mean_map, mean_pure, Function.comp_apply, set_get hb, Option.getD_some]
  have key := kBat_send_hLaw Γ sh hN (Xb := rowsOfB z b) (modA_get ha (takeTwo i s₂'.1 s₃'.1))
    (B := modA a (takeTwo i s₂'.1 s₃'.1) B) hi (row := .mask) hs (c := t.chalOf Γ i) (by simp [rowChal])
    (Xo := z.2.1 (b, a) .mask) (fun _ => ⟨fun _ _ => by simp [rowChal], by
      simp only [rowChal, reduceCtorEq, if_false, zero_scale, smul_zero, toRow_zero, add_zero]; rfl⟩)
    fun m B'' => F (Step.sends [m], B'', z.2)
  rw [kBat_takeTwo, mean_map] at key
  exact key

/-- **Round 3 is shared at its batch.** -/
theorem batchOK_third (hN : N < q) (z : State N r × (Hidden × Opened)) (hz : InvH Γ sh s₁ z) {b : ℕ} {B : Batch N r}
    (hb : z.1[b]? = some B) (a : ℕ) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) :
    BatchOK1 H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
    by_cases hact : ∃ β E₁ s₂' s₃', t.under i = some β ∧ t.took i .digits = some E₁ ∧
        received B t .nonce i s₂ = some s₂' ∧ received B t .rounding i s₃ = some s₃' ∧
        B.cert (some i) = none ∧ t.took i .nonce = none
    · obtain ⟨β, E₁, s₂', s₃', hu, hE, hr₂, hr₃, hc⟩ := hact
      have same : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' → t'.under i = some β ∧ t'.took i .digits = some E₁ ∧
          received B' t' .nonce i s₂ = some s₂' ∧ received B' t' .rounding i s₃ = some s₃' ∧
          (B'.cert (some i) = none ∧ t'.took i .nonce = none) := fun B' t' h h' =>
        ⟨by rw [h'.2.2.2.2.1]; exact hu, by rw [h'.2.2.2.2.2.2.1]; exact hE, by rw [received_same h h']; exact hr₂,
          by rw [received_same h h']; exact hr₃, by rw [h.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.1]; exact hc⟩
      by_cases hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧
          s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1 ∧
          z.2.2 (b, a) .nonce = some s₂'.1 ∧ z.2.2 (b, a) .rounding = some s₃'.1
      · by_cases hv : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E₁ s₂'.1 s₃'.1)
        · exact batchOK_third_sends H expandA Γ sh s₁ hN z hb ha ((hz.1 b B hb).att a t ha) hu hE hr₂ hr₃ hc hp hv
        · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.rejects (modA a (takeTwo i s₂'.1 s₃'.1))
            (fun up E hacc st B' hst h => ?_) (kBat_takeTwo Γ sh B _ a i s₂'.1 s₃'.1)
          obtain ⟨t', ha', h'⟩ := h.get ha
          obtain ⟨hu', hE', hr₂', hr₃', hc'⟩ := same B' t' h h'
          refine ⟨_, ?_, set_get hst _⟩
          simp only [parties, find_at hst, ha', Option.map_some, hu', hE', hr₂', hr₃']
          rw [if_pos hc', h'.chalOf, if_pos (by rw [sumTag_same h h', sumTag_same h h', hacc, hacc]; exact hp),
            if_neg (by exact (show ¬ Passes t'.d Γ.t (t.chalOf Γ i) (Γ.view t'.d (t.chalOf Γ i) E₁ s₂'.1 s₃'.1) by
              rw [h'.1]; exact hv)), ← put_eq_modA ha']
          rfl
      · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb
          (Step.opens (B.sg i).key (B.sg i).keyPads (B.attempts.map fun t => (t.sg i).pads))
          (fun B' => { B' with cert := update B'.cert (some i) (some (if s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 then .sum b a .rounding 0 i s₃'.1 s₃'.2 else .sum b a .nonce (t.chalOf Γ i) i s₂'.1 s₂'.2)) })
          (fun up E hacc st B' hst h => ?_)
          (kBat_field Γ sh (fun B' => { B' with cert := update B'.cert (some i) (some (if s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 then .sum b a .rounding 0 i s₃'.1 s₃'.2 else .sum b a .nonce (t.chalOf Γ i) i s₂'.1 s₂'.2)) })
            B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
        obtain ⟨t', ha', h'⟩ := h.get ha
        obtain ⟨hu', hE', hr₂', hr₃', hc'⟩ := same B' t' h h'
        refine ⟨_, ?_, set_get hst _⟩
        simp only [parties, find_at hst, ha', Option.map_some, hu', hE', hr₂', hr₃']
        rw [if_pos hc', h'.chalOf, if_neg (by rw [sumTag_same h h', sumTag_same h h', hacc, hacc]; exact hp),
          sumTag_same h h']
        simp only [drop]
        rw [(h.2.2.2.2.2.2.2.2.1 i).1, (h.2.2.2.2.2.2.2.2.1 i).2,
          forall₂_map_eq h.2.2.2.2.2.2.2.2.2.2 (f := fun t => (t.sg i).pads) (g := fun t => (t.sg i).pads)
            fun x y hxy => hxy.2.2.2.2.2.2.2.2.1 i]
    · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
        (kBat_id Γ sh B _)
      obtain ⟨t', ha', h'⟩ := h.get ha
      simp only [parties, find_at hst, ha', Option.map_some]
      split
      · rename_i β E₁ s₂' s₃' hu hE hr₂ hr₃
        rw [if_neg fun g => hact ⟨β, E₁, s₂', s₃', by rw [← h'.2.2.2.2.1]; exact hu,
          by rw [← h'.2.2.2.2.2.2.1]; exact hE, by rw [← received_same h h']; exact hr₂,
          by rw [← received_same h h']; exact hr₃, by rw [← h.2.2.2.2.2.2.2.1, ← h'.2.2.2.2.2.2.1]; exact g⟩]
      · rfl
end Third

end GyreHelped.Blame
