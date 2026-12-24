import Nunatak.Engine.Keygen.Proof.Coupling.Pair
/-! # Finals, heads and messages in both games -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}

section Slots
variable {y : Ctx G} {T : Table G κ Yb} {k : ℕ} {s : Str64} {v v' : Plain G} {a : Rho × Pair} {N : Party → ModPair}
  {b b' : Body G}
theorem slot₀₁ : BodyRel F c expandA y T k s v v' a N 2 (y.roles 0) (y.roles 1) b b' ↔
    b = .digests (y.coins 0).g ∧ b' = .digests (y.coins 0).g := by simp [BodyRel]
theorem slot₀₂ : BodyRel F c expandA y T k s v v' a N 2 (y.roles 0) (y.roles 2) b b' ↔
    b = .dealt (y.o₂ F c v) (y.levels F c v 0) ∧ b' = .dealt (y.o₂ F c v') (y.levels F c v' 0) := by simp [BodyRel]
theorem slot₁₀ : BodyRel F c expandA y T k s v v' a N 2 (y.roles 1) (y.roles 0) b b' ↔
    b = .digests (y.coins 1).g ∧ b' = .digests (y.coins 1).g := by simp [BodyRel]
theorem slot₁₂ : BodyRel F c expandA y T k s v v' a N 2 (y.roles 1) (y.roles 2) b b' ↔
    b = .signer (y.delta 1) (y.d₁ F c v) (y.levels F c v 1) ∧ b' = .signer (y.delta 1) (y.d₁ F c v') (y.levels F c v' 1) := by
  simp [BodyRel]
theorem slot₂₀ : BodyRel F c expandA y T k s v v' a N 3 (y.roles 2) (y.roles 0) b b' ↔
    ∃ f, b = .digestsFinal (y.coins 2).g f ∧ b' = .digestsFinal (y.coins 2).g f := by simp [BodyRel]
theorem slot₂₁ : BodyRel F c expandA y T k s v v' a N 3 (y.roles 2) (y.roles 1) b b' ↔
    ∃ f, b = .signerFinal (y.delta 2) (y.d₂ F c v) (y.levels F c v 2) f ∧
      b' = .signerFinal (y.delta 2) (y.d₂ F c v') (y.levels F c v' 2) f := by simp [BodyRel]
theorem slot_final {ρ : ℕ} {j i : Party} (h : ρ = 3 ∧ j ≠ y.roles 2 ∨ 4 ≤ ρ) (f : Final G) :
    BodyRel F c expandA y T k s v v' a N ρ j i (.final f) (.final f) := by
  unfold BodyRel
  rw [if_neg (by omega), if_neg (by rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h.2 h2, by omega])]
  exact ⟨rfl, fun _ => ⟨by simp [rhoIn], by simp [tIn]⟩⟩
end Slots

variable [Fintype Yb] [Nonempty Yb] {x : ℕ → Ctx G} {E : Env G} {T T₀ : Table G κ Yb} {N : Party → ModPair} {i : Party}
  {st st' : PState G κ} {val val' : Party → Plain G}
variable (hE : 2 ^ 16 < Fintype.card G.E)
include hE

omit hE [Fintype Yb] [Nonempty Yb] in
theorem Twin.known (t : Twin F c expandA x E N T i st val st' val') {K : Piece} (h : (x E.k).lacker K ≠ i)
    (hc : (x E.k).lacker K ≠ c) : A.at' st' val' K = A.at' st val K := by
  rw [t.at₁ h, t.at₂ h, rcd_known _ hc]
theorem J.final₁_eq (t : Twin F c expandA x E N T i st val st' val') (q : Fin 3) (h : (x E.k).lacker (PState.firstPair q) ≠ i)
    (hc : (x E.k).lacker (PState.firstPair q) ≠ c) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) :
    J F c x E T₀ (A.final₁ st val q u l₁ g) (A.final₁ st' val' q u l₁ g) fun a b _ => a = b := by
  unfold A.final₁ A.streamOf; rw [t.known h hc]
  exact (J.coins_eq hE t.loc t.loc' g).bind fun _ _ _ _ e => J.pure fun _ _ => by rw [e]
theorem J.final₂_eq (t : Twin F c expandA x E N T i st val st' val') (q : Fin 3)
    (h : (x E.k).lacker (PState.secondPair q) ≠ i) (hc : (x E.k).lacker (PState.secondPair q) ≠ c) (w l₂ : ℕ → Fq)
    (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    J F c x E T₀ (A.final₂ st val q w l₂ δ stmt lv) (A.final₂ st' val' q w l₂ δ stmt lv) fun a b _ => a = b := by
  unfold A.final₂ A.pvOf; rw [t.known h hc]
  refine (J.digests_eq hE t.loc t.loc' hc ..).bind fun _ _ _ _ e => ?_
  subst e
  exact (J.coins_eq hE t.loc t.loc' _).bind fun _ _ _ _ e => J.pure fun _ _ => by rw [e]

variable (S : Side F c x E i) (t : Twin F c expandA x E N T i st val st' val')
include S t

theorem JO.dealerFinal₁ (r : i = (x E.k).roles 0) :
    JO F c x E T₀ (A.dealerFinal₁ st val) (A.dealerFinal₁ st' val') fun a b _ => a = b := by
  subst r
  unfold A.dealerFinal₁; rw [t.loc.roles, t.loc'.roles]
  rcases cases₀ S.ne with ⟨hc, -⟩ | ⟨hc, hh⟩
  · have e := t.known (K := 0) (by simp) (by simp [hc])
    rw [t.got_c hc.symm, e]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact JO.lift' (J.final₁_eq hE t 1 (by simp [PState.firstPair]) (by simp [hc, PState.firstPair]) ..)
  · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨rfl, rfl⟩ := slot₁₀.1 hb
    rw [t.at₁ (K := 0) (by simp), t.at₂ (K := 0) (by simp)]
    exact JO.lift' (J.final₁ hE t.loc t.loc' (q := 1) ⟨by simp [hc], hs.symm⟩ (congrArg (·.proof 1) (t.at₁ (K := 0) (by simp)))
      (congrArg (·.proof 1) (t.at₂ (K := 0) (by simp))) hc.symm)
theorem JO.dealerFinal₂ (r : i = (x E.k).roles 0) :
    JO F c x E T₀ (A.dealerFinal₂ st val) (A.dealerFinal₂ st' val') fun a b _ => a = b := by
  obtain ⟨e₁, e₂⟩ := t.dealtD S.ne r
  subst r
  unfold A.dealerFinal₂; rw [t.loc.roles, t.loc'.roles, e₁, e₂]
  rcases cases₀ S.ne with ⟨hc, hh⟩ | ⟨hc, -⟩
  · rcases t.got_h hh 3 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨f, rfl, rfl⟩ := slot₂₀.1 hb
    rw [t.at₁ (K := 1) (by simp), t.at₂ (K := 1) (by simp)]
    exact JO.lift' (J.final₁ hE t.loc t.loc' (q := 2) ⟨by simp [hc], hs.symm⟩ (congrArg (·.proof 2) (t.at₁ (K := 1) (by simp)))
      (congrArg (·.proof 2) (t.at₂ (K := 1) (by simp))) hc.symm)
  · have e := t.known (K := 1) (by simp) (by simp [hc])
    refine JO.with_match fun m => ?_
    rw [t.got_c hc.symm, e, ← Sum.inl.inj (m.second 0 S.ne hc.symm).1]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact JO.lift' (J.final₁_eq hE t 2 (by simp [PState.firstPair]) (by simp [hc, PState.firstPair]) ..)
theorem JO.firstFinal₀ (r : i = (x E.k).roles 1) :
    JO F c x E T₀ (A.firstFinal₀ st val) (A.firstFinal₀ st' val') fun a b _ => a = b := by
  subst r
  unfold A.firstFinal₀; rw [t.loc.roles, t.loc'.roles]
  rcases cases₁ S.ne with ⟨hc, -⟩ | ⟨hc, hh⟩
  · have e := t.known (K := 0) (by simp) (by simp [hc])
    rw [t.got_c hc.symm, e]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact JO.lift' (J.final₁_eq hE t 0 (by simp [PState.firstPair]) (by simp [hc, PState.firstPair]) ..)
  · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨rfl, rfl⟩ := slot₀₁.1 hb
    rw [t.at₁ (K := 0) (by simp), t.at₂ (K := 0) (by simp)]
    exact JO.lift' (J.final₁ hE t.loc t.loc' (q := 0) ⟨by simp [hc], hs.symm⟩ (congrArg (·.proof 0) (t.at₁ (K := 0) (by simp)))
      (congrArg (·.proof 0) (t.at₂ (K := 0) (by simp))) hc.symm)
theorem JO.firstFinal₂ (r : i = (x E.k).roles 1) :
    JO F c x E T₀ (A.firstFinal₂ st val) (A.firstFinal₂ st' val') fun a b _ => a = b := by
  subst r
  unfold A.firstFinal₂; rw [t.loc.roles, t.loc'.roles]
  rcases cases₁ S.ne with ⟨hc, hh⟩ | ⟨hc, -⟩
  · rcases t.got_h hh 3 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨f, rfl, rfl⟩ := slot₂₁.1 hb
    rw [t.at₁ (K := 2) (by simp), t.at₂ (K := 2) (by simp)]
    exact JO.lift' (J.final₂ hE t.loc t.loc' (q := 2) ⟨by simp [hc], hs.symm⟩ (fun h => absurd hc.symm h)
      (congrArg (·.proof 2 0) (t.at₁ (K := 2) (by simp))) (congrArg (·.proof 2 0) (t.at₂ (K := 2) (by simp))) hc.symm)
  · have e := t.known (K := 2) (by simp) (by simp [hc])
    rw [t.got_c hc.symm, e]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact JO.lift' (J.final₂_eq hE t 2 (by simp [PState.secondPair]) (by simp [hc, PState.secondPair]) ..)
theorem JO.secondFinal₁ (r : i = (x E.k).roles 2) :
    JO F c x E T₀ (A.secondFinal₁ st val) (A.secondFinal₁ st' val') fun a b _ => a = b ∧ (A.dOneAtE₂ st).isSome := by
  subst r
  unfold A.secondFinal₁ A.dOneAtE₂; rw [t.loc.roles, t.loc'.roles]
  rcases cases₂ S.ne with ⟨hc, hh⟩ | ⟨hc, -⟩
  · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨rfl, rfl⟩ := slot₁₂.1 hb
    rw [t.at₁ (K := 2) (by simp), t.at₂ (K := 2) (by simp)]
    exact (JO.lift' (J.final₂ hE t.loc t.loc' (q := 1) ⟨by simp [hc], hs.symm⟩ (fun h => absurd hc.symm h)
      (congrArg (·.proof 1 0) (t.at₁ (K := 2) (by simp))) (congrArg (·.proof 1 0) (t.at₂ (K := 2) (by simp)))
      hc.symm)).mono fun _ _ _ _ h => ⟨h, rfl⟩
  · have e := t.known (K := 2) (by simp) (by simp [hc])
    rw [t.got_c hc.symm, e]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact (JO.lift' (J.final₂_eq hE t 1 (by simp [PState.secondPair]) (by simp [hc, PState.secondPair]) ..)).mono
          fun _ _ _ _ h => ⟨h, rfl⟩

omit t S in
/-- The dealer's proof has no digest of the dealing. -/
theorem JO.with_delta {α β : Type} {p : AProg G α} {p' : AProg G β} {Q : α → β → Table G κ Yb → Prop}
    (H : Honest F c (x E.k) E 0) (h : (x E.k).delta 0 = 0 → JO F c x E T₀ p p' Q) : JO F c x E T₀ p p' Q :=
  JO.with_alive fun _ _ j d => h (by obtain ⟨U, -, u⟩ := alive_reads j d H.prover H.sid; exact u.delta)
theorem JO.secondFinal₀ (r : i = (x E.k).roles 2) :
    JO F c x E T₀ (A.secondFinal₀ st val) (A.secondFinal₀ st' val') fun a b _ => a = b ∧ (A.dealtTwoAtE₂ st).isSome := by
  subst r
  unfold A.secondFinal₀ A.dealtTwoAtE₂; rw [t.loc.roles, t.loc'.roles]
  rcases cases₂ S.ne with ⟨hc, -⟩ | ⟨hc, hh⟩
  · have e := t.known (K := 1) (by simp) (by simp [hc])
    rw [t.got_c hc.symm, e]
    generalize st.got _ _ = o
    rcases o with _ | b
    · exact JO.fail
    cases b <;> first
      | exact JO.fail
      | exact (JO.lift' (J.final₂_eq hE t 0 (by simp [PState.secondPair]) (by simp [hc, PState.secondPair]) ..)).mono
          fun _ _ _ _ h => ⟨h, rfl⟩
  · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
    · exact JO.fail
    obtain ⟨rfl, rfl⟩ := slot₀₂.1 hb
    have H : Honest F c (x E.k) E 0 := ⟨by simp [hc], hs.symm⟩
    refine JO.with_delta hE H fun h0 => ?_
    rw [t.at₁ (K := 1) (by simp), t.at₂ (K := 1) (by simp)]
    have := J.final₂ hE (T₀ := T₀) t.loc t.loc' (q := 0) H (fun h => absurd hc.symm h)
      (congrArg (·.proof 0 0) (t.at₁ (K := 1) (by simp))) (congrArg (·.proof 0 0) (t.at₂ (K := 1) (by simp))) hc.symm
    rw [h0] at this
    exact (JO.lift' this).mono fun _ _ _ _ h => ⟨h, rfl⟩

/-! ## Heads -/

omit hE [Fintype Yb] [Nonempty Yb] in
theorem Twin.sentDigests (r : ℕ) {j : Party} (hj : j ≠ i) : A.sentDigests st r j = A.sentDigests st' r j := by
  unfold A.sentDigests
  by_cases hc : j = c
  · rw [t.got_c hc]
  rcases t.got_h (eq_third S.ne hj hc).symm r with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e, e']
  unfold BodyRel at hb
  split_ifs at hb
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := hb; rfl) | (obtain ⟨f, rfl, rfl⟩ := hb; rfl) | (obtain ⟨rfl, -⟩ := hb; rfl)

theorem JO.myDigests (p : Fin 3) (hp : (x E.k).roles p ≠ i)
    (h₂ : i = (x E.k).roles 2 → (A.dealtTwoAtE₂ st).isSome ∧ (A.dOneAtE₂ st).isSome)
    (h₁ : i = (x E.k).roles 1 → p = 2 → (A.dTwoAtE₁ st).isSome) :
    JO F c x E T₀ (A.myDigests st p) (A.myDigests st' p) fun a b _ => a = b := by
  have hs : ∀ r, JO F c x E T₀ (Couple.opt (A.sentDigests st r ((x E.k).roles p)))
      (Couple.opt (A.sentDigests st' r ((x E.k).roles p))) fun a b _ => a = b := fun r =>
    (JO.opt_eq (t.sentDigests S r hp)).mono fun _ _ _ _ h => h.1
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  have hr := t.role; have hr' := t.role'
  rw [Equiv.symm_apply_apply] at hr hr'
  have hne : p ≠ ri := fun e => hp (congrArg _ e)
  rcases role_cases p with rfl | rfl | rfl <;> simp only [A.myDigests, hr, hr', t.loc.roles, t.loc'.roles] <;> split_ifs with h
  · exact hs 2
  · obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
    have h0 := (h₂ rfl).1
    unfold A.dealtTwoAtE₂ at h0; unfold A.madeDigests; rw [t.loc.roles] at h0
    rcases cases₂ S.ne with ⟨hc, -⟩ | ⟨hc, hh⟩
    · rw [t.got_c hc.symm]; split at h0
      · rename_i e; rw [e]; exact JO.lift' (J.digests_eq hE t.loc t.loc' (q := 0) (by simp [hc, PState.secondPair]) ..)
      · cases h0
    · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
      · exact JO.fail
      obtain ⟨rfl, rfl⟩ := slot₀₂.1 hb
      have H : Honest F c (x E.k) E 0 := ⟨by simp [hc], hs.symm⟩
      refine JO.with_delta hE H fun h0 => ?_
      have := J.digests hE (T₀ := T₀) t.loc t.loc' (q := 0) H (fun h => absurd hc.symm h)
      rw [h0] at this
      exact JO.lift' (this.mono fun _ _ _ _ h => h.1.trans h.2.symm)
  · exact hs 2
  · obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
    have h0 := (h₂ rfl).2
    unfold A.dOneAtE₂ at h0; unfold A.madeDigests; rw [t.loc.roles] at h0
    rcases cases₂ S.ne with ⟨hc, hh⟩ | ⟨hc, -⟩
    · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
      · exact JO.fail
      obtain ⟨rfl, rfl⟩ := slot₁₂.1 hb
      exact JO.lift' ((J.digests hE t.loc t.loc' (q := 1) ⟨by simp [hc], hs.symm⟩ (fun h => absurd hc.symm h)).mono
        fun _ _ _ _ h => h.1.trans h.2.symm)
    · rw [t.got_c hc.symm]; split at h0
      · rename_i e; rw [e]; exact JO.lift' (J.digests_eq hE t.loc t.loc' (q := 1) (by simp [hc, PState.secondPair]) ..)
      · cases h0
  · exact hs 3
  · obtain rfl : ri = 1 := by rcases role_cases ri with e | e | e <;> simp_all
    have h0 := h₁ rfl rfl
    unfold A.dTwoAtE₁ at h0; unfold A.madeDigests; rw [t.loc.roles] at h0
    rcases cases₁ S.ne with ⟨hc, hh⟩ | ⟨hc, -⟩
    · rcases t.got_h hh 3 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e, e']
      · exact JO.fail
      obtain ⟨f, rfl, rfl⟩ := slot₂₁.1 hb
      exact JO.lift' ((J.digests hE t.loc t.loc' (q := 2) ⟨by simp [hc], hs.symm⟩ (fun h => absurd hc.symm h)).mono
        fun _ _ _ _ h => h.1.trans h.2.symm)
    · rw [t.got_c hc.symm]; split at h0
      · rename_i e; rw [e]; exact JO.lift' (J.digests_eq hE t.loc t.loc' (q := 2) (by simp [hc, PState.secondPair]) ..)
      · cases h0

/-- The bodies that a party needs in order to make the digests of the proof whose final a message of round `r` carries. -/
def Shaped (y : Ctx G) (i : Party) (st : PState G κ) (r : ℕ) : Prop :=
  (r = 3 → i = y.roles 2 → (A.dealtTwoAtE₂ st).isSome ∧ (A.dOneAtE₂ st).isSome) ∧
    (r = 4 → i = y.roles 1 → (A.dTwoAtE₁ st).isSome)

omit hE S t [Fintype Yb] [Nonempty Yb] in
theorem heads_eq (st : PState G κ) (val : Party → Plain G) (r : ℕ) (a b : Role) : A.heads st val r a b =
    (if a = 0 then pure none else some <$> A.delta st val a) >>= fun δ =>
      (finalOf r a b).elim (pure none) (fun p => some <$> A.myDigests st p) >>= fun g => pure (δ, g) := by
  unfold A.heads; cases finalOf r a b <;> split_ifs <;> rfl

theorem JO.heads (r : ℕ) {a b : Role} (hab : a ≠ b) (hi : (x E.k).roles a = i ∨ (x E.k).roles b = i)
    (sh : Shaped (x E.k) i st r) : JO F c x E T₀ (A.heads st val r a b) (A.heads st' val' r a b) fun a b _ => a = b := by
  rw [heads_eq, heads_eq]
  refine JO.bind (Q := fun a b _ => a = b) ?_ fun _ _ _ _ e => JO.bind (Q := fun a b _ => a = b) ?_
    fun _ _ _ _ e' => JO.pure fun _ _ => by rw [e, e']
  · split_ifs with h
    · exact JO.pure fun _ _ => rfl
    · exact JO.map ((JO.delta hE S t h fun h1 => ((role_cases a).resolve_left h).resolve_left h1).mono fun _ _ _ _ e => by rw [e]) fun _ _ _ _ _ h => h
  · rcases e' : finalOf r a b with _ | p
    · exact JO.pure fun _ _ => rfl
    have hf : (r = 3 ∨ r = 4) ∧ (r = 3 → p ≠ 2) ∧ (r = 4 → a ≠ 2 ∧ b ≠ 2) ∧ p ≠ a ∧ p ≠ b := by
      unfold finalOf at e'; split_ifs at e' with h1 h2 h3 <;> cases e'
      · exact ⟨Or.inl h1.1, fun _ => by decide, by omega, h1.2.1.symm, h1.2.2.symm⟩
      · refine ⟨Or.inl h2.1, fun _ => by decide, by omega, ?_⟩
        have := h2.2; simp only [h2.1, true_and] at h1; clear hi h2; revert a b; decide
      · exact ⟨Or.inr h3.1, by omega, fun _ => h3.2, h3.2.1.symm, h3.2.2.symm⟩
    refine JO.map ((JO.myDigests hE S t p ?_ (fun h => ?_) fun h hp => ?_).mono fun _ _ _ _ e => by rw [e])
      fun _ _ _ _ _ h => h
    · rcases hi with rfl | rfl <;> simp [hf.2.2.2.1, hf.2.2.2.2]
    · rcases hf.1 with h3 | h4
      · exact sh.1 h3 h
      · exfalso; have := hf.2.2.1 h4; rcases hi with hi | hi <;> rw [h] at hi <;> simp_all
    · exact sh.2 (hf.1.resolve_left fun h3 => hf.2.1 h3 hp) h

/-! ## Taking and sending messages -/

omit hE S t in
variable (F c expandA) in
/-- The messages of round `ρ` from honest party `j` to honest party `i`, in the two games. -/
def MsgRel (y : Ctx G) (T : Table G κ Yb) (k : ℕ) (s : Str64) (v v' : Plain G) (a : Rho × Pair) (N : Party → ModPair) (ρ : ℕ)
    (j i : Party) (m m' : Msg G κ) : Prop :=
  ∃ hd b b', m = .body hd b ∧ m' = .body hd b' ∧ BodyRel F c expandA y T k s v v' a N ρ j i b b'
omit hE S t in
variable (F c expandA x E N) in
/-- The inputs of honest party `i` that hold the messages of round `r`, in the two games. -/
structure InRel (T : Table G κ Yb) (i : Party) (r : ℕ) (ib ib' : Outbox G κ) : Prop where
  other : ∀ j, j ≠ third i c → ib j = ib' j
  honest : Option.Rel (fun m m' => (x E.k).sid (third i c) = E.s ∧
    MsgRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N r (third i c) i m m') (ib (third i c)) (ib' (third i c))
omit hE S t in
theorem InRel.mono {U : Table G κ Yb} {r : ℕ} {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i r ib ib')
    (e : Extends T U) : InRel F c expandA x E N U i r ib ib' :=
  ⟨h.other, optRel_mono h.honest fun _ _ ⟨a, hd, b, b', e1, e2, e3⟩ => ⟨a, hd, b, b', e1, e2, e3.mono e⟩⟩
omit hE S in
theorem InRel.expects {r : ℕ} {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T₀ i r ib ib') (js : List Party) :
    A.Expects st ib js ↔ A.Expects st' ib' js := by
  unfold A.Expects; rw [t.me, t.me']
  refine forall_congr' fun j => imp_congr_right fun _ => iff_congr ?_ Iff.rfl
  by_cases e : j = third i c
  · subst e; have := h.honest
    generalize ib (third i c) = o at *; generalize ib' (third i c) = o' at *
    cases this <;> simp
  · rw [h.other j e]

theorem JO.take {r : ℕ} {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i r ib ib') {j : Party} (hj : j ≠ i)
    (sh : ∀ b, Shaped (x E.k) i (st.keep r j b) r) :
    JO F c x E T₀ (A.take st val r j ib) (A.take st' val' r j ib') fun a a' _ =>
      a.2 = st.keep r j a.1 ∧ Twin F c expandA x E N T i a.2 val a'.2 val' ∧
        (∀ kd, A.finalIn a.1 kd = A.finalIn a'.1 kd) ∧ a'.2 = st'.keep r j a'.1 := by
  have key : ∀ hd b b', Twin F c expandA x E N T i (st.keep r j b) val (st'.keep r j b') val' →
      ((∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2) ↔ ∀ lv, b'.levels = some lv → LevelsFit lv.1 lv.2) →
      (∀ kd, A.finalIn b kd = A.finalIn b' kd) → ib j = some (.body hd b) → ib' j = some (.body hd b') →
      JO F c x E T₀ (A.take st val r j ib) (A.take st' val' r j ib') fun a a' _ =>
      a.2 = st.keep r j a.1 ∧ Twin F c expandA x E N T i a.2 val a'.2 val' ∧
        (∀ kd, A.finalIn a.1 kd = A.finalIn a'.1 kd) ∧ a'.2 = st'.keep r j a'.1 := by
    intro hd b b' t' hl hf e e'
    unfold A.take; rw [e, e', t.role, t.role', t.loc.roles, t.loc'.roles]
    refine (JO.check hl).bind fun _ _ _ _ _ => ?_
    refine (JO.heads hE S t' r (fun e => hj ((x E.k).roles.symm.injective e)) (Or.inr (by simp)) (sh b)).bind
      fun _ _ _ _ e => ?_
    subst e
    exact (JO.check Iff.rfl).bind fun _ _ _ _ _ => JO.pure fun _ _ => ⟨rfl, t', hf, rfl⟩
  by_cases hh : j = third i c
  · subst hh
    have := h.honest
    rcases e : ib (third i c) with _ | m <;> rcases e' : ib' (third i c) with _ | m' <;> rw [e, e'] at this <;> cases this
    · unfold A.take; rw [e, e']; exact JO.fail
    rename_i hm
    obtain ⟨hs, hd, b, b', rfl, rfl, hb⟩ := hm
    exact key hd b b' (t.keep S.ne (fun e => absurd e (third_ne S.ne).2.1) fun _ => ⟨hs, hb⟩) hb.shared.2.2.2 hb.shared.2.2.1 e e'
  · have e' := (h.other j hh).symm
    rcases e : ib j with _ | _ | _ | ⟨hd, b⟩ <;> rw [e] at e'
    all_goals try (unfold A.take; rw [e, e']; exact JO.fail)
    exact key hd b b (t.keep S.ne (fun _ => rfl) fun e => absurd e hh) Iff.rfl (fun _ => rfl) e e'

omit t in
theorem JO.takeAll {r : ℕ} (hr : 5 ≤ r) {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i r ib ib') (js : List Party)
    (hj : i ∉ js) (t : Twin F c expandA x E N T i st val st' val') :
    JO F c x E T₀ (A.takeAll st val r ib js) (A.takeAll st' val' r ib' js) fun a a' _ =>
      Twin F c expandA x E N T i a val a' val' ∧ ∀ ρ j, ρ ≠ r → a.got ρ j = st.got ρ j ∧ a'.got ρ j = st'.got ρ j := by
  induction js generalizing st st' T₀ with
  | nil => exact JO.pure fun _ _ => ⟨t, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | cons j js ih =>
    unfold A.takeAll; rw [List.foldlM_cons, List.foldlM_cons]
    refine JO.bind (Q := fun a a' _ => Twin F c expandA x E N T i a val a' val' ∧
        ∀ ρ j, ρ ≠ r → a.got ρ j = st.got ρ j ∧ a'.got ρ j = st'.got ρ j)
      ((JO.take hE S t h (fun e => hj (e ▸ List.mem_cons_self)) fun _ => ⟨by omega, by omega⟩).bind
        fun a _ _ _ ⟨e, t', _, e'⟩ => JO.pure fun _ _ => ⟨t', fun ρ j' hρ => by rw [e, e']; simp [PState.keep, hρ]⟩)
      fun _ _ _ _ ⟨t', e⟩ => (ih (fun e => hj (List.mem_cons_of_mem _ e)) t').mono fun _ _ _ _ ⟨t'', e'⟩ =>
        ⟨t'', fun ρ j hρ => ⟨(e' ρ j hρ).1.trans (e ρ j hρ).1, (e' ρ j hρ).2.trans (e ρ j hρ).2⟩⟩

omit hE S t in
variable (F c expandA x E N) in
/-- The messages that honest party `i` sends in round `r`, in the two games. -/
structure OutRel (T : Table G κ Yb) (i : Party) (r : ℕ) (out out' : Outbox G κ) : Prop where
  other : ∀ j, j ≠ third i c → out j = out' j
  honest : Option.Rel (MsgRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N r i (third i c)) (out (third i c))
    (out' (third i c))
omit hE S t in
theorem OutRel.none (T : Table G κ Yb) (r : ℕ) : OutRel F c expandA x E N T i r (fun _ => none) fun _ => none :=
  ⟨fun _ _ => rfl, .none⟩
omit hE S t in
theorem OutRel.mono {U : Table G κ Yb} {r : ℕ} {out out' : Outbox G κ} (h : OutRel F c expandA x E N T i r out out')
    (e : Extends T U) : OutRel F c expandA x E N U i r out out' :=
  ⟨h.other, optRel_mono h.honest fun _ _ ⟨hd, b, b', e1, e2, e3⟩ => ⟨hd, b, b', e1, e2, e3.mono e⟩⟩

omit hE S t in
variable (F c expandA x E N) in
/-- A body that honest party `i` sends in round `r`, in the two games. -/
def SendRel (T : Table G κ Yb) (i : Party) (r : ℕ) (m m' : Party × Body G) : Prop :=
  m.1 = m'.1 ∧ m.1 ≠ i ∧ (m.1 ≠ third i c → m.2 = m'.2) ∧
    (m.1 = third i c → BodyRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N r i (third i c) m.2 m'.2)

theorem JO.sendWith {r : ℕ} (sh : Shaped (x E.k) i st r) {ms ms' : List (Party × Body G)} {U : Table G κ Yb}
    (eU : Extends U T₀) (h : List.Forall₂ (SendRel F c expandA x E N U i r) ms ms') :
    JO F c x E T₀ (A.sendWith st val r ms) (A.sendWith st' val' r ms') fun a a' V => OutRel F c expandA x E N V i r a a' := by
  unfold A.sendWith
  refine JO.bind (JO.mapM (Q := fun (m m' : Party × Msg G κ) _ => m.1 = m'.1 ∧ (m.1 ≠ third i c → m.2 = m'.2) ∧
      (m.1 = third i c → MsgRel F c expandA (x E.k) U E.k E.s E.v E.v' E.a N r i (third i c) m.2 m'.2))
    (fun _ _ _ _ _ h => h) (fun m m' T₁ _ hm => ?_) h) fun hs hs' T₁ e₁ hf => JO.pure fun V eV => ?_
  · obtain ⟨e, ne, e1, e2⟩ := hm
    rw [← e, t.role, t.role', t.loc.roles, t.loc'.roles]
    refine (JO.heads hE S t r (fun e => ne ((x E.k).roles.symm.injective e).symm) (Or.inl (by simp)) sh).bind
      fun hd _ _ _ e' => JO.pure fun _ _ => ?_
    subst e'
    exact ⟨rfl, fun h => by rw [e1 h], fun h => ⟨hd, _, _, rfl, rfl, e2 h⟩⟩
  · have key : ∀ j, Option.Rel (fun m m' => (j ≠ third i c → m = m') ∧ (j = third i c →
        MsgRel F c expandA (x E.k) U E.k E.s E.v E.v' E.a N r i (third i c) m m'))
        ((hs.find? (·.1 = j)).map (·.2)) ((hs'.find? (·.1 = j)).map (·.2)) := fun j => by
      induction hf with
      | nil => exact .none
      | cons a _ ih =>
        rw [List.find?_cons, List.find?_cons, ← a.1]
        split
        · rename_i h; obtain rfl := of_decide_eq_true h; exact .some a.2
        · exact ih
    refine ⟨fun j hj => ?_, optRel_mono (key _) fun _ _ h => ?_⟩
    · have := key j
      generalize (hs.find? (·.1 = j)).map (·.2) = o at *; generalize (hs'.find? (·.1 = j)).map (·.2) = o' at *
      cases this with
      | none => rfl
      | some h => rw [h.1 hj]
    · obtain ⟨hd, b, b', e1, e2, e3⟩ := h.2 rfl
      exact ⟨hd, b, b', e1, e2, e3.mono (eU.trans (e₁.trans eV))⟩

end Nunatak.Engine.Keygen.Couple
