import Nunatak.Engine.Keygen.Proof.Coupling.Finals
/-! # Rounds 2 to 4 in both games -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-! ## Programs that do not stop -/

/-- The program does not stop, and its value meets `P`. -/
def Sure (P : α → Prop) (p : AProg G α) : Prop := Leaves (fun o => ∃ a, o = some a ∧ P a) p.run
namespace Sure
theorem pure {P : α → Prop} {a : α} (h : P a) : Sure (G := G) P (pure a) := ⟨a, rfl, h⟩
theorem bind {p : AProg G α} {f : α → AProg G β} {P : α → Prop} {P' : β → Prop} (hp : Sure P p)
    (hf : ∀ a, P a → Sure P' (f a)) : Sure P' (p >>= f) := by
  unfold Sure; rw [run_bind']
  exact leaves_bind hp fun _ ⟨a, e, h⟩ => by subst e; exact hf a h
theorem lift (p : BProg G α) : Sure (fun _ => True) (lift p) := leaves_bind (leaves_true p) fun a _ => ⟨a, rfl, trivial⟩
theorem map {p : AProg G α} (f : α → β) (hp : Sure (fun _ => True) p) : Sure (fun _ => True) (f <$> p) := by
  rw [← bind_pure_comp]; exact hp.bind fun _ _ => pure trivial
theorem mapM {ι : Type} {f : ι → AProg G α} (h : ∀ i, Sure (fun _ => True) (f i)) (l : List ι) :
    Sure (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact pure trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ _ => ih.bind fun _ _ => pure trivial
theorem sendWith {st : PState G κ} (val : Party → Plain G) {r : ℕ} (hr : r = 2 ∧ st.role ≠ 2 ∨ r = 3 ∧ st.role = 2 ∧
    (A.dealtTwoAtE₂ st).isSome ∧ (A.dOneAtE₂ st).isSome) (ms : List (Party × Body G)) :
    Sure (fun _ => True) (A.sendWith st val r ms) := by
  refine (mapM (fun m => bind (P := fun _ => True) ?_ fun _ _ => pure trivial) ms).bind fun _ _ => pure trivial
  rw [heads_eq]
  refine bind (P := fun _ => True) ?_ fun _ _ => bind (P := fun _ => True) ?_ fun _ _ => pure trivial
  · split_ifs with h
    · exact pure trivial
    refine map _ ?_
    unfold A.delta; rw [if_pos (Or.inr rfl)]
    split_ifs with h1
    · exact lift _
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
        (hr.resolve_left fun e => e.2 (((role_cases _).resolve_left h).resolve_left h1)).2.2.1
      rw [ho]; exact bind (P := fun _ => True) (pure trivial) fun _ _ => lift _
  · rcases hr with ⟨rfl, -⟩ | ⟨rfl, h2, h0, h1⟩
    · exact pure trivial
    unfold A.dealtTwoAtE₂ at h0; unfold A.dOneAtE₂ at h1
    rw [h2]; unfold finalOf
    split_ifs with a b
    · refine map _ ?_
      simp only [A.myDigests, h2]; rw [if_neg (by decide)]; unfold A.madeDigests
      split at h0
      · rename_i e; rw [e]; exact lift _
      · cases h0
    · refine map _ ?_
      simp only [A.myDigests, h2]; rw [if_neg (by decide)]; unfold A.madeDigests
      split at h1
      · rename_i e; rw [e]; exact lift _
      · cases h1
    all_goals simp at b
theorem deal {st : PState G κ} (val : Party → Plain G) (h : st.role ≠ 2) : Sure (fun a => a.2 = st) (deal st val) := by
  unfold Couple.deal; rw [← bind_pure_comp]
  refine bind (P := fun _ => True) ?_ fun _ _ => pure rfl
  split_ifs
  · exact (lift _).bind fun _ _ => sendWith val (Or.inl ⟨rfl, h⟩) _
  · exact (lift _).bind fun _ _ => (lift _).bind fun _ _ => sendWith val (Or.inl ⟨rfl, h⟩) _
end Sure

variable {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat} [Fintype Yb] [Nonempty Yb] {x : ℕ → Ctx G}
  {E : Env G} {T T₀ : Table G κ Yb} {N : Party → ModPair} {i : Party} {st st' : PState G κ} {val val' : Party → Plain G}

omit [Fintype Yb] [Nonempty Yb] in
theorem SendRel.of {r : ℕ} {j : Party} {b b' : Body G} (hj : j ≠ i) (hc : j = c → b = b') (hi : i ≠ c)
    (hh : j ≠ c → BodyRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N r i j b b') :
    SendRel F c expandA x E N T i r (j, b) (j, b') :=
  ⟨rfl, hj, fun h => hc (by by_contra h'; exact h (eq_third hi hj h')), fun h => by
    obtain rfl : j = third i c := h
    exact hh (third_ne hi).2.1⟩

variable (hE : 2 ^ 16 < Fintype.card G.E) (S : Side F c x E i) (t : Twin F c expandA x E N T i st val st' val')
include hE S t

theorem JO.deal (h2 : (x E.k).roles 2 ≠ i) : JO F c x E T₀ (deal st val) (deal st' val')
    fun a a' V => OutRel F c expandA x E N V i 2 a.1 a'.1 := by
  refine JO.map ?_ fun _ _ _ _ e h => h.mono e
  rw [t.role, t.role']
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  refine JO.with_match fun m => ?_
  split_ifs with h
  · subst h
    have H : Honest F c (x E.k) E 0 := ⟨S.ne, S.sid⟩
    refine JO.with_delta hE H fun h0 => ?_
    obtain ⟨e, e'⟩ := t.dealtD S.ne rfl
    have := J.prove hE (T₀ := T₀) t.loc t.loc' H (fun h => S.kf _ h (by simp [PState.secondPair]))
      (congrArg (·.proof 0) (t.at₁ (K := 0) (by simp))) (congrArg (·.proof 0 0) (t.at₁ (K := 1) (by simp)))
      (congrArg (·.proof 0) (t.at₂ (K := 0) (by simp))) (congrArg (·.proof 0 0) (t.at₂ (K := 1) (by simp)))
    rw [h0] at this
    unfold A.dealer₂
    rw [e, e', t.at₁ (K := 0) (by simp), t.at₁ (K := 1) (by simp), t.at₂ (K := 0) (by simp), t.at₂ (K := 1) (by simp),
      t.loc.roles, t.loc'.roles]
    refine (JO.lift' this).bind fun _ _ T₁ _ ⟨e, e'⟩ => ?_
    subst e e'
    refine JO.sendWith hE S t ⟨by omega, by omega⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot₀₁.2 ⟨rfl, rfl⟩) (.cons (SendRel.of (by simp) (fun hc => ?_) S.ne fun _ => slot₀₂.2 ⟨rfl, rfl⟩) .nil))
    obtain ⟨m1, m2, -⟩ := m.second 0 S.ne hc
    rw [Sum.inl.inj m1, m2]
  · obtain rfl : ri = 1 := by rcases role_cases ri with e | e | e <;> simp_all
    have H : Honest F c (x E.k) E 1 := ⟨S.ne, S.sid⟩
    unfold A.first₂ A.dOneAtE₁
    rw [t.at₁ (K := 0) (by simp), t.at₁ (K := 2) (by simp), t.at₂ (K := 0) (by simp), t.at₂ (K := 2) (by simp),
      t.loc.roles, t.loc'.roles]
    refine (JO.lift' (J.held_delta hE (q := 1) t.loc t.loc' (by decide) S)).bind fun _ _ T₁ _ ⟨e, e'⟩ => ?_
    subst e e'
    refine (JO.lift' (J.prove hE t.loc t.loc' H (fun h => S.kf _ h (by simp [PState.secondPair]))
      (congrArg (·.proof 1) (t.at₁ (K := 0) (by simp))) (congrArg (·.proof 1 0) (t.at₁ (K := 2) (by simp)))
      (congrArg (·.proof 1) (t.at₂ (K := 0) (by simp))) (congrArg (·.proof 1 0) (t.at₂ (K := 2) (by simp))))).bind
      fun _ _ T₂ _ ⟨e, e'⟩ => ?_
    subst e e'
    refine JO.sendWith hE S t ⟨by omega, by omega⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot₁₀.2 ⟨rfl, rfl⟩) (.cons (SendRel.of (by simp) (fun hc => ?_) S.ne fun _ => slot₁₂.2 ⟨rfl, rfl⟩) .nil))
    obtain ⟨m1, m2, -⟩ := m.second 1 S.ne hc
    exact (congrArg₂ (Body.signer _) (Sum.inr.inj m1) m2)

omit hE S t [Fintype Yb] [Nonempty Yb] in
theorem keep_other (st : PState G κ) {r ρ : ℕ} (h : ρ ≠ r) (j j' : Party) (b : Body G) :
    (st.keep r j b).got ρ j' = st.got ρ j' := by simp [PState.keep, h]
omit hE S t [Fintype Yb] [Nonempty Yb] in
theorem Shaped.keep {y : Ctx G} {r ρ : ℕ} (h : Shaped y i st ρ) (hr : ρ = 3 → r ≠ 2) (hr' : ρ = 4 → r ≠ 3) (j : Party)
    (b : Body G) : Shaped y i (st.keep r j b) ρ := by
  refine ⟨fun h3 e => ?_, fun h4 e => ?_⟩
  · have := h.1 h3 e; unfold A.dealtTwoAtE₂ A.dOneAtE₂ at *
    rwa [keep_other _ (hr h3).symm, keep_other _ (hr h3).symm]
  · have := h.2 h4 e; unfold A.dTwoAtE₁ at *
    rwa [keep_other _ (hr' h4).symm]

theorem JE.round₃ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 2 ib ib') :
    JE F c x E T₀ (A.round₃ st val ib) (A.round₃ st' val' ib')
      (fun a => c = (x E.k).roles 0 ∧ i = (x E.k).roles 2 ∧ ∃ o, A.dealtTwoAtE₂ a.2 = some o ∧ (x E.k).dealt ≠ some o)
      fun a a' V => OutRel F c expandA x E N V i 3 a.1 a'.1 := by
  unfold A.round₃
  rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h0 h1
  · subst h0
    refine JE.of ((JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_)
    refine (JO.take hE S t h (by simp) fun _ => ⟨by omega, by omega⟩).bind fun a a' _ _ ⟨_, t₁, _⟩ => ?_
    refine (JO.dealerFinal₁ hE S t₁ rfl).bind fun f _ _ _ e => ?_
    subst e
    exact (JO.sendWith hE S t₁ ⟨by simp, by omega⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot_final (by simp) f) .nil)).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  · subst h1
    refine JE.of ((JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_)
    refine (JO.take hE S t h (by simp) fun _ => ⟨by omega, by omega⟩).bind fun a a' _ _ ⟨_, t₁, _⟩ => ?_
    refine (JO.firstFinal₀ hE S t₁ rfl).bind fun f _ _ _ e => ?_
    subst e
    exact (JO.sendWith hE S t₁ ⟨by simp, by omega⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot_final (by simp) f) .nil)).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
  refine JE.bind (JO.check (h.expects t _)) fun _ _ _ _ _ => ?_
  refine JE.bind (JO.take hE S t h (by simp) fun _ => ⟨by omega, by omega⟩) fun a a' _ _ ⟨_, t₁, _⟩ => ?_
  refine JE.bind (JO.take hE S t₁ h (by simp) fun _ => ⟨by omega, by omega⟩) fun b b' _ _ ⟨_, t₂, _⟩ => ?_
  refine JE.bind (JO.secondFinal₀ hE S t₂ rfl) fun f₀ _ _ _ ⟨e, s₀⟩ => ?_
  subst e
  refine JE.bind (JO.secondFinal₁ hE S t₂ rfl) fun f₁ _ T₁ _ ⟨e, s₁⟩ => ?_
  subst e
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 s₀
  by_cases hd : c = (x E.k).roles 0 ∧ (x E.k).dealt ≠ some o
  · refine JE.esc (Sure.bind (P := fun o' => o' = o) (by rw [ho]; exact Sure.pure rfl) fun _ _ => (Sure.lift _).bind
      fun _ _ => (Sure.lift _).bind fun _ _ => (Sure.sendWith val (Or.inr ⟨rfl, by rw [t₂.role]; simp, s₀, s₁⟩) _).bind
      fun _ _ => Sure.pure ⟨hd.1, rfl, o, ho, hd.2⟩)
  have ho₂ : A.dealtTwoAtE₂ b.2 = some ((x E.k).o₂ F c E.v) ∧ A.dealtTwoAtE₂ b'.2 = some ((x E.k).o₂ F c E.v') := by
    rcases cases₂ S.ne with ⟨hc, -⟩ | ⟨hc, hh⟩
    · have e : (x E.k).dealt = some o := by by_contra h'; exact hd ⟨hc, h'⟩
      have : A.dealtTwoAtE₂ b'.2 = A.dealtTwoAtE₂ b.2 := by
        unfold A.dealtTwoAtE₂; rw [t₂.loc.roles, t₂.loc'.roles, t₂.got_c hc.symm]
      rw [this, ho, Ctx.o₂, Ctx.o₂, if_pos hc, if_pos hc, e]; exact ⟨rfl, rfl⟩
    · unfold A.dealtTwoAtE₂ at ho ⊢; rw [t₂.loc.roles] at ho ⊢; rw [t₂.loc'.roles]
      rcases t₂.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', hs, hb⟩ <;> rw [e] at ho ⊢ <;> rw [e']
      · cases ho
      · obtain ⟨rfl, rfl⟩ := slot₀₂.1 hb; exact ⟨rfl, rfl⟩
  refine JE.of (JO.with_match fun m => ?_)
  have H : Honest F c (x E.k) E 2 := ⟨S.ne, S.sid⟩
  rw [ho₂.1, ho₂.2]
  refine (JO.opt (Q := fun o o' => o = (x E.k).o₂ F c E.v ∧ o' = (x E.k).o₂ F c E.v') (.some ⟨rfl, rfl⟩)).bind
    fun _ _ _ _ ⟨⟨e, e'⟩, _⟩ => ?_
  subst e e'
  rw [t₂.at₁ (K := 1) (by simp), t₂.at₁ (K := 2) (by simp), t₂.at₂ (K := 1) (by simp), t₂.at₂ (K := 2) (by simp)]
  refine (JO.lift' (J.held_delta hE (q := 2) t₂.loc t₂.loc' (by decide) S)).bind fun _ _ T₁ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.lift' (J.prove hE t₂.loc t₂.loc' H (fun h => S.kf _ h (by simp [PState.secondPair]))
    (congrArg (·.proof 2) (t₂.at₁ (K := 1) (by simp))) (congrArg (·.proof 2 0) (t₂.at₁ (K := 2) (by simp)))
    (congrArg (·.proof 2) (t₂.at₂ (K := 1) (by simp))) (congrArg (·.proof 2 0) (t₂.at₂ (K := 2) (by simp))))).bind
    fun _ _ T₂ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.sendWith hE S t₂ ⟨fun _ _ => ⟨s₀, s₁⟩, by omega⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
    fun _ => slot₂₀.2 ⟨_, rfl, rfl⟩) (.cons (SendRel.of (by simp) (fun hc => ?_) S.ne fun _ => slot₂₁.2 ⟨_, rfl, rfl⟩)
    .nil))).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  obtain ⟨m1, m2, -⟩ := m.second 2 S.ne hc
  exact (congrArg₂ (fun d l => Body.signerFinal _ d l f₀) (Sum.inr.inj m1) m2)

theorem JO.round₄ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 3 ib ib') (sh : Shaped (x E.k) i st 3) :
    JO F c x E T₀ (A.round₄ st val ib) (A.round₄ st' val' ib') fun a a' V => OutRel F c expandA x E N V i 4 a.1 a'.1 := by
  unfold A.round₄
  rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h0 h1
  · subst h0
    refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
    refine (JO.take hE S t h (by simp) fun _ => ⟨by simp, by omega⟩).bind fun a a' _ _ ⟨_, t₁, hf⟩ => ?_
    refine (JO.opt_eq (hf.1 _)).bind fun f _ _ _ ⟨e, _⟩ => ?_
    subst e
    refine (JO.dealerFinal₁ hE S t₁ rfl).bind fun _ _ _ _ e => ?_
    subst e
    refine (JO.check Iff.rfl).bind fun _ _ _ _ _ => (JO.dealerFinal₂ hE S t₁ rfl).bind fun f _ _ _ e => ?_
    subst e
    exact (JO.sendWith hE S t₁ ⟨by omega, by simp⟩ (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot_final (by simp) f) .nil)).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  · subst h1
    refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
    refine (JO.take hE S t h (by simp) fun _ => ⟨by simp, by omega⟩).bind fun a a' _ _ ⟨ea, t₁, hf⟩ => ?_
    refine (JO.opt_eq (hf.1 _)).bind fun f _ _ _ ⟨e, hs⟩ => ?_
    subst e
    have sh : Shaped (x E.k) ((x E.k).roles 1) a.2 4 := ⟨by omega, fun _ _ => by
      unfold A.dTwoAtE₁; rw [t₁.loc.roles, ea]
      obtain ⟨b, s⟩ := a
      cases b <;> first | (simp [PState.keep]; done) | cases hs⟩
    refine (JO.firstFinal₀ hE S t₁ rfl).bind fun _ _ _ _ e => ?_
    subst e
    refine (JO.check Iff.rfl).bind fun _ _ _ _ _ => (JO.firstFinal₂ hE S t₁ rfl).bind fun f _ _ _ e => ?_
    subst e
    exact (JO.sendWith hE S t₁ sh (Extends.refl _) (.cons (SendRel.of (by simp) (fun _ => rfl) S.ne
      fun _ => slot_final (by simp) f) .nil)).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
  refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
  refine (JO.take hE S t h (by simp) fun _ => sh.keep (by omega) (by omega) _ _).bind fun a a' _ _ ⟨ea, t₁, hf⟩ => ?_
  refine (JO.take hE S t₁ h (by simp) fun _ => ea ▸ (sh.keep (by omega) (by omega) _ _).keep (by omega) (by omega) _ _).bind
    fun b b' _ _ ⟨_, t₂, hf'⟩ => ?_
  refine (JO.opt_eq (hf.1 _)).bind fun f _ _ _ ⟨e, _⟩ => ?_
  subst e
  refine (JO.opt_eq (hf'.1 _)).bind fun f _ _ _ ⟨e, _⟩ => ?_
  subst e
  refine (JO.secondFinal₀ hE S t₂ rfl).bind fun _ _ _ _ ⟨e, _⟩ => ?_
  subst e
  refine (JO.check Iff.rfl).bind fun _ _ _ _ _ => (JO.secondFinal₁ hE S t₂ rfl).bind fun _ _ _ _ ⟨e, _⟩ => ?_
  subst e
  exact (JO.check Iff.rfl).bind fun _ _ _ _ _ => JO.pure fun _ _ => OutRel.none _ _

end Nunatak.Engine.Keygen.Couple
