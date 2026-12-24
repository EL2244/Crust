import Nunatak.Engine.Keygen.Proof.Coupling.Open
/-! # The steps from round 5 on, in both games -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}
  {x : ℕ → Ctx G} {E : Env G} {T T₀ : Table G κ Yb} {N : Party → ModPair} {i : Party} {st st' : PState G κ}
  {val val' : Party → Plain G} {ext : Over}

theorem SendRel.mono {U : Table G κ Yb} {r : ℕ} {m m' : Party × Body G} (h : SendRel F c expandA x E N T i r m m')
    (e : Extends T U) : SendRel F c expandA x E N U i r m m' := ⟨h.1, h.2.1, h.2.2.1, fun e' => (h.2.2.2 e').mono e⟩
theorem SendRel.late {r : ℕ} (hr : 4 ≤ r) {j : Party} (hj : j ≠ i) {b : Body G}
    (h : j = third i c → Opened F c expandA (x E.k) T E.k E.s E.a N i j b) : SendRel F c expandA x E N T i r (j, b) (j, b) :=
  ⟨rfl, hj, fun _ => rfl, fun e => by
    obtain rfl : j = third i c := e
    unfold BodyRel; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, fun _ => h rfl⟩⟩
theorem forall₂_self {l : List Party} (h : ∀ j ∈ l, j ≠ i) : List.Forall₂ (fun j j' => j = j' ∧ j ≠ i) l l := by
  induction l with
  | nil => exact .nil
  | cons j l ih => exact .cons ⟨rfl, h j List.mem_cons_self⟩ (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
theorem Twin.others (t : Twin F c expandA x E N T i st val st' val') :
    List.Forall₂ (fun j j' => j = j' ∧ j ≠ i) st.others st'.others := by
  have : st'.others = st.others := by unfold PState.others; rw [t.me, t.me']
  rw [this]; exact forall₂_self fun j hj => t.me ▸ mem_others st hj
theorem Late.keep (L : Late F c expandA x E N i ext st val st' val') (t : Twin F c expandA x E N T i st val st' val')
    {a a' : Body G × PState G κ} {r : ℕ} (hr : 4 ≤ r) {j : Party} (t' : Twin F c expandA x E N T i a.2 val a'.2 val')
    (e : a.2 = st.keep r j a.1) (e' : a'.2 = st'.keep r j a'.1) : Late F c expandA x E N i ext a.2 val a'.2 val' :=
  L.of_got t t' fun ρ h j' => by rw [e, e', keep_other _ (by omega), keep_other _ (by omega)]; exact ⟨rfl, rfl⟩

/-- The share that the ideal functionality gives party `i`. -/
def idealOf (c : Party) (expandA : Rho → Mat) (a : Rho × Pair) (N : Party → ModPair) (i : Party) : Share :=
  ⟨fun p => if p = i then 0 else idealPieces c a.2 N p, ((a.1, expandA a.1), image (expandA a.1) a.2)⟩

variable [Fintype Yb] [Nonempty Yb] (hE : 2 ^ 16 < Fintype.card G.E) (S : Side F c x E i)
  (t : Twin F c expandA x E N T i st val st' val') (fx : Fixed c E ext)
include hE S t fx

theorem JO.openRho : JO F c x E T₀ (A.openRho st val fun _ => none) (A.openRho st' val' ext)
    fun a a' V => OutRel F c expandA x E N V i 5 a.1 a'.1 := by
  unfold A.openRho
  refine (JO.mapM (Q := fun m m' U => SendRel F c expandA x E N U i 5 m m') (fun _ _ _ _ e h => h.mono e)
    (fun j _ _ _ h => ?_) t.others).bind fun _ _ _ _ h => ?_
  · obtain ⟨rfl, hj⟩ := h
    refine (JO.rhoOpening hE S t fx hj).bind fun r _ U _ h => JO.pure fun _ e => ?_
    obtain ⟨rfl, h⟩ := h
    exact (SendRel.late (by omega) hj fun e => ⟨fun _ e' => by cases e'; exact h e, fun _ e' => by cases e'⟩).mono e
  · exact (JO.sendWith hE S t ⟨by omega, by omega⟩ (Extends.refl _) h).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e

theorem JO.round₅ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 4 ib ib') (sh : Shaped (x E.k) i st 4) :
    JO F c x E T₀ (A.round₅ st val (fun _ => none) ib) (A.round₅ st' val' ext ib')
      fun a a' V => OutRel F c expandA x E N V i 5 a.1 a'.1 := by
  unfold A.round₅
  rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h0 h1
  · subst h0
    refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
    refine (JO.take hE S t h (by simp) fun _ => ⟨by omega, by simp⟩).bind fun a a' _ _ ⟨_, t₁, hf⟩ => ?_
    refine (JO.opt_eq (hf.1 _)).bind fun f _ _ _ ⟨e, _⟩ => ?_
    subst e
    refine (JO.dealerFinal₂ hE S t₁ rfl).bind fun _ _ _ _ e => ?_
    subst e
    exact (JO.check Iff.rfl).bind fun _ _ _ _ _ => JO.pure fun _ _ => OutRel.none _ _
  · subst h1
    refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
    refine (JO.take hE S t h (by simp) fun _ => sh.keep (by omega) (by omega) _ _).bind fun a a' _ _ ⟨_, t₁, hf⟩ => ?_
    refine (JO.opt_eq (hf.1 _)).bind fun f _ _ _ ⟨e, _⟩ => ?_
    subst e
    refine (JO.firstFinal₂ hE S t₁ rfl).bind fun _ _ _ _ e => ?_
    subst e
    exact (JO.check Iff.rfl).bind fun _ _ _ _ _ => JO.openRho hE S t₁ fx
  · exact (JO.check (h.expects t _)).bind fun _ _ _ _ _ => JO.openRho hE S t fx

theorem JO.round₆ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 5 ib ib') (eT : Extends T T₀)
    (L : i = (x E.k).roles 0 → Late F c expandA x E N i ext st val st' val') :
    JO F c x E T₀ (A.round₆ st val (fun _ => none) expandA ib) (A.round₆ st' val' ext expandA ib')
      fun a a' V => OutRel F c expandA x E N V i 6 a.1 a'.1 := by
  unfold A.round₆
  rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  by_cases h0 : ri = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl]
    refine (JO.check (h.expects t _)).bind fun _ _ _ e₁ _ => ?_
    refine (JO.take hE S t h (by simp) fun _ => ⟨by omega, by omega⟩).bind fun a a' _ e₂ ⟨ea, t₁, _, ea'⟩ => ?_
    refine (JO.take hE S t₁ h (by simp) fun _ => ⟨by omega, by omega⟩).bind fun b b' _ e₃ ⟨eb, t₂, _, eb'⟩ => ?_
    have L₂ := ((L rfl).keep t (by omega) t₁ ea ea').keep t₁ (by omega) t₂ eb eb'
    refine (JO.rhoNow hE S t₂ fx (eT.trans (e₁.trans (e₂.trans e₃)))).bind fun _ _ _ _ ⟨e, e'⟩ => ?_
    subst e e'
    refine (JO.mapM (Q := fun m m' U => SendRel F c expandA x E N U ((x E.k).roles 0) 6 m m') (fun _ _ _ _ e h => h.mono e)
      (fun j _ _ _ h => ?_) (forall₂_self (i := (x E.k).roles 0) (by simp))).bind fun _ _ _ _ h => ?_
    · obtain ⟨rfl, hj⟩ := h
      refine (JO.rhoOpening hE S t₂ fx hj).bind fun r _ U _ h => (JO.tOpening hE S t₂ fx L₂ hj).bind
        fun y _ V eV h' => JO.pure fun _ e => ?_
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, h'⟩ := h'
      refine (SendRel.late (by omega) hj fun e => ⟨fun _ e' => ?_, fun _ e' => by cases e'; exact h' e⟩).mono e
      cases e'; have := h e; split_ifs at this ⊢; exacts [this, eV _ _ this]
    · exact (JO.sendWith hE S t₂ ⟨by omega, by omega⟩ (Extends.refl _) h).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e
  · rw [if_neg h0, if_neg h0]
    refine (JO.check (h.expects t _)).bind fun _ _ _ _ _ => ?_
    exact (JO.take hE S t h (by rcases role_cases ri with rfl | rfl | rfl <;> simp at h0 ⊢) fun _ => ⟨by omega, by omega⟩).bind
      fun _ _ _ _ _ => JO.pure fun _ _ => OutRel.none _ _

theorem JO.round₇ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 6 ib ib') (eT : Extends T T₀)
    (L : i ≠ (x E.k).roles 0 → A.Expects st ib [(x E.k).roles 0] → Late F c expandA x E N i ext st val st' val') :
    JO F c x E T₀ (A.round₇ st val (fun _ => none) expandA ib) (A.round₇ st' val' ext expandA ib')
      fun a a' V => OutRel F c expandA x E N V i 7 a.1 a'.1 := by
  unfold A.round₇
  rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h0
  · exact (JO.check (h.expects t _)).bind fun _ _ _ _ _ => JO.pure fun _ _ => OutRel.none _ _
  refine (JO.check (h.expects t _)).bind fun _ _ _ e₁ he => ?_
  refine (JO.take hE S t h (by simpa using Ne.symm h0) fun _ => ⟨by omega, by omega⟩).bind fun a a' _ e₂ ⟨ea, t₁, _, ea'⟩ => ?_
  have L₁ := (L (by simpa using h0) he).keep t (by omega) t₁ ea ea'
  refine (JO.rhoNow hE S t₁ fx (eT.trans (e₁.trans e₂))).bind fun _ _ _ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.mapM (Q := fun m m' U => SendRel F c expandA x E N U ((x E.k).roles ri) 7 m m') (fun _ _ _ _ e h => h.mono e)
    (fun j _ _ _ h => ?_) t₁.others).bind fun _ _ _ _ h => ?_
  · obtain ⟨rfl, hj⟩ := h
    refine (JO.tOpening hE S t₁ fx L₁ hj).bind fun y _ V _ h' => JO.pure fun _ e => ?_
    obtain ⟨rfl, h'⟩ := h'
    exact (SendRel.late (by omega) hj fun e => ⟨fun _ e' => (by cases e'), fun _ e' => by cases e'; exact h' e⟩).mono e
  · exact (JO.sendWith hE S t₁ ⟨by omega, by omega⟩ (Extends.refl _) h).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e

theorem JO.round₈ {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 7 ib ib') (eT : Extends T T₀)
    (L : Late F c expandA x E N i ext st val st' val') :
    JO F c x E T₀ (A.round₈ st val (fun _ => none) expandA ib) (A.round₈ st' val' ext expandA ib')
      fun a a' V => OutRel F c expandA x E N V i 8 a.1 a'.1 := by
  unfold A.round₈
  have hs : A.signers st' = A.signers st := by unfold A.signers; rw [t.me, t.me', t.loc.roles, t.loc'.roles]
  rw [hs]
  refine (JO.check (h.expects t _)).bind fun _ _ _ e₁ _ => ?_
  refine (JO.takeAll hE S (by omega) h _ (by simp [A.signers, t.me]) t).bind fun s s' _ e₂ ⟨t₁, hg⟩ => ?_
  have L₁ := L.of_got t t₁ fun ρ h j => hg ρ j (by omega)
  refine (JO.rhoNow hE S t₁ fx (eT.trans (e₁.trans e₂))).bind fun _ _ _ e₃ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.tNow hE S t₁ fx L₁ (eT.trans (e₁.trans (e₂.trans e₃)))).bind fun _ _ _ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.mapM (Q := fun m m' U => SendRel F c expandA x E N U i 8 m m') (fun _ _ _ _ e h => h.mono e)
    (fun j _ _ _ h => ?_) t₁.others).bind fun _ _ _ _ h => ?_
  · obtain ⟨rfl, hj⟩ := h
    rw [t₁.me, t₁.me']
    refine (JO.echoTo hE S t₁ L₁ _ _ (third_ne_left hj).1).bind fun _ _ _ _ e => (JO.pieceHashOf hE S t₁ L₁ hj).bind
      fun _ _ _ _ e' => JO.pure fun _ _ => ?_
    subst e e'
    exact SendRel.late (by omega) hj fun e => ⟨fun _ e' => (by cases e'), fun _ e' => by cases e'⟩
  · exact (JO.sendWith hE S t₁ ⟨by omega, by omega⟩ (Extends.refl _) h).bind fun _ _ _ _ o => JO.pure fun _ e => o.mono e

theorem JO.last {ib ib' : Outbox G κ} (h : InRel F c expandA x E N T i 8 ib ib') (eT : Extends T T₀)
    (L : Late F c expandA x E N i ext st val st' val') :
    JO F c x E T₀ (A.last st val (fun _ => none) expandA ib) (A.last st' val' ext expandA ib')
      fun a a' V => OutRel F c expandA x E N V i 9 a.1 a'.1 ∧ a.2.kept = some (idealOf c expandA E.a N i) := by
  unfold A.last
  have hs : st'.others = st.others := by unfold PState.others; rw [t.me, t.me']
  rw [hs]
  refine (JO.check (h.expects t _)).bind fun _ _ _ e₁ _ => ?_
  refine (JO.takeAll hE S (by omega) h _ (fun e => mem_others st e t.me.symm) t).bind fun s s' _ e₂ ⟨t₁, hg⟩ => ?_
  have L₁ := L.of_got t t₁ fun ρ h j => hg ρ j (by omega)
  refine (JO.rhoNow hE S t₁ fx (eT.trans (e₁.trans e₂))).bind fun _ _ _ e₃ ⟨e, e'⟩ => ?_
  subst e e'
  refine (JO.tNow hE S t₁ fx L₁ (eT.trans (e₁.trans (e₂.trans e₃)))).bind fun _ _ _ _ ⟨e, e'⟩ => ?_
  subst e e'
  obtain ⟨n1, n2, -⟩ := succ_facts i
  have he : ∀ j, j ≠ i → A.echoSeen s j = A.echoSeen s' j := fun j hj => by
    unfold A.echoSeen; rw [(t₁.got_late S.ne (by omega) hj).1]
  rw [t₁.me, t₁.me', L₁.piece _ n1, L₁.piece _ n2, L₁.piece' _ n1, L₁.piece' _ n2]
  refine (JO.opt_eq (he _ n1)).bind fun _ _ _ _ ⟨e, _⟩ => (JO.opt_eq (he _ n2)).bind fun _ _ _ _ ⟨e', _⟩ => ?_
  subst e e'
  refine (JO.echoTo hE S t₁ L₁ _ _ (third_ne_left n1).2).bind fun _ _ _ _ e => ?_
  subst e
  refine (JO.check Iff.rfl).bind fun _ _ _ _ _ => (JO.echoTo hE S t₁ L₁ _ _ (third_ne_left n2).2).bind fun _ _ _ _ e => ?_
  subst e
  refine (JO.check Iff.rfl).bind fun _ _ _ _ _ => (JO.check Iff.rfl).bind fun _ _ _ _ _ => ?_
  refine (JO.opt (Q := fun _ _ => True) (.some trivial)).bind fun _ _ _ _ ⟨_, e, _⟩ =>
    (JO.opt (Q := fun _ _ => True) (.some trivial)).bind fun _ _ _ _ ⟨_, e', _⟩ => JO.pure fun _ _ => ⟨OutRel.none _ _, ?_⟩
  cases e; cases e'
  have hP : idealPieces c E.a.2 N = update N c ((x E.k).hidden F c E.v) := by
    unfold idealPieces; congr 1
    rw [← L.sum, show univ.erase c = {c + 1, c + 2} by clear * -; revert c; decide, sum_pair (succ_ne c).2.2.1]; abel
  simp only [idealOf, hP, Option.some.injEq, Share.mk.injEq, and_true]
  funext p
  rcases (show p = i ∨ p = i + 1 ∨ p = i + 2 by clear * -; revert p i; decide) with rfl | rfl | rfl
  · rw [if_pos rfl, update_of_ne n2.symm, update_of_ne n1.symm]; rfl
  · rw [if_neg n1, update_of_ne (by clear * -; revert i; decide), update_self]
  · rw [if_neg n2, update_self]

end Nunatak.Engine.Keygen.Couple
