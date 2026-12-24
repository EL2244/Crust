import Nunatak.Engine.Main
/-! # Turns of an exchange, and a signature at the design's layout

One step of an exchange keeps the premise of `Layout.EndsMeet` (`waits_step`). The receiver's test of an end reads what the sender's end
reads (`receiver_reads`). Under SHAKE256, at the layout and the zero key, the errand of `Statement.Carried` signs on every path for
some function in place of the PRF (`signs_at_layout`). No claim carries the step along a whole run of the byte game. -/
noncomputable section
namespace Nunatak.Engine.Wire.Turns
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A program with no oracle has a leaf, so a claim on every path is never empty there. -/
theorem has_leaf {α : Type} {P P' : α → Prop} (p : Prog Empty (fun _ => Unit) α) (h : Leaves P p) (h' : Leaves P' p) :
    ∃ a, P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨a, h, h'⟩
  | draw l k ih => obtain ⟨b, -⟩ := l.support_nonempty; exact ih b (h b) (h' b)
  | ask x k ih => exact x.elim

/-- **A signature at the layout.** Under SHAKE256, at the layout and the zero key, and under each corruption, the errand gives on
every path a signature that the stock verifier accepts, and it is false that it gives none on every path. -/
theorem signs_at_layout [E : EarlyRule] (hE : E.Named) (expandA : Rho → Mat) (M : EtaMac) (key : Party → PairKey) (hk : Injective key)
    (A : Mat) (roles : Roles) :
    ∃ (F : Field₂) (co : F.E ≃ B32) (C : Code F M 350053), Fintype.card F.E = 2 ^ 256 ∧ Layout.Is co C ∧
      ∃ (Fw : PairKey → Sid → Record F M 350053) (σ : Sig),
        accepts (World.plain Fips204.real.out expandA).hash 55 (.of (0, A) (image A 0)) [0, 0] σ = pure True ∧ ∀ c n,
        Leaves (fun r => r.1 = some σ) (Carried.play (.plain Fips204.real.out expandA) c C Fw key (0, A) 0 0
          (Carried.errand (.plain Fips204.real.out expandA) c C Fw ((0, A), image A 0) 0 key roles n [0, 0]) (RState.init F M) RandState.init) ∧
        ¬ Leaves (fun r => r.1 = none) (Carried.play (.plain Fips204.real.out expandA) c C Fw key (0, A) 0 0
          (Carried.errand (.plain Fips204.real.out expandA) c C Fw ((0, A), image A 0) 0 key roles n [0, 0]) (RState.init F M) RandState.init) := by
  obtain ⟨⟨F, hF⟩, hco⟩ := layoutAtDesign'
  obtain ⟨co⟩ := hco F hF
  obtain ⟨C, hC⟩ := layoutMeets'.2 F M co
  have z := Stock.key_short Reaches.zero_key
  obtain ⟨Fw, J, σ, -, acc, all⟩ := wirePremiseHolds' Fips204.real.out expandA F M _ C key (0, A) 0 0 roles [0, 0] hE hk z.1 z.2
    (by simp; constructor <;> rfl) (Reaches.shake_whole A)
  refine ⟨F, co, C, hF, hC, Fw, σ, acc, fun c n => ⟨all c n, fun h => ?_⟩⟩
  obtain ⟨r, h₁, h₂⟩ := has_leaf _ (all c n) h
  exact Option.some_ne_none _ (h₁.symm.trans h₂)

/-- An honest signer's next body is one that the parser takes, under a well-formed plan. -/
theorem send_keeps {F : Field₂} {M : EtaMac} (co : F.E ≃ B32) (I : Inputs F M) (P : Part F M) (st : RunState F M)
    (ok : I.rq.plan.Ok) (h : Layout.Taken co I.rq.plan I.me st.mine) :
    Leaves (fun b => Layout.Taken co I.rq.plan I.me (st.mine ++ [b])) (I.nextBody P st) := by
  obtain ⟨C, e, d, -⟩ := layoutMeets'.2 F M co
  have := C.sends I P st ok
  revert this
  generalize I.nextBody P st = p
  intro this
  induction p with
  | ret b =>
    intro j hj
    rcases Nat.lt_or_ge j st.mine.length with l | l
    · obtain ⟨x, hx⟩ := h j l
      exact ⟨x, by rw [List.take_append_of_le_length l.le, List.getElem_append_left l]; exact hx⟩
    · have : j = st.mine.length := by simp at hj; omega
      subst this
      refine ⟨C.enc I.rq.plan I.me (placeAfter st.mine) b, ?_⟩
      have t := this.1
      rw [d] at t
      simpa using t
  | draw l k ih => exact fun b => ih b (this b)
  | ask x k ih => exact fun v => ih v (this v)

/-- **The receiver's test.** The input of the test of an end, written out as in `Inputs.accepts` (equal by reading), is `endValues`
of the sender, with the two lists of bodies exchanged. -/
theorem receiver_reads {F : Field₂} {M : EtaMac} (I : Inputs F M) (gs : Fin 6 → B64) (st : RunState F M) (b : Body F) :
    (MacIn.fin I.other ((I.transcript gs st.mine st.theirs).1, (I.transcript gs st.mine st.theirs).2 ++ [{ b with fin := none }]) : MacIn F M) =
      Layout.endValues { I with me := I.other } gs { st with mine := st.theirs, theirs := st.mine } b := by
  obtain ⟨A, rq, sid, me, sD, sC, g⟩ := I
  fin_cases me <;> rfl

/-- The run waits for the other signer's body, and the parser took each body so far. -/
def Waits {F : Field₂} {M : EtaMac} (co : F.E ≃ B32) (I : Inputs F M) (st : RunState F M) : Prop :=
  st.theirs.length + 1 = st.mine.length + I.me.val ∧ Layout.Taken co I.rq.plan I.me st.mine ∧ Layout.Taken co I.rq.plan I.other st.theirs
theorem taken_snoc {F : Field₂} (co : F.E ≃ B32) {p i} {bs : List (Body F)} {b x} (h : Layout.Taken co p i bs)
    (hb : Layout.dec co p i (placeAfter bs) x = some b) : Layout.Taken co p i (bs ++ [b]) := by
  intro j hj
  rcases Nat.lt_or_ge j bs.length with l | l
  · obtain ⟨y, hy⟩ := h j l
    exact ⟨y, by rw [List.take_append_of_le_length l.le, List.getElem_append_left l]; exact hy⟩
  · have : j = bs.length := by simp at hj; omega
    subst this
    exact ⟨x, by simpa using hb⟩
/-- **One step.** A run that waits, takes a body that the parser took and answers with a body waits again, and the state in which
it wrote that answer meets the premise of `EndsMeet`. -/
theorem waits_step {F : Field₂} {M : EtaMac} (co : F.E ≃ B32) (I : Inputs F M) (P : Part F M) (st : RunState F M)
    (ok : I.rq.plan.Ok) (w : Waits co I st) {b x} (hb : Layout.dec co I.rq.plan I.other (placeAfter st.theirs) x = some b) :
    let st₁ : RunState F M := { st with theirs := st.theirs ++ [b] }
    (st₁.theirs.length = st₁.mine.length + I.me.val ∧ Layout.Taken co I.rq.plan I.me st₁.mine ∧
      Layout.Taken co I.rq.plan I.other st₁.theirs) ∧
    Leaves (fun out => Waits co I { st₁ with mine := st₁.mine ++ [out] }) (I.nextBody P st₁) := by
  intro st₁
  have t := taken_snoc co w.2.2 hb
  have l : st₁.theirs.length = st₁.mine.length + I.me.val := by have := w.1; simp [st₁]; omega
  refine ⟨⟨l, w.2.1, t⟩, ?_⟩
  have := send_keeps co I P st₁ ok w.2.1
  revert this
  generalize I.nextBody P st₁ = p
  intro this
  induction p with
  | ret out => exact ⟨by have := l; simp at this ⊢; omega, this, t⟩
  | draw l k ih => exact fun b => ih b (this b)
  | ask x k ih => exact fun v => ih v (this v)

end Nunatak.Engine.Wire.Turns
