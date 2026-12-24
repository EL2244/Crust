import Nunatak.Engine.Proof.Facts.Holds
/-! # Relations that hold give the roundings -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

section Run
variable {F : Field₂} {M : EtaMac} (I : Inputs F M) (st : RunState F M)

/-- The opened bits are the sum of the first signer's and the second signer's bits. -/
theorem openedOn_split (side : Side) (k : Fin cap) (c : Fin side.coords) :
    I.openedOn st side k c = fun p => I.sentOn st (decide (0 = I.me)) side k c p + I.sentOn st (decide (1 = I.me)) side k c p := by
  funext p
  unfold Inputs.openedOn Inputs.opened Inputs.sentOn
  rcases Fin.exists_fin_two.1 ⟨I.me, rfl⟩ with h | h <;> rw [h]
  · simp
  · simp [add_comm]

theorem localWith_zero (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h : (side : Side) → Halves side)
    (side : Side) (k : Fin cap) (c : Fin side.coords) :
    localWith A rq s sA sB h 0 side k c =
      Engine.Adder.local₁ (dealerCoord A rq s sA sB side k c).1 (dealerCoord A rq s sA sB side k c).2.2.1 := by
  simp [localWith, localOf]

theorem localWith_one (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h : (side : Side) → Halves side)
    (side : Side) (k : Fin cap) (c : Fin side.coords) :
    localWith A rq s sA sB h 1 side k c =
      Engine.Adder.local₂ (dealerCoord A rq s sA sB side k c).2.1 (dealerCoord A rq s sA sB side k c).2.2.2 (h side k c) := by
  simp [localWith, localOf]
end Run

theorem wOf_g (A : Mat) (K : Piece) (g g' : Vec 5 (ZMod 8)) (x : NoncePiece) (b : Vec 6 Fq) (hK : K ≠ 2) :
    wOf A K g x b = wOf A K g' x b := by simp [wOf, hK]

theorem noncePiece_fresh {F : Field₂} {M : EtaMac} (seed : Sid → Seed F M) (s : Sid) (p : Plan) (j : ℕ)
    (hj : j < p.fresh) : noncePiece seed s p j = (seed s).nonce (toCap j) := by
  simp [noncePiece, Plan.oldAt, hj]

theorem placeOf_lt (p : Plan) (hok : p.Ok) (a : ℕ) (ha : a < p.attempts.length) : p.placeOf a < p.nonces := by
  apply hok.2.2.2.2.1
  simp only [Plan.placeOf, List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem ha

theorem rounds : Rounds := by
  intro F M I st sA sB h hok hD hgOld hdeal hs0 hs1
  unfold Inputs.secondTables at hs0 hs1
  have zf : (s : Side) → Fin cap → Fin s.coords → ℕ → Bit := fun _ _ _ _ => 0
  have D := (lanes.2.1 I.rq _ _ dealerShape
    (families_shaped (localWith I.A I.rq I.sid sA sB h 0) 0 zf zf zf).1
    (families_shaped (localWith I.A I.rq I.sid sA sB h 1) 0 zf zf zf).2.1).1 hdeal
  have S0 := (lanes.2.1 I.rq _ _ signerShape
    (families_shaped (localWith I.A I.rq I.sid sA sB h 0) 0 zf zf zf).2.2.1
    (families_shaped (localWith I.A I.rq I.sid sA sB h 0) 0 (fun s k c => (I.indices st s k c).2) (I.openedOn st)
      (I.sentOn st (decide (0 = I.me)))).2.2.2).1 hs0
  have S1 := (lanes.2.1 I.rq _ _ signerShape
    (families_shaped (localWith I.A I.rq I.sid sA sB h 1) 1 zf zf zf).2.2.1
    (families_shaped (localWith I.A I.rq I.sid sA sB h 1) 1 (fun s k c => (I.indices st s k c).2) (I.openedOn st)
      (I.sentOn st (decide (1 = I.me)))).2.2.2).1 hs1
  have hsD : I.seedD I.sid = (if I.me = 0 then sA else sB) I.sid := by rw [hD]
  -- the nonce side
  have hg : ∀ k : Fin cap, k.val < I.rq.plan.fresh → I.gFresh st k = gOf fun K => (![sA, sB, I.seedC] K I.sid).nonce k := by
    intro k hk
    funext c
    have hd := D .nonce k hk c
    have h0 := S0 .nonce k hk c
    have h1 := S1 .nonce k hk c
    rw [localWith_zero, localWith_one] at hd
    rw [localWith_zero, openedOn_split] at h0
    rw [localWith_one, openedOn_split] at h1
    have hall : Engine.Adder.AllHold ⟨19, 16, 3⟩ (index 8 16 ((sA I.sid).nonce k c)) (index 8 16 ((sB I.sid).nonce k c))
        (index 8 16 ((I.seedC I.sid).nonce k c)) ((sA I.sid).halves .nonce k c) ((sB I.sid).halvesB .nonce k c)
        (h .nonce k c) (I.sentOn st (decide (0 = I.me)) .nonce k c) (I.sentOn st (decide (1 = I.me)) .nonce k c) :=
      ⟨hd, h0, h1⟩
    have hr := Engine.Adder.relDesign.1 _ _ _ _ _ _ _ _ hall
    unfold Inputs.gFresh
    rw [openedOn_split, bridge.2 _ _ (by simp [Side.shape, Side.b, Side.n])]
    show ((Engine.Adder.outValue ⟨19, 16, 3⟩ _ : ℕ) : ZMod 8) = _
    rw [hr, ZMod.natCast_zmod_val]
    simp [gOf]
  refine ⟨hg, fun a ha => ?_⟩
  -- the commitment side
  set j := I.rq.plan.placeOf a with hj
  have hjn : j < I.rq.plan.nonces := placeOf_lt _ hok a ha
  set X : Piece → NoncePiece := fun K => noncePiece (![sA, sB, I.seedC] K) I.sid I.rq.plan j with hX
  have hgAt : I.gAt st j = gOf X := by
    unfold Inputs.gAt
    split_ifs with hjf
    · have hcap : (toCap j).val = j := toCap_val j (by have := hok.1; omega)
      rw [hg (toCap j) (by omega)]
      congr 1
      funext K
      simp only [hX]
      rw [noncePiece_fresh _ _ _ _ hjf]
    · exact hgOld j (by omega) hjn
  funext c
  have hd := D .commit a ha c
  have h0 := S0 .commit a ha c
  have h1 := S1 .commit a ha c
  rw [localWith_zero, localWith_one] at hd
  rw [localWith_zero, openedOn_split] at h0
  rw [localWith_one, openedOn_split] at h1
  have hall : Engine.Adder.AllHold ⟨18, 14, 3⟩
      (commitIndex I.A 0 0 (noncePiece sA I.sid I.rq.plan j) ((sA I.sid).attempt a) ((sA I.sid).eta a) c)
      (commitIndex I.A 1 0 (noncePiece sB I.sid I.rq.plan j) ((sB I.sid).attempt a) ((sB I.sid).eta a) c)
      (commitIndex I.A 2 (I.gAt st j) (noncePiece I.seedC I.sid I.rq.plan j) ((I.seedC I.sid).attempt a) 0 c)
      ((sA I.sid).halves .commit a c) ((sB I.sid).halvesB .commit a c)
      (h .commit a c) (I.sentOn st (decide (0 = I.me)) .commit a c) (I.sentOn st (decide (1 = I.me)) .commit a c) :=
    ⟨hd, h0, h1⟩
  have e0 : commitIndex I.A 0 0 (noncePiece sA I.sid I.rq.plan j) ((sA I.sid).attempt a) ((sA I.sid).eta a) c =
      index 16 14 (commitPoint I.A 0 0 (noncePiece sA I.sid I.rq.plan j) ((sA I.sid).attempt a) c) +
        2 ^ 14 * ((sA I.sid).eta a c).val := by simp [commitIndex]
  have e1 : commitIndex I.A 1 0 (noncePiece sB I.sid I.rq.plan j) ((sB I.sid).attempt a) ((sB I.sid).eta a) c =
      index 16 14 (commitPoint I.A 1 0 (noncePiece sB I.sid I.rq.plan j) ((sB I.sid).attempt a) c) +
        2 ^ 14 * ((sB I.sid).eta a c).val := by simp [commitIndex]
  have e2 : commitIndex I.A 2 (I.gAt st j) (noncePiece I.seedC I.sid I.rq.plan j) ((I.seedC I.sid).attempt a) 0 c =
      index 16 14 (commitPoint I.A 2 (I.gAt st j) (noncePiece I.seedC I.sid I.rq.plan j) ((I.seedC I.sid).attempt a) c) := by
    simp [commitIndex]
  rw [e0, e1, e2] at hall
  have hr := Engine.Adder.relDesign.2 _ _ _ _ _ _ _ _ _ _ hall
  have hx0 : x's I.A X (fun K => maskImage I.A ((![sA, sB, I.seedC] K I.sid).attempt a))
      (fun K => dither'Of ((![sA, sB, I.seedC] K I.sid).attempt a)) 0 c =
      commitPoint I.A 0 0 (noncePiece sA I.sid I.rq.plan j) ((sA I.sid).attempt a) c := by
    simp only [x's, commitPoint, hX]
    rw [wOf_g _ _ _ 0 _ _ (by decide)]
    rfl
  have hx1 : x's I.A X (fun K => maskImage I.A ((![sA, sB, I.seedC] K I.sid).attempt a))
      (fun K => dither'Of ((![sA, sB, I.seedC] K I.sid).attempt a)) 1 c =
      commitPoint I.A 1 0 (noncePiece sB I.sid I.rq.plan j) ((sB I.sid).attempt a) c := by
    simp only [x's, commitPoint, hX]
    rw [wOf_g _ _ _ 0 _ _ (by decide)]
    rfl
  have hx2 : x's I.A X (fun K => maskImage I.A ((![sA, sB, I.seedC] K I.sid).attempt a))
      (fun K => dither'Of ((![sA, sB, I.seedC] K I.sid).attempt a)) 2 c =
      commitPoint I.A 2 (I.gAt st j) (noncePiece I.seedC I.sid I.rq.plan j) ((I.seedC I.sid).attempt a) c := by
    rw [hgAt]
    rfl
  unfold Inputs.w1Hat
  rw [openedOn_split, bridge.2 _ _ (by simp [Side.shape, Side.b, Side.n])]
  show ((Engine.Adder.outValue ⟨18, 14, 3⟩ _ : ℕ) : ZMod 16) = _
  rw [hr]
  simp only [Pi.add_apply, w1Of, hx0, hx1, hx2]
end Nunatak.Engine.Facts
