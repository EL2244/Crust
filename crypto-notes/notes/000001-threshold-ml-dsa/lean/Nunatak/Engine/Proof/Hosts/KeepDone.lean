import Nunatak.Engine.Proof.Hosts.KeepInv
import Nunatak.Engine.Proof.Facts.Rounds
import Nunatak.Engine.Proof.Facts.Holds
import Nunatak.Engine.Proof.Facts.Lanes
/-! # A delivered run's openings are true

At a live delivery, the relations of all three proofs of the batch hold: the honest parties' by `DealerHolds` and
`SignerHolds` (with `SameTables`), a corrupt prover's because the delivery noted no slip (`falseDealerAt`,
`falseSignerAt` are false), and, when both signers are honest, the other run's relations hold on the same tables as this
run's (`Causal`). Then `Rounds` gives the true roundings and masked high bits (`rounds_at`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Facts

section Done
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem localWith_zero_dealt (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h h' : (side : Side) → Halves side)
    (side : Side) (k : Fin cap) (c : Fin side.coords) :
    localWith A rq s sA sB h 0 side k c = localWith A rq s sA sB h' 0 side k c := by
  simp [localWith, localOf]

theorem seeds_vec (seed : Piece → Sid → Seed F M) : (![seed 0, seed 1, seed 2] : Piece → Sid → Seed F M) = seed := by
  funext K; fin_cases K <;> rfl

/-- **The honest dealer's relations** on the signers' values with the dealt halves. -/
theorem dealer_holds_honest (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (hST : SameTables) :
    HoldsOn (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape
        (localWith A rq s sA sB (dealtHalves A rq s sA sB) 0 side k c))
      (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape
        (localWith A rq s sA sB (dealtHalves A rq s sA sB) 1 side k c)) := by
  have e : ∀ j, ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side → ∀ c,
      localWith A rq s sA sB (dealtHalves A rq s sA sB) j side k c = localAtDealer A rq s sA sB j side k c :=
    fun j side k hk c => (hST.2.1 F M A rq s sA sB j side k c hk).symm
  have h1 : (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape
      (localWith A rq s sA sB (dealtHalves A rq s sA sB) 0 side k c)) =
      batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape (localAtDealer A rq s sA sB 0 side k c) :=
    lanes.2.2.2 rq _ _ fun side k hk => funext fun c => by rw [e 0 side k hk c]
  have h2 : (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape
      (localWith A rq s sA sB (dealtHalves A rq s sA sB) 1 side k c)) =
      batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape (localAtDealer A rq s sA sB 1 side k c) :=
    lanes.2.2.2 rq _ _ fun side k hk => funext fun c => by rw [e 1 side k hk c]
  rw [h1, h2]
  exact dealerHolds F M A rq s sA sB
/-- Tables of a family of a signer's values read the dealt halves only at the plan's items. -/
theorem tables_congr_halves (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h h' : (side : Side) → Halves side)
    (j : Signer) (hh : ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side → h side k = h' side k)
    (rel : (side : Side) → Nunatak.Adder.Local side.n → List (List Nunatak.Adder.Bit × Nunatak.Adder.Bit)) :
    (batchTables rq fun side k c => rel side (localWith A rq s sA sB h j side k c)) =
      batchTables rq fun side k c => rel side (localWith A rq s sA sB h' j side k c) :=
  lanes.2.2.2 rq _ _ fun side k hk => funext fun c => by simp only [localWith, hh side k hk]

/-- A run's own relations hold on its tables, written over `localWith` with the dealt halves of its part. -/
theorem signer_holds_run (hST : SameTables) (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M)
    (hD : I.seedD = if I.me = 0 then sA else sB)
    (hhalf : ∀ o < I.total, (Inputs.halvesOf st true).getD o 0 = I.myHalf P st o) :
    HoldsOn (batchTables I.rq fun side k c => Engine.Adder.signerRel₁ side.shape I.me
        (localWith I.A I.rq I.sid sA sB (Inputs.dealtIn P) I.me side k c))
      (I.secondTables st I.me) := by
  have := signerHolds F M I P st hhalf
  unfold Inputs.firstTables at this
  simp only [hST.1 F M I P st sA sB hD] at this
  exact this

/-- A run's tables of the dealer's relations, written over `localWith` with the dealt halves of its part. -/
theorem dealerTables_eq (hST : SameTables) (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M)
    (hD : I.seedD = if I.me = 0 then sA else sB) :
    I.dealerTables P st = batchTables I.rq fun side k c => if I.me = 0 then
      Engine.Adder.dealerRel₁ side.shape (localWith I.A I.rq I.sid sA sB (Inputs.dealtIn P) I.me side k c)
      else Engine.Adder.dealerRel₂ side.shape (localWith I.A I.rq I.sid sA sB (Inputs.dealtIn P) I.me side k c) := by
  unfold Inputs.dealerTables
  simp only [hST.1 F M I P st sA sB hD]
theorem Fin2.cases' (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

theorem inputs_seedD (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
    (Run.inputs F M A r rq sd seed).seedD = if (Run.inputs F M A r rq sd seed).me = 0 then seed 0 else seed 1 := by
  show seed (pieceOf r.me) = if r.me = 0 then seed 0 else seed 1
  rcases Fin2.cases' r.me with h | h <;> simp [h, pieceOf]

/-- The honest dealer's tables, on either signer's values written with its own dealt halves, are the tables with the
dealer's dealt halves. -/
theorem tables_dealt (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h : (side : Side) → Halves side)
    (j : Signer) (hh : j = 1 → ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side → h side k = dealtHalves A rq s sA sB side k)
    (rel : (side : Side) → Nunatak.Adder.Local side.n → List (List Nunatak.Adder.Bit × Nunatak.Adder.Bit)) :
    (batchTables rq fun side k c => rel side (localWith A rq s sA sB h j side k c)) =
      batchTables rq fun side k c => rel side (localWith A rq s sA sB (dealtHalves A rq s sA sB) j side k c) := by
  rcases Fin2.cases' j with rfl | rfl
  · exact lanes.2.2.2 rq _ _ fun side k _ => funext fun c => by rw [localWith_zero_dealt A rq s sA sB h (dealtHalves A rq s sA sB)]
  · exact tables_congr_halves A rq s sA sB _ _ 1 (hh rfl) rel
theorem Corruption.At_unique {c : Corruption} {roles : Roles} {a b : Role} (ha : c.At roles a) (hb : c.At roles b) :
    a = b := ha.2.symm.trans hb.2

theorem roleOf_ne_zero (j : Signer) : roleOf j ≠ 0 := by rcases Fin2.cases' j with rfl | rfl <;> decide

/-- The other signer's relations, when it is honest: its run's own relations hold on its tables, and its tables of the
exchange are this run's (`Causal`). -/
theorem signer_holds_other (hST : SameTables) (hC : Causal) (A : Mat) (rq : Request) (sd : Sid)
    (seed : Piece → Sid → Seed F M) (r r'' : Run F M) (st : RunState F M) (P'' : Part F M) (hme : r''.me ≠ r.me)
    (hhalf'' : ∀ o < (Run.inputs F M A r'' rq sd seed).total,
      (Inputs.halvesOf r''.st true).getD o 0 = (Run.inputs F M A r'' rq sd seed).myHalf P'' r''.st o)
    (hgold : ∀ n, rq.plan.fresh ≤ n → r.gOld n = r''.gOld n)
    (hth : ∀ o < (Run.inputs F M A r rq sd seed).total,
      (Inputs.halvesOf st false).getD o 0 = (Inputs.halvesOf r''.st true).getD o 0)
    (hop : ∀ o, o + 1 < (Run.inputs F M A r rq sd seed).total → Inputs.opened st o = Inputs.opened r''.st o) :
    HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape r''.me
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P'') r''.me side k c))
      ((Run.inputs F M A r rq sd seed).secondTables st r''.me) := by
  have h := signer_holds_run hST (Run.inputs F M A r'' rq sd seed) P'' r''.st (seed 0) (seed 1)
    (inputs_seedD A r'' rq sd seed) hhalf''
  have e : (Run.inputs F M A r rq sd seed).secondTables st r''.me =
      (Run.inputs F M A r'' rq sd seed).secondTables r''.st r''.me := by
    refine hC.2.1 F M _ _ st r''.st r''.me rfl rfl rfl rfl (fun n hn => hgold n hn) (fun o ho => ?_) hop
    have h1 : decide (r''.me = r.me) = false := by simp [hme]
    have h2 : decide (r''.me = r''.me) = true := by simp
    show (Inputs.halvesOf st (decide (r''.me = r.me))).getD o 0 = (Inputs.halvesOf r''.st (decide (r''.me = r''.me))).getD o 0
    rw [h1, h2]; exact hth o ho
  rw [e]; exact h
/-- The corrupt other signer's relations, at a delivery that noted no slip. -/
theorem signer_holds_corrupt (hST : SameTables) {c : Corruption} (A : Mat) (rq : Request) (sd : Sid)
    (seed : Piece → Sid → Seed F M) (r : Run F M) (st : RunState F M)
    (hco : c.At rq.plan.roles (roleOf (1 - r.me))) (hns : ¬ falseSignerAt c A seed rq sd { r with st := st }) :
    HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape (1 - r.me)
        (localWith A rq sd (seed 0) (seed 1) (dealtHalves A rq sd (seed 0) (seed 1)) (1 - r.me) side k c))
      ((Run.inputs F M A r rq sd seed).secondTables st (1 - r.me)) := by
  have hf : ¬ FalseRel (batchTables rq fun s k c => Engine.Adder.signerRel₁ s.shape (1 - r.me)
      (localAtDealer A rq sd (seed 0) (seed 1) (1 - r.me) s k c))
      ((Run.inputs F M A r rq sd seed).secondTables st (1 - r.me)) := fun h' => hns ⟨hco, h'⟩
  rw [lanes.2.2.1, not_not] at hf
  have e : (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape (1 - r.me)
      (localWith A rq sd (seed 0) (seed 1) (dealtHalves A rq sd (seed 0) (seed 1)) (1 - r.me) side k c)) =
      batchTables rq fun s k c => Engine.Adder.signerRel₁ s.shape (1 - r.me)
        (localAtDealer A rq sd (seed 0) (seed 1) (1 - r.me) s k c) :=
    lanes.2.2.2 rq _ _ fun side k hk => funext fun c => by
      rw [← hST.2.1 F M A rq sd (seed 0) (seed 1) (1 - r.me) side k c hk]
  rw [e]; exact hf

/-- The corrupt dealer's relations, between the two honest runs, at a delivery that noted no slip; over the dealt halves of
the second signer's part. -/
theorem dealer_holds_corrupt (hST : SameTables) {c : Corruption} (A : Mat) {z : RState F M} (rq : Request) (sd : Sid)
    (seed : Piece → Sid → Seed F M) (r r'' : Run F M) (st : RunState F M) (P P'' : Part F M) (hd : c.At rq.plan.roles 0)
    (hr'' : r'' ∈ z.runs) (hme : r''.me ≠ r.me) (hsd'' : r''.sid = some sd) (hP'' : r''.st.part = some P'')
    (hnd : ¬ falseDealerAt c A z seed rq sd { r with st := st } P) :
    HoldsOn (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn (if r.me = 1 then P else P'')) 0 side k c))
      (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn (if r.me = 1 then P else P'')) 1 side k c)) := by
  have hf : ¬ (if r.me = 0 then FalseRel ((Run.inputs F M A r rq sd seed).dealerTables P st)
        ((Run.inputs F M A r'' rq sd seed).dealerTables P'' r''.st)
      else FalseRel ((Run.inputs F M A r'' rq sd seed).dealerTables P'' r''.st)
        ((Run.inputs F M A r rq sd seed).dealerTables P st)) :=
    fun h' => hnd ⟨hd, r'', hr'', hme, hsd'', P'', hP'', h'⟩
  have d := fun (r₀ : Run F M) (P₀ : Part F M) (st₀ : RunState F M) =>
    dealerTables_eq hST (Run.inputs F M A r₀ rq sd seed) P₀ st₀ (seed 0) (seed 1) (inputs_seedD A r₀ rq sd seed)
  rcases Fin2.cases' r.me with h0 | h1
  · have h1'' : r''.me = 1 := by rcases Fin2.cases' r''.me with e | e <;> simp_all
    rw [if_pos h0, lanes.2.2.1, not_not, d, d] at hf
    simp only [Run.inputs, h0, h1'', if_true, if_false, show (1 : Signer) ≠ 0 by decide, show ¬ (0 : Signer) = 1 by decide] at hf ⊢
    rw [lanes.2.2.2 rq (fun side k c => Engine.Adder.dealerRel₁ side.shape
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P'') 0 side k c)) _
        fun side k _ => funext fun c => by rw [localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (Inputs.dealtIn P)]]
    exact hf
  · have h0'' : r''.me = 0 := by rcases Fin2.cases' r''.me with e | e <;> simp_all
    rw [if_neg (by rw [h1]; decide), lanes.2.2.1, not_not, d, d] at hf
    simp only [Run.inputs, h1, h0'', if_true, if_false, show (1 : Signer) ≠ 0 by decide] at hf ⊢
    rw [lanes.2.2.2 rq (fun side k c => Engine.Adder.dealerRel₁ side.shape
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P) 0 side k c)) _
        fun side k _ => funext fun c => by rw [localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (Inputs.dealtIn P'')]]
    exact hf
/-- **A delivered run's openings are true.** At a delivery that noted no slip, with the run's roundings of old nonces true, its
own halves honest, the dealt halves of an honest dealer in the second signer's parts, and, when the other signer is honest,
the other run with honest halves, the same old roundings and the same exchange, the openings give the true roundings of the
fresh nonces and the true masked high bits of the attempts. -/
theorem rounds_at (hST : SameTables) (hC : Causal) {c : Corruption} {A : Mat} {z : RState F M} (hz : z.Good c)
    {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid} (hrq : r.request = some rq)
    {P : Part F M} {st : RunState F M} (seed : Piece → Sid → Seed F M)
    (hgold : ∀ j, rq.plan.fresh ≤ j → j < rq.plan.nonces →
      r.gOld j = Nunatak.gOf fun K => noncePiece (seed K) sd rq.plan j)
    (hhalf : ∀ o < (Run.inputs F M A r rq sd seed).total,
      (Inputs.halvesOf st true).getD o 0 = (Run.inputs F M A r rq sd seed).myHalf P st o)
    (hdealt : ¬ c.At rq.plan.roles 0 → r.me = 1 → ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side →
      Inputs.dealtIn P side k = dealtHalves A rq sd (seed 0) (seed 1) side k)
    (hnd : ¬ falseDealerAt c A z seed rq sd { r with st := st } P)
    (hns : ¬ falseSignerAt c A seed rq sd { r with st := st })
    (hother : ¬ c.At rq.plan.roles (roleOf (1 - r.me)) → ∃ r'' ∈ z.runs, r''.me ≠ r.me ∧ r''.sid = some sd ∧
      ∃ P'', r''.st.part = some P'' ∧
      (∀ o < (Run.inputs F M A r'' rq sd seed).total,
        (Inputs.halvesOf r''.st true).getD o 0 = (Run.inputs F M A r'' rq sd seed).myHalf P'' r''.st o) ∧
      (∀ n, rq.plan.fresh ≤ n → r.gOld n = r''.gOld n) ∧
      (∀ o < (Run.inputs F M A r rq sd seed).total,
        (Inputs.halvesOf st false).getD o 0 = (Inputs.halvesOf r''.st true).getD o 0) ∧
      (∀ o, o + 1 < (Run.inputs F M A r rq sd seed).total → Inputs.opened st o = Inputs.opened r''.st o) ∧
      (¬ c.At rq.plan.roles 0 → r''.me = 1 → ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side →
        Inputs.dealtIn P'' side k = dealtHalves A rq sd (seed 0) (seed 1) side k)) :
    (∀ k : Fin cap, k.val < rq.plan.fresh →
      (Run.inputs F M A r rq sd seed).gFresh st k = Nunatak.gOf fun K => (seed K sd).nonce k) ∧
    (∀ t : Fin cap, t.val < rq.plan.attempts.length →
      (Run.inputs F M A r rq sd seed).w1Hat st t =
        w1Of (x's A (fun K => noncePiece (seed K) sd rq.plan (rq.plan.placeOf t))
          (fun K => maskImage A ((seed K sd).attempt t)) (fun K => dither'Of ((seed K sd).attempt t))) +
        (seed 0 sd).eta t + (seed 1 sd).eta t) := by
  set I := Run.inputs F M A r rq sd seed with hI
  have hOk : rq.plan.Ok := by rw [(Run.request_some hrq).1]; exact (hz.honest r hr).2.2
  have hme_hon : ¬ c.At rq.plan.roles (roleOf r.me) := by rw [(Run.request_some hrq).1]; exact (hz.honest r hr).2.1
  have hg' : ∀ j, I.rq.plan.fresh ≤ j → j < I.rq.plan.nonces →
      I.gOld j = Nunatak.gOf fun K => noncePiece (![seed 0, seed 1, I.seedC] K) I.sid I.rq.plan j := by
    rw [show I.seedC = seed 2 from rfl, seeds_vec]; exact hgold
  -- the three families of relations hold over one choice of dealt halves
  obtain ⟨h, hdl, hs0, hs1⟩ : ∃ h : (side : Side) → Halves side,
      HoldsOn (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape (localWith A rq sd (seed 0) (seed 1) h 0 side k c))
        (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape (localWith A rq sd (seed 0) (seed 1) h 1 side k c)) ∧
      HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape 0 (localWith A rq sd (seed 0) (seed 1) h 0 side k c))
        (I.secondTables st 0) ∧
      HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape 1 (localWith A rq sd (seed 0) (seed 1) h 1 side k c))
        (I.secondTables st 1) := by
    have own : HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape r.me
        (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P) r.me side k c)) (I.secondTables st r.me) :=
      signer_holds_run hST I P st (seed 0) (seed 1) (inputs_seedD A r rq sd seed) hhalf
    by_cases hd : c.At rq.plan.roles 0
    · -- a corrupt dealer: both signers are honest
      have hoh : ¬ c.At rq.plan.roles (roleOf (1 - r.me)) := fun h' =>
        roleOf_ne_zero _ (Corruption.At_unique h' hd)
      obtain ⟨r'', hr'', hme, hsd'', P'', hP'', hh'', hg'', hth, hop, -⟩ := hother hoh
      have oth := signer_holds_other hST hC A rq sd seed r r'' st P'' hme hh'' hg'' hth hop
      refine ⟨Inputs.dealtIn (if r.me = 1 then P else P''),
        dealer_holds_corrupt hST A rq sd seed r r'' st P P'' hd hr'' hme hsd'' hP'' hnd, ?_⟩
      rcases Fin2.cases' r.me with h0 | h1
      · have h1'' : r''.me = 1 := by rcases Fin2.cases' r''.me with e | e <;> simp_all
        rw [h0] at own; rw [h1''] at oth
        simp only [h0, show ¬ (0 : Signer) = 1 by decide, if_false]
        refine ⟨?_, oth⟩
        rw [lanes.2.2.2 rq _ (fun side k c => Engine.Adder.signerRel₁ side.shape 0
          (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P) 0 side k c))
          fun side k _ => funext fun c => by rw [localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (Inputs.dealtIn P)]]
        exact own
      · have h0'' : r''.me = 0 := by rcases Fin2.cases' r''.me with e | e <;> simp_all
        rw [h1] at own; rw [h0''] at oth
        simp only [h1, if_true]
        refine ⟨?_, own⟩
        rw [lanes.2.2.2 rq _ (fun side k c => Engine.Adder.signerRel₁ side.shape 0
          (localWith A rq sd (seed 0) (seed 1) (Inputs.dealtIn P'') 0 side k c))
          fun side k _ => funext fun c => by rw [localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (Inputs.dealtIn P'')]]
        exact oth
    · -- an honest dealer
      refine ⟨dealtHalves A rq sd (seed 0) (seed 1), dealer_holds_honest A rq sd (seed 0) (seed 1) hST, ?_⟩
      rw [lanes.2.2.2 rq _ (fun side k c => Engine.Adder.signerRel₁ side.shape r.me
          (localWith A rq sd (seed 0) (seed 1) (dealtHalves A rq sd (seed 0) (seed 1)) r.me side k c))
          fun side k hk => funext fun c => by
            rcases Fin2.cases' r.me with h0 | h1
            · rw [h0, localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (dealtHalves A rq sd (seed 0) (seed 1))]
            · simp only [localWith, hdealt hd h1 side k hk]] at own
      have oth : HoldsOn (batchTables rq fun side k c => Engine.Adder.signerRel₁ side.shape (1 - r.me)
          (localWith A rq sd (seed 0) (seed 1) (dealtHalves A rq sd (seed 0) (seed 1)) (1 - r.me) side k c))
          (I.secondTables st (1 - r.me)) := by
        by_cases hco : c.At rq.plan.roles (roleOf (1 - r.me))
        · exact signer_holds_corrupt hST A rq sd seed r st hco hns
        · obtain ⟨r'', hr'', hme, hsd'', P'', hP'', hh'', hg'', hth, hop, hdl''⟩ := hother hco
          have hme'' : r''.me = 1 - r.me := Fin2.eq_of_ne_of_ne hme (Fin2.sub_ne r.me)
          have oth := signer_holds_other hST hC A rq sd seed r r'' st P'' hme hh'' hg'' hth hop
          rw [lanes.2.2.2 rq _ (fun side k c => Engine.Adder.signerRel₁ side.shape r''.me
              (localWith A rq sd (seed 0) (seed 1) (dealtHalves A rq sd (seed 0) (seed 1)) r''.me side k c))
              fun side k hk => funext fun c => by
                rcases Fin2.cases' r''.me with h0 | h1
                · rw [h0, localWith_zero_dealt A rq sd (seed 0) (seed 1) _ (dealtHalves A rq sd (seed 0) (seed 1))]
                · simp only [localWith, hdl'' hd h1 side k hk]] at oth
          rw [hme''] at oth
          exact oth
      rcases Fin2.cases' r.me with h0 | h1
      · rw [h0] at own oth; exact ⟨own, oth⟩
      · rw [h1] at own oth; exact ⟨oth, own⟩
  have := rounds F M I st (seed 0) (seed 1) h hOk (inputs_seedD A r rq sd seed) hg' hdl hs0 hs1
  rw [show I.seedC = seed 2 from rfl, seeds_vec] at this
  exact this
end Done
end Nunatak.Engine
