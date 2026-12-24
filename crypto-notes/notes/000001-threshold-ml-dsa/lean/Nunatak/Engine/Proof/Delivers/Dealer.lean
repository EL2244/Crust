import Nunatak.Engine.Proof.Delivers.Exchange
/-! # The parts of a dealer that adds a difference

The value of `dealerWith δ` under fixed oracles, and what the signers read from its parts: the dealt halves with the difference,
equal digests and points, the pairs and tags of the signers' proofs, and tags for signing that decode. With no difference
the dealer is the honest one, and the exchange is honest. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem dealtHalves_item (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (s : Side) (k : Fin cap)
    (c : Fin s.coords) (hk : k.val < rq.plan.items s) : dealtHalves A rq sd sA sB s k c =
      dealtOf s.shape (dealerCoord A rq sd sA sB s k c).1 (dealerCoord A rq sd sA sB s k c).2.1
        (dealerCoord A rq sd sA sB s k c).2.2.1 (dealerCoord A rq sd sA sB s k c).2.2.2 := if_pos hk

/-- The inputs of a dealer that adds `δ`. -/
structure Deal (F : Field₂) (M : EtaMac) where
  (δ : (side : Side) → Halves side) (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (keyA keyB : ModPair)

namespace Deal
variable (d : Deal F M)
/-- The dealer's program. -/
def prog : Ask F M (Message F M) := dealerWith d.δ d.A d.rq d.sd d.sA d.sB d.keyA d.keyB
/-- The halves that it deals. -/
def h (side : Side) : Halves side := dealtHalves d.A d.rq d.sd d.sA d.sB side + d.δ side
/-- The signers' values as it forms them. -/
def loc := Facts.localWith d.A d.rq d.sd d.sA d.sB d.h
/-- The tables of its proof at the first and at the second verifier. -/
def t₁ := batchTables d.rq fun side k i => Adder.dealerRel₁ side.shape (d.loc 0 side k i)
def t₂ := batchTables d.rq fun side k i => Adder.dealerRel₂ side.shape (d.loc 1 side k i)
/-- The tables of signer `j`'s proof at the dealer. -/
def own (j : Signer) := batchTables d.rq fun side k i => Adder.signerRel₁ side.shape j (d.loc j side k i)
/-- The call for the digest of the dealt halves. -/
def first : Call F M := .digest (d.sB d.sd).salt d.sd (.dealt (d.h .nonce, d.h .commit))
/-- Its proof, from the digest of the dealt halves. -/
def proof (g0 : B64) : Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) :=
  proveFS d.t₁.1 d.t₁.2.1 d.t₂.2.1 d.t₁.2.2 d.t₂.2.2 (d.sA d.sd).proofDealer ((d.sB d.sd).proofDealer 0) (d.sB d.sd).salt
    d.sd g0
/-- The value of its proof. -/
def fs := ev o (d.proof (o d.first))
/-- Its plain part for `E₁`, from the digests and the weights of `E₂`'s proof. -/
def oneOf (gs : Fin 6 → B64) (w : ℕ → F.E) : PartOne F M :=
  (gs, Check.Field.pair₁ F (d.own 1).1 (d.own 1).2.1 (d.own 1).2.2 w ((d.sB d.sd).proof 1) (points ((d.sA d.sd).coins 1)),
    coinTags ((d.sB d.sd).coinKeys 1) ((d.sA d.sd).coins 1),
    fun k => encodeTag ((signingTags d.A d.rq d.sd d.sA d.sB 0 d.keyA).1 k),
    fun a => encodeAttempt ((signingTags d.A d.rq d.sd d.sA d.sB 0 d.keyA).2 a))
/-- Its plain part for `E₂`, from the levels and the weights of `E₁`'s proof. -/
def twoOf (lv : Fin 5 → LevelVals F) (w : ℕ → F.E) : PartTwo F M :=
  ((d.h .nonce, d.h .commit), lv,
    Check.Field.pair₁ F (d.own 0).1 (d.own 0).2.1 (d.own 0).2.2 w ((d.sA d.sd).proof 0) (points ((d.sB d.sd).coins 0)),
    coinTags ((d.sA d.sd).coinKeys 0) ((d.sB d.sd).coins 0),
    fun k => encodeTag ((signingTags d.A d.rq d.sd d.sB d.sA 1 d.keyB).1 k),
    fun a => encodeAttempt ((signingTags d.A d.rq d.sd d.sB d.sA 1 d.keyB).2 a))
/-- The pad of the part for `E₂`. -/
def pad : PartTwo F M := (d.sB d.sd).padTwo (toCount d.rq.plan.fresh) (toCount d.rq.plan.attempts.length)
/-- The rest of its program, after its proof. -/
def rest (x : (Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) : Ask F M (Message F M) := do
  let w₁ ← weightsOf ((d.sB d.sd).coins 0).1
  let w₂ ← weightsOf ((d.sA d.sd).coins 1).1
  let one' := (d.oneOf x.2.1 w₂ + (d.sA d.sd).padOne).restrict d.rq
  let two' := (d.twoOf x.1 w₁ + d.pad).restrict d.rq
  pure ((one', ← ask' (.mac (d.sA d.sd).linkMac (.one one'))), (two', ← ask' (.mac (d.sB d.sd).linkMac (.two two'))))
theorem prog_eq : d.prog = ask' d.first >>= fun g0 => d.proof g0 >>= d.rest := rfl
/-- Its plain parts. -/
def one : PartOne F M := d.oneOf (d.fs o).2.1 (ev o (weightsOf ((d.sA d.sd).coins 1).1))
def two : PartTwo F M := d.twoOf (d.fs o).1 (ev o (weightsOf ((d.sB d.sd).coins 0).1))
/-- Its message. -/
def msg : Message F M :=
  (((d.one o + (d.sA d.sd).padOne).restrict d.rq, o (.mac (d.sA d.sd).linkMac (.one ((d.one o + (d.sA d.sd).padOne).restrict d.rq)))),
    ((d.two o + d.pad).restrict d.rq, o (.mac (d.sB d.sd).linkMac (.two ((d.two o + d.pad).restrict d.rq)))))
theorem ev_prog : ev o d.prog = d.msg o := by
  rw [prog_eq, ev_bind, ev_bind]
  unfold rest
  simp only [ev_bind, ev_pure]
  rfl
theorem noDraw_proof (g0 : B64) : NoDraw (d.proof g0) := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
theorem noDraw_rest (x) : NoDraw (d.rest x) := fun _ _ _ _ => trivial
theorem noDraw_prog : NoDraw d.prog :=
  noDraw_bind (noDraw_ask' _) fun g0 => noDraw_bind (d.noDraw_proof g0) d.noDraw_rest

/-- The exchange on its parts, with seed `C` and the roundings that the signers kept. -/
def ex (sC : Sid → Seed F M) (g : Signer → ℕ → Vec 5 (ZMod 8)) : Ex F M :=
  ⟨d.A, d.rq, d.sd, ![d.sA, d.sB, sC], g, ![.inl ((d.one o).restrict d.rq), .inr ((d.two o).restrict d.rq)]⟩

variable {d}
theorem h_off (hδ : OnPlan d.rq.plan d.δ) (s : Side) (k : Fin cap) (c : Fin s.coords) (l : Nunatak.Adder.Slot s.n)
    (hl : ¬ (k.val < d.rq.plan.items s ∧ Nunatak.Adder.Dealt s.shape l)) : d.h s k c l = 0 := by
  have h1 : d.δ s k c l = 0 := by_contra fun e => hl (hδ s k c l e)
  have h2 : dealtHalves d.A d.rq d.sd d.sA d.sB s k c l = 0 := by
    by_cases hk : k.val < d.rq.plan.items s
    · exact (congrFun (dealtHalves_item d.A d.rq d.sd d.sA d.sB s k c hk) l).trans (if_neg fun e => hl ⟨hk, e⟩)
    · exact congrFun (show dealtHalves d.A d.rq d.sd d.sA d.sB s k c = 0 from if_neg hk) l
  show dealtHalves d.A d.rq d.sd d.sA d.sB s k c l + d.δ s k c l = 0
  rw [h1, h2, add_zero]
theorem two_dealt (hδ : OnPlan d.rq.plan d.δ) : ((d.two o).restrict d.rq).1 = (d.h .nonce, d.h .commit) := by
  refine Prod.ext ?_ ?_
  · funext k c l
    show (if _ then d.h .nonce k c l else 0) = d.h .nonce k c l
    split
    · rfl
    · next hl => exact (h_off hδ .nonce k c l hl).symm
  · funext k c l
    show (if _ then d.h .commit k c l else 0) = d.h .commit k c l
    split
    · rfl
    · next hl => exact (h_off hδ .commit k c l hl).symm
theorem dealtIn_two (hδ : OnPlan d.rq.plan d.δ) : Inputs.dealtIn (.inr ((d.two o).restrict d.rq) : Part F M) = d.h := by
  funext s
  cases s
  · exact congrArg Prod.fst (two_dealt o hδ)
  · exact congrArg Prod.snd (two_dealt o hδ)
theorem fs_answer : Facts.answerOf o (d.proof (o d.first)) =
    some ((d.fs o).1, (d.fs o).2.1, (d.fs o).2.2.1, (d.fs o).2.2.2) := answer_ev o (d.noDraw_proof _)
theorem fs_levels (K : Known) (i : Fin 5) : (d.fs o).1 i = Check.Field.level F d.t₁.1 d.t₁.2.1 d.t₂.2.1 d.t₁.2.2 d.t₂.2.2
    (d.fs o).2.2.2 (d.sA d.sd).proofDealer ((d.sB d.sd).proofDealer 0) (d.fs o).2.2.1 i :=
  (K.sameCoins.2.1 F M o _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fs_answer o)).2.2 i
theorem shape₁ (K : Known) : d.t₁.1 = planShape d.rq := (K.restrict.2.2.2.2.2.2.2.2.2 d.rq (d.loc 0)).1
theorem shape₂ (K : Known) : d.t₂.1 = planShape d.rq := (K.restrict.2.2.2.2.2.2.2.2.2 d.rq (d.loc 1)).2
theorem two_levels (K : Known) : ((d.two o).restrict d.rq).2.1 = (d.fs o).1 := by
  refine K.restrict.2.2.2.2.2.2.2.1 F M d.rq (d.two o) fun i p hp => ?_
  show (d.fs o).1 i p = 0
  rw [fs_levels o K]
  exact K.restrict.2.2.2.2.2.2.2.2.1 F _ _ _ _ _ _ _ _ _ i p (by rw [shape₁ K]; exact hp)

variable (sC : Sid → Seed F M) (g : Signer → ℕ → Vec 5 (ZMod 8))
theorem digests_one : ev o (((d.ex o sC g).I 0).digests ((d.ex o sC g).P 0)) = (d.fs o).2.1 := rfl
theorem digests_two (K : Known) (hδ : OnPlan d.rq.plan d.δ) :
    ev o (((d.ex o sC g).I 1).digests ((d.ex o sC g).P 1)) = (d.fs o).2.1 := by
  obtain ⟨gs, e0, e1, e2⟩ := K.sameCoins.2.2.2 F M o ((d.ex o sC g).I 1) ((d.two o).restrict d.rq)
  obtain ⟨f1, f2, -⟩ := K.sameCoins.2.1 F M o _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fs_answer (d := d) o)
  refine (ev_of_answer o e0).trans (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [e1, f1, two_dealt o hδ]; rfl
  · rw [e2, f2, two_levels o K]; rfl
theorem coins_eq (K : Known) (j : Signer) :
    ev o (((d.ex o sC g).I j).dealerCoins (d.fs o).2.1) = ((d.fs o).2.2.2, (d.fs o).2.2.1) :=
  ev_of_answer o (K.sameCoins.1 F M o ((d.ex o sC g).I j) _ _ _ _ _ _ _ _ _ _ _ _ _ (fs_answer o))
theorem loc_eq (K : Known) (hδ : OnPlan d.rq.plan d.δ) (j : Signer) (st : RunState F M) :
    ((d.ex o sC g).I j).loc ((d.ex o sC g).P j) st = d.loc j := by
  rcases signer_cases j with rfl | rfl
  · exact (K.sameTables.1 F M _ _ st d.sA d.sB rfl).trans rfl
  · refine (K.sameTables.1 F M _ _ st d.sA d.sB rfl).trans ?_
    show Facts.localWith _ _ _ _ _ (Inputs.dealtIn (.inr ((d.two o).restrict d.rq) : Part F M)) _ = _
    rw [dealtIn_two o hδ]; rfl
theorem tables_one (K : Known) (hδ : OnPlan d.rq.plan d.δ) (st : RunState F M) :
    ((d.ex o sC g).I 0).dealerTables ((d.ex o sC g).P 0) st = d.t₁ := by
  unfold Inputs.dealerTables
  rw [loc_eq o sC g K hδ]
  simp only [show ((d.ex o sC g).I 0).me = 0 from rfl, if_true]
  rfl
theorem tables_two (K : Known) (hδ : OnPlan d.rq.plan d.δ) (st : RunState F M) :
    ((d.ex o sC g).I 1).dealerTables ((d.ex o sC g).P 1) st = d.t₂ := by
  unfold Inputs.dealerTables
  rw [loc_eq o sC g K hδ]
  simp only [show ((d.ex o sC g).I 1).me = 1 from rfl, one_ne_zero, if_false]
  rfl
theorem u_eq (K : Known) (hδ : OnPlan d.rq.plan d.δ) (j : Signer) : (d.ex o sC g).u j = d.own j := by
  unfold Ex.u Inputs.firstTables
  rw [loc_eq o sC g K hδ]
  rfl
theorem first_one (K : Known) (hδ : OnPlan d.rq.plan d.δ) (st : RunState F M) :
    ev o (((d.ex o sC g).I 0).firstPart ((d.ex o sC g).P 0) st) = ((d.fs o).2.2.1 4,
      Check.Field.pair₁ F d.t₁.1 d.t₁.2.1 d.t₁.2.2 (d.fs o).2.2.2 (d.sA d.sd).proofDealer (d.fs o).2.2.1) := by
  unfold Inputs.firstPart
  rw [ev_bind, ev_bind, digests_one, coins_eq o sC g K, tables_one o sC g K hδ]
  rfl
theorem first_two (K : Known) (hδ : OnPlan d.rq.plan d.δ) (st : RunState F M) :
    ev o (((d.ex o sC g).I 1).firstPart ((d.ex o sC g).P 1) st) = ((d.fs o).2.2.1 4,
      Check.Field.pair₂ F d.t₂.1 d.t₂.2.1 d.t₂.2.2 (d.fs o).2.2.2 (d.fs o).1 ((d.sB d.sd).proofDealer 0) (d.fs o).2.2.1) := by
  unfold Inputs.firstPart
  rw [ev_bind, ev_bind, digests_two o sC g K hδ, coins_eq o sC g K, tables_two o sC g K hδ, ← two_levels o K]
  rfl
/-- The test of the dealer's proof on the value `x` of its proof. -/
def Passes (d : Deal F M) (x : (Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) : Prop :=
  Check.Field.test F (Check.Field.pair₁ F d.t₁.1 d.t₁.2.1 d.t₁.2.2 x.2.2.2 (d.sA d.sd).proofDealer x.2.2.1)
    (Check.Field.pair₂ F d.t₂.1 d.t₂.2.1 d.t₂.2.2 x.2.2.2 x.1 ((d.sB d.sd).proofDealer 0) x.2.2.1)
/-- The exchange is honest once the dealer's proof passes its test. -/
theorem honest (K : Known) (hδ : OnPlan d.rq.plan d.δ) (ok : d.rq.plan.Ok) (old : ∀ n, d.rq.plan.fresh ≤ n → g 0 n = g 1 n)
    (hp : d.Passes (d.fs o)) : (d.ex o sC g).Honest o where
  ok := ok
  old := old
  gs := (digests_one o sC g).trans (digests_two o sC g K hδ).symm
  point st st' := by rw [first_one o sC g K hδ, first_two o sC g K hδ]
  test st st' := by rw [first_one o sC g K hδ, first_two o sC g K hδ]; exact hp
  tags j := by rcases signer_cases j with rfl | rfl <;> rfl
  pair j := by
    rw [u_eq o sC g K hδ]
    rcases signer_cases j with rfl | rfl <;> rfl
theorem tags_one (K : Known) : Part.tags F M ((d.ex o sC g).P 0) = some ((signingTags d.A d.rq d.sd d.sA d.sB 0 d.keyA).1,
    fun a => if a.val < d.rq.plan.attempts.length then (signingTags d.A d.rq d.sd d.sA d.sB 0 d.keyA).2 a else 0) :=
  K.sameTags.2.2.2.2.2.1 F M d.rq ((d.one o).1, (d.one o).2.1, (d.one o).2.2.1) _ _
theorem tags_two (K : Known) : Part.tags F M ((d.ex o sC g).P 1) = some ((signingTags d.A d.rq d.sd d.sB d.sA 1 d.keyB).1,
    fun a => if a.val < d.rq.plan.attempts.length then (signingTags d.A d.rq d.sd d.sB d.sA 1 d.keyB).2 a else 0) :=
  K.sameTags.2.2.2.2.2.2 F M d.rq ((d.two o).1, (d.two o).2.1, (d.two o).2.2.1, (d.two o).2.2.2.1) _ _

/-! ## No difference -/
theorem tables_zero (K : Known) (h0 : d.δ = 0) (j : Signer)
    (rel : (side : Side) → Nunatak.Adder.Local side.n → List (List Bit × Bit)) :
    (batchTables d.rq fun side k i => rel side (d.loc j side k i)) =
      batchTables d.rq fun side k i => rel side (localAtDealer d.A d.rq d.sd d.sA d.sB j side k i) := by
  refine K.lanes.2.2.2 d.rq _ _ fun s k hk => funext fun c => congrArg (rel s) ?_
  rw [K.sameTables.2.1 F M d.A d.rq d.sd d.sA d.sB j s k c hk]
  have : d.h = dealtHalves d.A d.rq d.sd d.sA d.sB := by funext s; simp [h, h0]
  rw [loc, this]
theorem holds_zero (K : Known) (h0 : d.δ = 0) : Facts.HoldsOn d.t₁ d.t₂ := by
  rw [t₁, t₂, tables_zero K h0 0 fun s => Adder.dealerRel₁ s.shape, tables_zero K h0 1 fun s => Adder.dealerRel₂ s.shape]
  exact K.dealerHolds F M d.A d.rq d.sd d.sA d.sB
theorem slots_le (K : Known) (ok : d.rq.plan.Ok) : d.t₁.1.sum ≤ Facts.maxSlots := by
  rw [t₁, K.lanes.1 d.rq _ _ (K.sizes.1 (d.loc 0) 0 0 0 0).1]
  exact (K.sizes.2.1 _ _ ok.1 ok.2.2.1).1
theorem passes_zero (K : Known) (h0 : d.δ = 0) (ok : d.rq.plan.Ok) : d.Passes (d.fs o) := by
  unfold Passes
  rw [funext (fs_levels o K), shape₂ K, ← shape₁ K]
  exact field_complete K.sizes F _ (slots_le K ok) _ _ _ _ (holds_zero K h0) _ _ _ _
theorem onPlan_zero (plan : Plan) : OnPlan plan 0 := fun _ _ _ _ h => absurd rfl h
end Deal

/-- With no difference the dealer is the honest dealer. -/
theorem dealerWith_zero (K : Known) (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (keyA keyB : ModPair) :
    dealerWith 0 A rq s sA sB keyA keyB = dealer A rq s sA sB keyA keyB := by
  let d : Deal F M := ⟨0, A, rq, s, sA, sB, keyA, keyB⟩
  have e1 := Deal.tables_zero (d := d) K rfl 0 fun s => Adder.dealerRel₁ s.shape
  have e2 := Deal.tables_zero (d := d) K rfl 1 fun s => Adder.dealerRel₂ s.shape
  have e3 := Deal.tables_zero (d := d) K rfl 0 fun s => Adder.signerRel₁ s.shape 0
  have e4 := Deal.tables_zero (d := d) K rfl 1 fun s => Adder.signerRel₁ s.shape 1
  have e5 : d.h = dealtHalves A rq s sA sB := by funext s; simp [Deal.h, d]
  change d.prog = _
  rw [Deal.prog_eq]
  unfold Deal.proof Deal.rest Deal.oneOf Deal.twoOf Deal.first Deal.own Deal.t₁ Deal.t₂
  rw [e1, e2, e3, e4, e5]
  rfl
end Nunatak.Engine.Delivery
