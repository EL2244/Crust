import Refine.Nunatak.Proof.Signer.Mid
import Refine.Nunatak.Proof.Dealer.Proofs
import Refine.Nunatak.Proof.Dealer.Bits
import Refine.Nunatak.Proof.Check.Congr
/-! # What the two proofs of the exchange read of the model -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange.Prove
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open _root_.Nunatak.Adder (Bit bit)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}

/-! ## States with the same halves -/

section Same
variable (e : halvesOf st' = halvesOf st)
include e
theorem openedOn_eq : I.openedOn st' = I.openedOn st := by unfold Inputs.openedOn Inputs.opened; rw [e]
theorem indices_eq : I.indices st' = I.indices st := by
  funext s; cases s
  · rfl
  · have g : I.gAt st' = I.gAt st := by unfold Inputs.gAt Inputs.gFresh; rw [openedOn_eq e]
    funext a c; simp only [Inputs.indices, g]
theorem loc_eq : I.loc P st' = I.loc P st := by unfold Inputs.loc; rw [indices_eq e]
theorem sentOn_eq : I.sentOn st' = I.sentOn st := by unfold Inputs.sentOn; rw [e]
theorem myHalf_eq : I.myHalf P st' = I.myHalf P st := by unfold Inputs.myHalf; rw [loc_eq e, indices_eq e, openedOn_eq e]
theorem firstTables_eq : I.firstTables P st' = I.firstTables P st := by unfold Inputs.firstTables; rw [loc_eq e]
theorem secondTables_eq : I.secondTables st' = I.secondTables st := by
  unfold Inputs.secondTables; rw [indices_eq e, openedOn_eq e, sentOn_eq e]
theorem mineN_eq : mineN st' = mineN st := by unfold mineN; rw [e]
theorem theirsN_eq : theirsN st' = theirsN st := by unfold theirsN; rw [e]
theorem adding_same (h : Adding I P st x) : Adding I P st' x := by
  have l : ownLocals I P st' = ownLocals I P st := by funext s c; cases s <;> simp only [ownLocals, loc_eq e] <;> rfl
  have ev : EvalAt I P st' = EvalAt I P st := by unfold EvalAt rBits eBits; rw [l, indices_eq e, openedOn_eq e]
  have g : GotAt I st' = GotAt I st := by unfold GotAt gotBits; rw [sentOn_eq e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mineN_eq e, theirsN_eq e]; exact h.counts
  · rw [e, myHalf_eq e]; exact h.honest
  · rw [ev, theirsN_eq e]; exact h.nonce
  · rw [ev, l, mineN_eq e, theirsN_eq e]; exact h.commit
  · rw [g, theirsN_eq e]; exact h.got
end Same
theorem seen {v : Seen} (h : view st' = v) : halvesOf st' true = v.mine ∧ halvesOf st' false = v.theirs ∧ coinsIn st' = v.coins ∧
    levelsIn st' = v.levels ∧ coinsOut st' = v.shown ∧ levelsOut st' = v.sent := by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem halves_of (a : halvesOf st' true = halvesOf st true) (b : halvesOf st' false = halvesOf st false) :
    halvesOf st' = halvesOf st := by funext c; cases c; exacts [b, a]

/-! ## Readers -/

section Follows
variable {α β γ : Type} {r : Reader α} {y : Slice U8} {a a' a'' : ℕ} {res : core.result.Result β Abort} {Q : α → β → Prop}
theorem cases (h : Follows r y a res a' Q) : (∃ e, r ((bytes y.val).drop a) = .error e ∧ res = .Err e) ∨
    ∃ v z, r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a') ∧ res = .Ok z ∧ a ≤ a' ∧ a' ≤ y.val.length ∧ Q v z := by
  unfold Follows at h
  split at h
  · exact .inl ⟨_, ‹_›, h⟩
  · obtain ⟨z, b, c, d, rfl, f⟩ := h; exact .inr ⟨_, z, ‹_›, b, c, d, f⟩
theorem of_error {e} (h : r ((bytes y.val).drop a) = .error e) : Follows r y a (.Err e : core.result.Result β Abort) a' Q := by
  unfold Follows; rw [h]
theorem of_ok {v z} (h : r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a')) (l : a ≤ a') (l' : a' ≤ y.val.length)
    (q : Q v z) : Follows r y a (.Ok z) a' Q := by
  unfold Follows; rw [h]; exact ⟨z, rfl, l, l', rfl, q⟩
theorem run_bind (f : α → Reader γ) (D : Bytes) : (r >>= f) D = match r D with
    | .error e => .error e
    | .ok (v, D') => f v D' := by
  show (r D >>= _) = _
  rcases r D with e | ⟨v, D'⟩ <;> rfl
theorem run_map (f : α → γ) (D : Bytes) : (f <$> r) D = match r D with
    | .error e => .error e
    | .ok (v, D') => .ok (f v, D') := by
  show (r D >>= _) = _
  rcases r D with e | ⟨v, D'⟩ <;> rfl
theorem run_refuse (c : Prop) (e) (D : Bytes) : refuse c e D = if c then .error e else .ok ((), D) := by
  unfold refuse; split <;> rfl
theorem run_pure (v : α) (D : Bytes) : (pure v : Reader α) D = .ok (v, D) := rfl
theorem cut_length {n D v D'} (h : cut n D = .ok (v, D')) : v.length = n := by
  unfold cut at h
  split at h
  · cases h
  · cases h; simp; omega
end Follows

/-! ## The check over GF(2^256) -/

abbrev gfR := Check.gfReading
theorem plenty_gf {N} (f : ℕ → Fin 256) : Check.Plenty gfR f 0 N := fun _ => trivial
theorem tab_gf (l : List U8) : Check.tab gfR l = bitsSeq l := rfl
theorem isNode_iff (z : GF) : Check.IsNode gfOf z ↔ ∃ i, z = gfNode i :=
  ⟨fun ⟨k, a, b⟩ => ⟨⟨k, a⟩, b.symm⟩, fun ⟨i, b⟩ => ⟨i.val, i.isLt, b.symm⟩⟩
theorem weightsOf_eq (ans : Replies) (sd) : val ans (weightsOf sd) = weightsFrom (ans (.weights sd)) := rfl
theorem first_shape : (I.firstTables P st).1 = laneProducts .First I.rq.plan.fresh I.rq.plan.attempts.length :=
  batchTables_fst (sized_signer₁ _ _)
theorem second_shape (j) : (I.secondTables st j).1 = laneProducts .First I.rq.plan.fresh I.rq.plan.attempts.length :=
  batchTables_fst (sized_signer₂ _ _ _ _)
theorem slots_le (ok : I.rq.plan.Ok) : signerSlots I.rq.plan ≤ 2 ^ 20 := signer_slots I.rq.plan ▸ (lane_le ok).1
theorem fieldAt_past {y : Bytes} {a : ℕ} (h : y.length ≤ a) : fieldAt y a = 0 := by
  have : fieldAt y a = gfOf 0 := by simp [fieldAt, List.drop_eq_nil_of_le h, number]
  rw [this]; simp [gfOf]
theorem readVals_eq {y : Bytes} {n : ℕ} (l : y.length = 32 * n) (hn : n ≤ 128) :
    Check.readVals (R := gfR) y = Check.Field.vals gfField (levelAt n y) := by
  funext p
  have e : Check.readVals (R := gfR) y p = fieldAt y (32 * p) := by
    show fieldAt ((y.drop (32 * p)).take 32) 0 = _
    simp [fieldAt, List.take_take]
  rw [e]
  unfold Check.Field.vals levelAt
  by_cases a : p < n
  · rw [dif_pos (by omega)]; exact (if_pos a).symm
  · rw [fieldAt_past (by omega)]
    split
    · exact (if_neg a).symm
    · rfl
/-- A signer's factors as the second verifier's do not read the bits received. -/
theorem factors_free (rq : Request) (j : Signer) (r e t t' : (s : Side) → Fin Engine.cap → Fin s.coords → ℕ → Bit) :
    (batchTables rq fun s k c => Adder.signerRel₂ s.shape j (r s k c) (e s k c) (t s k c)).2.1 =
      (batchTables rq fun s k c => Adder.signerRel₂ s.shape j (r s k c) (e s k c) (t' s k c)).2.1 := by
  have a (s : Side) (k c) : (Adder.signerRel₂ s.shape j (r s k c) (e s k c) (t s k c)).flatMap (·.1) =
      (Adder.signerRel₂ s.shape j (r s k c) (e s k c) (t' s k c)).flatMap (·.1) := by
    simp only [Adder.signerRel₂, List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.cons_append]
  have b := (batchTables_fst (rq := rq) (sized_signer₂ j r e t)).trans (batchTables_fst (sized_signer₂ j r e t')).symm
  simp only [batchTables, tablesOf] at b ⊢
  rw [b]
  simp only [lane, List.flatMap_append, List.flatMap_assoc, a]
theorem signerRel₂_congr (s : Side) (j : Signer) (r : ℕ → Bit) {e e' t t' : ℕ → Bit} (he : ∀ p, 3 ≤ p → p < s.n → e p = e' p)
    (ht : ∀ p, 3 ≤ p → p < s.n → t p = t' p) : Adder.signerRel₂ s.shape j r e t = Adder.signerRel₂ s.shape j r e' t' := by
  have n : s.shape.n = s.n ∧ s.shape.w = 3 ∧ 4 ≤ s.shape.b ∧ s.shape.b < s.n := by cases s <;> decide
  have ab (k : ℕ) (hk : s.shape.b + k ≤ s.n) : Adder.alphaBeta s.shape r e k = Adder.alphaBeta s.shape r e' k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Adder.alphaBeta]; rw [ih (by omega), he _ (by omega) (by omega)]
  unfold Adder.signerRel₂
  rw [ht _ (by omega) (by omega)]
  refine congrArg₂ (· ++ ·) (congrArg _ ?_) ?_
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [he _ (by omega) (by omega), ht _ (by omega) (by omega)]
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [ab k (by omega), he _ (by omega) (by omega), ht _ (by omega) (by omega)]
/-- The source of the weights of a signer's proof. -/
theorem weights_agree [nunatak.Ext] (L : Check.GfLaws) {tr p ans} (G : Answers tr p ans) (seed : Std.Array U8 32#usize)
    (C : Check.Coins gfR) {n : ℕ} (hn : n ≤ 2 ^ 20) (w : C.w = val ans (weightsOf (fieldAt (bytes seed.val) 0))) (k : ℕ) :
    Check.Agrees gfR nunatak.field.Gf256.Insts.NunatakFieldFieldU8 C n k (.Weights seed) := by
  intro _ m hm
  have l : m.val ≤ relCap := by unfold relCap; omega
  obtain ⟨v, e, len, at'⟩ := WP.spec_imp_exists (G.weights seed m l)
  show nunatak.field.Gf256.Insts.NunatakFieldFieldU8.weights seed m ⦃ v => Check.Held gfR v.val n C.w ⦄
  rw [show nunatak.field.Gf256.Insts.NunatakFieldFieldU8.weights seed m = ok v from L.2.2.2.1 seed m v e]
  refine (WP.spec_ok _).2 ⟨len.trans hm, fun _ _ => trivial, fun j hj => ?_⟩
  have a : j < relCap := by omega
  have b : j < v.val.length := by omega
  rw [w]
  have z : val ans (weightsOf (fieldAt (bytes seed.val) 0)) j = ans (.weights (fieldAt (bytes seed.val) 0)) ⟨j, a⟩ := dif_pos a
  refine Eq.trans ?_ ((at' ⟨j, a⟩ v.val[j] (by simp [b])).trans z.symm)
  simp [Check.rd, b]; rfl

/-! ## The proofs move on -/

variable (h : Proving S I P st x)
include h
theorem coins_length : x.own_coins.val.length = (coinsIn st).length := h.coins.length_eq.trans List.length_zipIdx
theorem proving_coin {c z} {v : alloc.vec.Vec (nunatak.proof.Coin nunatak.field.Gf256)}
    (e : view st' = { view st with coins := (view st).coins ++ [c] }) (k : (coinsIn st).length < 5)
    (l : (coinsIn st).length ≤ levelsOut st) (m : mineN st = I.total) (hv : v.val = x.own_coins.val ++ [z])
    (hz : match z with
      | .Weights seed => (coinsIn st).length = 0 ∧ bytes seed.val = fieldBytes c.1
      | .Point y => (coinsIn st).length ≠ 0 ∧ gf y = c.1
      | .Oracle .. => False) : Proving S I P st' { x with own_coins := v } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := seen e
  replace h₃ : coinsIn st' = coinsIn st ++ [c] := h₃
  replace h₄ : levelsIn st' = levelsIn st := h₄
  replace h₅ : coinsOut st' = coinsOut st := h₅
  replace h₆ : levelsOut st' = levelsOut st := h₆
  have s := halves_of h₁ h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := h.counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₃, h₄, h₅, h₆, mineN_eq s, theirsN_eq s, List.length_append]
    exact ⟨a₁, a₂, a₃, by omega, by simp; omega, a₆, a₇, a₈, fun _ => m, a₀⟩
  · show List.Forall₂ _ v.val _
    rw [hv, h₃, List.zipIdx_append]
    refine List.rel_append h.coins (.cons ?_ .nil)
    cases z <;> simpa using hz
  · have := h.prover
    show match x.prover with | none => _ | some y => _
    rw [h₅, h₆, theirsN_eq s, firstTables_eq s, secondTables_eq s]
    cases o : x.prover <;> rw [o] at this
    · exact this
    · obtain ⟨a, u, v, b, d, f⟩ := this
      refine ⟨a, u, v, b, d, f.congr ⟨fun w => ?_, fun j w => ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
      · simp only [ownCoins, h₃]; rw [List.getD_append _ _ _ _ (by omega)]
      · simp only [ownCoins, h₃]; rw [List.getD_append _ _ _ _ (by omega)]
  · rw [h₄, secondTables_eq s]; exact h.verifier
  · rw [h₄, h₆]; exact h.streams
theorem proving_shown {n : Usize} (e : view st' = { view st with shown := (view st).shown + 1 }) (hn : n.val = coinsOut st + 1)
    (k : coinsOut st < 5) (d : theirsN st = I.total) (p : x.prover.isSome) : Proving S I P st' { x with shown := n } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := seen e
  replace h₃ : coinsIn st' = coinsIn st := h₃
  replace h₄ : levelsIn st' = levelsIn st := h₄
  replace h₅ : coinsOut st' = coinsOut st + 1 := h₅
  replace h₆ : levelsOut st' = levelsOut st := h₆
  have s := halves_of h₁ h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := h.counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₃, h₄, h₅, h₆, mineN_eq s, theirsN_eq s]
    exact ⟨a₁, a₂, hn, a₄, a₅, by omega, by omega, fun _ => d, a₉, a₀⟩
  · rw [h₃]; exact h.coins
  · have := h.prover
    show match x.prover with | none => _ | some y => _
    rw [h₆, theirsN_eq s, firstTables_eq s, secondTables_eq s, show ownCoins S I st' = ownCoins S I st by simp only [ownCoins, h₃]]
    cases o : x.prover with
    | none => rw [o] at p; cases p
    | some y => rw [o] at this; exact this
  · rw [h₄, secondTables_eq s]; exact h.verifier
  · rw [h₄, h₆]; exact h.streams
theorem proving_sent {n : Usize} {y s₁ s₂ u v} (e : view st' = { view st with sent := (view st).sent + 1 })
    (hn : n.val = levelsOut st + 1) (k : levelsOut st < (coinsIn st).length) (p : x.prover.isSome) (d : theirsN st = I.total)
    (hu : Check.tab gfR u = (I.firstTables P st).2.1) (hv : Check.tab gfR v = (I.secondTables st I.me).2.1)
    (hy : Check.ProverAt y (I.firstTables P st).1 u v (ownCoins S I st) (levelsOut st + 1))
    (g₁ : ∃ f, Draws ((I.seedD I.sid).proof I.me) f ∧
      Mldsa.Gives s₁ f (32 * Check.used (signerSlots I.rq.plan) (levelsOut st + 1)))
    (g₂ : ∃ f, Draws ((I.seedC I.sid).proof I.me) f ∧ Mldsa.Gives s₂ f (if levelsOut st + 1 = 5 then 32 else 0)) :
    Proving S I P st' { x with prover := some y, levels_sent := n, with_v1 := s₁, with_v2 := s₂ } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := seen e
  replace h₃ : coinsIn st' = coinsIn st := h₃
  replace h₄ : levelsIn st' = levelsIn st := h₄
  replace h₅ : coinsOut st' = coinsOut st := h₅
  replace h₆ : levelsOut st' = levelsOut st + 1 := h₆
  have s := halves_of h₁ h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := h.counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₃, h₄, h₅, h₆, mineN_eq s, theirsN_eq s]
    exact ⟨hn, a₂, a₃, by omega, by omega, a₆, a₇, a₈, a₉, a₀⟩
  · rw [h₃]; exact h.coins
  · show _ ∧ _
    rw [h₆, theirsN_eq s, firstTables_eq s, secondTables_eq s, show ownCoins S I st' = ownCoins S I st by simp only [ownCoins, h₃]]
    exact ⟨d, u, v, hu, hv, hy⟩
  · rw [h₄, secondTables_eq s]; exact fun _ => h.verifier p
  · rw [h₄, h₆]; exact ⟨g₁, g₂, h.streams.2.2⟩
theorem proving_level {n : Usize} {lv o s₁ b} (e : view st' = { view st with levels := (view st).levels ++ [lv] })
    (hn : n.val = (levelsIn st).length + 1) (k : (levelsIn st).length < coinsOut st) (p : x.prover.isSome)
    (hb : b = decide ((levelsIn st).length + 1 = 5))
    (ho : match o with
      | none => (levelsIn st).length + 1 = 5
      | some y => (levelsIn st).length + 1 < 5 ∧ ∃ v l, Check.tab gfR v = (I.secondTables st I.other).2.1 ∧
        Check.tab gfR l = (I.secondTables st I.other).2.2 ∧ Check.SideAt (nunatak.proof.Second.side y) false
          (I.secondTables st I.other).1 v l (peerCoins S I) (Check.given₂ (I.secondTables st I.other).1.sum
            fun i => Check.Field.vals gfField ((levelsIn st ++ [lv]).getD i 0)) ((levelsIn st).length + 1))
    (g : ∃ f, Draws ((I.seedC I.sid).proof I.other) f ∧ Mldsa.Gives s₁ f (if (levelsIn st).length + 1 = 5 then 32 else 0)) :
    Proving S I P st' { x with verifier := o, peer_levels := n, with_p := s₁, peer_ok := b } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := seen e
  replace h₃ : coinsIn st' = coinsIn st := h₃
  replace h₄ : levelsIn st' = levelsIn st ++ [lv] := h₄
  replace h₅ : coinsOut st' = coinsOut st := h₅
  replace h₆ : levelsOut st' = levelsOut st := h₆
  have s := halves_of h₁ h₂
  have len : (levelsIn st').length = (levelsIn st).length + 1 := by simp [h₄]
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := h.counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₃, len, h₅, h₆, mineN_eq s, theirsN_eq s]
    exact ⟨a₁, hn, a₃, a₄, a₅, by omega, a₇, a₈, a₉, hb⟩
  · rw [h₃]; exact h.coins
  · have := h.prover
    show match x.prover with | none => _ | some y => _
    rw [h₆, theirsN_eq s, firstTables_eq s, secondTables_eq s, show ownCoins S I st' = ownCoins S I st by simp only [ownCoins, h₃]]
    cases o : x.prover with
    | none => rw [o] at p; cases p
    | some y => rw [o] at this; exact this
  · intro _
    rw [len, h₄, secondTables_eq s]
    cases o <;> exact ho
  · rw [len, h₆]; exact ⟨h.streams.1, h.streams.2.1, g⟩
omit h in
theorem msgs_update {ls : List (LevelVals gfField)} {y : Bytes} {n : ℕ} (k : ls.length < 5) (l : y.length = 32 * n) (hn : n ≤ 128) :
    Function.update (fun i : Fin 5 => Check.Field.vals gfField (ls.getD i 0)) ⟨ls.length, k⟩ (Check.readVals (R := gfR) y) =
      fun i : Fin 5 => Check.Field.vals gfField ((ls ++ [levelAt n y]).getD i 0) := by
  funext i
  by_cases e : i = ⟨ls.length, k⟩
  · subst e; refine (Function.update_self _ _ _).trans ?_; rw [readVals_eq l hn]; simp
  · refine (Function.update_of_ne e _ _).trans ?_
    have : i.val ≠ ls.length := fun x => e (Fin.ext x)
    by_cases a : i.val < ls.length
    · rw [List.getD_append _ _ _ _ a]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

end Refine.Nunatak.Engine.Exchange.Prove
