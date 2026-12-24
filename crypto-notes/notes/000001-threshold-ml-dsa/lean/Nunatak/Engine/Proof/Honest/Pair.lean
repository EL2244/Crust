import Nunatak.Engine.Proof.Honest.Sound
import Nunatak.Engine.Proof.Facts.Holds
import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Lanes
import Nunatak.Engine.Proof.Check.After
/-! # A body between two honest signers: its end, its coin and the test of its fifth level -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
variable {F : Field₂} {M : EtaMac}

/-- The two signers' runs of one batch, at the relay of the body `b` from the second to the first. -/
structure Pair (T : Tab (Call.Reply F M)) (I I' : Inputs F M) (P P' : Part F M) (gs : Fin 6 → B64) (st st' : RunState F M)
    (b : Body F) : Prop where
  A : I'.A = I.A
  rq : I'.rq = I.rq
  sid : I'.sid = I.sid
  me : I'.me = I.other
  seedC : I'.seedC = I.seedC
  gOld : ∀ n, I.rq.plan.fresh ≤ n → I'.gOld n = I.gOld n
  ok : I.rq.plan.Ok
  mine : Sound T I P gs ((I'.seedD I'.sid).coins I.me) st
  theirs : Sound T I' P' gs ((I.seedD I.sid).coins I.other) st'
  got : st.theirs <+: st'.mine
  gave : st'.theirs <+: st.mine
  next : st'.mine[st.theirs.length]? = some b
variable {T : Tab (Call.Reply F M)} {I I' : Inputs F M} {P P' : Part F M} {gs : Fin 6 → B64} {st st' : RunState F M} {b : Body F}
theorem me_add (I : Inputs F M) : I.me.val + I.other.val = 1 := by
  unfold other; rcases I.me with ⟨_ | _ | _, h⟩ <;> first | rfl | omega
theorem other_other {I I' : Inputs F M} (h : I'.me = I.other) : I'.other = I.me := by
  unfold other at *; rw [h]; simp
namespace Pair
variable (h : Pair T I I' P P' gs st st' b)
include h
theorem lengths : st.mine.length + I.me.val = st.theirs.length + 1 ∧ st'.mine.take st.theirs.length = st.theirs ∧
    st'.theirs.take (st.theirs.length + I'.me.val) = st.mine := by
  have h₁ := (List.getElem?_eq_some_iff.1 h.next).1
  have h₂ := h.mine.count; have h₃ := h.theirs.count; have h₄ := h.gave.length_le; have h₅ := me_add I
  rw [h.me] at h₃ ⊢
  refine ⟨by omega, (List.prefix_iff_eq_take.1 h.got).symm, ?_⟩
  rw [h.gave.eq_of_length (by omega)]; exact List.take_of_length_le (by omega)
theorem trueCoin : ∀ x ∈ b.coin, x = (shown ((I'.seedD I'.sid).coins I.me) ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩,
    (otherFromPart P').2 ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩) := fun x hx => by
  rw [(h.theirs.sent _ b h.next).1 x hx, h.lengths.2.1, nextCoin, other_other h.me]; rfl
theorem fin : ∀ t ∈ b.fin, T (.mac (I.seedC I.sid).exchangeMac (endIn I I.other gs st.mine st.theirs { b with fin := none })) =
    some t := fun t ht => by
  have := (h.theirs.sent _ b h.next).2.1 t ht
  rw [h.lengths.2.1, h.lengths.2.2, h.seedC, h.sid] at this
  refine Eq.trans (congrArg (macAt T _) ?_) this
  simp only [endIn, transcript, h.me, other]
  rcases I.me with ⟨_ | _ | _, hl⟩ <;> first | rfl | omega
theorem levels (hl : b.level.isSome) (h4 : (levelsIn st).length = 4) :
    levelsIn st ++ [b.level.getD 0] <+: st'.mine.filterMap (·.level) := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 hl
  have h₁ : st.theirs ++ [b] <+: st'.mine := by
    rw [List.prefix_iff_eq_take, List.length_append, List.length_singleton, List.take_succ, h.lengths.2.1, h.next]; rfl
  simpa [levelsIn, List.filterMap_append, e] using h₁.filterMap (·.level)
theorem tables (hf : Full I st) (hf' : Full I' st') : I'.secondTables st' I'.me = I.secondTables st I.other := by
  have ht : I'.total = I.total := by unfold total nonceOpenings; rw [h.rq]
  have e₁ : halvesOf st false = halvesOf st' true :=
    (h.got.flatMap _).eq_of_length (hf.2.trans (hf'.1.trans ht).symm)
  have e₂ : halvesOf st' false = halvesOf st true :=
    (h.gave.flatMap _).eq_of_length ((hf'.2.trans ht).trans hf.1.symm)
  rw [h.me]
  refine Facts.causal.2.1 F M I' I st' st _ h.A h.rq h.sid h.seedC (h.rq ▸ h.gOld) (fun o _ => ?_) fun o _ => ?_
  · have : I.other ≠ I.me := fun e => by have := me_add I; rw [e] at this; omega
    simp only [h.me, this, decide_true, decide_false, e₁]
  · funext k c; simp only [opened, e₁, e₂, add_comm]
/-- The test of the other's proof passes exactly when the gap of the dealer's pair meets `v̂`. -/
theorem pass {J : Inputs F M} (hJ : J = { I' with gOld := J.gOld }) (hs : shapeOk I.total st b) (hl : b.level.isSome)
    (h4 : (levelsIn st).length = 4) (w : ℕ → F.E) {T' : Tab (Call.Reply F M)} (hT : Extends T T')
    (hw : replay T' (weightsOf ((I.seedD I.sid).coins I.other).1) = some w) :
    Check.Field.test F (otherFromPart P).1 (Check.Field.pair₂ F (I.secondTables st I.other).1 (I.secondTables st I.other).2.1
      (I.secondTables st I.other).2.2 w (fun i => (levelsIn st ++ [b.level.getD 0]).getD i 0)
      ((I.seedC I.sid).proof I.other 0) (points ((I.seedD I.sid).coins I.other))) ↔
    (I.gap P st J P' w).1 * vhat I st w = (I.gap P st J P' w).2 := by
  have hp := h.levels hl h4
  have h5 : 5 ≤ levelsOut st' := by simpa [h4, levelsOut] using hp.length_le
  have hf' := h.theirs.levelFull (by omega)
  have ht := h.tables (h.mine.coinFull (by have := (hs.2.2.2.2.1 hl).2; omega)) hf'
  have hlv (i : Fin 5) : (levelsIn st ++ [b.level.getD 0]).getD i 0 =
      trueLevel I' P' ((I.seedD I.sid).coins I.other) st' w i := by
    obtain ⟨w', a₁, a₂⟩ := h.theirs.levels i (by omega)
    obtain rfl : w' = w := Option.some.inj ((replayMono _ _ _ _ hT a₁).symm.trans hw)
    rw [← a₂, getD_prefix hp (by simp [h4])]
  have hu : (I'.firstTables P' st').1 = (I.secondTables st I.other).1 := by
    unfold firstTables secondTables
    rw [Facts.lanes.1 _ _ _ (Facts.sizes.1 _ _ 0 0 0).2.2.1, Facts.lanes.1 _ _ _ (Facts.sizes.1 (fun _ _ _ => ⟨0, 0, 0⟩) _ _ _ _).2.2.2,
      h.rq]
  have hsum : (I'.firstTables P' st').1.sum ≤ Facts.maxSlots := by
    unfold firstTables
    rw [Facts.lanes.1 _ _ _ (Facts.sizes.1 _ _ 0 0 0).2.2.1, h.rq]
    exact (Facts.sizes.2.1 _ _ h.ok.1 h.ok.2.2.1).2
  have hh := Facts.signerHolds F M I' P' st' fun o ho => h.theirs.halves o (hf'.1 ▸ ho)
  have hg : I.gap P st J P' w = (otherFromPart P).1 - Check.Field.pair₁ F (I'.firstTables P' st').1 (I'.firstTables P' st').2.1
      (I'.firstTables P' st').2.2 w ((I'.seedD I'.sid).proof I'.me) (points ((I.seedD I.sid).coins I.other)) := by
    rw [gap_st I P st st', hJ]
    exact congrArg (fun t : List ℕ × (ℕ → Adder.Bit) × (ℕ → Adder.Bit) => _ - Check.Field.pair₁ F t.1 t.2.1 t.2.2 w _ _)
      (congrFun (congrFun (firstTables_blind I' I'.seedC J.gOld) P') st')
  obtain ⟨s₁, s₂⟩ := Facts.sizes.2.2.2.1 F _ (I'.firstTables P' st').2.1 (I'.secondTables st' I'.me).2.1 (I'.firstTables P' st').2.2
    (I'.secondTables st' I'.me).2.2 w ((I'.seedD I'.sid).proof I'.me) ((I'.seedC I'.sid).proof I'.me 0)
    (points ((I.seedD I.sid).coins I.other)) hsum
  have key := Check.shiftExact (Check.Field.ofBit F) (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F) _
    (Facts.sizes.2.2.1 _ hsum).2.1 _ _ _ _ hh w (Check.streamOf (Facts.firstDraws F (Check.draws (I'.firstTables P' st').1.sum)
      ((I'.seedD I'.sid).proof I'.me))) ((I'.seedC I'.sid).proof I'.me 0) (points ((I.seedD I.sid).coins I.other))
    (I.gap P st J P' w)
  rw [← s₂, hg, add_sub_cancel, ← funext s₁, ← hg] at key
  have e₂ : (I.seedC I.sid).proof I.other 0 = (I'.seedC I'.sid).proof I'.me 0 := by rw [h.seedC, h.sid, h.me]
  simp only [hlv, vhat]
  rw [e₂, ← hu, ← ht]
  exact key
end Pair
end Nunatak.Engine.Honest
