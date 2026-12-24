import Nunatak.Engine.Proof.Hosts.Settles
import Nunatak.Engine.Proof.Tools.All
/-! # The real engine and the engine that joins with the seeds' own values

The real engine with random seeds (`hostRandom`) and the same engine whose batches join signing with the records from the
seeds' own values (`hostKernel` with `keep`) differ only at the point where a batch joins signing. This file proves that the
two agree on live runs (`KeepAgree`) given an invariant of the real engine under which, at each live point where a batch
joins, the records that the signers computed are the records from the seeds' own values (`keepAgree_of`).

The steps: two engines whose operations differ only in the taking of a body give twin programs at every ask, once the taking
of a body gives twins (`twin_engineWith_take`); the taking of a body gives twins when the records agree at the join
(`twin_takeBody`); and twin programs give one mean to each test that is zero on dead states (`Tools`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts
open scoped ENNReal

section Keep
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- A state of the engine with its host's state is dead if the engine noted a slip. -/
def DeadAt {α : Type} (r : α × (RState F M × σ)) : Prop := r.2.1.slips ≠ []

/-- **Engines that differ only in the taking of a body.** If the taking of a body gives twin programs wherever the engine
calls it, then so does every ask. -/
theorem twin_engineWith_take (c : Corruption) (o : Ops F M W Q R σ)
    (t' : ℕ → Run F M → Body F → RState F M × σ → Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)))
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ)
    (htake : ∀ i r b, z.runs[i]? = some r → z.Route c r b →
      Twin DeadAt (o.take i r b (z, s)) (t' i r b (z, s))) :
    Twin DeadAt (engineWith c o x (z, s)) (engineWith c { o with take := t' } x (z, s)) := by
  rcases x with y | x
  · exact Twin.refl _ _
  cases x with
  | body i b =>
    simp only [engineWith]
    rcases h1 : z.runs[i]? with _ | r <;> try dsimp only
    · exact Twin.refl _ _
    · rcases h2 : r.request with _ | rq <;> try dsimp only
      · exact Twin.refl _ _
      · by_cases hc : c.At rq.plan.roles (roleOf (1 - r.me))
        · rw [if_pos hc, if_pos hc]
          refine htake i r b h1 fun rq' hrq' hn => ?_
          rw [h2] at hrq'; cases hrq'; exact absurd hc hn
        · rw [if_neg hc, if_neg hc]; exact Twin.refl _ _
  | relay i =>
    simp only [engineWith]
    rcases h1 : z.runs[i]? with _ | r <;> try dsimp only
    · exact Twin.refl _ _
    · rcases h2 : r.request with _ | rq <;> rcases h3 : r.sid with _ | sd <;> try dsimp only
      · exact Twin.refl _ _
      · exact Twin.refl _ _
      · exact Twin.refl _ _
      · by_cases hc : c.At rq.plan.roles (roleOf (1 - r.me))
        · rw [if_pos hc, if_pos hc]; exact Twin.refl _ _
        · rw [if_neg hc, if_neg hc]
          split
          · rename_i r' h4
            split
            · rename_i b h5
              by_cases hg : r'.gs = r.gs
              · rw [if_pos hg, if_pos hg]
                have hp := List.find?_some h4
                simp only [decide_eq_true_eq] at hp
                exact htake i r b h1 fun _ _ _ => ⟨r', List.mem_of_find?_eq_some h4, hp.1, hp.2.trans h3.symm, h5⟩
              · rw [if_neg hg, if_neg hg]; exact Twin.refl _ _
            · exact Twin.refl _ _
          · exact Twin.refl _ _
  | sign x => cases x <;> exact Twin.refl _ _
  | _ => exact Twin.refl _ _
theorem Seed.withFields_fields (v : Seed F M) : v.withFields v.fields = v := by cases v; rfl

theorem seedsWith_own (c : Corruption) (roles : Roles) (sd : Sid) (seedP : Piece → Sid → Seed F M) :
    seedsWith c roles sd seedP (seedP (hiddenPiece c roles) sd).fields = seedP := by
  funext K s'
  unfold seedsWith
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact Seed.withFields_fields _
  · rfl

/-- The state at which a taken body makes a batch join: the run took the body, three slips are noted, the run is replaced
and keeps its fresh nonces. -/
def joinPoint (A : Mat) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (z1 : RState F M)
    (st : RunState F M) (k₁ k₂ k₃ : Prop) : RState F M :=
  ((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st)).keep (r.took st)
    (Run.inputs F M A r rq sd seed)

/-- **The taking of a body over two hooks that differ only in joining signing** gives twin programs, if at each point where the
batch joins, the two ways of joining followed by the same end are twins. -/
theorem twin_takeBody (h : Hook F M W Q R σ)
    (φ' : (Piece → Sid → Seed F M) → Request → Sid → RState F M → σ → Prog Q R (σ × List ℕ)) (A : Mat) (c : Corruption)
    (pc : Party → ModPair) (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (s : σ)
    (hS : ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P →
      Leaves (fun q => Leaves (fun q2 => ∀ (o' : Option (Option (Body F) × Bool)) k₁,
          let k₂ := q2.1.2.delivered ∧ falseDealerAt c A q.2.1 q.1 rq sd { r with st := q2.1.2 } P
          let k₃ := q2.1.2.delivered ∧ falseSignerAt c A q.1 rq sd { r with st := q2.1.2 }
          q2.1.2.delivered → (joinPoint A i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).ready c rq sd →
          Twin DeadAt (h.settle q.1 rq sd (joinPoint A i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃) q2.2 >>= fun x =>
              pure (o', ((joinPoint A i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).join rq sd x.2, x.1)))
            (φ' q.1 rq sd (joinPoint A i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃) q2.2 >>= fun x =>
              pure (o', ((joinPoint A i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).join rq sd x.2, x.1))))
        (h.run ((Run.inputs F M A r rq sd q.1).take P r.st b) q.2.2)) (h.seedsZ c rq sd z s)) :
    Twin DeadAt (z.takeBody h A c pc i r b s) (z.takeBody { h with settle := φ' } A c pc i r b s) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    by_cases hg : ¬ r.st.failed ∧ ¬ r.done
    · rw [if_pos hg, if_pos hg]
      refine Twin.bind (hS rq sd P hrq hsd hP) fun q hq => ?_
      obtain ⟨seed, z1, s1⟩ := q
      refine Twin.bind hq fun q2 hq2 => ?_
      obtain ⟨⟨out, st⟩, s2⟩ := q2
      dsimp only
      rcases out with _ | o
      · exact Twin.refl _ _
      · dsimp only
        by_cases hdel : st.delivered
        · rw [if_pos hdel, if_pos hdel]
          split_ifs with hready
          · exact hq2 _ _ hdel hready
          · exact Twin.refl _ _
        · rw [if_neg hdel, if_neg hdel]; exact Twin.refl _ _
    · rw [if_neg hg, if_neg hg]; exact Twin.refl _ _
  · exact Twin.refl _ _
/-- **The records agree where a batch joins**: at each point of the real engine's next step where a taken body makes a batch
join, at a live state, the records that the signers computed are the records from the seeds' own values. -/
def SettleTrue [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (z : RState F M) (st : RandState F M) : Prop :=
  ∀ i r b rq sd P, z.runs[i]? = some r → z.Route c r b → r.request = some rq → r.sid = some sd → r.st.part = some P →
    Leaves (fun q => Leaves (fun q2 => ∀ k₁, q2.1.2.delivered →
        ¬ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P → ¬ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 } →
        let k₂ := q2.1.2.delivered ∧ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P
        let k₃ := q2.1.2.delivered ∧ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 }
        (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).ready c rq sd →
        (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).Live →
        records c a piece q.1 rq sd (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃) q2.2.proto =
          ideal c a.2 piece q.1 rq sd (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃) q2.2.proto)
      ((Hook.random W c a s piece Fpr key).run ((Run.inputs F M a.2 r rq sd q.1).take P r.st b) q.2.2))
      ((Hook.random W c a s piece Fpr key).seedsZ c rq sd z st)

/-- Where the records agree, the real engine and the engine that joins with the seeds' own values give twin programs. -/
theorem twin_keep [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M)
    (st : RandState F M) (hT : SettleTrue W c a s piece Fpr key z st) :
    Twin DeadAt (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr key) a.2 c piece) x (z, st))
      (engineWith c (Ops.ofHook { Hook.random W c a s piece Fpr key with settle := keep c a.2 piece W } a.2 c piece) x
        (z, st)) := by
  refine twin_engineWith_take c _ _ x z st fun i r b hi hroute => ?_
  refine twin_takeBody (Hook.random W c a s piece Fpr key) (keep c a.2 piece W) a.2 c piece i r b z st
    fun rq sd P hrq hsd hP => ?_
  refine leaves_mono (hT i r b rq sd P hi hroute hrq hsd hP) fun q hq => ?_
  refine leaves_mono hq fun q2 hq2 o' k₁ hdel hready => ?_
  refine Twin.pureR _ (Twin.ret ?_)
  by_cases hl : (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ (q2.1.2.delivered ∧
      falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P)
      (q2.1.2.delivered ∧ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 })).Live
  · left
    have hl3 := RState.live_of_slip (z := ((q.2.1.slip .coin k₁).slip .dealerRel _)) (k := .signerRel) hl
    have hl2 := RState.live_of_slip hl3.2
    have e := hq2 k₁ hdel (fun h' => hl2.1 ⟨hdel, h'⟩) (fun h' => hl3.1 ⟨hdel, h'⟩) hready hl
    simp only [seedsWith_own]
    rw [e]
  · right
    refine ⟨fun e => hl ?_, fun e => hl ?_⟩ <;> exact e
end Keep

section KeepAgree
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac} (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

/-- **The real engine and the engine that joins with the seeds' own values agree on live runs**, given an invariant of the
real engine's live states (from its first state, kept along live steps) under which the records agree where a batch joins. -/
theorem keepAgree_of (J : (RState F M × RandState F M) × Table F M → Prop) (hJ0 : J startRandom)
    (hJ : ∀ x u, J u → u.1.1.Live → ∀ r ∈ (hostRandom H E Fpr c a s named keys x u).support, r.2.1.1.Live → J r.2)
    (hJS : ∀ u, J u → u.1.1.Live → SettleTrue (EW H E) c a s (truePiece c s named) Fpr keys u.1.1 u.1.2) :
    SameLive (hostRandom H E Fpr c a s named keys) startRandom seenRandom
      (hostKernel H E Fpr c a s named keys (truePiece c s named) (keep c a.2 (truePiece c s named) (EW H E)))
      startRandom seenRandom := by
  intro α p f hf
  have stays : ∀ (φ : Kernel (EW H E) F M) (x : FCall (EW H E) F M) (u : (RState F M × RandState F M) × Table F M),
      ¬ u.1.1.Live → ∀ r ∈ (hostKernel H E Fpr c a s named keys (truePiece c s named) φ x u).support, ¬ r.2.1.1.Live := by
    intro φ x u hl r hr
    have := mem_under_of_leaves (P := fun x r => u.1.1.slips <+: r.2.1.slips) (oracles H E) _ x u
      (engineWith_slips c _ (ofHook_addsSlips _ a.2 c _) x u.1.1 u.1.2) r hr
    intro e; apply hl; unfold RState.Live at e ⊢; rw [e] at this; exact List.prefix_nil.1 this
  have e := Tools.rewriteLive (hostKernel H E Fpr c a s named keys (truePiece c s named) (keep c a.2 (truePiece c s named) (EW H E)))
    (hostRandom H E Fpr c a s named keys) (fun u => u.1.1.Live) J
    (stays _) (stays (Hook.random (EW H E) c a s (truePiece c s named) Fpr keys).settle) hJ
    (fun x u hu hl r hr => (under_twin (D := fun v : RState F M × RandState F M => v.1.slips ≠ []) (oracles H E) x u
      (twin_keep (EW H E) c a s (truePiece c s named) Fpr keys x u.1.1 u.1.2 (hJS u hu hl)) r (not_not.2 hr)).symm)
    p startRandom hJ0 rfl (fun r => f (r.1, seenRandom r.2))
    (fun r hr => hf _ _ _ (List.length_pos_of_ne_nil hr))
  exact e.symm
end KeepAgree
end Nunatak.Engine
