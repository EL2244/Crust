import Nunatak.Engine.Proof.Delivers.BesideLoop
/-! # A batch beside a corrupt signer that follows the protocol

With no change the exchange is the honest one. The honest signer is delivered at the last body of the corrupt signer, and the
batch joins signing with true records. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem self_or_other (i j : Signer) : i = 1 - j ∨ i = j := by revert i j; decide

namespace Ctx
variable {G : Ctx F M} {me : Signer} {rq : Request} {sd : Sid}
/-- The records of a batch whose one honest signer is delivered with all halves true. -/
theorem records_one (K : Known) (hc : G.c.At rq.plan.roles (roleOf me)) (hh : ¬ G.c.At rq.plan.roles (roleOf (1 - me)))
    {z z₀ : RState F M} {st : Protocol.State M} (h : Runs G.Fpr G.key z₀ st rq.plan (1 - me))
    (new : ∀ r ∈ z₀.runs, r.sid ≠ some sd) {gs : Option (Fin 6 → B64)}
    (hz : z.runs = z₀.runs ++ [(G.exTrue o rq sd).run (1 - me) ((G.exTrue o rq sd).last o (1 - me)) true gs])
    (hi : z.index = z₀.index) :
    records G.c G.a G.piece (G.seeds rq sd) rq sd z st =
      (joined G.a.2 G.piece G.Fpr G.key rq sd z₀ st, (List.range rq.plan.fresh).map (st.nonces.length + ·)) := by
  have ok := h.1
  have H := honest_ex o K ok (trueOld_true (G := G) rq sd)
  obtain ⟨r1, r2⟩ := rounds_at o K ok (trueOld_true rq sd) (1 - me) (Ex.last_halves K H (1 - me)).1 (Ex.last_halves K H (1 - me)).2
  rw [← G.inputs_true o rq sd (1 - me) ((G.exTrue o rq sd).last o (1 - me)) true gs] at r1 r2
  have hP : ((G.exTrue o rq sd).last o (1 - me)).part = some ((G.exTrue o rq sd).P (1 - me)) := by
    rcases signer_cases (1 - me) with e | e <;> rw [e] <;> rfl
  have htag : Part.tags F M ((G.exTrue o rq sd).P (1 - me)) = some
      ((signingTags G.a.2 rq sd (G.prf rq (pieceOf (1 - me))) (G.prf rq (verifierPiece (1 - me))) (pieceOf (1 - me))
          (keyPieceAt G.piece rq.plan.roles (pieceOf (1 - me)))).1,
        fun a => if a.val < rq.plan.attempts.length then
          (signingTags G.a.2 rq sd (G.prf rq (pieceOf (1 - me))) (G.prf rq (verifierPiece (1 - me))) (pieceOf (1 - me))
            (keyPieceAt G.piece rq.plan.roles (pieceOf (1 - me)))).2 a else 0) := by
    rw [← tags_seeds]
    rcases signer_cases (1 - me) with e | e <;> rw [e]
    · exact Deal.tags_one o _ _ K
    · exact Deal.tags_two o _ _ K
  generalize hR : (G.exTrue o rq sd).run (1 - me) ((G.exTrue o rq sd).last o (1 - me)) true gs = R at hz r1 r2
  have hrun (i : Signer) : (z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)) =
      if i = 1 - me then some R else none := by
    rw [hz, List.find?_append, List.find?_eq_none.2 fun r hr => by simp [new r hr], Option.none_or, ← hR]
    split
    · next e => subst e; exact List.find?_cons_of_pos (decide_eq_true ⟨rfl, rfl, rfl⟩)
    · next e => exact List.find?_cons_of_neg fun x => e (of_decide_eq_true x).1.symm
  have hp : (some R).bind (·.st.part) = some ((G.exTrue o rq sd).P (1 - me)) := by rw [← hR]; exact hP
  have hsel : (((if (0 : Signer) = 1 - me then some R else none).filter fun r => ¬ G.c.At rq.plan.roles (roleOf 0) ∧ r.done).orElse
      fun _ => (if (1 : Signer) = 1 - me then some R else none).filter fun r => ¬ G.c.At rq.plan.roles (roleOf 1) ∧ r.done) =
      some R := by
    have hd : R.done = true := by rw [← hR]; rfl
    rcases signer_cases me with rfl | rfl
    · rw [sub_zero] at hh ⊢
      rw [if_neg zero_ne_one, if_pos rfl]
      exact if_pos (decide_eq_true ⟨hh, hd⟩)
    · rw [sub_self] at hh ⊢
      rw [if_pos rfl, Option.filter_some, if_pos (decide_eq_true ⟨hh, hd⟩)]
      rfl
  unfold records
  simp only [hrun, seeds_here]
  rw [hsel]
  have hk (i : Signer) : (match ((if i = 1 - me then some R else none).bind (·.st.part)).bind (Part.tags F M) with
      | some t => if ¬ G.c.At rq.plan.roles (roleOf i) then t.1
        else keyTags (G.prf rq (verifierPiece i) sd).batchKey (keyPieceAt G.piece rq.plan.roles (pieceOf i))
      | none => keyTags (G.prf rq (verifierPiece i) sd).batchKey (keyPieceAt G.piece rq.plan.roles (pieceOf i))) =
      keyTags (G.prf rq (verifierPiece i) sd).batchKey (keyPieceAt G.piece rq.plan.roles (pieceOf i)) := by
    obtain rfl | rfl := self_or_other i me
    · rw [if_pos rfl, hp, Option.bind_some, htag]; exact if_pos hh
    · rw [if_neg (other_ne i).symm]; rfl
  have hn : (List.range rq.plan.fresh).map (fun k => (⟨rq.plan.roles, fun K => (G.prf rq K sd).nonce (toCap k),
      (Run.inputs F M G.a.2 R rq sd (G.seeds rq sd)).gFresh R.st (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec)) =
      (List.range rq.plan.fresh).map fun j => ⟨rq.plan.roles, fun K => noncePiece (G.prf rq K) sd rq.plan j,
        gOf fun K => noncePiece (G.prf rq K) sd rq.plan j, fun _ => none, fun _ => false⟩ := by
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    have e2 := r1 (toCap k) (by rw [toCap_val (hk.trans_le ok.1)]; exact hk)
    rw [show (G.exTrue o rq sd).last o (1 - me) = R.st by rw [← hR]; rfl] at e2
    simp only [noncePiece, oldAt_fresh hk, e2]
  dsimp only
  rw [hn]
  refine Prod.ext (state_ext ?_ rfl ?_ rfl) rfl
  · simp only [joined, newBatch, macKeys_self, not_at, if_false]
    exact congrArg (fun f => st.batches ++ [(⟨rq.plan.roles, fun i => (G.prf rq (verifierPiece i) sd).batchKey, f⟩ : BatchRec)]) (funext hk)
  · refine congrArg (st.attempts ++ ·) (List.map_congr_left fun t ht => ?_)
    rw [List.mem_range] at ht
    have e1 : (toCap t).val = t := toCap_val (ht.trans_le ok.2.2.1)
    have ht' : (toCap t).val < rq.plan.attempts.length := by rw [e1]; exact ht
    have e2 := r2 _ ht'
    rw [e1, show (G.exTrue o rq sd).last o (1 - me) = R.st by rw [← hR]; rfl] at e2
    have e3 := K.sameTags.2.1 F M G.a.2 rq sd (G.prf rq (pieceOf (1 - me))) (G.prf rq (verifierPiece (1 - me))) (1 - me)
      (keyPieceAt G.piece rq.plan.roles (pieceOf (1 - me))) (toCap t)
      (gOf fun K => noncePiece (G.prf rq K) sd rq.plan (rq.plan.placeOf t))
    rw [e1] at e3
    have hj : rq.plan.placeOf t < rq.plan.nonces := by
      refine ok.2.2.2.2.1 _ ?_
      rw [Plan.placeOf, List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem _
    have at' (d : Protocol.NonceRec) : ∃ n : Protocol.NonceRec, (st.nonces ++ (List.range rq.plan.fresh).map fun j =>
        (⟨rq.plan.roles, fun K => noncePiece (G.prf rq K) sd rq.plan j, gOf fun K => noncePiece (G.prf rq K) sd rq.plan j,
          fun _ => none, fun _ => false⟩ : Protocol.NonceRec)).getD (if rq.plan.placeOf t < rq.plan.fresh then
          st.nonces.length + rq.plan.placeOf t else
          ((rq.plan.oldAt (rq.plan.placeOf t)).bind fun x => z.indexOf (x.1, x.2.val)).getD 0) d = n ∧
        n.X = (fun K => noncePiece (G.prf rq K) sd rq.plan (rq.plan.placeOf t)) ∧
        n.g = gOf fun K => noncePiece (G.prf rq K) sd rq.plan (rq.plan.placeOf t) := by
      generalize rq.plan.placeOf t = j at hj ⊢
      by_cases hf : j < rq.plan.fresh
      · refine ⟨⟨rq.plan.roles, fun K => noncePiece (G.prf rq K) sd rq.plan j, gOf fun K => noncePiece (G.prf rq K) sd rq.plan j,
          fun _ => none, fun _ => false⟩, ?_, rfl, rfl⟩
        simp only [if_pos hf, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hf, Option.map_some, Option.getD_some]
      · have hl : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at hj; omega
        have hx : rq.plan.oldAt j = some rq.plan.old[j - rq.plan.fresh] := (if_neg hf).trans (List.getElem?_eq_getElem hl)
        obtain ⟨k, n, h1, h2, -, h4, h5⟩ := (h.2 _ (oldAt_mem hx)).2
        refine ⟨n, ?_, by simp only [h4, noncePiece, hx], by simp only [h5, noncePiece, hx]⟩
        rw [if_neg hf, hx, Option.bind_some, RState.indexOf, hi, ← RState.indexOf, h1, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1, h2, Option.getD_some]
    obtain ⟨n, e4, e5, e6⟩ := at' ⟨rq.plan.roles, 0, 0, fun _ => none, fun _ => false⟩
    rw [e4, e5, e6, e2]
    simp only [newAttempt, newBatch, macKeys_self, not_at, if_false, RState.indexOf, hi]
    refine congrArg₂ (fun f g => (⟨⟨_, _, f⟩, _, _, _, _, _, g, _, _, _, _, _, _, _, _⟩ : Protocol.AttemptRec M)) (funext hk)
      (funext fun i => ?_)
    obtain rfl | rfl := self_or_other i me
    · rw [if_pos rfl, hp, Option.bind_some, htag]
      exact (if_pos hh).trans ((if_pos ht').trans e3)
    · rw [if_neg (other_ne i).symm]
      rfl

/-- What the delivery of a batch with an unused name leaves in stock. -/
theorem stock_after {z₀ z : RState F M} {st st' : Protocol.State M} {i : Signer} (hu : Unused z₀ sd)
    (hkept : z.kept = z₀.kept ++ G.keepList rq sd i) (hdrop : z.dropped = z₀.dropped)
    (hidx : z.index = z₀.index ++ (List.range rq.plan.fresh).map fun k => ((sd, k), st.nonces.length + k))
    (hst : st' = joined G.a.2 G.piece G.Fpr G.key rq sd z₀ st) :
    (∀ k : Fin cap, k.val < rq.plan.fresh →
      HeldBy G.Fpr G.key z rq.plan.roles (sd, k) i ∧ Recorded G.Fpr G.key z st' rq.plan.roles (sd, k)) ∧
    ∀ roles x, (∀ j, HeldBy G.Fpr G.key z₀ roles x j → HeldBy G.Fpr G.key z roles x j) ∧
      (Recorded G.Fpr G.key z₀ st roles x → Recorded G.Fpr G.key z st' roles x) := by
  obtain ⟨-, -, u3, u4, u5, -, -⟩ := hu
  have hnew {x : Kept} (hx : x ∈ z.kept) : x ∈ z₀.kept ∨
      x.2.1 = sd ∧ x.2.2.2.2 = gOf fun K => (G.prf rq K sd).nonce (toCap x.2.2.1) := by
    rw [hkept, List.mem_append] at hx
    exact hx.imp_right mem_keepList
  refine ⟨fun j hj => ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun roles x => ⟨fun j hx => ⟨?_, hdrop ▸ hx.2.1, ?_⟩, ?_⟩⟩
  · rw [hkept]
    exact List.mem_append_right _ (List.mem_map.2 ⟨j.val, List.mem_range.2 hj, by rw [toCap_fin]⟩)
  · rw [hdrop]; exact fun h => u4 _ h rfl
  · intro x hx _ h2 h3
    rcases hnew hx with h | h
    · exact absurd h2 (u3 x h)
    · rw [h.2, h3, toCap_fin]
  · refine ⟨st.nonces.length + j.val, ⟨rq.plan.roles, fun K => (G.prf rq K sd).nonce j,
      gOf fun K => (G.prf rq K sd).nonce j, fun _ => none, fun _ => false⟩, ?_, ?_, rfl, rfl, rfl⟩
    · rw [RState.indexOf, hidx, List.find?_append, List.find?_eq_none.2 fun x hx => ?_,
        find_range sd st.nonces.length hj _ fun x => decide_eq_true_iff]
      · rfl
      · exact fun h => u5 x hx (congrArg Prod.fst (of_decide_eq_true h))
    · rw [hst]
      simp only [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, noncePiece, oldAt_fresh hj, toCap_fin]
  · rw [hkept]; exact List.mem_append_left _ hx.1
  · intro y hy h1 h2 h3
    rcases hnew hy with h | h
    · exact hx.2.2 y h h1 h2 h3
    · exact absurd (h2.symm.trans h.1) (u3 _ hx.1)
  · rintro ⟨a, m, h1, h2, h3⟩
    refine ⟨a, m, ?_, ?_, h3⟩
    · unfold RState.indexOf at h1 ⊢
      rw [hidx, List.find?_append]
      cases e0 : z₀.index.find? (·.1 = (x.1, x.2.val)) with
      | none => rw [e0] at h1; exact absurd h1 (by simp)
      | some y => rw [e0] at h1; exact h1
    · rw [hst]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2

theorem trc_same (e : Ex F M) (k : ℕ) : e.trc o me (fun _ b => b) k = e.tr o k := Ex.trc_eq (fun _ _ _ => rfl) k le_rfl
theorem coins_same : CoinsTrue o G me (fun _ b => b) rq sd := by
  intro k hk x hx
  rw [Option.mem_def, Ex.bodyc_own o _ hk, next_coin] at hx
  split at hx
  swap
  · exact absurd hx (by simp)
  obtain rfl := Option.some.inj hx
  rw [show (G.runAt o me (fun _ b => b) rq sd k).me = 1 - me from rfl, other_other, ← G.exOf_seed o 0 rq sd fun _ => trueRoundings G.Fpr G.key rq.plan]
  rfl
theorem last_count (e : Ex F M) (i : Signer) : (e.last o i).mine.length = bodyCount e.rq.plan i ∧
    (e.last o i).theirs.length = bodyCount e.rq.plan (1 - i) := by
  obtain ⟨h1, h2⟩ := e.last_lengths o
  unfold bodyCount
  rcases signer_cases i with rfl | rfl
  · rw [sub_zero]
    exact ⟨h1, h2.trans (by split <;> rfl)⟩
  · rw [sub_self]
    exact ⟨h2.trans (by split <;> rfl), h1⟩
theorem result_final (K : Known) {e : Ex F M} (H : e.Honest o) :
    ∃ out, e.resultc o me (fun _ b => b) (e.T + 11 - me.val) = (some (out, true), e.last o (1 - me)) ∧
      (e.last o (1 - me)).delivered := by
  rcases signer_cases me with rfl | rfl
  · have := Ex.result_last (Ex.takes_body K H (k := e.T + 11) le_rfl)
    rw [Ex.result, show who (e.T + 11 + 1) = 1 from e.who_twelve, decide_eq_true Ex.delivered_two] at this
    refine ⟨none, ?_, sub_zero (1 : Signer) ▸ Ex.delivered_two⟩
    rw [show e.T + 11 - (0 : Signer).val = e.T + 11 from rfl, Ex.resultc, Ex.heard,
      Ex.bodyc_of_eq e.who_eleven (trc_same o e _), trc_same, sub_zero]
    exact this
  · have d : (e.last o 0).delivered := e.stAt_last o ▸ Ex.delivered_one
    have := Ex.resultc_answer (e := e) (o := o) (j := 1) (ch := fun _ b => b) (fun _ _ => rfl) e.who_ten le_rfl
      ((Ex.takenc_of_eq e.who_ten (trc_same o e _)).2 (Ex.takes_body K H (by omega)))
    rw [show e.heard o 1 (fun _ b => b) (e.T + 10 + 2) = e.last o 0 by rw [Ex.heard, trc_same, sub_self]; rfl,
      decide_eq_true d] at this
    exact ⟨_, by rw [sub_self]; exact this, by rw [sub_self]; exact d⟩

variable [EarlyRule] (W : World)
theorem on_bodies_same (K : Known) (hG : G.c = ⟨rq.plan.roles (roleOf me), true⟩) {z₀ z : RState F M} {st : Protocol.State M}
    (h : Runs G.Fpr G.key z₀ st rq.plan (1 - me)) (hu : Unused z₀ sd)
    (hz : z.runs = z₀.runs ++ [G.runAt o me (fun _ b => b) rq sd me.val]) (kz : Keeps z₀ z)
    (nz : Notes (∀ r ∈ z₀.runs, r.own ≠ ![rq.n₁, rq.n₂] (1 - me)) z₀ rq sd z) :
    On o (fun x => x.1 = true ∧ DeliveredTo G.Fpr G.key G.a.2 G.piece (1 - me) rq sd z₀ st x.2.1 x.2.2)
      ((G.bodiesFrom o W me (fun _ _ b => b) rq sd z₀.runs.length 22 me.val).serve (G.eng W) (z, st)) := by
  have hc : G.c.At rq.plan.roles (roleOf me) := hG ▸ signer_at _ _
  have hh : ¬ G.c.At rq.plan.roles (roleOf (1 - me)) := hG ▸ signer_alone _ _ (role_ne me).2
  have hd : ¬ G.c.At rq.plan.roles 0 := hG ▸ signer_alone _ _ (role_ne me).1
  have H := honest_ex o K h.1 (trueOld_true (G := G) rq sd)
  obtain ⟨out, res, del⟩ := result_final o (me := me) K H
  have hw : who me.val = me := by rcases signer_cases me with rfl | rfl <;> rfl
  obtain ⟨m, n, hm, hn, hk⟩ : ∃ m n, (G.exTrue o rq sd).T + 11 - me.val = me.val + 2 * m ∧ 22 = n + 1 + m ∧
      who (me.val + 2 * m) = me := by
    rcases (G.exTrue o rq sd).T_cases with e | e <;> rw [e] <;> rcases signer_cases me with rfl | rfl
    exacts [⟨21, 0, rfl, rfl, rfl⟩, ⟨20, 1, rfl, rfl, rfl⟩, ⟨13, 8, rfl, rfl, rfl⟩, ⟨12, 9, rfl, rfl, rfl⟩]
  rw [hm] at res
  rw [hn]
  refine on_until o W (change := fun _ _ b => b) hc (fun _ _ => rfl) m _ _ z hw (by omega)
    (fun k hk' hj => (Ex.takenc_of_eq hj (trc_same o _ k)).2 (Ex.takes_body K H
      (show k ≤ (G.exTrue o rq sd).T + 11 by omega))) hz fun z₁ h1 k₁ q₁ =>
    on_bodies_succ o W (change := fun _ _ b => b) hc hk h1 st fun z₂ h2 k₂ q₂ => ?_
  rw [congrArg Prod.fst res]
  obtain ⟨r, hr⟩ : ∃ r, r = G.runAt o me (fun _ b => b) rq sd (me.val + 2 * m) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (G.exTrue o rq sd).bodyc o me (fun _ b => b) (me.val + 2 * m) := ⟨_, rfl⟩
  have tc : G.TrueCoin r rq sd b := by rw [hr, hb]; exact coins_same o _ hk
  have hran : ran r (some (out, true), (G.exTrue o rq sd).last o (1 - me)) = (G.exTrue o rq sd).run (1 - me)
      ((G.exTrue o rq sd).last o (1 - me)) true (some ((G.deal 0 rq sd).fs o).2.1) := by
    have hf : ((G.exTrue o rq sd).last o (1 - me)).failed = false := by
      rcases signer_cases (1 - me) with e | e <;> rw [e] <;> rfl
    rw [hr]
    exact congrArg (fun b => (G.exTrue o rq sd).run _ _ b _) (decide_eq_true ⟨del, by rw [hf]; exact Bool.false_ne_true⟩)
  have hI : Run.inputs F M G.a.2 r rq sd (G.seeds rq sd) = (G.exTrue o rq sd).I (1 - me) := by
    rw [hr]; exact G.inputs_true o rq sd _ _ _ _
  obtain ⟨zA, hA⟩ : ∃ zA, zA = G.keptBy z₂ z₀.runs.length r rq sd ((G.exTrue o rq sd).P (1 - me)) b
    (some (out, true), (G.exTrue o rq sd).last o (1 - me)) := ⟨_, rfl⟩
  have mk := ((kz.trans k₁).trans k₂).trans (G.marked_keeps z₂ z₀.runs.length r rq sd ((G.exTrue o rq sd).P (1 - me)) b
    (some (out, true), (G.exTrue o rq sd).last o (1 - me)))
  have runsA : zA.runs = z₀.runs ++ [(G.exTrue o rq sd).run (1 - me) ((G.exTrue o rq sd).last o (1 - me)) true
      (some ((G.deal 0 rq sd).fs o).2.1)] := by
    rw [hA]
    refine (G.marked_runs ..).trans ?_
    rw [h2, h1, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, hran]
  have keptA : zA.kept = z₀.kept ++ G.keepList rq sd (1 - me) := by
    rw [hA, keptBy, hran, hI, ← mk.kept]
    refine congrArg (_ ++ ·) (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    rw [← (rounds_at o K h.1 (trueOld_true rq sd) (1 - me) (Ex.last_halves K H _).1 (Ex.last_halves K H _).2).1 _
      (by rw [toCap_val (hk.trans_le h.1.1)]; exact hk)]
    rfl
  have nf : ¬ falseSignerAt G.c G.a.2 (G.seeds rq sd) rq sd { r with st := (G.exTrue o rq sd).last o (1 - me) } := by
    rintro ⟨-, hf⟩
    rw [show Run.inputs F M G.a.2 { r with st := (G.exTrue o rq sd).last o (1 - me) } rq sd (G.seeds rq sd) = _ from hI,
      show ((G.exTrue o rq sd).I (1 - me)).other = me from other_other me,
      Ex.second_full K.causal H.old (1 - me) me (Ex.last_halves K H _).1 (Ex.last_halves K H _).2, K.lanes.2.2.1] at hf
    refine hf ?_
    have := Ex.holds_own (e := G.exTrue o rq sd) K me
    rw [show (G.exTrue o rq sd).u me = (G.deal 0 rq sd).own me from
      Deal.u_eq o (d := G.deal 0 rq sd) _ _ K (Deal.onPlan_zero _) me, Deal.own,
      Deal.tables_zero K rfl me fun s => Adder.signerRel₁ s.shape me] at this
    exact this
  have quietA : Quiet z₂ zA := by
    have := G.marked_quiet z₂ z₀.runs.length r rq sd ((G.exTrue o rq sd).P (1 - me)) b
      (some (out, true), (G.exTrue o rq sd).last o (1 - me)) tc (fun x => hd x.2.1) fun x => nf x.2
    rw [hA]; exact ⟨this.1, this.2, this.3⟩
  have readyA : zA.ready G.c rq sd := by
    have mem := List.mem_append_right z₀.runs (List.mem_singleton_self ((G.exTrue o rq sd).run (1 - me)
      ((G.exTrue o rq sd).last o (1 - me)) true (some ((G.deal 0 rq sd).fs o).2.1)))
    rw [← runsA] at mem
    refine ⟨by rw [hA]; exact mk.settled ▸ hu.2.1, ⟨_, mem, rfl, rfl⟩, fun i hi => ?_⟩
    obtain rfl | rfl := self_or_other i me
    · refine ⟨_, mem, rfl, rfl, rfl, ?_, del.1⟩
      rcases signer_cases (1 - me) with e | e <;> rw [e] <;> rfl
    · exact absurd hc hi
  have recA := records_one o K hc hh h hu.1 runsA (by rw [hA]; exact mk.index)
  unfold afterBody
  rw [← hr, ← hb, res, G.after_join _ _ _ _ _ _ _ _ _ rfl del (hA ▸ readyA), ← hA, recA]
  have n' := nz.quiet (((q₁ (coins_same o)).trans q₂).trans quietA)
  obtain ⟨s1, s2⟩ := stock_after (G := G) (rq := rq) (st := st) (i := 1 - me)
    (z := zA.join rq sd ((List.range rq.plan.fresh).map (st.nonces.length + ·))) hu keptA (by rw [hA]; exact mk.dropped)
    (by rw [RState.join, List.zipWith_map_right, List.zipWith_self, hA]; exact congrArg (· ++ _) mk.index) rfl
  refine ⟨rfl, ⟨_, runsA, rfl, rfl, Ex.run_request _ _ _ _ _, rfl, rfl, del, ?_, last_count o _ _⟩,
    by rw [hA]; exact congrArg (· ++ _) mk.settled, rfl, s1, s2, fun new => n'.slips new ⟨hu.2.2.2.2.2.1, hu.2.2.2.2.2.2, ?_⟩⟩
  · rcases signer_cases (1 - me) with e | e <;> rw [e] <;> rfl
  · intro hx
    obtain ⟨x, hx, e0⟩ := List.mem_map.1 hx
    exact hu.2.2.1 _ (h.2 x hx).1.1 e0
end Ctx

theorem besideDelivers (K : Known) : BesideDelivers := by
  intro _ W F M Fpr key a s piece me n plan z st h
  refine leaves_aside _ fun o => Ctx.on_beside (G := ⟨⟨plan.roles (roleOf me), true⟩, a, s, piece, Fpr, key⟩) o W K n rfl h ?_
  rintro rq sd z' rfl hz kz nz
  by_cases hu : Unused z sd
  · exact on_mono o (Ctx.on_bodies_same o W K rfl h hu hz kz nz) fun x hx => ⟨rq, sd, x.1, rfl, rfl, fun _ => hx⟩
  · exact on_mono o (on_true o _) fun x _ => ⟨rq, sd, x.1, rfl, rfl, fun h' => absurd h' hu⟩
end Nunatak.Engine.Delivery
