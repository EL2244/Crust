import Refine.Nunatak.Proof.Total.Dealer
import Refine.Nunatak.Proof.Total.Tagged
/-! # The engine's contract, from the claims on the dealer and the signers -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Exchange

theorem IsPlan.unique {r r' : nunatak.engine.Plan} {p} (h : IsPlan r p) (h' : IsPlan r' p) : r = r' := by
  have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
  have i : Function.Injective fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val) := fun ⟨a, b⟩ ⟨c, d⟩ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [show a = c from Std.Array.ext _ _ (bytes_injective e₁), show b = d from UScalar.eq_of_val_eq e₂]
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := r
  obtain ⟨⟨a', b', c'⟩, d', e', f'⟩ := r'
  rw [show a = a' from v (h.roles.1.trans h'.roles.1.symm), show b = b' from v (h.roles.2.1.trans h'.roles.2.1.symm),
    show c = c' from v (h.roles.2.2.trans h'.roles.2.2.symm), show d = d' from v (h.fresh.trans h'.fresh.symm),
    show e = e' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 i (h.old.trans h'.old.symm)),
    show f = f' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => v) (h.attempts.trans h'.attempts.symm))]
/-- The setup that outside calls give a signer. -/
def setupOf (X : nunatak.Ext) (tr own common : Bytes) (p : Plan) : Setup where
  tr := tr
  own := own
  common := common
  mac := oraclesOf.mac
  padName s x := bytes (valueOr default (nunatak.hash.pad_name (sarr s) (slc x))).val
  pad s i n := flowOf X.hash_stream common s (labelOf "pad" i) n
  ans := answersOf tr p fun k z => match z with
    | .fin i (gs, bs) =>
      let x := exchangeMacInput gfEnc p (levelCount p) (levelCount p) i (gs, bs.dropLast)
        (bs.getLastD ⟨none, [], none, none, none⟩) true
      toB32 (.ofFn (oraclesOf.mac (b32Bytes k) x.1 x.2))
    | _ => 0
theorem serves [X : nunatak.Ext] (D : Defined) (tr own common) (I : In) (ok : I.rq.plan.Ok) (d : I.seedD = seedOf X own)
    (c : I.seedC = seedOf X common) : Serves (setupOf X tr own common I.rq.plan) I := by
  refine ⟨⟨d ▸ seeded D _, c ▸ seeded D _, D.coinWords⟩, answers D _ _ _,
    by split; exacts [sealsOne D _ ok _ _, ⟨sealsTwo D _ ok _ _, digests D _ ok _ _⟩], (runs_of_defined D).mac,
    fun s x => triple_ret (D.padName s x) fun a e => ?_, ?_, fun i gs bs b _ _ _ => ?_⟩
  · simp only [setupOf, sarr_bytes, slc_bytes, valueOr_of e]
  · rintro k s l n i e e'
    simp only [setupOf] at e ⊢
    rw [← e, ← e']
    exact WP.spec_mono (flow_spec D k s l n) fun _ h => h.1
  · simp only [setupOf, answersOf, List.dropLast_concat, List.getLastD_concat]
    exact b32Bytes_toB32 (List.length_ofFn ..)
theorem setupOf_same {X Y Z W : nunatak.Ext} (a : SameSeeds Z X) (b : SameSeeds Z Y) (c : SameHashes W X) (d : SameHashes W Y) :
    setupOf X = setupOf Y := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := c
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈⟩ := d
  funext tr own common p
  have m : (@oraclesOf X).mac = (@oraclesOf Y).mac := by simp only [oraclesOf, nunatak.hash.mac, c₃, d₃]
  unfold setupOf
  congr 1
  · simp only [nunatak.hash.pad_name, c₄, d₄]
  · rw [a.1, b.1]
  · funext z
    rcases z with _ | _ | _ | ⟨_, _, _ | _⟩ | ⟨_, _ | _ | _ | _⟩ <;>
      simp only [answersOf, digestOf, macOf, oracleAt, weightsAt, m, nunatak.hash.sid, nunatak.hash.digest,
        nunatak.hash.weight_words, nunatak.hash.oracle_words, nunatak.hash.coin_head, nunatak.hash.point_words,
        c₁, c₂, c₅, c₆, c₇, c₈, d₁, d₂, d₅, d₆, d₇, d₈] <;> rfl
/-- The signer is at a state of the model's run, under a setup that each allowed choice of outside calls serves. -/
def Alive (C : Calling) (plan : nunatak.engine.Plan) (sid : Sid64) (s : nunatak.engine.Signer) : Prop :=
  ∃ S I P st, (∀ X, C.Signs X → SameHashes (C.batch plan) X → @Serves X S I) ∧ SignerAt S I P st s ∧ IsPlan plan I.rq.plan ∧
    bytes sid.val = b64Bytes I.sid ∧ HoldsTags I P (bytes s.tags.val) ∧ (Part.tags gfField etaMac P).isSome
/-- The setup and the inputs from which signer i begins. -/
theorem starts (C : Calling) [X : nunatak.Ext] (A : C.Signs X) {keys : nunatak.engine.Keys} {plan} (now : SameHashes (C.batch plan) X)
    (k : KeysOk keys) {rq : Request} (hp : IsPlan plan rq.plan) (ok : rq.plan.Ok) {x : Slice U8} {sid : Sid64}
    (e : bytes x.val = requestBytes (bytes keys.tr.val) rq) (hs : nunatak.hash.sid x = .ok sid) {old} (o : OldOk plan old) (i : Signer)
    (me : keys.party.val = (rq.plan.roles (roleOf i)).val) : ∃ (S : Setup) (I : In), I.me = i ∧ I.rq = rq ∧ Starts S I keys old ∧
      bytes sid.val = b64Bytes I.sid ∧ ∀ Y, C.Signs Y → SameHashes (C.batch plan) Y → @Serves Y S I := by
  obtain ⟨M, hM⟩ := k.2.1
  have l : plan.old.val.length = rq.plan.old.length := by simpa using congrArg List.length hp.old
  choose! G hG using o.2
  let own := bytes (keys.pair.val[(rq.plan.roles (lacking (pieceOf i))).val]!).val
  let common := bytes (keys.pair.val[(rq.plan.roles 0).val]!).val
  let S := setupOf X (bytes keys.tr.val) own common rq.plan
  let I : In := ⟨M, rq, S.ans (.sid rq), i, seedOf X own, seedOf X common, fun j => G (old.getD (j - rq.plan.fresh) default)⟩
  refine ⟨S, I, rfl, rfl, ⟨⟨rfl, rfl, ok⟩, ⟨me, hM, rfl, rfl⟩, ⟨o.1.trans l, fun j g hg => ?_⟩, hp.once⟩, ?_, fun Y B now' => ?_⟩
  · simp only [I, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, Option.mem_def.1 hg, Option.getD_some]
    exact hG g (List.mem_of_getElem? hg)
  · have := (serves A.1 (bytes keys.tr.val) own common I ok rfl rfl).oracles.sid x rq.n₁ rq.n₂ e
    rw [hs, WP.spec_ok] at this
    exact this
  · have s : seedOf X = seedOf Y := (seedOf_allowed A.2).trans (seedOf_allowed B.2).symm
    have := @serves Y B.1 (bytes keys.tr.val) own common I ok (congrFun s _) (congrFun s _)
    rwa [← setupOf_same A.2 B.2 now now'] at this
theorem tags_short {I : In} {P z} (ok : I.rq.plan.Ok) (h : HoldsTags I P (bytes z)) : z.length < 2 ^ 30 := by
  have := h.1
  have : I.rq.plan.attempts.length ≤ 64 := ok.2.2.1
  rw [bytes_length] at *
  omega
theorem partIn_tags {S I y P z} (h : partIn S I y = .ok (P, z)) : (Part.tags gfField etaMac P).isSome := by
  unfold partIn at h
  dsimp only at h
  generalize (if I.me = 0 then oneLen I.rq.plan else twoLen I.rq.plan) = n at h
  generalize (if I.me = 0 then Sum.inl (oneOf I.rq.plan y) else Sum.inr (twoOf I.rq.plan y) : Got) = x at h
  split_ifs at h with a b c d e
  cases h
  simpa [Option.isSome_iff_ne_none] using e
/-- **The contract.** -/
theorem engineOk (W : Words64) (H₁ : Dealt) (H₂ : Exchange.Signs) (H₃ : Begun) (C : Calling) (X : nunatak.Ext) (A : C.Signs X) :
    EngineOk (fun p => SameHashes (C.batch p) X) (Alive C) := by
  refine ⟨dealer_returns A.1 H₁.2.2, ?_, ?_, ?_, ?_,
    fun _ _ _ ⟨_, _, _, _, _, h, _, e, _⟩ => Std.Array.ext _ _ (bytes_injective (h.fixed.sid.trans e.symm)), ?_⟩
  · rintro keys plan n1 n2 x sid old one two now me k ⟨rq, hp, ok, -, -, e⟩ hs o s₁ s₂
    obtain ⟨S, I, i, rfl, st, hsid, sv⟩ := starts C A now k hp ok e hs o 0 (me ▸ hp.roles.2.1)
    refine WP.spec_mono ((H₃ W S I keys old (sv X A now) st).first i x one two (st.tr.1 ▸ e) s₁ s₂) fun r h s m er => ?_
    subst er
    split at h
    · cases h
    obtain ⟨_, _, ⟨⟩, -, h, t⟩ := h
    exact ⟨S, I, _, _, sv, h, hp, hsid, t, partIn_tags ‹_›⟩
  · rintro keys plan n1 n2 x sid old msg now me k ⟨rq, hp, ok, e₁, e₂, e⟩ hs o s₁
    obtain ⟨S, I, i, rfl, st, hsid, sv⟩ := starts C A now k hp ok e hs o 1 (me ▸ hp.roles.2.2)
    refine WP.spec_mono ((H₃ W S I keys old (sv X A now) st).second i plan n1 n2 msg hp e₁ e₂ s₁) fun r h s m er => ?_
    subst er
    split at h
    · cases h
    split at h
    · cases h
    rename_i run
    obtain ⟨_, _, ⟨⟩, -, h, t⟩ := h
    refine ⟨S, I, _, _, sv, h, hp, hsid, t, ?_⟩
    rcases e₀ : partIn S I _ with _ | ⟨P, z⟩ <;> rw [e₀] at run
    · cases run
    simp only [Bind.bind, Except.bind] at run
    split at run <;> cases run
    exact partIn_tags e₀
  · rintro plan sid s msg now ⟨S, I, P, st, sv, h, hp, hsid, t⟩ sh
    refine WP.spec_mono ((H₂ W S I P st s (sv X A now) h).exchange msg sh) fun ⟨r, s'⟩ g m er => ?_
    dsimp only at g er
    subst er
    split at g
    · cases g.1
    obtain ⟨_, -, -, h', t'⟩ := g
    exact ⟨S, I, P, _, sv, h', hp, hsid, t' ▸ t⟩
  · rintro plan sid s now ⟨S, I, P, st, sv, h, hp, hsid, t⟩ fin
    have E := H₂ W S I P st s (sv X A now) h
    have d := E.finished
    rw [fin] at d
    have d : st.delivered := of_decide_eq_true ((WP.spec_ok _).1 d).symm
    refine WP.spec_mono E.prepared fun r g => ?_
    rw [if_pos d] at g
    obtain ⟨y, rfl, a, b, c, l₁, l₂, g₁, g₂⟩ := g
    have q := h.fixed.plan
    have l : s.plan.attempts.val.length = I.rq.plan.attempts.length := by simpa [nats] using congrArg List.length q.1.attempts
    refine ⟨y, rfl, ⟨b ▸ ⟨_, q⟩, by rw [l₁, b, q.1.fresh], fun g hg => ?_, by rw [l₂, b, l], fun g hg => ?_,
      wellTagged q.2 (b ▸ l) (c ▸ t.1) t.2⟩,
      b.trans (q.1.unique hp), a.trans (Std.Array.ext _ _ (bytes_injective (h.fixed.sid.trans hsid.symm))),
      c ▸ tags_short q.2 t.1⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨_, g₁ j g hj⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨_, g₂ j g hj⟩
  · rintro plan sid s ⟨S, I, P, st, -, h, -⟩
    obtain ⟨a, b, c, d⟩ := h.linked.flags
    have e := h.proving.counts.2.2.2.2.2.2.2.2.2
    unfold nunatak.engine.Signer.awaits_reply nunatak.engine.Signer.finished
    by_cases m : Ended st.mine
    · simp [a, b, c, e, m, d m, h.run.2.2]; split <;> simp [*]
    · simp [b, m]

end Refine.Nunatak.Engine
