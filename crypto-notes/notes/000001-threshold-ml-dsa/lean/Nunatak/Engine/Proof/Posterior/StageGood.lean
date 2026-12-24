import Nunatak.Engine.Proof.Toward.Stage
import Nunatak.Engine.Proof.Hosts.OfHook
/-! # The structural invariant under the engine toward a corrupt signer

The engine over the computations of a run (`Ops.play`, and so `Ops.honest`) and the engine toward a corrupt signer over any
plug-ins (`Ops.stage`) keep the structural invariant of live states and only add slips. Both end the taking of a body in one way,
written once as `closeWith`. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- The end of the taking of a body by run `i` (which is `r`), once its answer `out`, its new exchange `st` and the slips are
formed: a run with no answer may drop its old nonces, a delivered run keeps its fresh nonces with the roundings `g`, and a batch
that is then ready joins signing by `settle`. The answer is shown through `seen`. -/
def closeWith (settle : RState F M → σ → Prog Q R (σ × List ℕ)) (c : Corruption) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid)
    (seen : Option (Body F) × Bool → Option (Body F) × Bool) (g : ℕ → Vec 5 (ZMod 8))
    (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match out with
  | none => pure (none, (if r.st.mine = [] then z.setRun i (r.took st) else (z.setRun i (r.took st)).drop r.party r.plan, s))
  | some o =>
    if st.delivered then
      if ((z.setRun i (r.took st)).keepAt (r.took st) sd g).ready c rq sd then do
        let (s, idx) ← settle ((z.setRun i (r.took st)).keepAt (r.took st) sd g) s
        pure (some (seen o), (((z.setRun i (r.took st)).keepAt (r.took st) sd g).join rq sd idx, s))
      else pure (some (seen o), ((z.setRun i (r.took st)).keepAt (r.took st) sd g, s))
    else pure (some (seen o), (z.setRun i (r.took st), s))

theorem closeWith_good {settle : RState F M → σ → Prog Q R (σ × List ℕ)} {c : Corruption} {i : ℕ} {r : Run F M} {rq : Request}
    {sd : Sid} {P : Part F M} {b : Body F} {out} {st : RunState F M} {z : RState F M} (hin : TakeIn c z i r rq sd P b out st)
    (hset : ∀ z' s, z'.Names → z'.Runs c → (rq, sd) ∈ z'.names → z'.Live → z'.ready c rq sd → Leaves (fun q => q.2.length = rq.plan.fresh) (settle z' s))
    (seen g) (s : σ) : Leaves (fun q => q.2.1.Live → q.2.1.Good c) (closeWith settle c i r rq sd seen g out st z s) := by
  unfold closeWith
  rcases out with _ | o
  · have hfl : st.failed = true := hin.facts.2.2.2.2 rfl
    refine leaves_pure fun _ => ?_
    by_cases hm : r.st.mine = []
    · rw [if_pos hm]; exact hin.good_notDone (by simp [Run.took, hfl]) _ (.inl rfl)
    · rw [if_neg hm]; exact hin.good_notDone (by simp [Run.took, hfl]) _ (.inr rfl)
  · dsimp only
    by_cases hdel : st.delivered
    · rw [if_pos hdel]
      split_ifs with hready
      · have hnr := hin.good.namesRuns_set (r' := r.took st) hin.hi ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          (z' := (z.setRun i (r.took st)).keepAt (r.took st) sd g) rfl rfl rfl
        have hmem : (rq, sd) ∈ z.names := by
          obtain ⟨rq', e, n⟩ := hin.good.names.runs r (List.mem_of_getElem? hin.hi) sd hin.hsd
          rw [hin.hrq] at e; cases e; exact n
        by_cases hl : ((z.setRun i (r.took st)).keepAt (r.took st) sd g).Live
        · exact leaves_bind_of (hset _ s hnr.1 hnr.2 hmem hl hready) fun q hq =>
            leaves_pure fun _ => (hin.good_delivered rfl hdel g).1 hready q.2 hq
        · exact leaves_bind_all _ fun q => leaves_pure fun h => absurd h hl
      · exact leaves_pure fun _ => (hin.good_delivered rfl hdel g).2 hready
    · rw [if_neg hdel]
      exact leaves_pure fun _ => hin.good_notDone (by simp [Run.took, hdel]) _ (.inl rfl)

theorem closeWith_slips (settle : RState F M → σ → Prog Q R (σ × List ℕ)) (c : Corruption) (i : ℕ) (r : Run F M) (rq : Request)
    (sd : Sid) (seen g out) (st : RunState F M) (z : RState F M) (s : σ) :
    Leaves (fun q => q.2.1.slips = z.slips) (closeWith settle c i r rq sd seen g out st z s) := by
  unfold closeWith
  rcases out with _ | o
  · refine leaves_pure ?_
    dsimp only
    split <;> rfl
  · dsimp only
    split_ifs
    · exact leaves_bind_all _ fun q => leaves_pure rfl
    · exact leaves_pure rfl
    · exact leaves_pure rfl

/-! ## Parts that decode -/
theorem decodeTag_zero : (decodeTag 0).isSome := by
  have : ∀ j : Fin 9, (decodeQ ((0 : TagWords) j)).isSome := fun j => by simp [decodeQ, q]
  unfold decodeTag
  rw [dif_pos this]; rfl
theorem decodeAttempt_of_some (w : AttemptWords M) (a b) (e₁ : decodeTag w.1 = some a) (e₂ : decodeTag w.2.1 = some b) :
    decodeAttempt w = some (a, b, w.2.2) := by rw [decodeAttempt, e₁, e₂, Option.bind_some, Option.map_some]
theorem decodeAttempt_isSome (w : AttemptWords M) (h₁ : w.1 = 0) (h₂ : w.2.1 = 0) : (decodeAttempt w).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 decodeTag_zero
  rw [decodeAttempt_of_some w t t ((congrArg decodeTag h₁).trans ht) ((congrArg decodeTag h₂).trans ht)]
  exact Option.isSome_some
theorem Part.tags_inl (p : PartOne F M) (h₁ : ∀ k, p.2.2.2.1 k = 0) (h₂ : ∀ a, (p.2.2.2.2 a).1 = 0 ∧ (p.2.2.2.2 a).2.1 = 0) :
    (Part.tags F M (.inl p)).isSome := by
  unfold Part.tags
  dsimp only
  rw [dif_pos ⟨fun k => by rw [h₁]; exact decodeTag_zero, fun a => decodeAttempt_isSome _ (h₂ a).1 (h₂ a).2⟩]
  exact Option.isSome_some
theorem Part.tags_inr (p : PartTwo F M) (h₁ : ∀ k, p.2.2.2.2.1 k = 0)
    (h₂ : ∀ a, (p.2.2.2.2.2 a).1 = 0 ∧ (p.2.2.2.2.2 a).2.1 = 0) : (Part.tags F M (.inr p)).isSome := by
  unfold Part.tags
  dsimp only
  rw [dif_pos ⟨fun k => by rw [h₁]; exact decodeTag_zero, fun a => decodeAttempt_isSome _ (h₂ a).1 (h₂ a).2⟩]
  exact Option.isSome_some
theorem Stored.part_decodes (S : Stored F M) (me : Signer) : (Part.tags F M (S.part me)).isSome := by
  unfold Stored.part
  split
  · exact Part.tags_inl _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  · exact Part.tags_inr _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
/-- Each part that a run holds decodes. -/
def Play.Decodes (π : Play F M) : Prop := ∀ I x P, π.plain I x = some P → (Part.tags F M P).isSome
theorem Inputs.unpad_decodes (I : Inputs F M) (x P : Part F M) (h : I.unpad x = some P) : (Part.tags F M P).isSome := by
  unfold Inputs.unpad at h
  dsimp only at h
  split_ifs at h with e
  cases h; exact e
theorem Play.real_decodes : (Play.real : Play F M).Decodes := fun I x P h => I.unpad_decodes x P (by simpa only [Play.real] using h)
theorem Play.dealer_decodes : (Play.dealer : Play F M).Decodes := fun I x P h =>
  I.unpad_decodes x P (by simpa only [Play.dealer, Play.shifted] using h)
theorem Play.quiet_decodes : (Play.quiet : Play F M).Decodes := by
  intro I x P h
  simp only [Play.quiet, Option.some.injEq] at h
  subst h
  cases x
  · exact Part.tags_inl _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  · exact Part.tags_inr _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
theorem Play.Decodes.pick {π : Play F M} (h : π.Decodes) (c : Corruption) (r : Run F M) : (π.pick c r).Decodes := by
  unfold Play.pick
  split
  · exact h
  · exact Play.real_decodes

/-! ## Over the computations of a run -/
section Play
variable (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair)
theorem Play.send_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun r => r.2 = { st with mine := st.mine ++ [r.1] }) (π.send I P st) :=
  leaves_bind_all _ fun _ => leaves_pure rfl
theorem Play.take_leaves (I J : Inputs F M) (P P' : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (TakeFacts st b) (π.take I J P P' st b) := by
  unfold Play.take
  refine leaves_bind_all _ fun ok => ?_
  split_ifs with hok
  · dsimp only
    split_ifs with hfin
    · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
    · refine leaves_bind_of (π.send_leaves _ _ _) fun q hq => ?_
      obtain ⟨out, st'⟩ := q
      simp only at hq; subst hq
      split_ifs
      · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun h => by simp at h, fun _ => rfl⟩
      · exact leaves_pure ⟨rfl, List.prefix_append _ _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
  · exact leaves_pure ⟨rfl, List.prefix_refl _, .inl rfl, fun h => by simp at h, fun _ => rfl⟩
/-- What taking a part does to a run: it fails, or it holds a part that decodes and may have sent its first body. -/
def PartFacts (r r' : Run F M) : Prop :=
  r' = { r with st := { r.st with failed := true } } ∨ ∃ P gs l, (Part.tags F M P).isSome ∧
    r' = { r with st := { r.st with part := some P, mine := r.st.mine ++ l }, gs := some gs }
theorem PartFacts.good {z : RState F M} {i : ℕ} {r r' : Run F M} (hf : PartFacts r r') (hz : z.Good c) (hi : z.runs[i]? = some r)
    (hsd : r.sid.isSome) (hp : r.st.part = none) : (z.setRun i r').Good c := by
  obtain ⟨hm0, ht0, hd0⟩ := hz.noPart r (List.mem_of_getElem? hi) hp
  rcases hf with rfl | ⟨P, gs, l, hP, rfl⟩
  · exact hz.setRun' hi ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsd (.inl rfl) (List.prefix_refl _) (fun h => absurd hm0 h) (.inl rfl)
      (fun _ => ⟨hm0, ht0, hd0⟩) rfl
  · exact hz.setRun' hi ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsd (.inr ⟨hp, _, rfl, hP⟩) (List.prefix_append _ _) (fun _ => rfl)
      (.inl rfl) (fun h => by simp at h) rfl
theorem Play.partAfter_leaves (hπ : π.Decodes) (seed) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) : Leaves (fun q => ∃ k r', PartFacts r r' ∧ q.2.1 = (z.slip .part k).setRun i r')
      (π.partAfter h A c seed i r rq sd x mac z s) := by
  unfold Play.partAfter
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨mac', s2⟩ := q
  dsimp only
  split
  · next P hP =>
    have hd : (Part.tags F M P).isSome := by
      split_ifs at hP
      exact hπ _ _ _ hP
    refine leaves_bind_all _ fun q => ?_
    obtain ⟨gs, s3⟩ := q
    dsimp only
    split
    · refine leaves_bind_of (leaves_hookRun h (π.send_leaves _ _ _) s3) fun q hst => ?_
      obtain ⟨⟨out, st'⟩, s4⟩ := q
      simp only at hst; subst hst
      exact leaves_pure ⟨_, _, .inr ⟨P, gs, [out], hd, rfl⟩, rfl⟩
    · exact leaves_pure ⟨_, _, .inr ⟨P, gs, [], hd, by rw [List.append_nil]⟩, rfl⟩
  · exact leaves_pure ⟨_, _, .inl rfl, rfl⟩
/-- The engine's state with the three slips of a taken body. -/
def RState.slips₃ (z : RState F M) (k₁ k₂ k₃ : Prop) : RState F M := ((z.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃
theorem Play.takeAfter_eq (seed seedS) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F)
    (z : RState F M) (s : σ) : ∃ (k₁ k₂ k₃ : _ → Prop) (seen : _) (g : RunState F M → ℕ → Vec 5 (ZMod 8)),
    π.takeAfter h A c seed seedS i r rq sd P b z s =
      h.run (π.take (Run.inputs F M A r rq sd seed) (r.otherInputs A rq sd seed) P (z.otherPart r sd P) r.st b) s >>= fun q =>
        closeWith (h.settle seedS rq sd) c i r rq sd seen (g q.1.2) q.1.1 q.1.2 (z.slips₃ (k₁ q.1) (k₂ q.1) (k₃ q.1)) q.2 := by
  refine ⟨fun y => y.1.isSome ∧ ¬ π.trueCoin (Run.inputs F M A r rq sd seed) (r.otherInputs A rq sd seed) r.st b,
    fun y => y.2.delivered ∧ falseDealerAt c A z seed rq sd { r with st := y.2 } P,
    fun y => y.2.delivered ∧ falseSignerAt c A seed rq sd { r with st := y.2 },
    fun o => (o.1.map (z.seen c rq (Run.inputs F M A r rq sd seed)), o.2),
    fun st k => π.g (Run.inputs F M A r rq sd seed) st (toCap k), ?_⟩
  unfold Play.takeAfter
  refine bind_congr fun q => ?_
  obtain ⟨⟨out, st⟩, s⟩ := q
  rcases out with _ | o <;> rfl
theorem TakeIn.of_frame {z z1 : RState F M} {i r rq sd P b out} {st : RunState F M} (hz : z.Good c) (hq : z.Frame z1)
    (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd) (hP : r.st.part = some P)
    (hg : ¬ r.st.failed ∧ ¬ r.done) (hT : TakeFacts r.st b (out, st)) (hroute : z.Route c r b) (k₁ k₂ k₃ : Prop) :
    TakeIn c (z1.slips₃ k₁ k₂ k₃) i r rq sd P b out st :=
  ⟨(((hq.good hz).slip _ _).slip _ _).slip _ _, by simp [RState.slips₃, hq.1, hi], hrq, hsd, hP, by simpa using hg.1,
    by simpa using hg.2, hT, hroute.of_runs (by simp [RState.slips₃, hq.1])⟩
theorem RState.slips_slips₃ (z : RState F M) (k₁ k₂ k₃ : Prop) : z.slips <+: (z.slips₃ k₁ k₂ k₃).slips :=
  (RState.slips_slip _ _ _).trans ((RState.slips_slip _ _ _).trans (RState.slips_slip _ _ _))

/-- **The engine over the computations of a run meets the contract.** -/
theorem play_keepsGood (hπ : π.Decodes) (hset : Settles (W := W) c h.settle) : (Ops.play π h A c pc).KeepsGood c := by
  refine ⟨ofHook_ora_good h A c pc, fun rq sd z s => seedsZ_frame h c rq sd z s, ofHook_deal_good h A c pc,
    fun i r rq sd x mac z s hz hi hrq hsd hp hf => ?_, fun i r b z s hz hi hroute => ?_⟩
  · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
    refine leaves_mono (Play.partAfter_leaves _ h A c (hπ.pick c r) ..) ?_
    rintro y ⟨k, r', hf, e⟩ -
    rw [e]
    exact hf.good c ((hq.good hz).slip _ _) (by rw [RState.slip_runs, hq.1]; exact hi) (by simp [hsd]) hp
  · simp only [Ops.play]
    split
    · rename_i rq sd P hrq hsd hP
      split_ifs with hg
      · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
        obtain ⟨seed, z1, s1⟩ := q
        obtain ⟨k₁, k₂, k₃, seen, g, e⟩ := Play.takeAfter_eq (π.pick c r) h A c ((π.pick c r).view seed) seed i r rq sd P b z1 s1
        dsimp only
        rw [e]
        refine leaves_bind_of (leaves_hookRun h (Play.take_leaves ..) s1) fun q hT => ?_
        exact closeWith_good (TakeIn.of_frame c hz hq hi hrq hsd hP hg hT hroute ..) (fun z' s => hset _ _ _ z' s) ..
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
/-- **The engine over the computations of a run only adds slips.** -/
theorem play_addsSlips (hπ : π.Decodes) : (Ops.play π h A c pc).AddsSlips := by
  have o := ofHook_addsSlips h A c pc
  refine ⟨o.ora, o.seeds, o.deal, fun i r rq sd x mac z s => ?_, fun i r b z s => ?_⟩
  · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
    refine leaves_mono (Play.partAfter_leaves _ h A c (hπ.pick c r) ..) ?_
    rintro y ⟨k, r', -, e⟩
    rw [e]
    exact hq.2.2.2.2.2.2.trans (RState.slips_slip _ _ _)
  · simp only [Ops.play]
    split
    · rename_i rq sd P hrq hsd hP
      split_ifs with hg
      · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
        obtain ⟨seed, z1, s1⟩ := q
        obtain ⟨k₁, k₂, k₃, seen, g, e⟩ := Play.takeAfter_eq (π.pick c r) h A c ((π.pick c r).view seed) seed i r rq sd P b z1 s1
        dsimp only
        rw [e]
        refine leaves_bind_all _ fun q => leaves_mono (closeWith_slips ..) fun y hy => ?_
        rw [hy]
        exact hq.2.2.2.2.2.2.trans (RState.slips_slips₃ ..)
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
theorem honest_decodes : (if c.active then Play.dealer else Play.quiet : Play F M).Decodes := by
  split
  · exact Play.dealer_decodes
  · exact Play.quiet_decodes
/-- The engine with two honest signers on shapes meets the contract. -/
theorem honest_keepsGood (hset : Settles (W := W) c h.settle) : (Ops.honest h A c pc).KeepsGood c :=
  play_keepsGood _ h A c pc (honest_decodes c) hset
/-- The engine with two honest signers on shapes only adds slips. -/
theorem honest_addsSlips : (Ops.honest h A c pc).AddsSlips := play_addsSlips _ h A c pc (honest_decodes c)
end Play

/-! ## Over plug-ins -/
section Stage
variable (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
theorem Plug.take_leaves (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) (b : Body F) :
    Leaves (TakeFacts st b) (X.take I S cs st b) := by
  unfold Plug.take
  refine leaves_bind_all _ fun ok => ?_
  split_ifs with hok
  · dsimp only
    split_ifs with hfin
    · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
    · refine leaves_bind_all _ fun out => ?_
      split_ifs
      · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun h => by simp at h, fun _ => rfl⟩
      · exact leaves_pure ⟨rfl, List.prefix_append _ _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
  · exact leaves_pure ⟨rfl, List.prefix_refl _, .inl rfl, fun h => by simp at h, fun _ => rfl⟩
theorem stageClose_eq (i : ℕ) (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (S : Stored F M)
    (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    ∃ k : Prop, stageClose X A c i r b rq sd seed S out st z s =
      closeWith (X.settle rq sd) c i r rq sd id (fun k => (Run.inputs F M A r rq sd seed).gFresh st (toCap k)) out st
        ((z.slip .coin k).slip .signerRel (st.delivered ∧ FalseRel (ownTabs A rq sd seed S.dealt (1 - r.me))
          ((Run.inputs F M A r rq sd seed).secondTables st (1 - r.me)))) s := by
  refine ⟨out.isSome ∧ ¬ ∀ x ∈ b.coin, x.1 = shown ((seed (pieceOf (1 - r.me)) sd).coins r.me)
    ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  unfold stageClose
  rcases out with _ | o <;> rfl
theorem stagePart_leaves (hs : ∀ rq sd z s, Leaves (fun r => z.Frame r.2.1) (base.seeds rq sd (z, s))) (i : ℕ) (r : Run F M)
    (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ) (G : Store F M) :
    Leaves (fun q => ∃ z1 k r', z.Frame z1 ∧ PartFacts r r' ∧ q.2.1 = (z1.slip .part k).setRun i r')
      (stagePart X A base c i r rq sd x mac z s G) := by
  unfold stagePart
  refine leaves_bind_of (hs rq sd z s) fun q hq => ?_
  obtain ⟨seed, z1, s1⟩ := q
  refine leaves_bind_all _ fun mac' => ?_
  dsimp only
  split
  · next S _ =>
    split_ifs
    · exact leaves_bind_all _ fun out => leaves_pure ⟨z1, _, _, hq, .inr ⟨_, _, [out], S.part_decodes _, rfl⟩, rfl⟩
    · exact leaves_pure ⟨z1, _, _, hq, .inr ⟨_, _, [], S.part_decodes _, by rw [List.append_nil]⟩, rfl⟩
    · exact leaves_pure ⟨z1, _, _, hq, .inl rfl, rfl⟩
  · exact leaves_pure ⟨z1, _, _, hq, .inl rfl, rfl⟩
theorem stageDeal_leaves (hs : ∀ rq sd z s, Leaves (fun r => z.Frame r.2.1) (base.seeds rq sd (z, s))) (rq : Request)
    (t₁ t₂ : B32) (z : RState F M) (s : σ) (G : Store F M) :
    Leaves (fun q => ∃ sd, (z.named rq sd).Frame q.2.1) (stageDeal X A base c pc rq t₁ t₂ z s G) := by
  unfold stageDeal
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨sd, s1⟩ := q
  refine leaves_bind_of (hs rq sd _ s1) fun q hq => ?_
  obtain ⟨seed, z1, s2⟩ := q
  dsimp only
  split_ifs
  · split
    · exact leaves_pure ⟨sd, hq⟩
    · exact leaves_bind_all _ fun S => leaves_pure ⟨sd, hq⟩
  · exact leaves_pure ⟨sd, hq⟩

/-- **The engine toward a corrupt signer meets the contract**, over a base that meets it and plug-ins whose way of joining
signing gives one index for each fresh nonce. -/
theorem stage_keepsGood (hb : base.KeepsGood c) (hset : Settles (W := W) c fun _ => X.settle) :
    (Ops.stage X A base c pc).KeepsGood c := by
  refine ⟨fun y z s hz => leaves_map _ (hb.ora y z s.1 hz), fun rq sd z s => leaves_map _ (hb.seeds rq sd z s.1),
    fun rq t₁ t₂ z s hz => ?_, fun i r rq sd x mac z s hz hi hrq hsd hp hf => leaves_map _ ?_,
    fun i r b z s hz hi hroute => leaves_map _ ?_⟩
  · exact leaves_mono (stageDeal_leaves X A base c pc hb.seeds ..) fun q ⟨sd, hq⟩ hl => hq.good (hz.named _ _ (hq.live hl))
  · split
    · exact hb.part i r rq sd x mac z s.1 hz hi hrq hsd hp hf
    · refine leaves_mono (stagePart_leaves X A base c hb.seeds ..) ?_
      rintro y ⟨z1, k, r', hq, hf, e⟩ -
      show y.2.1.Good c
      rw [e]
      exact hf.good c ((hq.good hz).slip _ _) (by rw [RState.slip_runs, hq.1]; exact hi) (by simp [hsd]) hp
  · split
    · exact hb.take i r b z s.1 hz hi hroute
    · unfold stageTake
      split
      · rename_i rq sd P hrq hsd hP
        split_ifs with hg
        · refine leaves_bind_of (hb.seeds rq sd z s.1) fun q hq => ?_
          obtain ⟨seed, z1, s1⟩ := q
          dsimp only
          split
          · next S _ =>
            refine leaves_bind_of (X.take_leaves ..) fun q hT => ?_
            obtain ⟨out, st⟩ := q
            obtain ⟨k, e⟩ := stageClose_eq X A c i r b rq sd seed S out st z1 s1
            dsimp only
            rw [e]
            have hr1 : z1.runs = z.runs := hq.1
            exact closeWith_good ⟨((hq.good hz).slip _ _).slip _ _, by simp [hr1, hi], hrq, hsd, hP, by simpa using hg.1,
              by simpa using hg.2, hT, RState.Route.of_runs hroute (by simp [hr1])⟩ (fun z' s => hset seed _ _ z' s) ..
          · exact leaves_pure fun _ => hq.good hz
        · exact leaves_pure fun _ => hz
      · exact leaves_pure fun _ => hz
/-- **The engine toward a corrupt signer only adds slips**, over a base that only adds slips and whose read of seeds changes
nothing but keys and slips. -/
theorem stage_addsSlips (hb : base.AddsSlips) (hs : ∀ rq sd z s, Leaves (fun r => z.Frame r.2.1) (base.seeds rq sd (z, s))) :
    (Ops.stage X A base c pc).AddsSlips := by
  refine ⟨fun y z s => leaves_map _ (hb.ora y z s.1), fun rq sd z s => leaves_map _ (hb.seeds rq sd z s.1),
    fun rq t₁ t₂ z s => ?_, fun i r rq sd x mac z s => leaves_map _ ?_, fun i r b z s => leaves_map _ ?_⟩
  · exact leaves_mono (stageDeal_leaves X A base c pc hs ..) fun q ⟨sd, hq⟩ => (RState.slips_named z rq sd).trans hq.2.2.2.2.2.2
  · split
    · exact hb.part i r rq sd x mac z s.1
    · refine leaves_mono (stagePart_leaves X A base c hs ..) ?_
      rintro y ⟨z1, k, r', hq, -, e⟩
      show z.slips <+: y.2.1.slips
      rw [e]
      exact hq.2.2.2.2.2.2.trans (RState.slips_slip _ _ _)
  · split
    · exact hb.take i r b z s.1
    · unfold stageTake
      split
      · rename_i rq sd P hrq hsd hP
        split_ifs with hg
        · refine leaves_bind_of (hs rq sd z s.1) fun q hq => ?_
          obtain ⟨seed, z1, s1⟩ := q
          dsimp only
          split
          · next S _ =>
            refine leaves_bind_all _ fun q => ?_
            obtain ⟨out, st⟩ := q
            obtain ⟨k, e⟩ := stageClose_eq X A c i r b rq sd seed S out st z1 s1
            dsimp only
            rw [e]
            refine leaves_mono (closeWith_slips ..) fun y hy => ?_
            show z.slips <+: y.2.1.slips
            rw [hy]
            exact hq.2.2.2.2.2.2.trans ((RState.slips_slip _ _ _).trans (RState.slips_slip _ _ _))
          · exact leaves_pure hq.2.2.2.2.2.2
        · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
end Stage
end Nunatak.Engine
