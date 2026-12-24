import Nunatak.Engine.Proof.Honest.Halves
import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Lanes
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The value of the test of a signer's proof is a fresh draw

Under a corrupt dealer the second stream of a signer's proof, in the hidden seed `C`, is read once: when the other signer
tests the fifth level. Its first draw enters `v̂` with a weight that is not zero, so `v̂` is uniform. -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts Inputs
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

/-- The run with levels and ends of zeros, with the value `vh` of the test of the other's proof. -/
abbrev tested (vh : Inputs F M → RunState F M → (ℕ → F.E) → PMF F.E) : Play F M := .shifted id nextHalves vh gFresh
theorem fits_second (I : Inputs F M) (hok : I.rq.plan.Ok) (st : RunState F M) (j : Signer) :
    (I.secondTables st j).1.sum ≤ Facts.maxSlots := by
  unfold secondTables
  rw [Facts.lanes.1 _ _ _ (Facts.sizes.1 (fun _ _ _ => ⟨0, 0, 0⟩) j _ _ _).2.2.2]
  exact (Facts.sizes.2.1 _ _ hok.1 hok.2.2.1).2
/-- `v̂` is the first draw of the second stream times a weight that is not zero, plus a value that reads no stream. -/
theorem vhat_eq (I : Inputs F M) (hok : I.rq.plan.Ok) (st : RunState F M) : ∃ e : F.E ≃ F.E,
    ∀ I', stripI I' = stripI I → ∀ w, vhat I' st w = e ((I'.seedC I'.sid).proof I'.other 0) := by
  have hfit := (Facts.sizes.2.2.1 _ (fits_second I hok st I.other)).2.1
  have hW : 2 * Check.width (I.secondTables st I.other).1.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hA := Check.lag_zero_ne (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F)
    (b := Check.width (I.secondTables st I.other).1.sum 4) (by omega)
    (Facts.sizes.2.2.2.2.2.1 F (((I.seedD I.sid).coins I.other).2 4))
  refine ⟨(Equiv.mulLeft₀ _ hA).trans (Equiv.addRight (vhat (stripI I) st 0)), fun I' h w => ?_⟩
  simp only [vhat, Check.Field.pair₂, Check.pair₂_fst, strip_secondTables h, strip_coins h, strip_other h, Equiv.trans_apply,
    Equiv.mulLeft₀_apply, Equiv.coe_addRight]
  congr 1
  show _ = _ * (0 : F.E) + _
  rw [mul_zero, zero_add]; rfl

theorem both_of_dealer {c : Corruption} {roles : Roles} (h : c.At roles 0) : BothHonest c roles :=
  ⟨fun h' => absurd (h.2.symm.trans h'.2) (by decide), fun h' => absurd (h.2.symm.trans h'.2) (by decide)⟩
theorem next_tested {I I' : Inputs F M} (h : stripI I = stripI I') (vh vh') (P : Part F M) (st : RunState F M)
    {ks : B32 → Prop} (T : Table F M) : Agree (EndIn ks) id ((tested vh).next I P st)
      ((tested vh').next I' P (Eraser.keepAll.st st)) T := by
  rw [Eraser.keepAll_st]
  simp only [Play.shifted, ← strip_digests h, ← strip_firstPart h, ← strip_nextHalves h, ← strip_total h, ← strip_nextCoin h]
  exact Agree.of_avoids (avoids_bind (avoids_end (plain_digests ..).2) fun _ => avoids_bind
    (avoids_ite (avoids_map _ (avoids_end (plain_firstPart ..).2)) (avoids_pure _)) fun _ => avoids_bind
    (avoids_ite (avoids_end (plain_weights _).2) (avoids_pure _)) fun _ => avoids_pure _)
theorem accepts_tested {I I' J J' : Inputs F M} (h : stripI I = stripI I') (hJ : stripI J = stripI J')
    (hD : (J.seedD J.sid).proof = (J'.seedD J'.sid).proof) (vh vh') (P Q : Part F M) {st : RunState F M} {b : Body F}
    {ks : B32 → Prop} (T : Table F M) (hv : (b.level.isSome ∧ (levelsIn st).length = 4) → vh I st = vh' I' st) :
    Agree (EndIn ks) id ((tested vh).accepts I J P Q st b) ((tested vh').accepts I' J' P Q (Eraser.keepAll.st st) b) T := by
  rw [Eraser.keepAll_st]
  have hg : I'.gap P st J' Q = I.gap P st J Q := by
    unfold Inputs.gap; rw [strip_firstTables hJ, hD, strip_me hJ, strip_coins h, strip_other h]
  have e : (tested vh').accepts I' J' P Q st b = (tested vh).accepts I J P Q st b := by
    simp only [Play.shifted, ← strip_digests h, ← strip_firstPart h, ← strip_total h, ← strip_firstOk h, ← strip_coinOk h, hg,
      ← strip_coins h, ← strip_other h]
    by_cases hl : b.level.isSome ∧ (levelsIn st).length = 4
    · rw [hv hl]
    · simp only [if_neg hl]
  rw [e]
  exact Agree.of_avoids (avoids_bind (avoids_end (plain_digests ..).2) fun _ => avoids_bind
    (avoids_end (plain_firstPart ..).2) fun _ => avoids_bind (avoids_ite (avoids_bind (avoids_end (plain_weights _).2)
      fun _ _ => avoids_pure _) (avoids_pure _)) fun _ => avoids_pure _)

/-- The name has a request whose dealer is honest. -/
def SNamed (c : Corruption) (z : RState F M) (sd : Sid) : Prop := ∃ rq, (rq, sd) ∈ z.names ∧ ¬ c.At rq.plan.roles 0
/-- The name has a request whose dealer is corrupt. -/
def DNamed (c : Corruption) (z : RState F M) (sd : Sid) : Prop := ∃ rq, (rq, sd) ∈ z.names ∧ c.At rq.plan.roles 0
/-- The verifier of signer `j`'s proof in the batch of the name has failed or taken five levels. -/
def Checked (z : RState F M) (sd : Sid) (j : Signer) : Prop :=
  ∃ r ∈ z.runs, r.sid = some sd ∧ r.me = 1 - j ∧ (r.st.failed ∨ 5 ≤ (levelsIn r.st).length)
/-- Two tables differ at most in the streams of the corrupt party's hidden seeds at the names and signers of `A`. -/
def Differ (c : Corruption) (A : Sid → Signer → Prop) (Θ Θ' : SeedTable F M) : Prop :=
  Alike c Θ Θ' ∧ ∀ sd j, ¬ A sd j → (Θ (c.party, sd)).proof j = (Θ' (c.party, sd)).proof j
/-- The streams that no step has read. -/
def Unread (c : Corruption) (u : U F M) (sd : Sid) (j : Signer) : Prop := ¬ SNamed c u.1.1 sd ∧ ¬ Checked u.1.1 sd j
/-- The table with the stream of signer `j`'s proof in the corrupt party's hidden seed at the name set to `τ`. -/
def put (c : Corruption) (sd : Sid) (j : Signer) (Θ : SeedTable F M) (τ : Stream F) : SeedTable F M :=
  update Θ (c.party, sd) { Θ (c.party, sd) with proof := update (Θ (c.party, sd)).proof j τ }
theorem mean_put (c : Corruption) (sd : Sid) (j : Signer) (G : SeedTable F M → ℝ≥0∞) :
    mean (unif (SeedTable F M)) G = mean (unif (SeedTable F M)) fun Θ => mean (unif (Stream F)) fun τ => G (put c sd j Θ τ) := by
  have hinv : Involutive fun x : SeedTable F M × Stream F => (put c sd j x.1 x.2, (x.1 (c.party, sd)).proof j) :=
    fun x => by simp [put]
  have := mean_unif_equiv hinv.toPerm fun x => G x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem differ_put {c : Corruption} (hc : c.active) {A : Sid → Signer → Prop} {sd : Sid} {j : Signer} (h : A sd j)
    (Θ : SeedTable F M) (τ : Stream F) : Differ c A Θ (put c sd j Θ τ) := by
  refine ⟨⟨fun n => ?_, fun h => by simp [hc] at h⟩, fun sd' j' h' => ?_⟩
  · by_cases e : n = (c.party, sd)
    · subst e; simp [put]
    · simp [put, update_of_ne e]
  · by_cases e : sd' = sd
    · subst e
      have : j' ≠ j := by rintro rfl; exact h' h
      simp [put, update_of_ne this]
    · rw [put, update_of_ne (by simpa using e)]
theorem checked_set {z z' : RState F M} {i : ℕ} {r r' : Run F M} (hi : z.runs[i]? = some r) (hr : z'.runs = z.runs.set i r')
    (h₁ : ∀ sd, r.sid = some sd → r'.sid = some sd) (h₂ : r'.me = r.me) (h₃ : r.st.failed → r'.st.failed)
    (h₄ : r.st.theirs <+: r'.st.theirs) {sd : Sid} {j : Signer} (h : Checked z sd j) : Checked z' sd j := by
  obtain ⟨y, a₁, a₂, a₃, a₄⟩ := h
  by_cases e : y = r
  · subst e
    refine ⟨r', hr ▸ List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _, h₁ _ a₂, h₂.trans a₃, a₄.imp h₃ fun h => h.trans ?_⟩
    exact (h₄.filterMap _).length_le
  · exact ⟨y, hr ▸ List.mem_set_of_ne' a₁ hi e, a₂, a₃, a₄⟩

namespace Setup
variable [EarlyRule] {S : Setup F M} {Θ Θ' : SeedTable F M} {π : Play F M} {z : RState F M} {st : EagerState F M}
  {T : Table F M} {g : SlipKind → ℝ≥0∞} {Off : U F M → Prop}
theorem Moves.checked {u u' : U F M} (hπ : Decodes π) (h : S.Moves Θ π u u') (hl : u'.1.1.Live) (hg : u.1.1.Good S.c)
    {sd : Sid} {j : Signer} (hc : Checked u.1.1 sd j) : Checked u'.1.1 sd j := by
  refine (h.keeps (Inv := fun u => u.1.1.Good S.c ∧ Checked u.1.1 sd j) (fun u u' m hl h => ⟨m.good hπ h.1 hl, ?_⟩) hl ⟨hg, hc⟩).2
  obtain ⟨hg, h⟩ := h
  cases m.kind with
  | note a => unfold Checked at *; rwa [a]
  | add r => obtain ⟨y, a₁, a⟩ := h; exact ⟨y, List.mem_append_left _ a₁, a⟩
  | adopt i r n₂ sd hi ho =>
    refine checked_set hi rfl (fun _ e => ?_) (by rfl) (by exact id) (by exact List.prefix_refl _) h
    simp [hg.otherName r (List.mem_of_getElem? hi) ho] at e
  | deal => exact h
  | fail i r hi hr => exact checked_set hi hr (fun _ e => e) rfl (fun _ => rfl) (List.prefix_refl _) h
  | part i r rq sd x P gs st' hi _ _ _ _ _ _ _ _ _ hs =>
    rcases hs with ⟨-, _, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact checked_set hi rfl (fun _ e => by exact e) (by rfl) (by exact id) (by exact List.prefix_refl _) h
  | take i r rq sd P b out st' hi _ _ _ hf _ _ _ ht hr =>
    refine checked_set hi hr (fun _ e => e) rfl (fun h => by simp [hf] at h) ?_ h
    rcases ht.facts.2.2.1 with e | e <;> simp [e]
omit [EarlyRule] in
theorem proof_seeds (hc : S.c.active) (rq : Request) (sd : Sid)
    (h : ∀ j, (Θ (S.c.party, sd)).proof j = (Θ' (S.c.party, sd)).proof j) (K : Piece) :
    (S.seeds Θ rq sd K sd).proof = (S.seeds Θ' rq sd K sd).proof := by
  simp only [fetched, cutAt, ite_self, SeedView.of, tableView]
  split_ifs with hh
  · rw [hh hc]; exact funext h
  · rfl
omit [EarlyRule] in
theorem seed_eq (h : Alike S.c Θ Θ') (hc : S.c.active) {rq : Request} {sd : Sid}
    (h' : ∀ j, (Θ (S.c.party, sd)).proof j = (Θ' (S.c.party, sd)).proof j) (K : Piece) :
    S.seeds Θ rq sd K sd = S.seeds Θ' rq sd K sd := by
  have h₁ := congrFun (alike_strip h rq sd K) sd
  have h₂ := proof_seeds hc rq sd h' K
  revert h₁ h₂
  simp only [strip]
  generalize S.seeds Θ rq sd K sd = a; generalize S.seeds Θ' rq sd K sd = b
  intro h₁ h₂
  exact (congrArg (fun v : Seed F M => ({ v with proof := a.proof } : Seed F M)) h₁).trans (by rw [h₂])
theorem checked_take {ρ : Play F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} {b : Body F} {v v'}
    (hi : z.runs[i]? = some r) (hs : r.sid = some sd) (hck : b.level.isSome ∧ (levelsIn r.st).length = 4) {y}
    (h : y ∈ (S.lo (ρ.takeAfter (S.hook Θ) S.a.2 S.c v v' i r rq sd P b z st) T).support) : Checked y.1.2.1 sd (1 - r.me) := by
  unfold Play.takeAfter at h
  obtain ⟨⟨out, s'⟩, T₁, h₁, h⟩ := mem_run_seq h
  obtain ⟨-, -, -, f₄, f₅, -⟩ := (took_of_mem h₁).facts
  dsimp only at h f₄ f₅
  generalize hz : RState.slip (RState.slip (RState.slip z _ _) _ _) _ _ = z₁ at h
  have hlt : i < z₁.runs.length := by rw [← hz]; simpa using (List.getElem?_eq_some_iff.1 hi).1
  have key {z' : RState F M} (e : z'.runs = z₁.runs.set i { r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) }) :
      Checked z' sd (1 - r.me) := by
    refine ⟨{ r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) }, e ▸ List.mem_set hlt _, hs, by simp, ?_⟩
    rcases out with _ | o
    · exact .inl (f₅ rfl)
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hck.1
      have := hck.2
      simp only [levelsIn] at this
      simp [levelsIn, (f₄ rfl).2, List.filterMap_append, hl, this]
  rcases out with _ | o
  · rw [mem_lawWith_pure.1 h]; dsimp only; split_ifs <;> exact key rfl
  · dsimp only at h
    split_ifs at h
    · obtain ⟨x, -, h⟩ := mem_lawWith_seq.1 h
      rw [mem_lawWith_pure.1 h]; exact key rfl
    · rw [mem_lawWith_pure.1 h]; exact key rfl
    · rw [mem_lawWith_pure.1 h]; exact key rfl
omit [EarlyRule] in
theorem seedC_eq {rq : Request} (hd : S.c.At rq.plan.roles 0) (sd : Sid) : S.seeds Θ rq sd 2 sd = Θ (S.c.party, sd) := by
  have : rq.plan.roles (lacking 2) = S.c.party := by
    show rq.plan.roles 0 = _
    rw [← hd.2]; exact Equiv.apply_symm_apply _ _
  simp only [fetched, cutAt, ite_self, SeedView.of, tableView, this, hiddenKey, implies_true, if_true]
omit [EarlyRule] in
theorem seedD_eq (h : Alike S.c Θ Θ') {rq : Request} (hd : S.c.At rq.plan.roles 0) (sd : Sid) (j : Signer) :
    S.seeds Θ rq sd (pieceOf j) = S.seeds Θ' rq sd (pieceOf j) :=
  alike_known h rq sd _ (by rw [hiddenPiece, hd.2]; fin_cases j <;> decide)
omit [EarlyRule] in
theorem run_keepAll (r : Run F M) : (Eraser.keepAll : Eraser F M).run S.c r = r := by
  unfold Eraser.run Eraser.pick; rw [ite_self, Eraser.keepAll_st]; simp [Eraser.keepAll]
omit [EarlyRule] in
theorem abs_keepAll (u : U F M) : (Eraser.keepAll : Eraser F M).abs S.c False u = u := by
  refine Prod.ext (Prod.ext (Eraser.keepAll_state _) rfl) (funext fun x => ?_)
  refine if_neg fun h => ?_
  rcases x with _ | _ | _ | _ | ⟨k, _ | _ | _ | _⟩ <;> first | exact h.elim | exact h.1

/-- **Two tables that differ only in streams give one step**, if a stream that differs is read only where the name clashes or
the test is zero. -/
theorem agrees_tables (hκ : S.κ.Reads S.c) (hc : S.c.active) (h : Alike S.c Θ Θ') (hz : z.Good S.c)
    (vh : Inputs F M → RunState F M → (ℕ → F.E) → PMF F.E)
    (hS : ∀ rq sd, ¬ S.c.At rq.plan.roles 0 → (∀ j, (Θ (S.c.party, sd)).proof j = (Θ' (S.c.party, sd)).proof j) ∨
      (¬ (z.named rq sd).Live ∧ (rq, sd) ∉ z.names) ∨ ∀ u : U F M, (rq, sd) ∈ u.1.1.names → Off u)
    (hV : ∀ (r : Run F M) rq sd, S.c.At rq.plan.roles 0 → vh (Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd)) r.st =
      vh (Run.inputs F M S.a.2 r rq sd (S.seeds Θ' rq sd)) r.st ∨ ∀ u : U F M, Checked u.1.1 sd (1 - r.me) → Off u) :
    S.Agrees Eraser.keepAll False Θ Θ' (tested vh) (tested vh) z st T g Off := by
  have zero {rq : Request} {sd : Sid} {Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞} (hΨ : Test g Off Ψ) {p p' T T'}
      (h₁ : ∀ y ∈ (S.lo p T).support, Off (y.1.2, y.2) ∨ ¬ y.1.2.1.Live ∧ False)
      (h₂ : ∀ y ∈ (S.lo p' T').support, Off (y.1.2, y.2)) : S.Sim Eraser.keepAll False Ψ p p' T T' :=
    .const 0 (fun y hy => by rw [abs_keepAll]; exact hΨ.2 _ ((h₁ y hy).resolve_right fun h => h.2)) fun y hy => hΨ.2 _ (h₂ y hy)
  refine ⟨fun r _ r' _ _ _ _ _ _ => gs_kept rfl r r', fun rq sd hd => ?_, ?_, ?_⟩
  · rcases hS rq sd hd with h' | h' | h'
    · exact .inl (near_dealer _ _ _ (alike_strip h ..) (alike_strip h ..) (seed_eq h hc h' _) (seed_eq h hc h' _) _ _)
    · exact .inr (.inl h'.1)
    · exact .inr (.inr h')
  · intro i r rq sd x mac hi hq hs hP hf hx hl Ψ hΨ
    have hp := (Run.request_some hq).1
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
    have hn := named_of_run hz (List.mem_of_getElem? hi) hq hs
    by_cases hb : BothHonest S.c r.plan.roles
    · have hI := strip_inputs h r rq sd
      rw [pick_both _ hb, partAfter_eq, partAfter_eq]
      refine part_frame hp (not_end_partIn _) (by exact congrArg (fun f => (f sd).linkMac) (alike_strip h rq sd _)) (by rfl)
        (fun _ => ?_) (fun _ P _ T₁ _ => ?_) (fun _ P _ _ T₁ _ => ?_) hΨ
      all_goals rw [Eraser.pick_both _ hb, run_keepAll]
      · rw [show (Eraser.keepAll : Eraser F M).part = id from rfl, Option.map_id_apply]
        simp only [Play.shifted, id, strip_unpad hI]
      · simp only [Play.shifted, id, ← strip_digests hI]
        exact Agree.of_avoids (avoids_end (plain_digests ..).2)
      · exact next_tested hI _ _ _ _ _
    · rcases hS rq sd (fun hd => hb (hp ▸ both_of_dealer hd)) with h' | h' | h'
      · exact other_part h hb hp (proof_seeds hc rq sd h') (fetched_readZ rq sd) hl x mac hΨ
      · exact absurd hn h'.2
      · refine zero (rq := rq) (sd := sd) hΨ (fun y hy => .inl (h' _ ((moves_part (f.1 ▸ hi) hq hs hP hf hx
          (fetched_readZ rq sd) hy).names (f.2.1 ▸ hn)))) fun y hy => h' _ ?_
        rw [run_keepAll, ← alike_readZ h, ← alike_fetch h, Eraser.keepAll_state] at hy
        obtain ⟨f', -, -⟩ := S.readZ_frame Θ' rq sd z st
        exact (moves_part (f'.1 ▸ hi) hq hs hP hf hx (fetched_readZ rq sd) hy).names (f'.2.1 ▸ hn)
  · intro i r rq sd P b hi hq hs hP hf hdn ho hl Ψ hΨ
    have hp := (Run.request_some hq).1
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
    obtain ⟨f', -, -⟩ := S.readZ_frame Θ' rq sd z st
    have hn := named_of_run hz (List.mem_of_getElem? hi) hq hs
    have he : (Eraser.keepAll : Eraser F M).pick S.c r.plan.roles = Eraser.keepAll := ite_self _
    by_cases hb : BothHonest S.c r.plan.roles
    · have hd : S.c.At rq.plan.roles 0 := hp ▸ dealer_of_both hc hb
      have hI := strip_inputs h r rq sd
      by_cases hv : (b.level.isSome ∧ (levelsIn r.st).length = 4) → vh (Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd)) r.st =
          vh (Run.inputs F M S.a.2 r rq sd (S.seeds Θ' rq sd)) r.st
      · rw [pick_both _ hb]
        refine take_frame hκ h (fun _ => rfl) hp (fun _ => by exact ⟨alike_strip h rq sd _, alike_strip h rq sd _⟩)
          (fun h => absurd hb h) (fun r' hr' hs' => (plan_eq (f.good hz) hr' (f.2.1 ▸ hn) hs').2.trans hp)
          (take_agree _ ?_ fun y _ _ => ?_) (by rfl) fun s k => ?_
        all_goals rw [he, run_keepAll]
        · refine accepts_tested hI ?_ ?_ _ _ _ _ _ hv
          · simp only [stripI, Run.otherInputs, Play.shifted, id, alike_strip h]
          · simp only [Run.otherInputs, Play.shifted, id, seedD_eq h hd]
        · exact next_tested hI _ _ _ _ _
        · rw [Eraser.keepAll_st]; exact congrFun (congrFun (strip_gFresh hI) s) k
      · obtain ⟨hck, hne⟩ := Classical.not_imp.1 hv
        have hoff := (hV r rq sd hd).resolve_left hne
        refine zero (rq := rq) (sd := sd) hΨ (fun y hy => .inl (hoff _ (checked_take (f.1 ▸ hi) hs hck hy))) fun y hy => hoff _ ?_
        rw [run_keepAll, he, Eraser.keepAll_state] at hy
        exact checked_take (f.1 ▸ hi) hs hck hy
    · rcases hS rq sd (fun hd => hb (hp ▸ both_of_dealer hd)) with h' | h' | h'
      · exact other_take hκ (fun _ => rfl) h (f.good hz) (f.2.1 ▸ hn) hb hp (proof_seeds hc rq sd h') (fetched_readZ rq sd) hl P b
      · exact absurd hn h'.2
      · refine zero (rq := rq) (sd := sd) hΨ (fun y hy => .inl (h' _ ((moves_take (f.1 ▸ hi) hq hs hP hf hdn
          (fetched_readZ rq sd) (fun h => absurd h hb) hy).names (f.2.1 ▸ hn)))) fun y hy => h' _ ?_
        rw [run_keepAll, he, ← alike_readZ h, ← alike_fetch h, Eraser.keepAll_state] at hy
        exact (moves_take (f'.1 ▸ hi) hq hs hP hf hdn (fetched_readZ rq sd) (fun h => absurd h hb) hy).names (f'.2.1 ▸ hn)
end Setup
end Nunatak.Engine.Honest
