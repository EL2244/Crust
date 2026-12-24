import Nunatak.Engine.Proof.Honest.Frame
/-! # Runs with a corrupt signer, and the erasure of halves and roundings -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

theorem pick_both {c : Corruption} (π : Play F M) {r : Run F M} (h : BothHonest c r.plan.roles) : π.pick c r = π := if_pos h
theorem pick_not {c : Corruption} (π : Play F M) {r : Run F M} (h : ¬ BothHonest c r.plan.roles) : π.pick c r = Play.real :=
  if_neg h
theorem real_view (v : Piece → Sid → Seed F M) : (Play.real : Play F M).view v = v := rfl
theorem known_of_not_both {c : Corruption} {roles : Roles} (h : ¬ BothHonest c roles) : ¬ hiddenKey c (roles 0) := by
  intro hh
  refine h ⟨fun hc => ?_, fun hc => ?_⟩ <;>
  · have := hc.2
    rw [Corruption.role, ← hh hc.1, Equiv.symm_apply_apply] at this
    exact absurd this (by decide)
theorem dealer_of_both {c : Corruption} {roles : Roles} (hc : c.active) (h : BothHonest c roles) : c.At roles 0 := by
  refine ⟨hc, ?_⟩
  have h₁ : c.role roles ≠ 1 := fun e => h.1 ⟨hc, e⟩
  have h₂ : c.role roles ≠ 2 := fun e => h.2 ⟨hc, e⟩
  revert h₁ h₂; generalize c.role roles = x; revert x; decide
theorem decodes_shifted (v h vh g) : Setup.Decodes (Play.shifted v h vh g : Play F M) := fun I x P hP => by
  simp only [Play.shifted, Inputs.unpad] at hP
  split_ifs at hP with h
  exact Option.some.inj hP ▸ h
theorem decodes_real : Setup.Decodes (Play.real : Play F M) := fun I x P hP => by
  simp only [Play.real, Inputs.unpad] at hP
  split_ifs at hP with h
  exact Option.some.inj hP ▸ h
theorem not_end_partIn (x : Part F M) (ks : B32 → Prop) (k : B32) : ¬ EndIn ks (.mac k (partIn x)) := by
  rcases x with p | p <;> exact id

namespace Setup
variable [EarlyRule] {S : Setup F M} {e : Eraser F M} {cut : Prop} {Θ Θ' : SeedTable F M} {π π' : Play F M} {z : RState F M}
  {st : EagerState F M} {T : Table F M} {g : SlipKind → ℝ≥0∞} {Off : U F M → Prop} {i : ℕ} {r : Run F M} {rq : Request}
  {sd : Sid} {Ψ : Option (Option (Body F) × Bool) × U F M → ℝ≥0∞}
omit [EarlyRule] in
theorem strip_inputs (h : Alike S.c Θ Θ') (r : Run F M) (rq : Request) (sd : Sid) :
    stripI (Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd)) = stripI (Run.inputs F M S.a.2 r rq sd (S.seeds Θ' rq sd)) := by
  simp only [stripI, Run.inputs, alike_strip h]
omit [EarlyRule] in
theorem key_kept (hb : ¬ BothHonest S.c rq.plan.roles) (hF : S.Fetched Θ z st rq sd) (hl : z.Live) :
    ¬ ends cut st (S.seeds Θ rq sd 2 sd).exchangeMac := fun h => hF.2.2 hl _ (hF.2.1 (known_of_not_both hb)) h.2
/-- A run with a corrupt signer takes its part alike. -/
theorem other_part (h : Alike S.c Θ Θ') (hb : ¬ BothHonest S.c r.plan.roles) (hp : rq.plan = r.plan)
    (hs : ∀ K, (S.seeds Θ rq sd K sd).proof = (S.seeds Θ' rq sd K sd).proof) (hF : S.Fetched Θ z st rq sd) (hl : z.Live)
    (x : Part F M) (mac : B32) (hΨ : Test g Off Ψ) : S.Sim e cut Ψ
      ((π.pick S.c r).partAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) i r rq sd x mac z st)
      ((π'.pick S.c r).partAfter (S.hook Θ') S.a.2 S.c ((π'.pick S.c r).view (S.seeds Θ' rq sd)) i (e.run S.c r) rq sd x mac
        (e.state S.c z) st) T (dropEnds cut st T) := by
  rw [pick_not π hb, pick_not π' hb, partAfter_eq, partAfter_eq, real_view, real_view]
  have hI := strip_inputs h r rq sd
  have hr : Run.inputs F M S.a.2 (e.run S.c r) rq sd (S.seeds Θ' rq sd) =
      Run.inputs F M S.a.2 r rq sd (S.seeds Θ' rq sd) := by rw [e.run_not hb]
  rw [hr]
  refine part_frame hp (not_end_partIn _) (by exact congrArg (fun f => (f sd).linkMac) (alike_strip h rq sd _)) (by rfl) (fun _ => ?_)
    (fun _ P _ T₁ _ => ?_) (fun _ P _ _ T₁ _ => ?_) hΨ
  · rw [e.pick_not hb, show (Eraser.keepAll : Eraser F M).part = id from rfl, Option.map_id_apply]
    simp only [Play.real, strip_unpad hI]
  · rw [e.pick_not hb]
    show Agree _ id (Inputs.digests _ P) (Inputs.digests _ P) _
    rw [← strip_digests hI]; exact Agree.of_avoids (avoids_end (plain_digests ..).2)
  · rw [e.pick_not hb, Eraser.keepAll_st]
    show Agree _ id (Inputs.nextBody _ P _) (Inputs.nextBody _ P _) _
    rw [← near_nextBody hI (hs _) (hs _)]; exact Agree.of_avoids (avoids_nextBody _ _ _ (key_kept (hp ▸ hb) hF hl))
/-- A run with a corrupt signer takes a body alike. -/
theorem other_take (hκ : S.κ.Reads S.c) (he : S.c.active → e.part = id) (h : Alike S.c Θ Θ') (hz : z.Good S.c)
    (hn : (rq, sd) ∈ z.names) (hb : ¬ BothHonest S.c r.plan.roles) (hp : rq.plan = r.plan)
    (hs : ∀ K, (S.seeds Θ rq sd K sd).proof = (S.seeds Θ' rq sd K sd).proof) (hF : S.Fetched Θ z st rq sd) (hl : z.Live)
    (P : Part F M) (b : Body F) : S.Sim e cut Ψ
      ((π.pick S.c r).takeAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) (S.seeds Θ rq sd) i r rq sd P b z st)
      ((π'.pick S.c r).takeAfter (S.hook Θ') S.a.2 S.c ((π'.pick S.c r).view (S.seeds Θ' rq sd)) (S.seeds Θ' rq sd) i
        (e.run S.c r) rq sd ((e.pick S.c r.plan.roles).part P) ((e.pick S.c r.plan.roles).body b) (e.state S.c z) st) T
      (dropEnds cut st T) := by
  rw [pick_not π hb, pick_not π' hb, real_view, real_view]
  have hI := strip_inputs h r rq sd
  have hk := key_kept (cut := cut) (hp ▸ hb) hF hl
  refine take_frame hκ h he hp (fun _ => by exact ⟨alike_strip h rq sd _, alike_strip h rq sd _⟩) (fun _ => by exact alike_strip h rq sd)
    (fun r' hr' hs' => (plan_eq hz hr' hn hs').2.trans hp) (take_agree _ ?_ fun y _ _ => ?_) ?_ fun s k => ?_
  all_goals rw [e.run_not hb, e.pick_not hb, Eraser.keepAll_st]
  · show Agree _ id (Inputs.accepts _ P _ b) (Inputs.accepts _ P _ b) _
    rw [← near_accepts hI (hs _) (hs _)]; exact Agree.of_avoids (avoids_accepts _ _ _ hk _)
  · show Agree _ id (Inputs.nextBody _ P _) (Inputs.nextBody _ P _) _
    rw [← near_nextBody hI (hs _) (hs _)]; exact Agree.of_avoids (avoids_nextBody _ _ _ hk)
  · have : (S.seeds Θ' rq sd (pieceOf (1 - r.me)) sd).coins = (S.seeds Θ rq sd (pieceOf (1 - r.me)) sd).coins :=
      congrArg (fun f => (f sd).coins) (alike_strip h rq sd _).symm
    simp only [Play.real, Run.otherInputs, this]; rfl
  · exact congrFun (congrFun (strip_gFresh hI) s) k

omit [EarlyRule] in
theorem alike_refl (c : Corruption) (Θ : SeedTable F M) : Alike c Θ Θ := ⟨fun _ => rfl, fun _ => rfl⟩
omit [EarlyRule] in
theorem gs_kept (he : e.gs = id) (r r' : Run F M) : (e.run S.c r').gs = (e.run S.c r).gs ↔ r'.gs = r.gs := by
  have (r : Run F M) : (e.run S.c r).gs = r.gs := by
    simp only [Eraser.run, Eraser.pick]; split_ifs
    · rw [he]; simp
    · simp [Eraser.keepAll]
  rw [this, this]
omit [EarlyRule] in
theorem view_dealer (v : Piece → Sid → Seed F M) (j : Signer) : Play.dealer.view v (pieceOf j) = v (pieceOf j) := by
  fin_cases j <;> rfl

/-- **Halves and roundings may be erased** once the test of the other's proof is a fresh draw. -/
theorem agrees_halves (hκ : S.κ.Reads S.c) (hz : z.Good S.c) :
    S.Agrees eraseHalves False Θ Θ fresh Play.dealer z st T g Off := by
  refine ⟨fun r _ r' _ _ _ _ _ _ => gs_kept rfl r r', fun _ _ _ => .inl rfl, ?_, ?_⟩
  · intro i r rq sd x mac hi hq hs _ _ _ hl Ψ hΨ
    have hp := (Run.request_some hq).1
    by_cases hb : BothHonest S.c r.plan.roles
    swap; · exact other_part (alike_refl ..) hb hp (fun _ => rfl) (fetched_readZ rq sd) hl x mac hΨ
    rw [pick_both _ hb, pick_both _ hb, partAfter_eq, partAfter_eq]
    have hI : Run.inputs F M S.a.2 (eraseHalves.run S.c r) rq sd (Play.dealer.view (S.seeds Θ rq sd)) =
        { Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd) with
          seedC := Play.dealer.view (S.seeds Θ rq sd) 2, gOld := (eraseHalves.run S.c r).gOld } := by
      simp only [Run.inputs, view_dealer]; rfl
    rw [hI]
    refine part_frame hp (not_end_partIn _) (by rfl) (by rfl) (fun _ => ?_) (fun _ P _ T₁ _ => ?_) (fun _ P _ _ T₁ _ => ?_) hΨ
    all_goals rw [Eraser.pick_both _ hb]
    · exact (Option.map_id_apply).symm
    · exact Agree.of_avoids (avoids_end (plain_digests ..).2)
    · exact next_halves _ _ _ _ _
  · intro i r rq sd P b hi hq hs _ _ _ _ hl Ψ hΨ
    have hp := (Run.request_some hq).1
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
    have hn : (rq, sd) ∈ (S.readZ Θ rq sd z st).names := f.2.1 ▸ named_of_run hz (List.mem_of_getElem? hi) hq hs
    by_cases hb : BothHonest S.c r.plan.roles
    swap; · exact other_take hκ (fun _ => rfl) (alike_refl ..) (f.good hz) hn hb hp (fun _ => rfl) (fetched_readZ rq sd) hl P b
    rw [pick_both _ hb, pick_both _ hb]
    have hI : Run.inputs F M S.a.2 (eraseHalves.run S.c r) rq sd (Play.dealer.view (S.seeds Θ rq sd)) =
        { Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd) with
          seedC := Play.dealer.view (S.seeds Θ rq sd) 2, gOld := (eraseHalves.run S.c r).gOld } := by
      simp only [Run.inputs, view_dealer]; rfl
    have hJ : (eraseHalves.run S.c r).otherInputs S.a.2 rq sd (Play.dealer.view (S.seeds Θ rq sd)) =
        { r.otherInputs S.a.2 rq sd (S.seeds Θ rq sd) with
          seedC := Play.dealer.view (S.seeds Θ rq sd) 2, gOld := (eraseHalves.run S.c r).gOld } := by
      simp only [Run.otherInputs, view_dealer]; rfl
    refine take_frame hκ (alike_refl ..) (fun _ => rfl) hp (fun _ => by exact ⟨rfl, rfl⟩) (fun h => absurd hb h)
      (fun r' hr' hs' => (plan_eq (f.good hz) hr' hn hs').2.trans hp) (take_agree _ ?_ fun y _ _ => ?_) (by rfl) fun s k => ?_
    all_goals rw [Eraser.pick_both _ hb]
    · rw [hI, hJ]; exact accepts_halves _ _ _ _ _ _ _ _ _ _
    · rw [hI]; exact next_halves _ _ _ _ _
    · rfl

/-! ## Whole runs -/
theorem sticks (π : Play F M) (Θ : SeedTable F M) : Sticks (S.host Θ π) first :=
  fun x u _ hk _ hr => first_of_prefix (moves_step x u hr).slips hk
theorem good_step (hπ : Decodes π) {x} {u : U F M} (hu : u.1.1.Good S.c) {y} (hy : y ∈ (S.host Θ π x u).support)
    (hl : first y.2 = none) : y.2.1.1.Good S.c :=
  (moves_step x u hy).keeps (Inv := fun u => u.1.1.Good S.c) (fun _ _ m hl h => m.good hπ h hl) (first_none.1 hl) hu
omit [EarlyRule] in
theorem abs_start (e : Eraser F M) (c : Corruption) (cut : Prop) : e.abs c cut startEager = startEager := by
  refine Prod.ext rfl (funext fun x => ?_)
  simp [Eraser.abs, dropEnds, dropAt, startEager]
/-- A test of the result, the log and the first slip. -/
def final {α : Type} (f : α × Log → ℝ≥0∞) (g : SlipKind → ℝ≥0∞) (r : α × U F M) : ℝ≥0∞ :=
  (firstEager r.2).2.elim (f (r.1, (firstEager r.2).1)) g
omit [EarlyRule] in
theorem marked_final {α : Type} (f : α × Log → ℝ≥0∞) : Marked first g (final (F := F) (M := M) f g) := fun r k hk => by
  unfold final; rw [show (firstEager r.2).2 = some k from hk]; rfl
/-- Two engines that agree at each step, after an erasure, give each final test one mean. -/
theorem run_abs {Inv : U F M → Prop} (h0 : Inv startEager) (hg : ∀ u, Inv u → u.1.1.Good S.c ∧ (cut → Keyed Θ u))
    (hi : ∀ x u, Inv u → ∀ y ∈ (S.host Θ π x u).support, first y.2 = none → Inv y.2)
    (ha : ∀ z st T, Inv ((z, st), T) → z.Live → S.Agrees e cut Θ Θ π π' z st T g fun _ => False) {α : Type}
    (p : Common.Prog (FCall S.W F M) (FReply S.W F M) α) (f : α × Log → ℝ≥0∞) :
    mean (lawWith (S.host Θ π) p startEager) (final f g) = mean (lawWith (S.host Θ π') p startEager) (final f g) := by
  have := abs_run (e.abs S.c cut) (sticks π Θ) (sticks π' Θ) (fun _ => rfl) (fun x u hu _ y hy hl => hi x u hu y hy hl)
    (fun x ⟨⟨z, st⟩, T⟩ hu hl Φ hΦ => frame_step (alike_refl ..) (hg _ hu).1 (first_none.1 hl) (hg _ hu).2
      (ha z st T hu (first_none.1 hl)) x ⟨hΦ, fun _ h => h.elim⟩) p startEager h0 rfl (final f g) (marked_final f)
  rwa [abs_start] at this
theorem run_halves (hκ : S.κ.Reads S.c) {α : Type} (p : Common.Prog (FCall S.W F M) (FReply S.W F M) α)
    (f : α × Log → ℝ≥0∞) :
    mean (lawWith (S.host Θ fresh) p startEager) (final f g) = mean (lawWith (S.host Θ Play.dealer) p startEager) (final f g) :=
  run_abs (Inv := fun u => u.1.1.Good S.c) (RState.good_init _) (fun _ h => ⟨h, False.elim⟩)
    (fun _ _ hu _ hy hl => good_step (decodes_shifted _ _ _ _) hu hy hl) (fun _ _ _ hz _ => agrees_halves hκ hz) p f
end Setup
end Nunatak.Engine.Honest
