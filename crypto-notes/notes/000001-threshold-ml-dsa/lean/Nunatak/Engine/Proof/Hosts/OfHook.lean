import Nunatak.Engine.Proof.Hosts.Steps
import Nunatak.Engine.Proof.Hosts.Engine
/-! # The engine's own operations meet the contract

Over any hook whose way of joining signing gives one index for each fresh nonce (`Settles`), the engine's own operations
(`Ops.ofHook`) meet `Ops.KeepsGood`, and only add slips. So the engine over any such hook keeps the structural invariant on
live results (`engine_good`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section OfHook
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- A program of the engine's oracles, served by the hook, keeps what the program's results meet. -/
theorem leaves_hookRun (h : Hook F M W Q R σ) {α : Type} {P : α → Prop} {p : Ask F M α} (hp : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (h.run p s) := by
  unfold Hook.run
  induction p generalizing s with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind_all _ fun r => ih r.1 (hp r.1) r.2

/-- The read of seeds changes nothing but keys and slips. -/
theorem seedsZ_frame (h : Hook F M W Q R σ) (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => z.Frame r.2.1) (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨seed, s'⟩ := q
  refine leaves_pure ⟨?_, ?_, ?_, ?_, ?_, ?_, RState.slips_slip (z.known c rq sd seed) .key _⟩ <;>
    simp [RState.keyCheck, RState.known]

/-- The signer's next body is appended to the bodies it sent. -/
theorem Inputs.send_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun r => r.2 = { st with mine := st.mine ++ [r.1] }) (I.send P st) := by
  unfold Inputs.send
  exact leaves_bind_all _ fun b => leaves_pure rfl

theorem Inputs.take_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (TakeFacts st b) (I.take P st b) := by
  unfold Inputs.take
  refine leaves_bind_all _ fun ok => ?_
  split_ifs with hok
  · dsimp only
    split_ifs with hfin
    · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
    · refine leaves_bind_of (Inputs.send_leaves _ _ _) fun q hq => ?_
      obtain ⟨out, st'⟩ := q
      simp only at hq; subst hq
      split_ifs
      · exact leaves_pure ⟨rfl, List.prefix_refl _, .inr rfl, fun h => by simp at h, fun _ => rfl⟩
      · exact leaves_pure ⟨rfl, List.prefix_append _ _, .inr rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
  · exact leaves_pure ⟨rfl, List.prefix_refl _, .inl rfl, fun h => by simp at h, fun _ => rfl⟩
variable (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair)

theorem ofHook_ora_good (y : W.Q ⊕ Call F M) (z : RState F M) (s : σ) (hz : z.Good c) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) ((Ops.ofHook h A c pc).ora y (z, s)) := by
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨r, s'⟩ := q
  refine leaves_pure fun hl => ?_
  rcases y with y | q
  · exact hz.keyCheck _
  · cases q with
    | sid rq => exact (hz.named rq r (RState.live_of_slip (z := z.named rq r) (k := .key) hl).2).keyCheck _
    | digest salt sd x =>
      dsimp only
      exact (hz.congr (z' := { z with forgerKeys := z.forgerKeys ++ [salt] }) rfl rfl (fun _ x => x) rfl rfl rfl).keyCheck _
    | mac k x =>
      dsimp only
      exact (hz.congr (z' := { z with forgerKeys := z.forgerKeys ++ [k] }) rfl rfl (fun _ x => x) rfl rfl rfl).keyCheck _
    | coin => exact hz.keyCheck _
    | weights => exact hz.keyCheck _

theorem ofHook_deal_good (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : σ) (hz : z.Good c) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) ((Ops.ofHook h A c pc).deal rq t₁ t₂ (z, s)) := by
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨sd, s'⟩ := q
  refine leaves_bind_of (seedsZ_frame h c rq sd (z.named rq sd) s') fun q hq => ?_
  obtain ⟨seed, z2, s2⟩ := q
  dsimp only
  split_ifs
  · refine leaves_bind_all _ fun q => ?_
    obtain ⟨out, s3⟩ := q
    refine leaves_pure fun hl => ?_
    have hl2 : z2.Live := hl
    exact (hq.good (hz.named _ _ (hq.live hl2))).congr rfl rfl (fun _ x => x) rfl rfl rfl
  · exact leaves_pure fun hl => hq.good (hz.named _ _ (hq.live hl))

theorem ofHook_part_good (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M)
    (s : σ) (hz : z.Good c) (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (hp : r.st.part = none) (hf : r.st.failed = false) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) ((Ops.ofHook h A c pc).part i r rq sd x mac (z, s)) := by
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hd0 : r.done = false := (hz.noPart r hr hp).2.2
  refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
  obtain ⟨seed, z1, s1⟩ := q
  refine leaves_bind_all _ fun q => ?_
  obtain ⟨mac', s2⟩ := q
  have g1 : z1.Good c := hq.good hz
  have hi1 : z1.runs[i]? = some r := by rw [hq.1]; exact hi
  have hi2 : ∀ b, (z1.slip .part b).runs[i]? = some r := fun b => by rw [RState.slip_runs]; exact hi1
  have hsd' : r.sid.isSome := by simp [hsd]
  rcases x with p | p <;> (
    dsimp only
    split
    · rename_i hm
      refine leaves_bind_all _ fun q => ?_
      obtain ⟨gs, s3⟩ := q
      dsimp only
      split
      · refine leaves_bind_of (leaves_hookRun h (Inputs.send_leaves _ _ _) s3) fun q hst => ?_
        obtain ⟨⟨out, st'⟩, s4⟩ := q
        simp only at hst; subst hst
        refine leaves_pure fun _ => ?_
        exact (g1.slip .part _).setRun' (r := r) (hi2 _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsd'
          (.inr ⟨hp, _, rfl, hm.2⟩) (List.prefix_append _ _) (fun _ => rfl) (.inl rfl) (fun h => by simp at h) rfl
      · refine leaves_pure fun _ => ?_
        exact (g1.slip .part _).setRun' (r := r) (hi2 _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsd'
          (.inr ⟨hp, _, rfl, hm.2⟩) (List.prefix_refl _) (fun _ => rfl) (.inl rfl) (fun h => by simp at h) rfl
    · refine leaves_pure fun _ => ?_
      obtain ⟨hm0, ht0, -⟩ := hz.noPart r hr hp
      exact (g1.slip .part _).setRun' (r := r) (hi2 _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsd'
        (.inl rfl) (List.prefix_refl _) (fun h => absurd hm0 h) (.inl rfl) (fun _ => ⟨hm0, ht0, hd0⟩) rfl)
theorem RState.Route.of_runs {c : Corruption} {z z' : RState F M} {r : Run F M} {b : Body F} (h : z.Route c r b)
    (hr : z'.runs = z.runs) : z'.Route c r b := by
  intro rq hrq hn; rw [hr]; exact h rq hrq hn

theorem ofHook_take_good (hset : Settles (W := W) c h.settle) (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (s : σ)
    (hz : z.Good c) (hi : z.runs[i]? = some r) (hroute : z.Route c r b) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) ((Ops.ofHook h A c pc).take i r b (z, s)) := by
  show Leaves _ (z.takeBody h A c pc i r b s)
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    by_cases hg : ¬ r.st.failed ∧ ¬ r.done
    · rw [if_pos hg]
      refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
      obtain ⟨seed, z1, s1⟩ := q
      refine leaves_bind_of (leaves_hookRun h (Inputs.take_leaves _ _ _ _) s1) fun q hT => ?_
      obtain ⟨⟨out, st⟩, s2⟩ := q
      have g1 : z1.Good c := hq.good hz
      have hr1 : z1.runs = z.runs := hq.1
      dsimp only at hT ⊢
      have hin : ∀ (k₁ k₂ k₃ : Prop), TakeIn c (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃) i r rq sd P b out st :=
        fun k₁ k₂ k₃ => ⟨((g1.slip _ _).slip _ _).slip _ _, by simp [hr1, hi], hrq, hsd, hP, by simpa using hg.1,
          by simpa using hg.2, hT, hroute.of_runs (by simp [hr1])⟩
      rcases out with _ | o
      · have hfl : st.failed = true := hT.2.2.2.2 rfl
        refine leaves_pure fun _ => ?_
        by_cases hm : r.st.mine = []
        · rw [if_pos hm]
          exact (hin _ _ _).good_notDone (by simp [Run.took, hfl]) _ (.inl rfl)
        · rw [if_neg hm]
          exact (hin _ _ _).good_notDone (by simp [Run.took, hfl]) _ (.inr rfl)
      · have hsome : (some o : Option (Option (Body F) × Bool)).isSome := rfl
        dsimp only
        by_cases hdel : st.delivered
        · rw [if_pos hdel, RState.keep_eq_keepAt]
          split_ifs with hready
          · have hset' : ∀ z' : RState F M, z'.Names → z'.Runs c → (rq, sd) ∈ z'.names → z'.ready c rq sd →
                Leaves (fun q => z'.Live → q.2.length = rq.plan.fresh) (h.settle seed rq sd z' s2) := by
              intro z' hN hR hrn hrd
              by_cases hl : z'.Live
              · exact leaves_mono (hset seed rq sd z' s2 hN hR hrn hl hrd) fun q e _ => e
              · exact leaves_true (fun q h' => absurd h' hl) _
            have hnr := fun k₁ k₂ k₃ => ((hin k₁ k₂ k₃).good).namesRuns_set (r' := r.took st) (hin k₁ k₂ k₃).hi
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              (z' := ((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st)).keepAt
                (r.took st) sd (fun k => (Run.inputs F M A r rq sd seed).gFresh st (toCap k))) rfl rfl rfl
            have hmem : (rq, sd) ∈ z.names := by
              obtain ⟨rq', e, n⟩ := hz.names.runs r (List.mem_of_getElem? hi) sd hsd
              rw [hrq] at e; cases e; exact n
            refine leaves_bind_of (hset' _ (hnr _ _ _).1 (hnr _ _ _).2
              (by have hn1 : z1.names = z.names := hq.2.1
                  simp only [RState.keepAt, RState.setRun, RState.slip_names, hn1]; exact hmem) hready) fun q hq3 => ?_
            obtain ⟨s3, idx⟩ := q
            refine leaves_pure fun hl => ?_
            exact ((hin _ _ _).good_delivered hsome hdel _).1 hready idx (hq3 hl)
          · refine leaves_pure fun _ => ?_
            exact ((hin _ _ _).good_delivered hsome hdel _).2 hready
        · rw [if_neg hdel]
          refine leaves_pure fun _ => ?_
          exact (hin _ _ _).good_notDone (by simp [Run.took, hdel]) _ (.inl rfl)
    · rw [if_neg hg]; refine leaves_pure ?_; exact fun _ => hz
  · refine leaves_pure ?_; exact fun _ => hz
/-- **The engine's own operations meet the contract**, over any hook whose way of joining signing gives one index for each fresh
nonce. -/
theorem ofHook_keepsGood (hset : Settles (W := W) c h.settle) : (Ops.ofHook h A c pc).KeepsGood c :=
  ⟨ofHook_ora_good h A c pc, fun rq sd z s => seedsZ_frame h c rq sd z s, ofHook_deal_good h A c pc,
    fun i r rq sd x mac z s hz hi hrq hsd hp hf => ofHook_part_good h A c pc i r rq sd x mac z s hz hi hrq hsd hp hf,
    fun i r b z s hz hi hroute => ofHook_take_good h A c pc hset i r b z s hz hi hroute⟩

theorem RState.slips_keyCheck (z : RState F M) (hid : List B32) : z.slips <+: (z.keyCheck hid).slips :=
  RState.slips_slip _ _ _

/-- **The engine's own operations only add slips.** -/
theorem ofHook_addsSlips : (Ops.ofHook h A c pc).AddsSlips := by
  refine ⟨fun y z s => ?_, fun rq sd z s => ?_, fun rq t₁ t₂ z s => ?_, fun i r rq sd x mac z s => ?_,
    fun i r b z s => ?_⟩
  · refine leaves_bind_all _ fun q => ?_
    obtain ⟨r, s'⟩ := q
    refine leaves_pure ?_
    rcases y with y | q
    · exact RState.slips_keyCheck _ _
    · cases q with
      | sid rq => exact (RState.slips_named z rq r).trans (RState.slips_keyCheck _ _)
      | digest salt sd x => exact RState.slips_keyCheck ({ z with forgerKeys := z.forgerKeys ++ [salt] } : RState F M) _
      | mac k x => exact RState.slips_keyCheck ({ z with forgerKeys := z.forgerKeys ++ [k] } : RState F M) _
      | coin => exact RState.slips_keyCheck _ _
      | weights => exact RState.slips_keyCheck _ _
  · exact leaves_mono (seedsZ_frame h c rq sd z s) fun q hq => hq.2.2.2.2.2.2
  · refine leaves_bind_all _ fun q => ?_
    obtain ⟨sd, s'⟩ := q
    refine leaves_bind_of (seedsZ_frame h c rq sd (z.named rq sd) s') fun q hq => ?_
    obtain ⟨seed, z2, s2⟩ := q
    have e : z.slips <+: z2.slips := (RState.slips_named z rq sd).trans hq.2.2.2.2.2.2
    dsimp only
    split_ifs
    · exact leaves_bind_all _ fun q => leaves_pure e
    · exact leaves_pure e
  · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
    obtain ⟨seed, z1, s1⟩ := q
    refine leaves_bind_all _ fun q => ?_
    obtain ⟨mac', s2⟩ := q
    have e : ∀ k, z.slips <+: (z1.slip .part k).slips := fun k => hq.2.2.2.2.2.2.trans (RState.slips_slip _ _ _)
    rcases x with p | p <;> (
      dsimp only
      split
      · refine leaves_bind_all _ fun q => ?_
        obtain ⟨gs, s3⟩ := q
        dsimp only
        split
        · exact leaves_bind_all _ fun q => leaves_pure (e _)
        · exact leaves_pure (e _)
      · exact leaves_pure (e _))
  · show Leaves _ (z.takeBody h A c pc i r b s)
    unfold RState.takeBody
    split
    · rename_i rq sd P hrq hsd hP
      by_cases hg : ¬ r.st.failed ∧ ¬ r.done
      · rw [if_pos hg]
        refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
        obtain ⟨seed, z1, s1⟩ := q
        refine leaves_bind_all _ fun q => ?_
        obtain ⟨⟨out, st⟩, s2⟩ := q
        have e : ∀ k₁ k₂ k₃, z.slips <+: (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).slips :=
          fun k₁ k₂ k₃ => hq.2.2.2.2.2.2.trans ((RState.slips_slip _ _ _).trans ((RState.slips_slip _ _ _).trans
            (RState.slips_slip _ _ _)))
        rcases out with _ | o
        · refine leaves_pure ?_
          by_cases hm : r.st.mine = []
          · rw [if_pos hm]; exact e _ _ _
          · rw [if_neg hm]; exact e _ _ _
        · dsimp only
          by_cases hdel : st.delivered
          · rw [if_pos hdel]
            split_ifs
            · exact leaves_bind_all _ fun q => leaves_pure (e _ _ _)
            · exact leaves_pure (e _ _ _)
          · rw [if_neg hdel]; exact leaves_pure (e _ _ _)
      · rw [if_neg hg]; exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)

/-- **The engine over any hook keeps the structural invariant** on live results, if the hook's way of joining signing gives one
index for each fresh nonce. -/
theorem engine_good (hset : Settles (W := W) c h.settle) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ)
    (hz : z.Good c) : Leaves (fun r => r.2.1.Live → r.2.1.Good c) (engine h A c pc x (z, s)) := by
  rw [engine_eq_engineWith]; exact engineWith_good c _ (ofHook_keepsGood h A c pc hset) x z s hz

/-- **Slips only grow along the engine over any hook.** -/
theorem engine_slips (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ) :
    Leaves (fun r => z.slips <+: r.2.1.slips) (engine h A c pc x (z, s)) := by
  rw [engine_eq_engineWith]; exact engineWith_slips c _ (ofHook_addsSlips h A c pc) x z s
end OfHook
end Nunatak.Engine
