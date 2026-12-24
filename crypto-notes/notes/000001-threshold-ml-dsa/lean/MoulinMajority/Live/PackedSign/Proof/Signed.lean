import MoulinMajority.Live.PackedSign.Proof.Door
/-! # Each outcome comes from a session that the honest signers ran on a packed batch -/
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {α : Type} {g : Oracles} {m : CoordRuns G} {z : St (later G g)}

def first (w : SessionRecord G) : Transcript G := dOn w.batch.task.afterCommit (aft w.batch.rounds) ({ request := (w.attempts, w.msg) } :: w.batch.late)
theorem phase_first {w : SessionRecord G} (hk : w.batch.task.slots ≠ 0) (τ) : ((unpack w).phase τ).d = first w := by
  have e : (unpack w).batch.transcript.afterCommit = dOn w.batch.task.afterCommit (aft w.batch.rounds) [] := by rw [unpack_transcript]; exact aft_eq hk
  simp only [SessionRecord.phase, BatchRecord.ready, e]; rfl
namespace Strict
def Passed (b : BatchRecord G) (z : St (later G g)) : Prop := ∃ κ j, Thru b.task b.rounds κ j z.1
theorem passed_stays (hG : G.Ok) (b : BatchRecord G) : Real.Stays g (Passed b) := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, let ⟨κ, j, h⟩ := hz.2; ⟨κ, j, h.grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr)⟩⟩
def Signs (w : SessionRecord G) (z : St (later G g)) : Prop := (∃ S K, w.batch.task = .batch S w.ready.key K) ∧ w.batch.task.Ok ∧ Passed w.batch z ∧ z.2.1.Signed (first w)
theorem Signs.carry (hG : G.Ok) (hz : MoulinMajority.Reached g z) {w : SessionRecord G} (h : Signs w z) {p : Coordinator G α} :
    Gives (strict G g) p m z fun _ _ z' => Signs w z' :=
  (((passed_stays hG _).gives hz h.2.2.1).and ((Real.signed_stays _).gives hz h.2.2.2)).mono fun _ _ _ e => ⟨h.1, h.2.1, e⟩
theorem waves_rule (hG : G.Ok) {br : BatchRecord G} {key : KeyInfo} {I} (task : ∃ S K, br.task = .batch S key K) (ok : br.task.Ok)
    (i S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p : ReadyBatch} {signed m} {z : St (later G g)}, MoulinMajority.Reached g z → p.key = key → Passed br z →
    (∀ j ∈ br.task.afterCommit.parties \ G.corrupt, Real.At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m z) →
    Gives (strict G g) (forgetCommands (Recording.sessions br.task.afterCommit br i S c n p signed)) m z fun y _ z' => ∀ w ∈ y.2, Signs w z' := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z hz po pa rest
    rw [dropWaves_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have pa₁ := ((passed_stays hG br).free hf ⟨hz, pa⟩).2
    have rest₁ (j) (hj : j ∈ br.task.afterCommit.parties \ G.corrupt) : Real.At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m z₁ :=
      (rest j hj).keep (Real.free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure nofun
    have kept : Gives (strict G g) (forgetCommands (Recording.afterCommit br.task.afterCommit i S (signing br.task.afterCommit i p ts msg) {} (some (.sign ts msg))
        (fun j => Recording.move (.online (.sign (c j) ts msg))) true true c none)) m z₁ fun _ m' z' =>
        ∀ j ∈ br.task.afterCommit.parties \ G.corrupt, Real.At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m' z' :=
      Real.gives_all fun j => Real.gives_all fun hj => (rest₁ j hj).carry hG hz₁ (R := fun _ => True) fun no m z h =>
        Real.gives_of_map (Q := fun _ m' z' => m.Le m' ∧ Sits (c j) _ m' z'.2.1 ∧ True) (by
          rw [drop_late _ _ _ _ _ _ _ _ _ _ _ _ fun j => drop_wave' _ _ _]
          refine (Real.Leaves.late i S _ _ _ true _ _ _ (fun j' _ m z h => ?_) nofun (.inr (signing_flies ..)) m z h).mono fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Real.Leaves.wave e m z h)
    refine Gives.bind ((((Real.late_ruleL (I := I) (d := dOn br.task.afterCommit (aft br.rounds) ({ request := (ts, msg) } :: br.late)) (pre := []) (Φ := fun _ _ => True) hG
      (Real.signed_stays (dOn br.task.afterCommit (aft br.rounds) ({ request := (ts, msg) } :: br.late)))
      (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
      (by simp only [drop_wave']; exact Real.door_waveL (d := dOn br.task.afterCommit (aft br.rounds) br.late) (t := br.task.afterCommit) hG hz₁ rfl ts msg rest₁) (absurd rfl) (.inr (signing_flies ..))).and kept).and
      ((passed_stays hG br).gives hz₁ pa₁)).both reached_steady hz₁ fun r m₂ z₂ hz₂ ⟨⟨⟨_, h⟩, rest₂⟩, pa₂⟩ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    have k₂ : Signs ⟨br, c, ts, msg, p, r.2.2⟩ z₂ := ⟨po ▸ task, ok, pa₂, (h r rfl).1⟩
    refine Gives.bind (Gives.hear fun s z₃ hf => Gives.bind ?_)
    have hz₃ := reached_steady.free hf hz₂
    have k₃ : Signs ⟨br, c, ts, msg, p, r.2.2⟩ z₃ := ⟨k₂.1, k₂.2.1, ((passed_stays hG br).free hf ⟨hz₂, pa₂⟩).2, ((Real.signed_stays _).free hf ⟨hz₂, k₂.2.2.2⟩).2⟩
    refine ((ih (p := { p with image := fun τ => if τ ∈ ts then none else p.image τ }) hz₃ po k₃.2.2.1 fun j hj => (rest₂ j hj).keep
      (Real.free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1).and (k₃.carry hG hz₃)).mono fun q _ _ h => ?_
    exact Gives.pure fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ h.2) (h.1 w)
def AllKept (l : List (SessionRecord G)) (z : St (later G g)) : Prop :=
  ∀ w ∈ l, w.batch.task.slots ≠ 0 → Disjoint w.batch.task.rounders G.corrupt → Signs w z
theorem batch_rule (hG : G.Ok) (hz : MoulinMajority.Reached g z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K : Task G).signers) (n) :
    Gives (strict G g) (forgetCommands (Recording.batch S i key K n)) m z fun y _ z' => AllKept y.2 z' := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [← ht] at hi
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  by_cases good : t.slots ≠ 0 ∧ Disjoint t.rounders G.corrupt
  swap
  · refine Gives.bind (Real.gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨κ, h, c⟩
    · exact Gives.pure nofun
    dsimp only
    rw [drop_bind]
    refine Gives.bind (Real.gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨_ | p, c, l⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    · exact (Real.waves_task _ _ _ _ _ _ _ _ _).mono fun _ _ _ h w hw h1 h2 => absurd (by rw [h w hw] at h1 h2; exact ⟨h1, h2⟩) good
  obtain ⟨h0, hon⟩ := good
  have io : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  have ne : (t.parties \ G.corrupt).Nonempty := by
    obtain ⟨j, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 (Task.keepers_subset _ hi)))
    exact ⟨j, mem_sdiff.2 ⟨(mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self), disjoint_left.1 hon (by simp [Task.rounders, e])⟩⟩
  by_cases ok : t.Ok
  swap
  · refine Gives.bind ((Real.early_bad hG ok ne key i).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure nofun
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  refine Gives.bind ((earlyAll G _ (strict G g) t m z hG (planned G hG) hb (glob hG (planned G hG) hz).sane key i fun _ => hi).both
    reached_steady hz fun y m₁ z₁ hz₁ ⟨_, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure nofun
  obtain ⟨I, hI⟩ : ∃ I, (dOn t h' []).sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [dOn, Transcript.sid, e]
  dsimp only
  rw [drop_bind]
  refine Gives.bind ((Real.late_ruleL (t := t.afterCommit) (I := I) (d := dOn t.afterCommit (aft h') []) (pre := []) (Φ := fun _ _ => True) hG (thru_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
    (by simp only [drop_reply']; exact door_pass hG hb h0 hz₁ h.1 hi h.2 hI) (absurd rfl) (.inr (loading_flies ..))).both reached_steady hz₁
    fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure nofun
  · exact Gives.pure nofun
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨-, rfl, p1, -⟩ := path_load io pt
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (ok.after hG)
  exact (waves_rule (br := ⟨t, h', l, κ.revealed⟩) hG ⟨_, _, ht⟩ ok _ _ n hz₂ p1 ⟨κ, j₀, th j₀ hj₀⟩
    fun j hj => by simpa [dAt, dOn, BatchRecord.late] using (h₃ rfl).2 j hj).mono fun _ _ _ h w hw _ _ => h w hw
theorem life_rule (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (later G g)}, MoulinMajority.Reached g z →
    Gives (strict G g) (forgetCommands (firstBatches key K n p)) m z fun y _ z' => AllKept y.2 z' := by
  induction n with
  | zero => exact fun _ => Gives.pure nofun
  | succ n ih =>
    intro p m z hz
    rw [firstBatches, drop_bind, drop_hearS]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    rcases e : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    obtain ⟨pre, nd, pw, -⟩ := Bound.pick_prefix (show (p.pick key.committee a.search).2 = some (i :: W) from congrArg Prod.snd e)
    rw [e] at pre nd pw
    simp only [drop_bind, drop_pure]
    refine Gives.bind ((batch_rule hG hz₁ (by rw [Bound.widen_keepers _ key _ pre nd pw]; simp) _).both reached_steady hz₁ fun y m₂ z₂ hz₂ h₂ => Gives.bind ?_)
    refine ((ih hz₂).and (Real.gives_all fun w => Real.gives_all fun hw => Real.gives_all fun h1 => Real.gives_all fun h2 =>
      (h₂ w hw h1 h2).carry hG hz₂)).mono fun r _ _ h =>
        Gives.pure fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h.1 w)
theorem beside_kept (hG : G.Ok) (B : MoulinMajority.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, AllKept r.1.2 r.2 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : MoulinMajority.Reached g ((World.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y _ z' => AllKept y.2.2 z' := by
    simp only [drop_bind, drop_hearS, drop_pure]
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    exact (life_rule hG _ _ n (reached_steady.free hf start)).mono fun _ _ _ h => Gives.pure h
  exact Wp.sound B rule B.first y hy
end Strict

theorem signed_outcomes (hG : G.Ok) (D : Driver G) {ρ msg n n'} (g : Oracles) :
    ∀ r ∈ (fixed g ((network D n ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init)).support, Done ρ msg n' r.1 → ∀ o ∈ r.1.2.2,
    r.2.2.Signed o.phase.d ∧ (∃ S K, o.phase.d.task = .batch S o.phase.key K) ∧ o.phase.d.task.Ok ∧ o.phase.attempts ≠ [] ∧ o.phase.d.sid.isSome ∧
      (∃ w ∈ r.1.2.1, ∃ l ∈ (fixed g w.outcomes).support, o ∈ l) ∧ o.phase.msg = msg ∧ o.phase.key.committee = ρ ∧
      ∃ a ∈ r.2.1.runs, a.result.isSome ∧ a.transcript.task.slots ≠ 0 ∧ (∃ K, a.transcript.task = Packed.first o.phase.key K) ∧
        o.phase.d.task = a.transcript.afterCommit.task ∧ a.transcript.afterCommit.past <:+ o.phase.d.past := by
  intro r hr ⟨home, _, each⟩ o ho
  obtain ⟨r₀, hr₀, er⟩ := Real.lift_path _ (World.empty, GameState.init.2, false) r hr
  clear hr
  subst er
  have hr := hr₀
  clear hr₀
  rw [network] at hr
  erw [lawWith_bind] at hr
  obtain ⟨⟨⟨tale, ws⟩, z₁⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have kept := Strict.beside_kept hG _ _ _ hy
  erw [lawWith_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, outs⟩ := Real.outs_from (ws.map unpack) u hu
  obtain rfl : r₀ = ((tale, ws.map unpack, u.1.flatten), u.2) := (PMF.mem_support_pure_iff ..).1 hr
  obtain ⟨l, hl, ho⟩ := List.mem_flatten.1 ho
  obtain ⟨w', hw', hl⟩ := outs l hl
  obtain ⟨τ, ew⟩ := Real.outcome_wave hl ho
  obtain ⟨e1, e2, k0, ⟨K₀, fst⟩, hon, τ', hτ, -⟩ := each w' hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
  replace k0 : w.batch.task.slots ≠ 0 := k0
  obtain ⟨⟨S, K, task⟩, ok, ⟨κ, j, c, a, ha, -, da, -, ka, -⟩, sg⟩ := kept w hw k0 hon
  obtain ⟨K', hK, -⟩ := Task.after_batch task
  have at' : ((unpack w).phase τ).attempts = w.attempts := by rw [Correct.Phase.attempts, phase_first k0]; rfl
  have ms : ((unpack w).phase τ).msg = w.msg := by rw [Correct.Phase.msg, phase_first k0]; rfl
  rw [ew, at', ms, phase_first k0]
  refine ⟨e ▸ sg, ⟨_, _, hK⟩, ok.after hG, List.ne_nil_of_mem hτ, Transcript.rid_isSome.2 (List.cons_ne_nil _ _), ⟨_, hw', l, hl, ho⟩, e1,
    (congrArg KeyInfo.committee e2).trans home, a, e ▸ List.mem_of_getElem? ha, by rw [ka]; rfl, by rw [da]; exact k0, ⟨K₀, by rw [da]; exact fst.trans (congrArg (Packed.first · K₀) e2.symm)⟩, ?_⟩
  rw [da, aft_eq k0]
  exact ⟨rfl, List.suffix_append _ _⟩
end MoulinMajority.Live.PackedSign
