import ExactSeeds.SlotRuns.Proof.HonestBatch
import ExactSeeds.SlotRuns.Proof.HonestRun
/-! The sessions of the honest coordinator on slots, against those over the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Completes (Outcome Session Fits)
open LowerBounds.Exact (law)
open ExactSeeds.Proof.Runs (laid second again output Wired Clean Freed Blank prepared)
variable {Y : Trial} {d m : Y.Mem} {st s : Y.St} {T : Y.Tb} {x : Session Y.Γ Y.ρ} {k g : ℕ} {ε : ℝ≥0∞} {α β : Type}
  {pl pl' : Y.G.Plan}

theorem hot_slotOf {n : ℕ} (σ : Sorting n) (w : ℕ) (y : Vec n (Kind × ℤ)) (j : ℕ) (ζ : Fp) (o : Choice) :
    ∃ l < 32, (slotOf σ w y j ζ o).B = unit (some l) := by
  unfold slotOf
  dsimp only
  split
  · exact ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  split
  · exact ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  split <;> exact ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
theorem hot_of_wired {h : Held Y.ρ} {a : Name} (w : Wired Y.Γ.σ Y.a.2 h a) (P j) : ∃ l < 32, (h.slots a P j).B = unit (some l) := by
  cases P
  · obtain ⟨ζ, o, e⟩ := w.low; rw [e]; exact hot_slotOf ..
  · obtain ⟨ζ, o, e⟩ := w.kept; rw [e]; exact hot_slotOf ..
  · obtain ⟨ζ, o, e⟩ := w.fresh; rw [e]; exact hot_slotOf ..
theorem within_first (e : d.reqs = [x.first k g]) (caps : k ≤ Y.G.most ∧ g ≤ Y.G.most ∧ k ≤ 2 ^ 16 ∧ g ≤ 2 ^ 16) (kp f m ω ζ) :
    Within d (laid Y.scene (x.first k g) 0 x.named (Held.empty Y.ρ) kp f m ω ζ) (x.request k g) := by
  refine ⟨⟨by simpa [Session.request] using caps.1, by simpa [Session.request] using caps.2.1, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Session.request, List.mem_append, List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hy <;> dsimp only <;> omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have hi := List.mem_range.1 hi
    simp [e, ExactSeeds.Proof.Runs.laid, ExactSeeds.Proof.Runs.grown, ExactSeeds.Proof.Runs.here, Session.first, hi]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    simp [e]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hot_of_wired (ExactSeeds.Proof.Runs.values_first (E := Y.scene) (List.mem_range.1 hi)).1
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    simp [e]
theorem within_second (e : d.reqs = [x.first 1 1, second (E := Y.scene) x]) (most : 1 ≤ Y.G.most) (kp f m ω ζ kp' f' m' ω' ζ') :
    Within d (laid Y.scene (second (E := Y.scene) x) 1 0 (laid Y.scene (x.first 1 1) 0 x.named (Held.empty Y.ρ) kp f m ω ζ)
      kp' f' m' ω' ζ') (again (E := Y.scene) x) := by
  refine ⟨⟨most, most, by simp⟩, fun y hy => ?_, by simp [e], fun y hy => ?_, by simp [e]⟩
  · obtain rfl := List.mem_singleton.1 hy
    simp [e, ExactSeeds.Proof.Runs.laid, ExactSeeds.Proof.Runs.grown, ExactSeeds.Proof.Runs.here]
  · obtain rfl := List.mem_singleton.1 hy
    exact hot_of_wired (ExactSeeds.Proof.Runs.wired_laid (E := Y.scene) (y := (0, 0)) (j := 0) one_pos rfl
      (ExactSeeds.Proof.Runs.keptLaid_old (by simp) ExactSeeds.Proof.Runs.keptLaid_new)).1
theorem Ran.ideal {r n p} (R : Ran r n st p s) (a : r.again = false) (c : Clean (E := Y.scene) st) :
    ExactSeeds.Proof.Runs.Ran (E := Y.scene) r n st p s :=
  ⟨R.out, R.given, R.settles, R.settled a, ⟨R.same.1, R.same.2.1, R.same.2.2.1, R.same.2.2.2.1⟩, fun a d => R.same.2.2.2.2 ▸ c a d,
    R.others, R.three, R.closed⟩
theorem honest_prep (F : Fits Y.C Y.s x) : (x.prep \ Y.C).Nonempty :=
  (ExactSeeds.Proof.Runs.online_of_fits (E := Y.scene) F (r := x.request 1 1) rfl).honest.mono (sdiff_subset_sdiff F.sets.2.1 subset_rfl)

theorem acts_approve (j msg) (m : Y.Mem) (st : Y.St) : ∃ m', Keeps m m' ∧
    Y.acts (.inr (.plain (.approve j msg))) (m, st) = (fun y => (.plain y.1, m', y.2)) <$> Y.side.rules (.approve j msg) st :=
  ⟨m, rfl, rfl⟩
theorem acts_close (j a) (m : Y.Mem) (st : Y.St) : ∃ m', Keeps m m' ∧
    Y.acts (.inr (.plain (.closeAttempt j a))) (m, st) = (fun y => (.plain y.1, m', y.2)) <$> Y.side.rules (.closeAttempt j a) st :=
  ⟨m, rfl, rfl⟩
/-- The known streams, the approval and the first batch, before any program. -/
theorem near_first (F : Fits Y.C Y.s x) (hc : k ≤ Y.cap) (K : Y.Mem → Y.Drive α) (ν : Held Y.ρ → PMF β) (B : α → Y.Full → β → Prop)
    (hK : ∀ d m h p, Agree d m → d.reqs = [x.first k g] → m.runs = (fun _ => []) →
      (∃ kp f m ω ζ, h = laid Y.scene (x.first k g) 0 x.named (Held.empty Y.ρ) kp f m ω ζ) →
      Y.Near ε (K d) ((m, opened Y.scene x k g h p), fun _ => none) (ν h) B) :
    Y.Near ε (ask Y.H Y.E (.fix Y.known Y.points) >>= fun _ => toAll Y.H Y.E Y.C x.S (fun j => .plain (.approve j x.msg)) >>= fun _ =>
      batch Y.H Y.E Y.C Y.known Y.points (Mem.start Y.G Y.ρ) (x.first k g) x.z x.named >>= K) Y.start
      ((firstLaw Y.scene x k g).bind ν) B := by
  refine Near.mono (ε := 0 + (0 + (0 + ε))) ?_ (fun _ _ _ => id) (by simp)
  refine likely_fix.near fun _ ⟨⟨m₀, s₀⟩, T₀⟩ ⟨a, r, e, t⟩ => ?_
  dsimp only at a r e t
  subst e t
  refine (sure_put x.S (.approve · x.msg) (fun _ p => { p with approves := x.msg :: p.approves }) (fun _ => trivial)
    (fun j => acts_approve j _) fun _ _ _ c _ => by rw [← c]; rfl).near fun _ ⟨⟨m₁, s₁⟩, T₁⟩ ⟨e, k', t⟩ => ?_
  dsimp only at e k' t
  subst e t
  refine (near_batch (z := x.z) (ExactSeeds.Proof.Runs.mayBatch_first (E := Y.scene) ((Blank.start (E := Y.scene)).approve x.S x.msg) F.sets.1
    ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc) (k'.stands a) rfl (honest_prep F)).bind fun d ⟨⟨m₂, s₂⟩, T₂⟩ h b => ?_
  obtain ⟨p, e⟩ := b.state
  have t := b.table
  dsimp only at e t
  subst e t
  exact hK d m₂ h p b.agree b.reqs (b.runs.trans (k'.runs.trans r)) b.laid

theorem risk_le (r : RunReq Y.Γ.N) (h : Held Y.ρ) : Y.risk r h ≤ r.attempts.length * .ofReal Y.G.nodeChance := by
  unfold risk; split_ifs
  exacts [zero_le, le_rfl]
/-- The first run. -/
theorem likely_first (F : Fits Y.C Y.s x) (hk : 0 < k) (hg : 0 < g) {h p} (a : Agree d m) (r : m.runs = fun _ => [])
    (w : Within d h (x.request k g)) :
    Y.Likely (Y.risk (x.request k g) h) (run Y.H Y.E Y.C Y.pk Y.known Y.points d (x.request k g) pl 0)
      ((m, opened Y.scene x k g h p), fun _ => none) fun o s =>
        ExactSeeds.Proof.Runs.Ran (E := Y.scene) (x.request k g) 0 (opened Y.scene x k g h p) o s.1.2 ∧ Agree d s.1.1 ∧
        (∀ j ∈ x.O \ Y.C, (s.1.1.runs j).length = 1) ∧ (o.2.length = 3 → Setup.Fresh s.2 4) :=
  have ready := ExactSeeds.Proof.Runs.ready_request (E := Y.scene) F hk hg h p
  (likely_run ready w a (fun j _ => by rw [r]; rfl) fun _ _ _ _ => rfl).mono fun _ _ R => ⟨R.1.ideal rfl ready.clean, R.2⟩
theorem result_first {h p o} (hk : 0 < k) (R : ExactSeeds.Proof.Runs.Ran (E := Y.scene) (x.request k g) 0 (opened Y.scene x k g h p) o s) :
    result o.1 s = signedOnly x.msg (output (E := Y.scene) (x.request k g) h) := by
  obtain ⟨r1, r2, r3⟩ := ran_first (E := Y.scene) hk R
  exact (ExactSeeds.Proof.Runs.outcome_eq (E := Y.scene) r1 r2 r3).trans (congrArg (signedOnly x.msg) R.out)

theorem near_sign (F : Fits Y.C Y.s x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ Y.cap)
    (caps : k ≤ Y.G.most ∧ g ≤ Y.G.most ∧ k ≤ 2 ^ 16 ∧ g ≤ 2 ^ 16) :
    Y.Near (k * .ofReal Y.G.nodeChance) (sign Y.H Y.E Y.C Y.pk Y.known Y.points x pl k g) Y.start
      (Completes.outcome Y.H Y.C Y.cap Y.a Y.s (Completes.sign Y.H Y.C · x k g)) fun o s b => result o s.1.2 = b := by
  rw [ideal_sign (E := Y.scene) F hk hg hc]
  refine .map (near_first F hc _ _ _ fun d m h p a e r ⟨kp, f, m', ω, ζ, eh⟩ => .map (Likely.toNear ?_))
  exact (likely_first F hk hg a r (eh ▸ within_first e caps kp f m' ω ζ)).mono (fun o s R => result_first hk R.1)
    ((risk_le _ _).trans_eq (by simp [Session.request]))

/-- The preparers that are not online close the first attempt. -/
theorem likely_close (F : Fits Y.C Y.s x) (carry : Y.Γ.carry = true) {h p o}
    (R : ExactSeeds.Proof.Runs.Ran (E := Y.scene) (x.request 1 1) 0 (opened Y.scene x 1 1 h p) o s) (three : o.2.length = 3) :
    Y.Likely 0 (toAll Y.H Y.E Y.C (x.prep \ x.O) fun j => .plain (.closeAttempt j (0, 0))) ((m, s), T) fun _ s' =>
      (Freed (E := Y.scene) x s'.1.2 ∧ s'.1.2.values = h ∧ s'.1.2.given = s.given ∧ s'.1.2.signed = s.signed) ∧ Keeps m s'.1.1 ∧
        s'.2 = T := by
  have close j (hj : j ∈ (x.prep \ x.O) \ Y.C) (s' : Y.St) (c : s'.party j = s.party j) (_ : s'.batches = s.batches) :
      Y.scene.host (.inr (.closeAttempt j (0, 0))) s' =
        pure (.done, { s' with party := update s'.party j ((s.party j).close Y.Γ [(0, 0)]) }) := by
    simp only [mem_sdiff] at hj
    have e := (R.others j fun c => hj.1.2 (mem_sdiff.1 c).1).trans (ExactSeeds.Proof.Runs.batched_party (E := Y.scene)
      ((Blank.start (E := Y.scene)).approve x.S x.msg) (mem_sdiff.2 ⟨hj.1.1, hj.2⟩))
    rw [← c]
    exact if_pos (by rw [c, e]; simp [prepared, Protocol.Local.verdict, Session.first])
  obtain ⟨_, s₁, e₁, free⟩ := ExactSeeds.Proof.Runs.ends_close (E := Y.scene) F.sets.2.1 carry R three
  obtain ⟨_, s₂, e₂, rfl⟩ := ExactSeeds.Proof.Runs.ends_put (E := Y.scene) (st := s) (x.prep \ x.O) (.closeAttempt · (0, 0))
    (fun _ p => p.close Y.Γ [(0, 0)]) close
  obtain rfl := (Prod.mk.inj (Prog.ret.inj (e₁.symm.trans e₂))).2
  exact (sure_put (x.prep \ x.O) (.closeAttempt · (0, 0)) (fun _ p => p.close Y.Γ [(0, 0)]) (fun _ => trivial)
    (fun j => acts_close j _) close).mono fun _ s' r => ⟨r.1 ▸ free, r.2⟩

/-- The host does not read what the coordinator names. -/
theorem Near.anew (t) {P : Y.Drive α} {s : Y.Full} {p : PMF β} {A : α → Y.Full → β → Prop} (h : (Y.anew t).Near ε P s p A) :
    Y.Near ε P s p A := h
theorem near_carried (F : Fits Y.C Y.s x) (carry : Y.Γ.carry = true) (hc : 2 ≤ Y.cap) (most : 1 ≤ Y.G.most)
    (later : Y.G.Streams) :
    Y.Near (.ofReal Y.G.nodeChance) (signCarried Y.H Y.E Y.C Y.pk Y.known Y.points x pl later pl') Y.start
      (Completes.outcome Y.H Y.C Y.cap Y.a Y.s (Completes.signCarried Y.H Y.C · x)) fun o s b => result o s.1.2 = b := by
  rw [ideal_carried (E := Y.scene) F carry hc]
  simp only [signCarried, opening, bind_assoc, bind_map_left]
  refine near_first F (Nat.le_of_succ_le hc) _ _ _ fun d m h p a e r ⟨kp, f, m', ω, ζ, eh⟩ => ?_
  have first := likely_first (p := p) (pl := pl) F one_pos one_pos a r (eh ▸ within_first e ⟨most, most, by norm_num, by norm_num⟩ kp f m' ω ζ)
  unfold carriedLaw
  split_ifs with c
  swap
  · refine (first.near (ε' := 0) fun o s R => ?_).mono (fun _ _ _ => id) ((add_zero _).trans_le ((risk_le _ _).trans_eq (by
      simp [Session.request])))
    rw [if_neg fun d => c (R.1.three.1 d)]
    exact .pure (result_first one_pos R.1)
  rw [risk, if_pos c] at first
  refine Near.mono (ε := 0 + (0 + (0 + .ofReal Y.G.nodeChance))) ?_ (fun _ _ _ => id) (by simp)
  refine first.near fun ⟨o, v⟩ ⟨⟨m₁, s₁⟩, T₁⟩ ⟨R, a₁, l₁, fresh⟩ => ?_
  have three : v.length = 3 := R.three.2 c
  obtain ⟨r1, r2, r3⟩ := ran_first (E := Y.scene) one_pos R
  obtain rfl : o = none := R.out.trans (output_none c)
  rw [if_pos three]
  refine (likely_close F carry R three).near fun _ ⟨⟨m₂, s₂⟩, T₂⟩ ⟨⟨free, ev, eg, es⟩, k₂, t⟩ => ?_
  dsimp only at free ev eg es k₂ t fresh l₁ a₁ r1 r2 r3
  subst t
  obtain ⟨p', eb⟩ := free.batches
  have e1 : s₂.batches.length = 1 := by rw [eb]; rfl
  have := near_batch (Y := Y.anew later) (T := T₂) (z := x.z) (free.mayBatch F hc) ((k₂.stands a₁.toStands).anew later)
    (by rw [e, e1]; rfl) (honest_prep F)
  rw [e1, ev] at this
  refine Near.anew later <| this.bind fun d' ⟨⟨m₃, s₃⟩, T₃⟩ h' b => .map (Likely.toNear ?_)
  obtain ⟨p₃, e₃⟩ := b.state
  obtain ⟨kp', f', m'', ω', ζ', eh'⟩ := b.laid
  have t := b.table
  dsimp only at e₃ t
  subst e₃ t
  rw [e1, ev, eh] at eh'
  refine (likely_run (Y := Y.anew later) (free.ready F h' p₃)
    (eh' ▸ within_second (Y := Y.anew later) (by rw [b.reqs, e]; rfl) most ..) b.agree
    (fun j hj => by rw [show m₃.runs = m₂.runs from b.runs, k₂.runs]; exact l₁ j hj) (fresh three)).mono
    (fun o s ⟨R', _⟩ => ?_) ((risk_le _ _).trans_eq (by simp))
  exact (ExactSeeds.Proof.Runs.outcome_eq (E := Y.scene) (msg := x.msg)
    (fun y => (R'.given y).trans (or_iff_right fun d => by simpa using (r1 y).1 (eg ▸ d)))
    (fun m hm => (R'.settles.only m hm).elim (fun d => r2 m (es ▸ d)) id) (R'.settles.more (es ▸ r3))).trans
    (congrArg (signedOnly x.msg) R'.out)
end ExactSeeds.SlotRuns.Proof.Trial
