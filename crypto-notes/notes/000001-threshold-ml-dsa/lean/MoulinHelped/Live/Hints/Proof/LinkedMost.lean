import MoulinHelped.Live.Hints.GamePlan
import MoulinHelped.Live.Proof.Link.Top
/-! # A batch that ends with an empty finding commits nothing

An empty finding comes from a disclosure by all honest parties. The run of the least honest party then waits for nothing and has
not sent the echo on which parties commit, and it stays so. A session that commits has such a run that has sent the echo. -/
open MoulinMajority
open Common MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {m : CoordRuns G} {z : St U} {t : Task G} {w w' : World G} {ℓ : Party G} {lo c : ℕ}

/-- Run c belongs to the least honest party of a batch, and has ended before the echo on which parties commit. -/
def DeadAt (c : ℕ) (w : World G) : Prop := ∃ a, w.runs[c]? = some a ∧ (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 1) ∧ a.wait = none ∧ ¬ a.Locked
theorem DeadAt.grows (h : DeadAt c w) (e : w.Grows w') : DeadAt c w' := by
  obtain ⟨a, ha, h₁⟩ := h
  obtain ⟨b, hb, -, -, -, -, -, -, -, e'⟩ := e.runs c a ha
  cases e' h₁.2.1
  exact ⟨_, hb, h₁⟩
def Marked (t : Task G) (ℓ : Party G) (c : ℕ) (w : World G) : Prop := ∃ a, w.runs[c]? = some a ∧ a.party = ℓ ∧ a.transcript.task = t
theorem Marked.grows (h : Marked t ℓ c w) (e : w.Grows w') : Marked t ℓ c w' := by
  obtain ⟨a, ha, h₁, h₂⟩ := h
  obtain ⟨b, hb, e₁, e₂, -⟩ := e.runs c a ha
  exact ⟨b, hb, e₁.trans h₁, e₂.trans h₂⟩
theorem long_grows (h : lo ≤ w.runs.length) (e : w.Grows w') : lo ≤ w'.runs.length := by
  rcases lo with _ | lo
  · exact Nat.zero_le _
  obtain ⟨b, hb, -⟩ := e.runs lo _ (List.getElem?_eq_getElem h)
  exact (List.getElem?_eq_some_iff.1 hb).1
theorem gives_of_always {α : Type} {P : α → Prop} {p : Coordinator G α} (h : Find.HAlways P p) : Gives μ p m z fun a _ _ => P a := by
  have := h m
  unfold Gives
  generalize p m = r at this
  induction r generalizing z with
  | ret a => exact this
  | draw q k ih => exact fun b _ => ih b (this b)
  | ask x k ih => rcases x with x | x; exacts [fun r _ => ih _ (this _), fun a _ _ => ih _ (this _)]

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem steady_of {P : World G → Prop} (h : ∀ w w', P w → w.Grows w' → P w') : Steady μ fun z => z.1.Sane Task.plan ∧ P z.1 :=
  fun x z hz r hr => ⟨sane_steady hG hρ x z hz.1 r hr, h _ _ hz.2 (grows_step hG hρ hz.1 hr)⟩
variable (hℓ : ℓ ∈ t.parties \ G.corrupt) (lead : t.IsLeader ℓ) (cap : t.cap.1 = 1)
include hℓ lead cap
theorem ending_dead (h : RoundLog G) {c : Party G → ℕ} (hz : z.1.Sane Task.plan) (mk : Marked t ℓ (c ℓ) z.1) :
    Gives μ (h.discloseAndReplay t c) m z fun y _ z' => ¬ y.Nonempty → DeadAt (c ℓ) z'.1 := by
  have st := steady_of (μ := μ) hG hρ (P := Marked t ℓ (c ℓ)) fun _ _ => Marked.grows
  rw [ending_eq]
  refine Gives.bind ((Gives.gather (fun _ z => z.1.Sane Task.plan ∧ Marked t ℓ (c ℓ) z.1) (fun _ _ _ => True)
    (fun j x _ z => j = ℓ → IsShow x.1 → DeadAt (c ℓ) z.1)
    (fun j hj m z hI _ => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m m' z z' hf _ hI => ⟨st.free hf hI, fun _ _ _ h e s => (h e s).grows (free_grows hG hρ hf hI.1)⟩) ⟨hz, mk⟩ fun _ _ => trivial).mono
    fun y m' z' ⟨_, _, said, hd, hp⟩ => Gives.pure fun ne => ?_)
  · rw [← e₁] at hI
    rw [e₃, ← e₁]
    refine ⟨le_grown .., st _ _ hI r hr, ?_, fun j' _ _ => ⟨id, fun _ h e s => (h e s).grows (grows_step hG hρ hI.1 hr)⟩⟩
    rintro rfl s
    obtain ⟨a, ha, e1, e2⟩ := hI.2
    obtain ⟨μ', hy⟩ := moves_of hG hρ hr
    rw [answer_stop, ha] at hy
    obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
    dsimp only at y1 y2 s
    refine ⟨{ a with wait := none }, by rw [← y2]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, by rw [e1, e2]; exact ⟨lead, cap⟩, rfl, fun lk => ?_⟩
    obtain ⟨y, hy, hs⟩ := locked_head hI.1.toTidy ha lk
    rw [← y1] at s
    erw [if_neg fun h => h.2.2.2 y hy hs] at s
    cases s
  · by_cases hs : (sortMessages t y.2.1 IsShow).Nonempty
    · exact absurd (by rwa [if_pos hs]) ne
    · exact hp ℓ hℓ rfl (taken_none hd hs hℓ).2.2.2
theorem later_dead (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v (c : Party G → ℕ) m (z : St U), h.rounds ≠ [] →
    z.1.Sane Task.plan ∧ Marked t ℓ (c ℓ) z.1 →
    Gives μ (coordBeforeCommit t key p h v c) m z fun y _ z' => ∀ f, y = .inl f → ¬ f.Nonempty → DeadAt (c ℓ) z'.1 := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ _ _ _ _ => Gives.pure nofun
  | fail => exact fun h _ c m z _ hz => Gives.map ((ending_dead hG hρ hℓ lead cap h hz.1 hz.2).mono fun _ _ _ h f e => by cases e; exact h)
  | send f k ih =>
    intro h v c m z ne hz
    have st := steady_of (μ := μ) hG hρ (P := Marked t ℓ (c ℓ)) fun _ _ => Marked.grows
    have n : ¬ h.rounds.length = 0 := by simpa using ne
    rw [early_fly_eq]
    simp only [if_neg n]
    refine Gives.bind (Gives.steady st hz fun y m₁ z₁ h₁ => ite_gives (fun hs => Gives.pure fun f e => by cases e; exact absurd hs) fun _ =>
      Gives.bind (Gives.steady st h₁ fun h' m₂ z₂ h₂ => Gives.bind (Gives.steady st h₂ fun r m₃ z₃ h₃ =>
        ite_gives (fun a => Gives.pure fun f e ne => by cases e; exact absurd (.inl a.2) ne) fun _ => ite_gives
          (fun _ => Gives.map ((ending_dead hG hρ hℓ lead cap _ h₃.1 h₃.2).mono fun _ _ _ h f e => by cases e; exact h))
          fun _ => ih _ _ _ _ _ _ _ (by simp [RoundLog.push]) h₃)))
theorem early_dead (key : KeyInfo) (i) (hz : z.1.Sane Task.plan) : Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y _ z' =>
    ∀ f, y = .inl f → ¬ f.Nonempty → ∃ c, z.1.runs.length ≤ c ∧ DeadAt c z'.1 := by
  change Gives μ (coordBeforeCommit t key (.send {} _) {} {} 0) m z _
  have st := steady_of (μ := μ) hG hρ (P := fun w => z.1.runs.length ≤ w.runs.length) fun _ _ => long_grows
  rw [early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ z' => z'.1.Sane Task.plan ∧ z.1.runs.length ≤ z'.1.runs.length) (fun _ _ _ => True)
    (fun j x _ z' => x.1 ≠ .quiet → z.1.runs.length ≤ x.2.1 ∧ Marked t j x.2.1 z'.1)
    (fun j hj m z₀ hI _ => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m m' z z' hf _ hI => ⟨st.free hf hI, fun _ _ _ h s => ⟨(h s).1, (h s).2.grows (free_grows hG hρ hf hI.1)⟩⟩) ⟨hz, le_rfl⟩ fun _ _ => trivial).mono
    fun y m₁ z₁ ⟨_, hI, said, hd, hp⟩ => ite_gives (fun hs => Gives.pure fun f e => by cases e; exact absurd hs) fun hs => ?_)
  · rw [← e₁] at hI
    rw [e₃, ← e₁]
    refine ⟨le_grown .., st _ _ hI r hr, fun s => ⟨hI.2, ?_⟩, fun j' _ _ => ⟨id, fun _ h s => ⟨(h s).1, (h s).2.grows (grows_step hG hρ hI.1 hr)⟩⟩⟩
    rcases start_cases (moves_of hG hρ hr) with ⟨-, hy⟩ | hy
    · exact ⟨_, by rw [show r.2.1 = _ from congrArg Prod.snd hy]; exact List.getElem?_concat_length, rfl, rfl⟩
    · exact absurd (congrArg Prod.fst hy) s
  obtain ⟨low, mk⟩ := hp ℓ hℓ (taken_none hd hs hℓ).2.1
  have st' := steady_of (μ := μ) hG hρ (P := Marked t ℓ (y.2.2 ℓ).1) fun _ _ => Marked.grows
  exact Gives.bind (Gives.steady st' ⟨hI.1, mk⟩ fun h' m₂ z₂ h₂ => Gives.bind (Gives.steady st' h₂ fun r m₃ z₃ h₃ =>
    ite_gives (fun a => absurd a.1 (by simp)) fun _ => ite_gives (fun a => absurd a (by simp)) fun _ =>
      (later_dead hG hρ hℓ lead cap key _ _ _ (fun j => (y.2.2 j).1) _ _ (by simp [RoundLog.push]) h₃).mono fun _ _ _ h f e ne => ⟨_, low, h f e ne⟩))
omit hℓ lead cap
theorem early_named (ok : ¬ t.Ok) {j} (hj : j ∈ t.parties \ G.corrupt) (key : KeyInfo) (i) :
    Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y _ _ => ∀ f, y = .inl f → f.Nonempty := by
  change Gives μ (coordBeforeCommit t key (.send {} _) {} {} 0) m z _
  rw [early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet)
    (fun j hj m z₀ _ _ => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ⟨le_grown .., trivial, ?_, fun _ _ _ => ⟨id, fun _ => id⟩⟩)
    (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono fun y m' z' ⟨_, _, said, hd, h⟩ =>
      ite_gives (fun hs => Gives.pure fun f e => by cases e; exact hs) fun hs => absurd (h j hj) (taken_none hd hs hj).2.1)
  exact (start_cases (moves_of hG hρ hr)).elim (fun h => absurd h.1.1 ok) fun h => (Prod.mk.inj h).1
theorem batch_dead {S : List (Party G)} (hon : ∃ j ∈ S, j ∉ G.corrupt) (i key K n) (hz : z.1.Sane Task.plan) :
    Gives μ (batch S i key K n) m z fun y _ z' => ∀ f ∈ y.1, ¬ f.Nonempty → ∃ c, z.1.runs.length ≤ c ∧ DeadAt c z'.1 := by
  obtain ⟨j, hj, hc⟩ := hon
  have early : Gives μ (coordBeforeCommit (.batch S.toFinset key K) key ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i) {} {} 0) m z
      fun y _ z' => ∀ f, y = .inl f → ¬ f.Nonempty → ∃ c, z.1.runs.length ≤ c ∧ DeadAt c z'.1 := by
    by_cases ok : (Task.batch S.toFinset key K : Task G).Ok
    · obtain ⟨ℓ, hℓ⟩ := min_of_nonempty (honest_holder hG ok)
      exact early_dead hG hρ (sdiff_subset_sdiff (Task.holders_subset _) (Subset.refl _) (mem_of_min hℓ)) hℓ rfl key i hz
    · exact (early_named hG hρ ok (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hc⟩) key i).mono fun _ _ _ h f e ne => absurd (h f e) ne
  rw [Find.batch_eq]
  refine Gives.bind (early.both (sane_steady hG hρ) hz fun y m₁ z₁ h₁ h => ?_)
  rcases y with y | y
  · exact Gives.pure fun f e => by cases e; exact h _ rfl
  · exact (Find.batchTail_some _ _ _ _ _ _ _).mono fun _ _ _ h f hf ne => absurd ((h f hf).resolve_right nofun) ne
omit hG hρ

variable {g : Oracles}
theorem life_dead (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (Mid G g)}, (∀ e ∈ p.disputes, #e ≤ 2) → z.1.Sane Task.plan →
    Gives (midMode g) (forgetCommands (firstBatches key K n p)) m z fun y _ z' => ∃ N : Finset ℕ,
      (y.1.2.countP fun x => decide ¬ x.2.Nonempty) ≤ #N ∧ ∀ c ∈ N, z.1.runs.length ≤ c ∧ DeadAt c z'.1 := by
  have hρ := planned G hG
  induction n with
  | zero => exact fun _ _ => Gives.pure ⟨∅, le_rfl, nofun⟩
  | succ n ih =>
    intro p m z hp hz
    have st := steady_of (μ := midMode g) hG hρ (P := fun w => z.1.runs.length ≤ w.runs.length) fun _ _ => long_grows
    rw [firstBatches, drop_bind, drop_hearS]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ := st.free hf ⟨hz, le_rfl⟩
    have pairs := Find.pick_pairs key.committee p a.search
    rcases e : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact Gives.pure ⟨∅, le_rfl, nofun⟩
    · exact Gives.pure ⟨∅, le_rfl, nofun⟩
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -⟩ := Bound.pick_prefix e2
    obtain ⟨hWS, -⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
    obtain ⟨j, hj, hc⟩ := Find.pick_honest hG key.committee p hp a.search e2 (by simp)
    rw [e] at hWS pairs
    simp only [drop_bind, drop_pure]
    refine Gives.bind (Gives.both st h₁ (gives_of_map (f := Prod.fst) (drop_batch _ _ _ _ _ ▸
      (batch_dead hG hρ ⟨j, hWS.subset hj, hc⟩ i key _ _ h₁.1).and (gives_of_always (Find.batch_good _ i key _ _)))) fun y m₂ z₂ h₂ ⟨dead, good⟩ => Gives.bind ?_)
    have hp₁ : ∀ e ∈ (if y.1.2 = true then { p₁ with failed := false } else p₁).disputes, #e ≤ 2 := by
      split_ifs <;> exact pairs ▸ hp
    have hp₂ : ∀ e ∈ (y.1.1.elim (if y.1.2 = true then { p₁ with failed := false } else p₁)
        (Selector.note key.committee (if y.1.2 = true then { p₁ with failed := false } else p₁) (i :: W))).disputes, #e ≤ 2 := by
      rcases e' : y.1.1 with _ | f
      exacts [hp₁, Find.note_pairs _ _ _ f hp₁ (good f e')]
    by_cases emp : ∃ f ∈ y.1.1, ¬ f.Nonempty
    · obtain ⟨f, hf, ne⟩ := emp
      obtain ⟨c, low, dc⟩ := dead f hf ne
      refine (ih hp₂ h₂.1).both (steady_of hG hρ (P := DeadAt c) fun _ _ => DeadAt.grows) ⟨h₂.1, dc⟩ fun r _ z₃ h₃ ⟨N, cn, hN⟩ =>
        Gives.pure ⟨insert c N, ?_, fun x hx => ?_⟩
      · have lt : c < z₂.1.runs.length := let ⟨_, ha, _⟩ := dc; (List.getElem?_eq_some_iff.1 ha).1
        rw [card_insert_of_notMem fun h => absurd (hN c h).1 (by omega), List.countP_append, add_comm]
        exact add_le_add cn (List.countP_le_length.trans (by cases y.1.1 <;> simp))
      · rcases mem_insert.1 hx with rfl | hx
        exacts [⟨h₁.2.trans low, h₃.2⟩, ⟨h₂.2.trans (hN x hx).1, (hN x hx).2⟩]
    · refine (ih hp₂ h₂.1).mono fun r _ z₃ ⟨N, cn, hN⟩ => Gives.pure ⟨N, ?_, fun x hx => ⟨h₂.2.trans (hN x hx).1, (hN x hx).2⟩⟩
      rw [List.countP_append, List.countP_eq_zero.2, zero_add]
      · exact cn
      rcases e' : y.1.1 with _ | f
      · simp
      · simpa using not_not.1 fun ne => emp ⟨f, e', ne⟩
theorem beside_dead (hG : G.Ok) (B : MoulinHelped.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (midMode g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, ∃ N : Finset ℕ, (r.1.1.2.2.1.countP fun x => decide ¬ x.2.Nonempty) ≤ #N ∧ ∀ c ∈ N, DeadAt c r.2.1 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : Reached ((World.empty, GameState.init.2, false) : St (Mid G g)) := .refl
  have rule : Gives (midMode (G := G) g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y _ z' => ∃ N : Finset ℕ, (y.2.1.2.countP fun x => decide ¬ x.2.Nonempty) ≤ #N ∧ ∀ c ∈ N, DeadAt c z'.1 := by
    simp only [drop_bind, drop_hearS, drop_pure]
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    exact (life_dead hG _ _ n (by simp [startFrom]) (midCore hG (reached_steadyM.free hf start)).1).mono fun _ _ _ ⟨N, h, h'⟩ =>
      Gives.pure ⟨N, h, fun c hc => (h' c hc).2⟩
  exact Wp.sound B rule B.first y hy

theorem card_le_countP {α : Type} (Q : α → Bool) (l : List α) : ∀ N : Finset ℕ, (∀ c ∈ N, ∃ a, l[c]? = some a ∧ Q a) → #N ≤ l.countP Q := by
  induction l using List.reverseRecOn with
  | nil => exact fun N h => (card_eq_zero.2 (eq_empty_of_forall_notMem fun c hc => by simpa using h c hc)).le
  | append_singleton l a ih =>
    intro N h
    have rest := ih (N.erase l.length) fun c hc => by
      obtain ⟨b, hb, q⟩ := h c (mem_of_mem_erase hc)
      have lt := (List.getElem?_eq_some_iff.1 hb).1
      have := ne_of_mem_erase hc
      simp only [List.length_append, List.length_singleton] at lt
      exact ⟨b, by rwa [List.getElem?_append_left (by omega)] at hb, q⟩
    rw [List.countP_append]
    by_cases e : l.length ∈ N
    · obtain ⟨b, hb, q⟩ := h _ e
      cases List.getElem?_concat_length.symm.trans hb
      rw [← card_erase_add_one e, List.countP_singleton, if_pos q]; omega
    · rw [erase_eq_of_notMem e] at rest; omega
theorem batches_dead (ok : G.Ok) (hw : w.Sane Task.plan) {N : Finset ℕ} (hN : ∀ c ∈ N, DeadAt c w) :
    #(((w.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset) + #N ≤ cnt 1 w := by
  let P : PrepRun G → Prop := fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 1
  let T : Finset (SessionId G) := ((w.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset
  let S : Finset (PrepRun G) := ((w.runs.filter fun b => decide (P b)).filter fun b => decide b.Locked).toFinset
  have sub : T.image some ⊆ S.image fun b => b.transcript.sid := by
    intro o ho
    obtain ⟨I, hI, rfl⟩ := mem_image.1 ho
    obtain ⟨hm, hk⟩ := List.mem_filter.1 (List.mem_toFinset.1 hI)
    obtain ⟨a, ha, hr, hκ⟩ := (hw.passed.2 I).1 hm
    obtain ⟨κ, hκ'⟩ := Option.isSome_iff_exists.1 hκ
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h, hh⟩ := min_of_nonempty (honest_holder ok (hw.runs c a hc).task.1)
    obtain ⟨b, hb, lk, -⟩ := passed G Task.plan w ok (planned G ok) hw a ha κ hκ' h
      (sdiff_subset_sdiff ((Task.holders_subset _).trans subset_union_left) (Subset.refl _) (mem_of_min hh))
    obtain ⟨hbr, hbs, -, hbd⟩ := mate_spec hb
    have hbt := mate_task hb
    refine mem_image.2 ⟨b, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hbr, decide_eq_true ⟨?_, ?_⟩⟩, decide_eq_true lk⟩), hbd.trans hr⟩
    · show (b.transcript.task.holders \ G.corrupt).min = some b.party
      rw [hbt, hbs]; exact hh
    · rw [hbt]; revert hk; dsimp only; cases a.transcript.task <;> simp [Task.cap]
  have one : #T ≤ (w.runs.filter fun b => decide (P b)).countP fun b => decide b.Locked :=
    calc #T = #(T.image some) := (card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ #(S.image fun b => b.transcript.sid) := card_le_card sub
      _ ≤ #S := card_image_le
      _ ≤ _ := List.toFinset_card_le _
      _ = _ := (List.countP_eq_length_filter ..).symm
  have two : #N ≤ (w.runs.filter fun b => decide (P b)).countP fun b => decide ¬ (decide b.Locked = true) := by
    rw [List.countP_filter]
    exact card_le_countP _ _ N fun c hc => let ⟨a, ha, h1, _, h2⟩ := hN c hc; ⟨a, ha, by simp [P, h1, h2]⟩
  refine (add_le_add one two).trans (le_of_eq ?_)
  rw [← List.length_eq_countP_add_countP, ← List.countP_eq_length_filter]; rfl

/-- In the middle game each batch that commits has a record, if each batch without an empty finding has one. -/
theorem linkedMost : LinkedMost := by
  intro G D msg n k hG g r hr o z un ⟨⟨home, many, each⟩, small⟩
  have rep := reported hG D n g r hr un home
  rw [fixed_mid, network, Cheaters.withRecords] at hr
  erw [lawWith_bind] at hr
  obtain ⟨⟨⟨tale, ws⟩, z₁⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨hz, m, kept⟩ := beside_kept hG _ _ _ hy
  obtain ⟨N, cn, hN⟩ := beside_dead hG _ _ _ hy
  have few := cnt_network hG D n _ _ hy
  erw [lawWith_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, outs⟩ := outs_support ws u hu
  obtain rfl : r = ((tale, ws, u.1.flatten), u.2) := (PMF.mem_support_pure_iff ..).1 hr
  dsimp only [o, z, empties] at *
  rw [e] at un rep ⊢
  have sane := (midCore hG hz).1
  have kp (w) (hw : w ∈ ws) := kept w hw (each w hw).2.2.1 (each w hw).2.2.2.1
  have dead := batches_dead hG sane hN
  set T := ((z₁.1.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset
  have sub : (ws.map (·.batch.transcript.sid)).toFinset ⊆ T.image some := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨_, _, _, I, pa, -, -, -, ⟨no, hn⟩, -⟩ := kp w hw
    refine mem_image.2 ⟨I, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, ?_⟩), pa.rid.symm⟩
    obtain ⟨S, K, ht⟩ := pa.task
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 pa.rid
    simp [dOn, ht]
  have card : #(T.image some) = #T := card_image_of_injective _ (Option.some_injective _)
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨(((Nat.sub_le_sub_left small n).trans many).trans ((card_le_card sub).trans card.le)).trans ((List.toFinset_card_le _).trans ?_), fun w hw =>
    let ⟨l, h1, h2⟩ := outs w hw; ⟨l, h1, fun _ h => List.mem_flatten.2 ⟨l, h2, h⟩⟩, fun no I x hp hb => ?_⟩
  · rw [← List.countP_eq_length_filter, List.countP_map]; rfl
  have hn : Numbered I no z₁.1 := by rw [Numbered, List.getElem?_map, hp]; rfl
  have : some I ∈ (ws.map (·.batch.transcript.sid)).toFinset :=
    eq ▸ mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, hb⟩))
  obtain ⟨w, hw, hI⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
  obtain ⟨e1, e2, -, e4, e5, τ, t1, t2, t3⟩ := each w hw
  obtain ⟨_, -, eI⟩ := Option.map_eq_some_iff.1 hI
  exact ⟨eI ▸ e4, w, hw, τ, t1, e1, e2, t2, t3, stands_of hG hz un (kp w hw) e4 e5 (e2 ▸ rep) hI hn⟩
end MoulinHelped.Live.Hints
