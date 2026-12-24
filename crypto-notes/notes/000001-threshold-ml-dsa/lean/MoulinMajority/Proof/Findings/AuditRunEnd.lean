import Moulin.Proof.Chain.TopNum
import MoulinMajority.Proof.Blame.Early
import MoulinMajority.Proof.Findings.AuditRunShow
import MoulinMajority.Proof.Findings.AuditRunWalk
import MoulinMajority.Proof.Findings.DrawsHit
import MoulinMajority.Proof.Findings.Law
import MoulinMajority.Proof.LinkCountField
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem getD_sort_lt' (s : Finset ℕ) {B : ℕ} (hB : 0 < B) (hs : ∀ c ∈ s, c < B) (k : ℕ) : (s.sort (· ≤ ·)).getD k 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (s.sort (· ≤ ·))[k]? with _ | c
  · simpa using hB
  · exact hs c ((Finset.mem_sort _).1 (List.mem_of_getElem? h))

theorem rowEvent_congr_lt (t : Task G) {r : Broadcast G} {B : ℕ} (hB : 0 < B) (hr : ∀ c ∈ r.audited, c < B)
    {e₁ e₂ : Party G → ℕ → Pair} (h : ∀ j ∈ t.rounders, ∀ c < B, e₁ j c = e₂ j c) : RowEvent t r e₁ ↔ RowEvent t r e₂ := by
  have hs : ∀ g, rowSum t r e₁ g = rowSum t r e₂ g := by
    intro g
    unfold rowSum
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj _ (getD_sort_lt' _ hB hr _)]
  simp only [RowEvent, hs]

theorem cands_pos {t : Task G} (hb : t.Batch) : 0 < t.candidates := by have := batch_tries hb; unfold Task.candidates; omega

variable {U : Above G} {μ : Mode G (Laws U)}

theorem ending_audit (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {t : Task G}
    (hb : t.Batch) {h : RoundLog G} {b : Party G → Message G} {v' : View G} {c : Party G → ℕ} {m : CoordRuns G}
    {z : St U} (hz : z.1.Sane Task.plan) (tied : Tied t { h with rounds := h.rounds ++ [(b, v')] } c m z.1)
    (h3 : h.rounds.length = 3) (haud : Drawn' t h) (hfail : ¬ (h.audit t (h.rounds[2]?.elim {} (·.2.broadcast)) b).2) :
    Gives μ (({ h with rounds := h.rounds ++ [(b, v')] } : RoundLog G).discloseAndReplay t c) m z fun f _ _ => ¬ f.Nonempty →
      RowEvent t (h.rounds[2]?.elim {} (·.2.broadcast)) (residues t (mixOwn t h c z.1)) := by
  set h' : RoundLog G := { h with rounds := h.rounds ++ [(b, v')] } with hh'
  have hl' : h'.rounds.length = 4 := by simp [hh', h3]
  have open' : t.slots = 0 → ∀ echo κ, t.plan.stage t h'.gots.dropLast ≠ some (.inl (.lock echo κ)) := fun _ echo κ hl => by
    have := batch_lock_long hb.new hl
    simp [RoundLog.gots, hl'] at this
  rw [endsSplit]
  refine Gives.map ((showStep' G U μ t m z hG hρ hb hz h' c tied (by omega) open' (by omega)).mono
    fun y m' z' ⟨le, said, hd, hp⟩ hne => ?_)
  have hs := ended_heard hne
  have hc := emptyClean G t h' y.2.1 hne
  have row := clean_audit hG hb h b v' hc tied.formed haud h3 hfail
  have hr : ∀ c' ∈ (h.rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast)).audited, c' < t.candidates := by
    obtain ⟨y2, hy2⟩ : ∃ y2, h.rounds[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hy2]; intro c' hc'; exact Finset.mem_range.1 ((haud y2 hy2).2 hc')
  refine (rowEvent_congr_lt _ (cands_pos hb) hr fun j hj k hk => ?_).1 row
  by_cases hC : j ∈ G.corrupt
  · rw [residues_shown_corrupt hG hb hc (by omega) hj hC hk]
    refine congrFun (residues_congr _ ?_) k
    simp only [mixOwn, if_pos hC, corruptOwn, hh']
    rw [List.getElem?_append_left (show 1 < h.rounds.length by omega)]
  · have hj' : j ∈ t.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨mem_old_of_rounder hj, hC⟩
    obtain ⟨a, ha, hsa⟩ := hp j hj'
    have hyj : y.2.1 j = said j := (taken_none hd hs hj').1
    obtain ⟨-, a', ha', -, -, -, -, -, hhand⟩ := tied.runs j hj'
    have e : a = a' := Option.some.inj ((Option.mem_def.1 ha).symm.trans ha')
    subst e
    obtain ⟨y1, hy1⟩ : ∃ y1, h'.rounds[1]? = some y1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have o1 : h'.shownOwn t y.2.1 j = ⟨(z.1.own a).streams, h'.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0,
        a.own.2⟩ := by unfold RoundLog.shownOwn; rw [hyj, hsa]
    have o2 : mixOwn t h c z.1 j = dealOnly t (z.1.own a) := by unfold mixOwn; rw [if_neg hC, ha']; rfl
    refine residues_deal hG hb hj (fun _ _ => by rw [o1, o2]; rfl) ?_ hk (by rw [o1, o2]; rfl)
    rw [o1, o2]
    show _ = t.receives 1 0 (t.receives 1 0 a.own.1.received)
    rw [hands_hands, hhand, fold_deal j _ hy1, fold_deal j _ (y := y1) (by rw [List.getElem?_dropLast, if_pos (by omega), hy1])]

theorem mem_keys_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {I : α} (h : (l.lookup I).isSome) :
    I ∈ l.map (·.1) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i he; simp [beq_iff_eq.1 he]
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_append_of_nodup {α β : Type} [BEq α] [LawfulBEq α] {pre l : List (α × β)} {I : α}
    (hnd : ((pre ++ l).map (·.1)).Nodup) (hI : (l.lookup I).isSome) : (pre ++ l).lookup I = l.lookup I := by
  induction pre with
  | nil => rfl
  | cons q pre ih =>
    have hq : q.1 ≠ I := by
      intro e
      have hmem := mem_keys_of_lookup hI
      simp only [List.cons_append, List.map_cons, List.nodup_cons, List.map_append, List.mem_append] at hnd
      exact hnd.1 (.inr (e ▸ hmem))
    simp only [List.cons_append, List.lookup]
    rw [show (I == q.1) = false from beq_eq_false_iff_ne.2 (Ne.symm hq)]
    exact ih (by simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2)

theorem mixOwn_grows {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w w' : World G} (hw : w.Sane Task.plan)
    (hw' : w'.Sane Task.plan) (g : w.Grows w') (tied : Tied t h c m w) (h3 : 3 ≤ h.rounds.length) :
    ∀ j ∈ t.rounders, mixOwn t h c w' j = mixOwn t h c w j := by
  intro j hj
  unfold mixOwn
  split_ifs with hC
  · rfl
  have hjRC : j ∈ t.rounders \ G.corrupt := Finset.mem_sdiff.2 ⟨hj, hC⟩
  obtain ⟨-, a, ha, -, hdg, -⟩ := tied.runs j (Finset.mem_sdiff.2 ⟨mem_old_of_rounder hj, hC⟩)
  obtain ⟨a₀, ha₀, -, -, -, I, hrid, hlk⟩ := (potInv_of_tied hw tied (by omega)).2 j hjRC
  rw [ha, Option.mem_some_iff] at ha₀
  subst ha₀
  have hpast : 2 ≤ a.transcript.past.length := by rw [hdg]; simp [RoundLog.digest]; omega
  obtain ⟨b, hb, bs, bt, bpast, -, bnamed, bhd, -, -⟩ := g.runs (c j) a ha
  have same := grows_deal g ha hb hpast
  rw [show a.transcript.task = t by rw [hdg]; rfl] at same
  rw [ha, hb]
  simp only [Option.elim]
  obtain ⟨pre, hpre⟩ := g.tables
  have hl : w'.tables.lookup I = w.tables.lookup I := by
    rw [← hpre]
    exact lookup_append_of_nodup (by rw [hpre]; exact hw'.tables) hlk
  exact deal_eq_of bs (bnamed (by intro e; rw [e] at hpast; simp at hpast)) same (bhd hpast).2
    (rid_grows bt bpast (by rw [hrid]; rfl)) hrid hl

theorem early_three_rule {t : Task G} (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch)
    (key : KeyInfo) (i : Party G) (hi : i ∈ t.signers) (n₀ : ℕ) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U)
    (hz : z.1.Sane Task.plan) (hn : n₀ ≤ z.1.runs.length) (tied : Tied t h c m z.1) (hc : ∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j)
    (h3 : h.rounds.length = 3) (haud : Drawn' t h)
    (p : PreCommit G (PrepResult G)) (hp : p = (t.plan.party t i).after h.gots) :
    Gives μ (coordBeforeCommit t key p h h.last c) m z fun y m' z' => ∀ f, y = .inl f → ¬ f.Nonempty →
      OwnHit n₀ m' z'.1 ∨ RowEvent t h.last.broadcast (residues t (mixOwn t h c z.1)) := by
  cases p with
  | ask x k => exact x.elim
  | done κ => exact Gives.pure fun f hf => by cases hf
  | fail =>
    exact (ending_own planned hG hρ hb hz tied h3.ge hi (.inl hp.symm) haud hc).mono fun _ _ _ hy f hf hne => .inl (hy f hf hne)
  | send s k =>
    have hlast : h.last.broadcast = h.rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) := by
      obtain ⟨y2, hy2⟩ : ∃ y2, h.rounds[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hy2]
      have : h.rounds.getLast? = some y2 := by
        rw [List.getLast?_eq_getElem?, h3]; exact hy2
      simp [RoundLog.last, this]
    rw [early_fly_eq]
    refine Gives.bind ((hand_rule hG hρ hb hz (.inr tied) ⟨s, k, hp.symm⟩).both (steady_grows hG hρ z)
      ⟨hz, .refl _⟩ fun y m₁ z₁ hz₁ hh => ?_)
    obtain ⟨le, h1, h2⟩ := hh
    obtain ⟨hz₁, hg₁⟩ := hz₁
    have h0 : h.rounds.length ≠ 0 := by omega
    dsimp only at h2 ⊢
    simp only [h0, if_false] at h2 ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure fun f hf hne => by cases hf; exact absurd hs hne
    rw [if_neg hs]
    unfold RoundLog.bound
    rw [if_neg (by omega), pure_bind]
    refine Gives.bind (further_rule fun r z₂ e₂ nn ww => ?_)
    set v' := RoundLog.reply t h y.1 (bodies y.2.1) r h.rounds.length with hv'
    have ef : (h.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := rfl
    have tied' := h2 hs _ _ ef (reply_formed rfl _ _ _ ww) (fun e0 => e0.elim)
    have hg₂ : z.1.Grows z₂.1 := by rw [e₂]; exact hg₁
    rw [← e₂] at hz₁ tied'
    split_ifs with a1 a2
    · exact Gives.pure fun f hf hne => by cases hf; exact absurd (Or.inl a1.2) hne
    · have hr : ∀ c' ∈ h.last.broadcast.audited, c' < t.candidates := by
        rw [hlast]
        obtain ⟨y2, hy2⟩ : ∃ y2, h.rounds[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hy2]; intro c' hc'; exact Finset.mem_range.1 ((haud y2 hy2).2 hc')
      refine Gives.map ((ending_audit (μ := μ) hG hρ hb hz₁ tied' h3 haud
        (by rw [← hlast]; exact (a2.resolve_right (by omega)).2)).mono fun f _ _ hf => ?_)
      intro f' hf' hne
      cases hf'
      right
      have row := hf hne
      rw [← hlast] at row
      refine (rowEvent_congr_lt _ (cands_pos hb) hr fun j hj k _ => ?_).1 row
      exact congrFun (residues_congr _ (mixOwn_grows hz hz₁ hg₂ tied (by omega) j hj)) k
    · obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
      have g5 : (h.push (bodies y.2.1) v').gots.dropLast = h.gots := by simp [RoundLog.gots, ef]
      have haud' : Drawn' t (h.push (bodies y.2.1) v') := by
        intro y' hy'; rw [ef, List.getElem?_append_left (by omega)] at hy'; exact haud y' hy'
      have key4 := early_late_rule (μ := μ) planned hG hρ hb key i hi n₀ (k v'.broadcast v'.broadcast.list) _ c m₁ z₂ hz₁
        (le_trans hn (grows_length hg₂))
        (by rw [g3, g1, g5, PartySteps.after_append, ← hp]; exact (PartySteps.after_nil _).symm) tied' hc
        (by simp [ef, h3]) haud'
      rw [g4] at key4
      exact Gives.mono (Q' := fun y m' z' => ∀ f, y = .inl f → ¬ f.Nonempty → OwnHit n₀ m' z'.1 ∨
        RowEvent t h.last.broadcast (residues t (mixOwn t h c z.1))) key4 fun y' m' z' hy f hf hne => Or.inl (hy f hf hne)

theorem walk_three : WalkThree := by
  intro G g B t key i planned hG hρ hb hi n₀ h c m b z hz hn tied hc h3 haud p hp
  by_cases hR : RowEvent t h.last.broadcast (residues t (mixOwn t h c z.1))
  · rw [if_pos hR]
    exact Tool.Hyb.val_le_one _ _ (fun a s => by unfold auditFin; split_ifs <;> simp) _ _
  · rw [if_neg hR]
    have hW := Wp.sound B (early_three_rule (μ := realMode G g) planned hG hρ hb key i hi n₀ h c m z hz hn tied hc h3
      haud p hp) b
    refine le_of_eq ?_
    unfold Hop.val runsBeside
    refine avg_eq_of_support _ _ 0 fun q hq => ?_
    have hq' := hW q hq
    unfold auditFin
    rw [if_neg]
    rintro ⟨⟨f, hf, hne⟩, hnot⟩
    rcases hq' f hf hne with hown | hrow
    · exact hnot hown
    · exact hR hrow

theorem step_start_quiet {t : Task G} (hn : ¬ t.Ok) (j : Party G) (z : St U) :
    ∀ r ∈ (step Task.plan μ (.start j t) z).support, r.1 = Response.quiet := by
  intro r hr
  unfold step at hr
  rw [answer_start] at hr
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [StateT.run_bind] at hq
  obtain ⟨b, -, hq⟩ := (PMF.mem_support_bind_iff _ _ _).1 hq
  rw [StateT.run_pure] at hq
  have hq := mem_pure_pmf hq
  subst hq
  have : ¬ z.1.Starts j t b.1 := fun hs => hn hs.1
  simp only [this, if_false]

theorem start_quiet {t : Task G} (hn : ¬ t.Ok) (h : RoundLog G) (hl : h.rounds.length = 0) (v : View G) (c : Party G → ℕ)
    (m : CoordRuns G) (z : St U) :
    Gives μ (gather t v true (h.hand t v c)) m z fun y _ _ => ∀ j ∈ t.parties \ G.corrupt, y.2.1 j = .quiet := by
  refine (Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ x _ _ => x.1 = .quiet)
    (fun j _ m' z' _ _ => ?_) (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ h => h⟩) trivial (fun _ _ => trivial)).mono
    fun y m' z' hh j hj => ?_
  · refine Gives.visit fun z₁ n e₁ => ?_
    unfold RoundLog.hand
    rw [if_pos hl]
    refine Gives.move fun r hr z₃ n' e₃ => ⟨⟨List.subset_append_left _ _, List.subset_append_left _ _, subset_refl _⟩,
      trivial, step_start_quiet hn j z₁ r hr, fun _ _ _ => ⟨fun _ => trivial, fun _ h => h⟩⟩
  · obtain ⟨-, -, said, hd, hp⟩ := hh
    rw [hd.1 j]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (Finset.mem_sdiff.1 hj).2
    · exact hp j hj

theorem earlyAudit_ok (keeps : Keeps) (planned : Planned) (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G))
    (i : Party G) (key : KeyInfo) (K : Size) (m : CoordRuns G) (b : B.σ) (z : St (later G g)) (hG : G.Ok)
    (hi : i ∈ (batchTask S key K).signers)
    (hr : Reaches g (.empty, GameState.init.2, false) z) (hok : (batchTask S key K).Ok) :
    Hop.val (step Task.plan (realMode G g)) (fun y z' => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
      ¬ OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) (runsBeside B (batchEarly S i key K) m b) z ≤
      .ofReal (1.00001 * 80 * Real.exp (-(2 * 8027 / 500))) := by
  have hz := reaches_sane keeps planned hG hr
  have hb : (batchTask S key K).Batch := ⟨hok, _, _, _, rfl⟩
  have w0 := walk_zero (key := key) (i := i) B walk_three residueLaw keeps planned hG (planned G hG) hb hi m b z hz
  refine le_trans w0 ?_
  have hR : #(batchTask S key K).rounders ≤ 128 := by
    refine (Finset.card_le_card fun j hj => mem_old_of_rounder hj).trans ?_
    exact (Finset.card_le_card hok.1).trans (Linking.Count.card_on hG _)
  have hd : Chain.dithered ^ (64 * #(batchTask S key K).rounders) ≤ 1.00001 := by
    rw [show 64 * #(batchTask S key K).rounders = 4 * (16 * #(batchTask S key K).rounders) by ring]
    exact Chain.dithered_le (by omega)
  have hpos : 0 ≤ Chain.dithered := Chain.dithered_nonneg
  rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_mul (pow_nonneg hpos _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : 0 ≤ 80 * Real.exp (-(2 * 8027 / 500)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hd he]

theorem earlyAudit_notOk (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
    (m : CoordRuns G) (b : B.σ) (z : St (later G g)) (hS : ∃ j ∈ S, j ∉ G.corrupt) (hok : ¬ (batchTask S key K).Ok) :
    Hop.val (step Task.plan (realMode G g)) (fun y z' => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
      ¬ OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) (runsBeside B (batchEarly S i key K) m b) z = 0 := by
  obtain ⟨s, k, hsk⟩ : ∃ s k, (batchTask S key K).plan.party (batchTask S key K) i = .send s k := ⟨_, _, rfl⟩
  unfold batchEarly
  rw [hsk, early_fly_eq]
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  refine le_antisymm (le_trans (val_le_support _ _ (fun _ _ => 0) _ _ fun q hq => ?_) (le_of_eq (val_const' g _ _ _))) zero_le
  have hW := Wp.sound B (start_quiet (μ := realMode G g) hok ({} : RoundLog G) rfl {} 0 m z) b q hq
  obtain ⟨⟨⟨y, m₁⟩, b'⟩, z₁⟩ := q
  dsimp only at hW ⊢
  obtain ⟨j, hjS, hjC⟩ := hS
  have hj : j ∈ (batchTask S key K).parties \ G.corrupt := Finset.mem_sdiff.2 ⟨by simpa [Task.parties] using hjS, hjC⟩
  have hs : (sortMessages (batchTask S key K) y.2.1 Sends).Nonempty := by
    refine Or.inr (Or.inr (Or.inl ?_))
    intro e
    have : j ∈ (sortMessages (batchTask S key K) y.2.1 Sends).silent :=
      List.mem_filter.2 ⟨mem_list.2 (Finset.mem_sdiff.1 hj).1, by simp only [hW j hj]⟩
    rw [e] at this
    cases this
  simp only [List.length_nil, if_true]
  rw [if_pos hs, StateT.run_pure]
  show Hop.val _ _ (Prog.ret ((_, m₁), b')) z₁ ≤ _
  rw [Tool.Hyb.val_ret]
  rw [if_neg (by rintro ⟨⟨f, hf, hn⟩, -⟩; cases hf; exact hn hs)]

theorem earlyAudit_of (keeps : Keeps) (planned : Planned) : EarlyAudit := by
  intro G g B S i key K m b z hG hi hS hr _
  by_cases hok : (batchTask S key K).Ok
  · exact earlyAudit_ok keeps planned G g B S i key K m b z hG hi hr hok
  · rw [earlyAudit_notOk G g B S i key K m b z hS hok]; exact zero_le

end MoulinMajority.Find
