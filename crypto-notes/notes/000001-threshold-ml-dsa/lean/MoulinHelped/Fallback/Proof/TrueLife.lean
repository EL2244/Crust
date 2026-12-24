import MoulinHelped.Fallback.Proof.TrueSnap
import MoulinHelped.Proof.Findings.Union
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {g : Oracles} {m : CoordRuns G} {z : St (later G g)} {t : Task G}

/-- The word that the coordinator sends in a plain batch. -/
def plainWord (t : Task G) (A : Mat) (h : RoundLog G) : Vals := ofQ fun k =>
  nth (imageOf A (after (2816 * candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) (k / 1536)) (h.roundingSum t))) (k % 1536)
def wordAt (t : Task G) : ℕ := if t.slots = 0 then 3 else 6
def wordOf (t : Task G) (A : Mat) (h : RoundLog G) : Vals := if t.slots = 0 then plainWord t A h else h.word t A
theorem wordOf_congr (A : Mat) {h h' : RoundLog G} (e : ∀ n < wordAt t, h'.rounds[n]? = h.rounds[n]?) : wordOf t A h' = wordOf t A h := by
  unfold wordOf wordAt at *
  split_ifs at e ⊢
  · unfold plainWord RoundLog.roundingSum; rw [e 2 (by omega)]
  · unfold RoundLog.word RoundLog.read RoundLog.roundingSum; rw [e 1 (by omega), e 2 (by omega), e 5 (by omega)]
variable (g t) in
def WordOk (key : KeyInfo) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[wordAt t]?, y.2.broadcast.word = wordOf t (g (.a key.rho)) h
theorem further_word (key : KeyInfo) (h h₁ : RoundLog G) (e₁ : h₁.rounds = h.rounds) (c b) : Gives (strict G g) (h₁.further t key h.last c b h.rounds.length) m z
    fun r _ _ => h.rounds.length = wordAt t → r.word = wordOf t (g (.a key.rho)) h := by
  rw [← wordOf_congr (h := h) (h' := h₁) _ fun n _ => by rw [e₁]]
  unfold RoundLog.further wordAt wordOf
  by_cases h0 : t.slots = 0
  · rw [if_neg (by simp [h0]), if_neg (by simp [h0]), if_pos h0, if_pos h0]
    split
    · exact Gives.pure (by omega)
    · exact Gives.drawn fun r => by omega
    · rename_i e
      refine Gives.map (Gives.oracles_eval (Hop.noDraw_call _) fun _ => ?_)
      rw [plainWord, e₁, show h.last = h.rounds[2]?.elim {} (·.2) by rw [RoundLog.last, List.getLast?_eq_getElem?, e]]
      cases h.rounds[2]? <;> rfl
    · rename_i h3; exact Gives.pure fun e => absurd e h3
  rw [if_neg h0, if_neg h0]
  refine ite_gives (fun _ => Gives.map (Gives.oracles_eval (Hop.noDraw_call _) fun _ => rfl)) fun n => gives_any.mono fun _ _ _ _ e => absurd ⟨h0, e⟩ n
theorem early_word (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ h c m (z : St (later G g)), WordOk g t key h →
    Gives (strict G g) (coordBeforeCommit t key p h h.last c) m z fun y _ _ => ∀ q ∈ y.getRight?, WordOk g t key q.2.1 := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun h c m z hw => Gives.pure fun q hq => by cases hq; exact hw
  | fail => exact fun h c m z _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)
  | send f k ih =>
    intro h c m z hw
    rw [early_fly_eq]
    refine Gives.bind (gives_any.mono fun y m₁ z₁ _ => ite_gives (fun _ => Gives.pure nofun) fun _ =>
      Gives.bind (bound_rule fun h₁ e₁ => Gives.bind ((further_word key h h₁ e₁ _ _).mono fun r m₂ z₂ hr => ?_)))
    refine ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)) fun _ => ?_
    generalize hv : h₁.reply t y.1 (bodies y.2.1) r h.rounds.length = v'
    have ef : (h₁.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := by rw [RoundLog.push, e₁]
    have := ih v'.broadcast v'.broadcast.list (h₁.push (bodies y.2.1) v') (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) m₂ z₂ fun u hu => ?_
    · rwa [show (h₁.push (bodies y.2.1) v').last = v' by simp [RoundLog.last, ef]] at this
    rw [ef] at hu
    have lt := (List.getElem?_eq_some_iff.1 hu).1
    simp only [List.length_append, List.length_singleton] at lt
    rw [wordOf_congr (h := h) _ fun n hn => by rw [ef, List.getElem?_append_left (by omega)]]
    by_cases e : h.rounds.length = wordAt t
    · rw [List.getElem?_append_right (by omega), e, Nat.sub_self] at hu
      cases hu
      rw [← hv, reply_r]
      exact hr e
    · rw [List.getElem?_append_left (by omega)] at hu
      exact hw u hu
theorem early_bad (hG : G.Ok) (ok : ¬ t.Ok) (ne : (t.parties \ G.corrupt).Nonempty) (key i) :
    Gives (strict G g) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y _ _ => y.getRight? = none := by
  obtain ⟨j, hj⟩ := ne
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [e, early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet)
    (fun j hj m z _ _ => Gives.visit_late (Gives.move fun r hr => ⟨le_grown .., trivial, ?_, fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono fun y m' z' ⟨_, _, said, hd, h⟩ => ?_)
  swap
  · exact (start_cases (moves_of hG (planned G hG) hr)).elim (fun h => absurd h.1.1 ok) fun h => (Prod.mk.inj h).1
  · have q : y.2.1 j = .quiet := by rw [hd.1 j, if_neg (mem_sdiff.1 hj).2, show said j = _ from h j hj, ite_self]
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 (mem_sdiff.1 hj).1, by rw [q]⟩)))))]
    exact Gives.pure rfl


/-- The transcript of the ready batch. -/
def readyAt (b : BatchSeen G) : Transcript G := dAt b.transcript.afterCommit b.opening.dropLast
variable (g) in
structure Passing (b : BatchSeen G) (i : Party G) (κ : PrepResult G) (I : SessionId G) : Prop where
  task : ∃ S K, b.task = .batch S b.key K
  ok : b.task.Ok ∧ i ∈ b.task.afterCommit.parties
  told : κ.revealed = b.revealed
  rid : b.transcript.sid = some I
  word : WordOk g b.task b.key b.rounds
  long : b.task.slots ≠ 0 → b.rounds.rounds.length = 18
  load : b.opening.length = 3
def Pooled (g : Oracles) (b : BatchSeen G) (p : ReadyBatch) : Prop := p.key = b.key ∧ p.A = g (.a b.key.rho) ∧
  ∀ τ, p.image τ = none ∨ p.image τ = images b.task.afterCommit p.A (b.rounds.rounds[wordAt b.task]?.elim 0 (·.2.broadcast.word)) b.revealed τ
/-- What stands in the state for a six-round phase on the batch b that ended with no finding. -/
def Kept (b : BatchSeen G) (v : ℕ → Correct.Phase G) (m : CoordRuns G) (z : St (later G g)) : Prop := ∃ (ts : List ℕ) (msg : Bytes) (l : List (RoundSeen G))
  (p : ReadyBatch) (i : Party G) (κ : PrepResult G) (I : SessionId G), v = b.six ts msg l ∧ Passing g b i κ I ∧ Pooled g b p ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧
  (∀ j ∈ b.task.afterCommit.parties \ G.corrupt, Through b.task b.rounds κ j z.1) ∧
  ∃ r full, Path g b.task.afterCommit i (signing b.task.afterCommit i p ts msg) l r full none ∧
    (full = false → Snap b.task I b.key κ.revealed (b.at { request := (ts, msg) }) l.dropLast z) ∧ (full = true → ∀ j ∈ b.task.afterCommit.parties \ G.corrupt, ∃ c, At I (dAt (b.at { request := (ts, msg) }) l.dropLast) (some (⊤, logs l j)) j c m z)
theorem numbered_stays (hG : G.Ok) (I : SessionId G) (no) : Stays g fun z => Numbered I no z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, hz.2.grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr).passed⟩
theorem Stays.gives {P : St (later G g) → Prop} (h : Stays g P) (hz : Reached g z) (hp : P z) {p : Coordinator G α} :
    Gives (strict G g) p m z fun _ _ z' => P z' := Gives.steady h ⟨hz, hp⟩ fun _ _ _ h => h.2
theorem At.carry (hG : G.Ok) (hz : Reached g z) {I d l j c} (h : At I d l j c m z) {p : Coordinator G α} {R}
    (lv : ∀ no, Leaves g c (IsRun j no d l) p R) : Gives (strict G g) p m z fun _ m' z' => At I d l j c m' z' :=
  let ⟨no, h1, h2⟩ := h
  (((numbered_stays hG I no).gives hz h1).and (lv no m z h2)).mono fun _ _ _ h => ⟨no, h.1, h.2.2.1⟩
theorem Kept.carry (hG : G.Ok) (hz : Reached g z) {b v} (h : Kept b v m z) {p : Coordinator G α}
    (lv : ∀ I d l j c, At I d l j c m z → (readyAt b).past.length < d.past.length → ∀ P, Leaves g c P p) : Gives (strict G g) p m z fun _ m' z' => Kept b v m' z' := by
  obtain ⟨ts, msg, l, p₀, i, κ, I, h0, h1, h2, h3, h4, r, full, h6, h7, h8⟩ := h
  have a1 := (through_stays hG _ κ).gives (p := p) (m := m) hz h4
  have a4 : Gives (strict G g) p m z fun _ m' z' => full = true → ∀ j ∈ b.task.afterCommit.parties \ G.corrupt,
      ∃ c, At I (dAt (b.at { request := (ts, msg) }) l.dropLast) (some (⊤, logs l j)) j c m' z' :=
    gives_all fun e => gives_all fun j => gives_all fun hj => let ⟨c, h⟩ := h8 e j hj
      (h.carry hG hz fun _ => lv _ _ _ _ _ h (by simp [readyAt, dAt, BatchSeen.at]; omega) _).mono fun _ _ _ h => ⟨c, h⟩
  have a3 : Gives (strict G g) p m z fun _ _ z' => full = false → Snap b.task I b.key κ.revealed (b.at { request := (ts, msg) }) l.dropLast z' :=
    gives_all fun e => (snap_stays hG _ _ _ _).gives hz (h7 e)
  exact ((a1.and a3).and a4).mono fun _ _ _ h => ⟨ts, msg, l, p₀, i, κ, I, h0, h1, h2, h3, h.1.1, r, full, h6, h.1.2, h.2⟩
theorem oracles_mem (p : X α) : Gives (strict G g) (oracles p) m z fun a _ _ => a ∈ (fixed g p).support := by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih => exact fun b hb => Wp.both (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial (ih b) fun a _ _ h => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h⟩
  | ask y k ih => intro r hr; rw [late_eq hr]; exact ih _
/-- The memory has grown by phases that are kept. -/
def Grown (key : KeyInfo) (M M' : Memory G) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∀ v ∈ M'.ended, v ∈ M.ended ∨ ∃ b : BatchSeen G, b.key = key ∧ Kept b v.1 m z ∧ v.2 ∈ (fixed g (validSignatures v.1)).support

theorem phases_ruleL (hG : G.Ok) {b : BatchSeen G} {i κ I} (pa : Passing g b i κ I) (S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p signed M m} {z : St (later G g)}, Reached g z → Pooled g b p → (∀ j ∈ b.task.afterCommit.parties \ G.corrupt, Through b.task b.rounds κ j z.1) →
    (∀ j ∈ b.task.afterCommit.parties \ G.corrupt, At I (readyAt b) none j (c j) m z) →
    Gives (strict G g) (phases b.task.afterCommit b i S c n p signed M) m z fun y m' z' => Grown b.key M y.2 m' z' := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure fun _ => .inl
  | succ n ih =>
    intro p signed M m z hz po th rest
    rw [phases_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have th₁ := ((through_stays hG _ κ).free hf ⟨hz, th⟩).2
    have rest₁ (j) (hj : j ∈ b.task.afterCommit.parties \ G.corrupt) : At I (readyAt b) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases e : a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure fun _ => .inl
    have open' := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.2
    dsimp only
    generalize kind b.task.afterCommit M a ts msg = k
    have kept : Gives (strict G g) (onePhase b.task.afterCommit b i S c p (taking k ts) msg a k) m z₁ fun _ m' z' =>
        ∀ j ∈ b.task.afterCommit.parties \ G.corrupt, At I (readyAt b) none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ fun no => Leaves.one b i S (fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Leaves.wave e m z h) fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after_mem fun u hu => ⟨.refl _, brief_run h u hu, trivial⟩
          · exact Leaves.brief e m z h
    have new : Gives (strict G g) (onePhase b.task.afterCommit b i S c p (taking k ts) msg a k) m z₁ fun y m' z' => k = 0 → y.1 = none → Kept b y.2 m' z' := by
      by_cases k0 : k = 0
      swap
      · exact gives_any.mono fun _ _ _ _ e => absurd e k0
      subst k0
      rw [onePhase, if_pos rfl, taking, if_pos rfl]
      refine Gives.map ((late_ruleL (d := b.at { request := (ts, msg) }) (pre := []) hG (through_stays hG _ κ) (snap_stays hG b.key κ.revealed _)
        (fun l m z c hz th h => snap_of hG pa.task.choose_spec.choose_spec pa.ok.1 pa.rid (l₀ := _ :: _) (by simp [pa.load]) hz th h) _ hz₁
        (door_waveL hG (through_stays hG _ κ) hz₁ th₁ ts msg rest₁) (absurd rfl) (.inr (signing_flies ..)) (within_top _)).mono fun r m₂ z₂ h _ e => ?_)
      rcases r with f | r
      · cases e
      obtain ⟨th₂, full, pt, h1, h2⟩ := h.2 r rfl
      exact ⟨ts, msg, r.2.2, p, i, κ, I, rfl, pa, po, open', th₂, r.1, full, pt, fun e => (h2 e).1, fun e j hj => ⟨_, h1 e j hj⟩⟩
    refine Gives.bind (((kept.and new).and ((through_stays hG _ κ).gives hz₁ th₁)).both reached_steady hz₁ fun y m₂ z₂ hz₂ ⟨⟨rest₂, k₂⟩, th₂⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure fun _ => .inl) fun no => ?_
    have po' : Pooled g b { p with image := fun τ => if τ ∈ taking k ts then none else p.image τ } :=
      ⟨po.1, po.2.1, fun τ => by dsimp only; split_ifs; exacts [.inl rfl, po.2.2 τ]⟩
    refine Gives.bind ((((gives_oracles _).and (oracles_mem _)).and (Q' := fun _ m' z' => k = 0 → Kept b y.2 m' z') (gives_all fun k0 =>
      (k₂ k0 (by simpa using no)).carry hG hz₂ fun _ _ _ _ _ _ _ _ => Leaves.oracles _)).mono ?_)
    rintro s _ z₃ ⟨⟨⟨rfl, hf⟩, hs⟩, k₃⟩
    have hz₃ := reached_steady.free hf hz₂
    have rest₃ (j) (hj : j ∈ b.task.afterCommit.parties \ G.corrupt) :=
      (rest₂ j hj).keep (free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1
    refine ((ih hz₃ po' ((through_stays hG _ κ).free hf ⟨hz₂, th₂⟩).2 rest₃).and (Q' := fun _ m' z' => k = 0 → Kept b y.2 m' z') (gives_all fun k0 =>
      (k₃ k0).carry hG hz₃ fun _ _ _ _ x hx lt P => Leaves.phases _ _ _ (fun j' hj' e => ?_) _ _ _ _)).mono fun y' m' z' h v hv => ?_
    · subst e
      obtain ⟨_, -, -, a₁, h₁, -, -, d₁, -⟩ := rest₃ j' hj'
      obtain ⟨_, -, -, a₂, h₂, -, -, d₂, -⟩ := hx
      cases h₁.symm.trans h₂
      rw [← d₁, d₂] at lt; omega
    · refine (h.1 v hv).elim (fun e => ?_) .inr
      dsimp only at e
      split_ifs at e with k0
      · exact (List.mem_cons.1 e).elim (fun e => .inr ⟨b, rfl, e ▸ ⟨h.2 k0, hs⟩⟩) .inl
      · exact .inl e
theorem batch_ruleL (hG : G.Ok) (hz : Reached g z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K).holders) (ne : ∃ j ∈ S, j ∉ G.corrupt) (n M) :
    Gives (strict G g) (batch S i key K n M) m z fun y m' z' => Grown key M y.2 m' z' := by
  rw [batch_eq]
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [← ht] at hi ⊢
  by_cases ok : t.Ok
  swap
  · refine Gives.bind ((early_bad hG ok (let ⟨j, hj, hc⟩ := ne; ⟨j, mem_sdiff.2 ⟨ht ▸ List.mem_toFinset.2 hj, hc⟩⟩) key i).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure fun _ => .inl
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have io : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  refine Gives.bind (((earlyAll G _ (strict G g) t m z hG (planned G hG) hb (glob hG (planned G hG) hz).sane key i fun _ => hi).and
    (early_word key _ {} 0 m z nofun)).both reached_steady hz fun y m₁ z₁ hz₁ ⟨⟨_, h⟩, wd⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure fun _ => .inl
  obtain ⟨I, hI⟩ : ∃ I, (whole t h').sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [whole, Transcript.sid, e]
  obtain ⟨long, door⟩ := door_passL hG hb hz₁ h.1 io h.2 hI
  refine Gives.bind ((late_ruleL (t := t.afterCommit) (I := I) (d := (whole t h').afterCommit) (pre := []) (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ => trivial) _ hz₁
    door (absurd rfl) (.inr (loading_flies ..)) (load_two ..).1).both reached_steady hz₁ fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure fun _ => .inl
  · exact Gives.pure fun _ => .inl
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨l3, rfl, p1, p2, p3⟩ := path_load io hG (ok.after hG) (by rw [Task.after_new]; exact hb.new) pt
  exact phases_ruleL (b := ⟨t, key, h', l, κ.revealed⟩) hG ⟨⟨_, _, ht⟩, ⟨ok, io⟩, rfl, hI, wd _ rfl, long, l3⟩ _ n hz₂
    ⟨p1, p2, fun τ => .inr (congrFun p3 τ)⟩ th (h₃ rfl).2
theorem life_ruleL (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {M m} {z : St (later G g)}, Reached g z → (∀ e ∈ p.disputes, #e ≤ 2) →
    Gives (strict G g) (lifetime key K n p M) m z fun y m' z' => Grown key M y.2 m' z' := by
  induction n with
  | zero => exact fun _ _ => Gives.pure fun _ => .inl
  | succ n ih =>
    intro p M m z hz hp
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    split
    swap
    · exact Gives.pure fun _ => .inl
    rename_i p' i W hpk
    have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by
      have := Find.pick_pairs key.committee p a.search
      rw [hpk] at this
      rw [this]; exact hp
    obtain ⟨pre, nd, pw, on⟩ := Packed.Bound.pick_prefix (ρ := key.committee) (p := p) (z := a.search) (W := i :: W) (by rw [hpk])
    rw [hpk] at pre nd pw on
    obtain ⟨j, hj, hC⟩ := Find.pick_honest hG key.committee p hp a.search (l := i :: W) (by rw [hpk]) (by simp)
    have kp := Packed.Bound.widen_holders (ρ := key.committee) p' key (if p'.failed then 4 else K) _ pre nd pw
      (Find.chosen_in hG pre on a.signers)
    have wb := (Packed.Bound.widen_between (ρ := key.committee) p' pre).1
    generalize p'.widen key.committee (i :: W) = sw at kp wb ⊢
    rcases sw with ⟨S, k', w⟩
    dsimp only at kp wb ⊢
    refine Gives.bind (((batch_ruleL hG hz₁ (by rw [kp]; simp) ⟨j, wb.subset hj, hC⟩ _ _).and
      (gives_of_always (batch_good _ _ _ _ _ _) _ _)).both reached_steady hz₁ fun ⟨⟨y, signed⟩, M₂⟩ m₂ z₂ hz₂ ⟨gr, good⟩ => Gives.bind ?_)
    have hp'' : ∀ e ∈ (if signed = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by split_ifs <;> exact hp'
    refine ((ih hz₂ (by cases y; exacts [hp'', Find.note_pairs _ _ _ _ hp'' (good _ rfl)])).and (Q' := fun _ m' z' => Grown key M M₂ m' z')
      (gives_all fun v => gives_all fun hv => ?_)).mono fun r m₃ z₃ h => Gives.pure fun v hv => (h.1 v hv).elim (h.2 v) .inr
    rcases gr v hv with e | ⟨b, hb, k, hs⟩
    · exact gives_any.mono fun _ _ _ _ => .inl e
    · exact (k.carry hG hz₂ fun _ _ _ _ _ _ _ P => Leaves.life _ _ _ _ _).mono fun _ _ _ h => .inr ⟨b, hb, h, hs⟩
theorem beside_kept (hG : G.Ok) (B : Cheaters G) (n : ℕ) (N) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (beside B n N ()) (.empty, GameState.init.2, false)).support,
    ∀ v ∈ r.1.2.ended, ∃ (b : BatchSeen G) (m : CoordRuns G), b.key = r.1.1.1 ∧ Kept b v.1 m r.2 ∧ v.2 ∈ (fixed g (validSignatures v.1)).support := by
  intro r hr
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y m' z' => Grown y.1 { limit := N } y.2.2 m' z' :=
    Gives.bind (Gives.hear fun a z hf => Gives.bind ((life_ruleL hG a.key _ n (reached_steady.free hf start) fun _ h => by cases h).mono fun _ _ _ h => Gives.pure h))
  intro v hv
  obtain ⟨b, hb, k⟩ := (Wp.sound B rule B.first y hy v hv).resolve_left nofun
  exact ⟨b, _, hb, k⟩
end MoulinHelped.Fallback.Link
