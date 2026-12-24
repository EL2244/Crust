import MoulinHelped.Fallback.Proof.CalmWalk
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Calm
open Classical Finset Shared.Games Moulin.Proof Common Link Short
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)}

/-- Each honest helper of the batch b has made the deposit that its last message of the opening holds. -/
def Deposits (b : BatchSeen G) (I : SessionId G) (z : St (later G g)) : Prop :=
  ∀ j ∈ (b.task.afterCommit.parties \ b.task.afterCommit.signers) \ G.corrupt, ∀ sn ∈ b.opening.getLast?, Deposited I (sn.messages j).sum j z
theorem deposits_stay (hG : G.Ok) (b : BatchSeen G) (I : SessionId G) : Stays g (Deposits b I) := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj sn hs => (deposited_stays hG I _ j x z ⟨hz.1, hz.2 j hj sn hs⟩ r hr).2⟩
/-- What the batch b has left in the state. -/
def Behind (b : BatchSeen G) (κ : PrepResult G) (I : SessionId G) (z : St (later G g)) : Prop :=
  (∀ j ∈ b.task.afterCommit.parties \ G.corrupt, Through b.task b.rounds κ j z.1) ∧ Deposits b I z
theorem behind_stays (hG : G.Ok) (b : BatchSeen G) (κ) (I : SessionId G) : Stays g (Behind b κ I) := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, (through_stays hG _ κ x z ⟨hz.1, hz.2.1⟩ r hr).2, (deposits_stay hG b I x z ⟨hz.1, hz.2.2⟩ r hr).2⟩
/-- What stands in the state for a short phase on the batch b that ended with no finding. -/
def KeptS (b : BatchSeen G) (v : ℕ → Correct.Phase G) (m : CoordRuns G) (z : St (later G g)) : Prop := ∃ (ts : List ℕ) (msg : Bytes) (l : List (Seen G))
  (p : ReadyBatch) (i : Party G) (κ : PrepResult G) (I : SessionId G), v = b.four ts msg l ∧ Passing g b i κ I ∧ Pooled g b p ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧
  Behind b κ I z ∧ (Disjoint b.task.afterCommit.signers G.corrupt →
    let d := b.at { request := (ts, msg), fast := true }
    ∃ full, PathS g b.task.afterCommit b.held (fastSigning b.task.afterCommit i p ts msg) l full ∧
      ∀ j ∈ (b.task.afterCommit.among b.task.afterCommit.signers).parties \ G.corrupt,
      ∃ c, Seat I d (dS d (if full then l.dropLast else l)) l (full = true) j c m z)
theorem Seat.carry (hG : G.Ok) (hz : Reached g z) {I d D l ex j c} (h : Seat I d D l ex j c m z) {p : Coordinator G α}
    (lv : ∀ P, Calm.Leaves g c P p) : Gives (strict G g) p m z fun _ m' z' => Seat I d D l ex j c m' z' :=
  let ⟨no, a, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ((((numbered_stays hG I no).gives hz h1).and (lv _ m z h2)).and (Gives.steady (sides_steady z.2.1) (.of_eq rfl) fun _ _ _ h => h)).mono
    fun _ _ _ h => ⟨no, a, h.1.1, h.1.2.2.1, h3, h4, h5, h6.mono h.2, h7⟩
theorem KeptS.carry (hG : G.Ok) (hz : Reached g z) {b v} (h : KeptS b v m z) {p : Coordinator G α}
    (lv : ∀ I d j c, At I d none j c m z → (readyAt b).past.length < d.past.length → ∀ P, Calm.Leaves g c P p) :
    Gives (strict G g) p m z fun _ m' z' => KeptS b v m' z' := by
  obtain ⟨ts, msg, l, p₀, i, κ, I, h0, h1, h2, h3, h4, h5⟩ := h
  refine (((behind_stays hG b κ _).gives (p := p) (m := m) hz h4).and (gives_all fun hon => ?_)).mono fun _ _ _ h =>
    ⟨ts, msg, l, p₀, i, κ, I, h0, h1, h2, h3, h.1, h.2⟩
  obtain ⟨full, h6, h8⟩ := h5 hon
  exact (gives_all fun j => gives_all fun hj => let ⟨c, h⟩ := h8 j hj
    (h.carry hG hz (lv _ _ _ _ h.at (by simp [readyAt, dAt, dS, BatchSeen.at]; omega))).mono fun _ m' z' h =>
      Exists.intro (p := fun c => Seat I _ _ l _ j c m' z') c h).mono fun _ _ _ h => ⟨full, h6, h⟩
def GrownS (key : KeyInfo) (M M' : Memory G) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∀ v ∈ M'.short, v ∈ M.short ∨ ∃ b : BatchSeen G, b.key = key ∧ KeptS b v.1 m z ∧ v.2 ∈ (fixed g (validSignatures v.1)).support

theorem phases_ruleS (hG : G.Ok) {b : BatchSeen G} {i κ I} (pa : Passing g b i κ I) (S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p signed M m} {z : St (later G g)}, Reached g z → Pooled g b p → Behind b κ I z →
    (∀ j ∈ b.task.afterCommit.parties \ G.corrupt, At I (readyAt b) none j (c j) m z) →
    Gives (strict G g) (phases b.task.afterCommit b i S c n p signed M) m z fun y m' z' => GrownS b.key M y.2 m' z' := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure fun _ => .inl
  | succ n ih =>
    intro p signed M m z hz po th rest
    rw [phases_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have th₁ := ((behind_stays hG b κ _).free hf ⟨hz, th⟩).2
    have rest₁ (j) (hj : j ∈ b.task.afterCommit.parties \ G.corrupt) : At I (readyAt b) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases e : a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure fun _ => .inl
    have open' := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.2
    dsimp only
    generalize kind b.task.afterCommit M a ts msg = k
    have kept : Gives (strict G g) (onePhase b.task.afterCommit b i S c p (taking k ts) msg a k) m z₁ fun _ m' z' =>
        ∀ j ∈ b.task.afterCommit.parties \ G.corrupt, At I (readyAt b) none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ fun no => Link.Leaves.one b i S (fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Link.Leaves.wave e m z h) fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after_mem fun u hu => ⟨.refl _, brief_run h u hu, trivial⟩
          · exact Link.Leaves.brief e m z h
    have new : Gives (strict G g) (onePhase b.task.afterCommit b i S c p (taking k ts) msg a k) m z₁ fun y m' z' => k ≠ 0 → y.1 = none → KeptS b y.2 m' z' := by
      by_cases k0 : k = 0
      · exact gives_any.mono fun _ _ _ _ e => absurd k0 e
      have op (τ) (h : τ ∈ taking k ts) : p.image τ ≠ none := open' τ (by rw [taking, if_neg k0] at h; exact List.mem_of_mem_take h)
      rw [onePhase, if_neg k0]
      by_cases hon : Disjoint b.task.afterCommit.signers G.corrupt
      swap
      · exact Gives.map (((behind_stays hG b κ _).gives hz₁ th₁).mono fun r _ _ h _ _ => ⟨_, msg, r.2, p, i, κ, I, rfl, pa, po, op, h, fun e => absurd e hon⟩)
      rw [show sharedPad b.task.afterCommit a = fun _ => 0 from funext fun _ => if_pos hon]
      exact Gives.map (((short_rule (d := b.at { request := (taking k ts, msg), fast := true }) (pre := []) hG hon _ hz₁
        (door_brief hG hz₁ _ msg rfl fun j hj => rest₁ j (mem_sdiff.2 ⟨Leaves.among_sub (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) (.inr ⟨_, _, rfl⟩)).and ((behind_stays hG b κ _).gives hz₁ th₁)).mono fun r _ _ h _ e =>
          ⟨_, msg, r.2, p, i, κ, I, rfl, pa, po, op, h.2, fun _ => h.1 e⟩)
    refine Gives.bind (((kept.and new).and ((behind_stays hG b κ _).gives hz₁ th₁)).both reached_steady hz₁ fun y m₂ z₂ hz₂ ⟨⟨rest₂, k₂⟩, th₂⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure fun _ => .inl) fun no => ?_
    have po' : Pooled g b { p with image := fun τ => if τ ∈ taking k ts then none else p.image τ } :=
      ⟨po.1, po.2.1, fun τ => by dsimp only; split_ifs; exacts [.inl rfl, po.2.2 τ]⟩
    refine Gives.bind ((((gives_oracles _).and (oracles_mem _)).and (Q' := fun _ m' z' => k ≠ 0 → KeptS b y.2 m' z') (gives_all fun k0 =>
      (k₂ k0 (by simpa using no)).carry hG hz₂ fun _ _ _ _ _ _ _ => Calm.Leaves.oracles _)).mono ?_)
    rintro s _ z₃ ⟨⟨⟨rfl, hf⟩, hs⟩, k₃⟩
    have hz₃ := reached_steady.free hf hz₂
    have rest₃ (j) (hj : j ∈ b.task.afterCommit.parties \ G.corrupt) :=
      (rest₂ j hj).keep (free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1
    refine ((ih hz₃ po' ((behind_stays hG b κ _).free hf ⟨hz₂, th₂⟩).2 rest₃).and (Q' := fun _ m' z' => k ≠ 0 → KeptS b y.2 m' z') (gives_all fun k0 =>
      (k₃ k0).carry hG hz₃ fun _ _ _ x hx lt P => Calm.Leaves.phases _ _ _ (fun j' hj' e => ?_) _ _ _ _)).mono fun y' m' z' h v hv => ?_
    · subst e
      obtain ⟨_, -, -, a₁, h₁, -, -, d₁, -⟩ := rest₃ j' hj'
      obtain ⟨_, -, -, a₂, h₂, -, -, d₂, -⟩ := hx
      cases h₁.symm.trans h₂
      rw [← d₁, d₂] at lt; omega
    · refine (h.1 v hv).elim (fun e => ?_) .inr
      dsimp only at e
      split_ifs at e with k0
      · exact .inl e
      · exact (List.mem_cons.1 e).elim (fun e => .inr ⟨b, rfl, e ▸ ⟨h.2 k0, hs⟩⟩) .inl
theorem batch_ruleS (hG : G.Ok) (hz : Reached g z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K).holders) (ne : ∃ j ∈ S, j ∉ G.corrupt) (n M) :
    Gives (strict G g) (batch S i key K n M) m z fun y m' z' => GrownS key M y.2 m' z' := by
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
    simp [Link.whole, Transcript.sid, e]
  obtain ⟨long, door⟩ := door_passL hG hb hz₁ h.1 io h.2 hI
  refine Gives.bind (((late_ruleL (t := t.afterCommit) (I := I) (d := (whole t h').afterCommit) (pre := []) (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ => trivial) _ hz₁
    door (absurd rfl) (.inr (loading_flies ..)) (load_two ..).1).and (deposit_rule (t := t.afterCommit) (I := I) (d := (whole t h').afterCommit) (pre := []) hG
      (through_stays (t := t) hG h' κ) _ hz₁ door (fun e => absurd e (by simp)) (.inr (loading_flies ..)) (load_two ..).2)).both reached_steady hz₁ fun y m₂ z₂ hz₂ ⟨⟨_, h₂⟩, dp⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure fun _ => .inl
  · exact Gives.pure fun _ => .inl
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨l3, rfl, p1, p2, p3⟩ := path_load io hG (ok.after hG) (by rw [Task.after_new]; exact hb.new) pt
  exact phases_ruleS (b := ⟨t, key, h', l, κ.revealed⟩) hG ⟨⟨_, _, ht⟩, ⟨ok, io⟩, rfl, hI, wd _ rfl, long, l3⟩ _ n hz₂
    ⟨p1, p2, fun τ => .inr (congrFun p3 τ)⟩ ⟨th, (dp _ rfl rfl).2⟩ (h₃ rfl).2
theorem life_ruleS (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {M m} {z : St (later G g)}, Reached g z → (∀ e ∈ p.disputes, #e ≤ 2) →
    Gives (strict G g) (lifetime key K n p M) m z fun y m' z' => GrownS key M y.2 m' z' := by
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
    refine Gives.bind (((batch_ruleS hG hz₁ (by rw [kp]; simp) ⟨j, wb.subset hj, hC⟩ _ _).and
      (gives_of_always (batch_good _ _ _ _ _ _) _ _)).both reached_steady hz₁ fun ⟨⟨y, signed⟩, M₂⟩ m₂ z₂ hz₂ ⟨gr, good⟩ => Gives.bind ?_)
    have hp'' : ∀ e ∈ (if signed = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by split_ifs <;> exact hp'
    refine ((ih hz₂ (by cases y; exacts [hp'', Find.note_pairs _ _ _ _ hp'' (good _ rfl)])).and (Q' := fun _ m' z' => GrownS key M M₂ m' z')
      (gives_all fun v => gives_all fun hv => ?_)).mono fun r m₃ z₃ h => Gives.pure fun v hv => (h.1 v hv).elim (h.2 v) .inr
    rcases gr v hv with e | ⟨b, hb, k, hs⟩
    · exact gives_any.mono fun _ _ _ _ => .inl e
    · exact (k.carry hG hz₂ fun _ _ _ _ _ _ P => Calm.Leaves.life _ _ _ _ _).mono fun _ _ _ h => .inr ⟨b, hb, h, hs⟩
theorem beside_short (hG : G.Ok) (B : Cheaters G) (n : ℕ) (N) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (beside B n N ()) (.empty, GameState.init.2, false)).support,
    ∀ v ∈ r.1.2.short, ∃ (b : BatchSeen G) (m : CoordRuns G), b.key = r.1.1.1 ∧ KeptS b v.1 m r.2 ∧ v.2 ∈ (fixed g (validSignatures v.1)).support := by
  intro r hr
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y m' z' => GrownS y.1 { limit := N } y.2.2 m' z' :=
    Gives.bind (Gives.hear fun a z hf => Gives.bind ((life_ruleS hG a.key _ n (reached_steady.free hf start) fun _ h => by cases h).mono fun _ _ _ h => Gives.pure h))
  intro v hv
  obtain ⟨b, hb, k⟩ := (Wp.sound B rule B.first y hy v hv).resolve_left nofun
  exact ⟨b, _, hb, k⟩
end MoulinHelped.Fallback.Calm
