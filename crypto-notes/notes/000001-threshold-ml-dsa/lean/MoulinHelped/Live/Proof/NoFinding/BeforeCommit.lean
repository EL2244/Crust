import MoulinHelped.Live.Proof.NoFinding.Blame
import MoulinHelped.Live.Proof.NoFinding.Says
import MoulinHelped.Proof.Blame.Early
import MoulinHelped.Proof.Blame.Glob
import MoulinHelped.Proof.Findings.AuditRunWalk
open MoulinMajority
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {t : Task G} {h : RoundLog G} {c : Party G → ℕ}
  {s₀ s s' : FaithfulState G} {i : Party G} {α : Type}

theorem GivesF.any {p : Coordinator G α} : GivesF g D p m z s fun _ _ _ _ => True :=
  GivesF.of (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => trivial)

theorem bound_F {a : CorruptReply G} {Q : RoundLog G → CoordRuns G → St (later G g) → FaithfulState G → Prop}
    (hQ : ∀ h₁ : RoundLog G, h₁.rounds = h.rounds → (h.rounds.length = 1 → h₁.streams = a.streams) → (h.rounds.length ≠ 1 → h₁ = h) → Q h₁ m z s) :
    GivesF g D (h.bound t a) m z s Q := by
  unfold RoundLog.bound
  split_ifs with e
  · intro h₁ hh
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh
    exact hQ _ rfl (fun _ => rfl) fun n => absurd e n
  · exact hQ h rfl (fun e' => absurd e' e) fun _ => rfl
theorem alone_further {key v b n} : Alone (h.further t key v c b n) := by
  unfold RoundLog.further
  split_ifs
  · exact (Alone.oracles _).map _
  · exact .pure _
  · exact .pure _
  · rcases n with _ | _ | _ | _ | n
    exacts [.pure _, .pure _, .drawn _, (Alone.oracles _).map _, .pure _]
theorem further_aud (hb : Opens t) {key v b n} : Gives (strict G g) (h.further t key v c b n) m z fun r _ _ =>
    n = 2 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates := by
  by_cases e : n = 2
  · subst e
    simp only [RoundLog.further, show ¬ ((2 : ℕ) = 6) from by decide, show ¬ (3 ≤ (2 : ℕ)) from by decide, and_false, if_false]
    show Gives _ (drawn (Find.rowDraw t)) _ _ _
    exact fun r hr _ => Find.rowDraw_aud t hb.tries_le r hr
  · exact Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ e' => absurd e' e
theorem further_F (hb : Opens t) {key v b n} {Q : Broadcast G → CoordRuns G → St (later G g) → FaithfulState G → Prop} (hQ : ∀ r z', z'.1 = z.1 →
    (n = 0 → r.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) → (t.slots ≠ 0 → n = 10 → r.word = h.clear t b) →
    (n = 2 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) → Q r m z' s) : GivesF g D (h.further t key v c b n) m z s Q :=
  (GivesF.alone alone_further ((further_rule (Q := fun r m' z' => m' = m ∧ z'.1 = z.1 ∧
      (n = 0 → r.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) ∧ (t.slots ≠ 0 → n = 10 → r.word = h.clear t b))
    fun _ _ e h1 h2 => ⟨rfl, e, h1, h2⟩).and (further_aud hb))).mono fun r _ z' _ ⟨⟨⟨e₁, e₂, h1, h2⟩, h3⟩, e₃⟩ => by
      subst e₁ e₃; exact hQ r z' e₂ h1 h2 h3

theorem follows_nil (hv : s₀.views = none) : Follows t s₀ {} s₀ :=
  ⟨by rw [if_pos rfl, ← hv], nofun, nofun, nofun, nofun, nofun⟩
theorem reply_parts (a : CorruptReply G) (b r n) : let v := h.reply t a b r n
    v.said = (fun _ => .quiet) ∧ (v.dither = fun i => if i ∈ G.corrupt then h.dither i else 0) ∧ v.broadcast.audited = r.audited ∧
      ∀ j, (v.priv j).named = (fun i => if i ∈ G.corrupt then some (a.streams j i) else none) ∧ (v.priv j).spoiled = {i ∈ G.corrupt | j ∈ a.spoil i} := by
  unfold RoundLog.reply
  split_ifs <;> exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Follows.push (hG : G.Ok) (hb : Opens t) (hf : Follows t s₀ h s) (ht : s₀.t = t)
    (fly : ∃ f k, (t.plan.party t i).after h.gots = .send f k) {w x : Party G → Response G} (eT : h.rounds ≠ [] → s'.T = s.T)
    (es : s' = { s₀ with T := s'.T, views := some (views h) }) (ew : w = fun j => firstMessage (s'.holds (views h) j) (s'.stepsAfter (views h) j))
    (ex : ∀ j ∈ G.corrupt, x j = w j) {h₁ : RoundLog G} (e₁ : h₁.rounds = h.rounds) {key pool σ}
    (k₁ : h.rounds.length = 1 → h₁.streams = (D.act w s'.T key pool σ).streams) (k₂ : h.rounds.length ≠ 1 → h₁ = h) {r : Broadcast G}
    (aud : h.rounds.length = 2 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) :
    Follows t s₀ (h₁.push (bodies x) (h₁.reply t (D.act w s'.T key pool σ) (bodies x) r h.rounds.length)) s' := by
  obtain ⟨p1, p2, p3, p4⟩ := reply_parts (t := t) (h := h₁) (D.act w s'.T key pool σ) (bodies x) r h.rounds.length
  generalize h₁.reply t (D.act w s'.T key pool σ) (bodies x) r h.rounds.length = v' at p1 p2 p3 p4 ⊢
  have ef : (h₁.push (bodies x) v').rounds = h.rounds ++ [(bodies x, v')] := by rw [RoundLog.push, e₁]
  have ev : views (h₁.push (bodies x) v') = views h ++ [v'] := by simp [views, ef]
  have lv : (views h).length = h.rounds.length := by simp [views]
  have t' : s'.t = t := by rw [es]; exact ht
  have cases' {n y} (hy : (h₁.push (bodies x) v').rounds[n]? = some y) :
      h.rounds[n]? = some y ∧ h.rounds ≠ [] ∧ n < h.rounds.length ∨ n = h.rounds.length ∧ y = (bodies x, v') := by
    rw [ef] at hy
    rcases Nat.lt_or_ge n h.rounds.length with hn | hn
    · rw [List.getElem?_append_left hn] at hy
      exact .inl ⟨hy, List.ne_nil_of_length_pos (by omega), hn⟩
    · have hn' : n < h.rounds.length + 1 := by simpa using (List.getElem?_eq_some_iff.1 hy).1
      obtain rfl : n = h.rounds.length := by omega
      rw [List.getElem?_concat_length] at hy
      exact .inr ⟨rfl, (Option.some.inj hy).symm⟩
  refine ⟨?_, fun y hy => ?_, fun n y hy j hj => ?_, fun y hy j i' hi' => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [if_neg (by simp [ef]), ev, List.dropLast_concat]; exact es
  · rw [ef, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hf.plain y hy
    · exact ⟨p1, fun j => (p4 j).2.trans (by simp [Driver.act])⟩
  · rcases cases' hy with ⟨hy', ne, hn⟩ | ⟨rfl, rfl⟩
    · obtain ⟨f, k, a1, a2⟩ := hf.sent n y hy' j hj
      rw [ev, List.take_append_of_le_length (by omega)]
      refine ⟨f, k, ?_, ?_⟩
      · simpa only [FaithfulState.stepsAfter, t', hf.task ht] using a1
      · simpa only [FaithfulState.holds, t', hf.task ht, eT ne] using a2
    · rw [ev, ← lv, List.take_left']
      swap
      · rfl
      obtain ⟨f, k, a1⟩ := fly_all hG hb fly j
      rw [← next_views t'] at a1
      refine ⟨f, k, a1, ?_⟩
      show (x j).body = _
      rw [ex j (mem_inter.1 hj).2, ew]
      simp only [a1, firstMessage, Response.body]
  · rcases cases' hy with ⟨hy', ne, -⟩ | ⟨-, rfl⟩
    · rw [eT ne]; exact hf.named y hy' j i' hi'
    · exact (congrFun (p4 j).1 i').trans (if_pos hi')
  · rcases cases' hy with ⟨hy', ne, hn⟩ | ⟨e, rfl⟩
    · rw [eT ne, k₂ (by omega)]; exact hf.bound y hy'
    · exact ⟨k₁ e.symm, fun j hj => (congrFun p2 j).trans (if_pos hj)⟩
  · rcases cases' hy with ⟨hy', -⟩ | ⟨e, rfl⟩
    · exact hf.drawn y hy'
    · dsimp only; rw [p3]; exact aud e.symm

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem ending_F (hb : t.Batch) (hz : z.1.Sane Task.plan) (tied : Tied t h c m z.1) (hf : Follows t s₀ h s) (hp : s₀.phase = .early i)
    (ht : s₀.t = t) (three : 3 ≤ h.rounds.length) (open' : t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ)))
    (few : t.slots ≠ 0 → h.rounds.length ≤ 17) : GivesF g D (h.discloseAndReplay t c) m z s fun y _ _ s' =>
      y = {} ∧ ∃ T l, s' = FaithfulState.batchOver { s₀ with T := T, views := l } (some {}) := by
  have ho : Opens t := ⟨hb.1, hb.new⟩
  have hc := cleanRule G t h c m z.1 s₀ s hG hρ ho hz ht tied hf three
  rw [ending_eq]
  refine GivesF.bind (((GivesF.of (showStep' G _ _ t m z hG hρ hb hz h c tied (by omega) open' few)).and
    (GivesF.gathered fun j => Alone.move _)).mono fun y m' z' s' ⟨⟨_, said, hd, hp'⟩, ga⟩ => GivesF.pure ?_)
  have hon (j) (hj : j ∈ t.parties \ G.corrupt) : y.2.1 j = shows h c z.1 s j := by
    obtain ⟨a, ha, e⟩ := hp' j hj
    rw [ga.said hd (mem_sdiff.1 hj).2, e, shows, if_neg (mem_sdiff.1 hj).2, show z.1.runs[c j]? = some a from ha]
    rfl
  obtain ⟨w, hsay, -, ew⟩ := ga
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  have ne : h.rounds ≠ [] := tied.some
  obtain ⟨e1, e2⟩ := says_stop (i := i) (l := (views h).dropLast) (by rw [hf.same]; exact hp) (by rw [hf.same]; exact if_neg ne)
    (by
      obtain ⟨k, d, e⟩ := hc.shown j₀ (mem_sdiff.1 hj₀).1
      exact ⟨j₀, k, d, (if_pos hj₀).trans ((hon j₀ hj₀).trans e)⟩) hsay
  have all (j) (hj : j ∈ t.parties) : y.2.1 j = shows h c z.1 s j := by
    by_cases hC : j ∈ G.corrupt
    · obtain ⟨y₁, hy₁⟩ : ∃ y₁, h.rounds[1]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have e3 : (views h).dropLast[1]? = some y₁.2 := by
        rw [List.getElem?_dropLast, if_pos (by simp [views]; omega), views, List.getElem?_map, hy₁]; rfl
      rw [ew j hC, e1, shows, if_pos hC]
      simp only [FaithfulState.holds, e3, Option.elim, (hf.bound y₁ hy₁).2 j hC]
    · exact hon j (mem_sdiff.2 ⟨hj, hC⟩)
  have hc' := clean_congr hc all
  refine ⟨by rw [if_neg (taken_shown hc'.shown), verdict_clean hc' (by omega)], s.T, _, e2.trans (by rw [← hf.same])⟩

theorem early_F (hb : Opens t) (key : KeyInfo) (hi : i ∈ t.holders) (hp : s₀.phase = .early i) (ht : s₀.t = t) (p : PreCommit G (PrepResult G)) :
    ∀ (h : RoundLog G) c m (z : St (later G g)) s, z.1.Sane Task.plan → p = (t.plan.party t i).after h.gots →
      (h.rounds = [] ∨ Tied t h c m z.1) → Follows t s₀ h s →
    GivesF g D (coordBeforeCommit t key p h h.last c) m z s fun y m' z' s => match y with
      | .inl y => t.Batch → m'.missed ⊆ G.corrupt → y = {} ∧ ∃ T l, s = FaithfulState.batchOver { s₀ with T := T, views := l } (some {})
      | .inr (κ, h, c) => Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ ∧ Follows t s₀ h s := by
  induction p with
  | ask x k => exact x.elim
  | done κ =>
    intro h c m z s _ e tied hf
    refine GivesF.pure ⟨tied.resolve_left fun e' => ?_, e.symm, hf⟩
    simp only [RoundLog.gots, e', List.map_nil, PartySteps.after_nil] at e
    cases e
  | fail =>
    intro h c m z s hz e tied hf
    by_cases hB : t.Batch
    swap
    · exact GivesF.map (GivesF.any.mono fun _ _ _ _ _ b => absurd b hB)
    suffices x : Tied t h c m z.1 ∧ 3 ≤ h.rounds.length ∧
        (t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ))) ∧ (t.slots ≠ 0 → h.rounds.length ≤ 17) from
      GivesF.map ((ending_F hG hρ hB hz x.1 hf hp ht x.2.1 x.2.2.1 x.2.2.2).mono fun _ _ _ _ h _ _ => h)
    by_cases hk : t.slots = 0
    swap
    · have ok : Ok t := ⟨hG, hb.1, hk⟩
      have hgots : h.gots = heardOf (h.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
      rw [hgots] at e
      have go : ¬ Goes t (Call.replyOf (h.rounds.map (·.2.broadcast))) (min h.rounds.length 17) := by
        rcases Call.stage_cases stages ok t.plan i (h.rounds.map (·.2.broadcast)) with ⟨-, -, k', c'⟩ | ⟨-, -, c'⟩ | ⟨b', -⟩
        · rw [← e] at c'; cases c'
        · rw [← e, if_pos hi] at c'; cases c'
        · simpa using b'
      have three : 3 ≤ h.rounds.length := by
        by_contra hn
        exact go (Call.goes_short (by omega))
      have tied := tied.resolve_left fun e' => by simp [e'] at three
      refine ⟨tied, three, fun hk' => absurd hk' hk, fun _ => ?_⟩
      by_contra hn
      obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
      obtain ⟨j, hj⟩ := honest_nonempty hG hb.1
      obtain ⟨-, -, -, -, -, -, go', -⟩ := Name.waits_run ok hz e' (tied.runs j hj)
      have len : h.rounds.length = l.length + 1 := by simp [e']
      have g17 := go'.mono (show 17 ≤ l.length by omega)
      rw [Name.digest_reply e'] at g17
      rw [min_eq_right (by omega)] at go
      refine go ((goes_congr fun n hn => ?_).1 g17)
      rw [e', List.map_append, List.map_singleton,
        Call.replyOf_append (l := l.map (·.2.broadcast)) (n := n) (r := y.2.broadcast) (by simp; omega) (by simp; omega)]
    have st := (member_fail hk).1 e.symm
    have three : 3 ≤ h.rounds.length := by
      by_contra hn
      obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
      cases st.symm.trans hσ
    have tied := tied.resolve_left fun e' => by simp [e'] at three
    refine ⟨tied, three, fun _ echo κ hl => ?_, fun hk' => absurd hk hk'⟩
    obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
    rw [(digest_gots (t := t) e').2.2.1, (digest_gots e').1, (stage_lock hl).2] at st
    cases st
  | send f k ih =>
    intro h c m z s hz e tied hf
    have fly : ∃ f k, (t.plan.party t i).after h.gots = .send f k := ⟨f, k, e.symm⟩
    have al (j) : Alone (h.hand t h.last c j) := by unfold RoundLog.hand; split_ifs <;> exact Alone.move _
    have cl (j) : Clear g (h.hand t h.last c j) := by
      unfold RoundLog.hand
      split_ifs with e0
      · exact clear_start hG hρ
      · obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left fun e' : h.rounds = [] => e0 (by rw [e']; rfl)
        exact clear_reply hG hρ (by rw [(digest_gots (t := t) e').2.2.2]; exact (hf.plain y (by simp [e'])).2 j)
    rw [early_fly_eq]
    refine GivesF.bind (((GivesF.of (hand_rule_o hG hρ hb hz tied fly)).and (GivesF.unblamed al cl)).both (sane_steady hG hρ) hz
      fun y m₁ z₁ s₁ hz₁ ⟨⟨_, h1, h2⟩, ⟨w, hsay, ea, ex⟩, clear⟩ => ?_)
    dsimp only at h2 ⊢
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c' at h2 ⊢
    obtain ⟨eT, es, ew⟩ := says_hand hf hp ht fly (fun j k d => by
      split_ifs with hj
      exacts [not_shown h1 hj k d, nofun]) hsay
    have t₁ : s₁.t = t := by rw [es]; exact ht
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]
      refine GivesF.pure fun _ hm => absurd hs (taken_quiet h1 hm (fun j hj => ?_) clear)
      obtain ⟨f', k', a1⟩ := fly_all hG hb fly j
      rw [ex j (mem_inter.1 hj).2, ew]
      simp only [next_views t₁, a1, firstMessage]
      exact ⟨_, rfl⟩
    rw [if_neg hs]
    refine GivesF.bind (bound_F fun h₁ e₁ k₁ k₂ => GivesF.bind (further_F hb fun r z₂ e₂ nn ww aud => ?_))
    have hf' : Follows t s₀ (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)) s₁ := by
      rw [ea] at k₁ ⊢
      exact hf.push hG hb ht fly eT es ew ex e₁ k₁ k₂ aud
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) fun h0 => by rw [reply_r]; exact nn h0
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by
      simp [RoundLog.gots, ef]
    rw [← e₂] at hz₁ tied'
    split_ifs with a1 a2
    · refine GivesF.pure fun hB _ => absurd ?_ a1.2
      obtain rfl := k₂ (by omega)
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, h₁.rounds[2]? = some y₂ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine audit_clean hG hB (cleanRule G t _ c' m₁ z₂.1 s₀ s₁ hG hρ hb hz₁ ht tied' hf' (by simp [ef]; omega)) a1.1 ?_
      rw [show h₁.last = y₂.2 by rw [RoundLog.last, List.getLast?_eq_getElem?, a1.1, hy₂]; rfl]
      exact (hf.drawn y₂ hy₂).2
    · by_cases hB : t.Batch
      swap
      · exact GivesF.map (GivesF.any.mono fun _ _ _ _ _ b => absurd b hB)
      have n3 : h.rounds.length ≤ 3 := by rcases a2 with a2 | a2 <;> omega
      have n2 : 2 ≤ h.rounds.length := by rcases a2 with a2 | a2 <;> omega
      refine GivesF.map ((ending_F hG hρ hB hz₁ tied' hf' hp ht (by simp [ef]; omega) (fun hk echo κ hl => ?_)
        fun _ => by simp [ef]; omega).mono fun _ _ _ _ h _ _ => h)
      have a3 : h.rounds.length = 3 := a2.elim (·.1) fun a2 =>
        absurd (fun g _ s hs => absurd hs (by omega) : h₁.SquaresOk t (bodies y.2.1)) a2.2
      have := batch_lock_long hb.2 hl
      rw [g5] at this
      simp [RoundLog.gots, a3] at this
    · have := ih _ _ _ c' m₁ z₂ s₁ hz₁ (by rw [g3, g1, g5, PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) (.inr tied') hf'
      rwa [g4] at this

omit hG hρ in
theorem earlyRule : EarlyRule := fun _ _ _ _ key _ m z s₀ hG hρ hb hi hz hp ht hv =>
  early_F hG hρ hb key hi hp ht _ {} 0 m z s₀ (glob hG hρ hz).sane (PartySteps.after_nil _).symm (.inl rfl) (follows_nil hv)
end MoulinHelped.Live
