import MoulinMajority.Proof.Findings.FamilyNeeds
import MoulinMajority.Proof.Findings.FamilyRules
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles}

def RestInv (t : Task G) (c : Party G → ℕ) (k : ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  z.1.Sane Task.plan ∧ (∀ j n, (batchRid t c).2.1 j = some (.inl n) → n ∈ m.prep) ∧
  (∀ j ∈ t.parties \ G.corrupt, k ≤ j.val → ∃ a, z.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.transcript.past = []) ∧
  ∀ j ∈ t.parties \ G.corrupt, ∀ j' ∈ t.parties \ G.corrupt, c j = c j' → j = j'

theorem look_same {z : St (later G g)} : ∀ r ∈ (step Task.plan (realMode G g) .look z).support, r.2 = z := by
  intro r hr
  rw [step_look, PMF.support_pure, Set.mem_singleton_iff] at hr
  rw [hr]

theorem reply_other (keeps : Keeps) (hρ : Fitting (G := G) Task.plan) (hG : G.Ok) {z : St (later G g)} {c' : ℕ}
    {r : Broadcast G} {p : Private G} :
    ∀ y ∈ (step Task.plan (realMode G g) (.reply c' r p) z).support, ∀ c'' ≠ c', y.2.1.runs[c'']? = z.1.runs[c'']? := by
  intro y hy c'' hne
  have hm := (keeps G Task.plan hG hρ).2.2 _ _ _ z y hy
  rcases e : z.1.runs[c']? with _ | a
  · obtain ⟨μ, hμ⟩ := hm
    have h0 : z.1.hears c' r p = none := by simp [World.hears, e]
    rw [answer_reply_none Task.plan μ z.1 h0] at hμ
    have h2 := congrArg Prod.snd hμ
    simp only at h2
    rw [← h2]
    rfl
  · rcases Stop.moves_reply_runs e hm with h | ⟨x, hx, -⟩
    · rw [h]
    · rw [hx, List.getElem?_set_ne (Ne.symm hne)]

theorem RestInv.succ {t : Task G} {c : Party G → ℕ} {k : ℕ} {m : CoordRuns G} {z : St (later G g)} (h : RestInv t c k m z) :
    RestInv t c (k + 1) m z := ⟨h.1, h.2.1, fun j hj hk => h.2.2.1 j hj (by omega), h.2.2.2⟩
theorem RestInv.state {t : Task G} {c : Party G → ℕ} {k : ℕ} {m : CoordRuns G} {z z' : St (later G g)} (h : RestInv t c k m z)
    (e : z'.1 = z.1) : RestInv t c k m z' := by
  unfold RestInv; rw [e]; exact h
theorem RestInv.grow {t : Task G} {c : Party G → ℕ} {k : ℕ} {m m' : CoordRuns G} {z : St (later G g)} (h : RestInv t c k m z)
    (e : ∀ n ∈ m.prep, n ∈ m'.prep) : RestInv t c k m' z :=
  ⟨h.1, fun j n hn => e n (h.2.1 j n hn), h.2.2.1, h.2.2.2⟩
theorem RestInv.reply (keeps : Keeps) (hρ : Fitting (G := G) Task.plan) (hG : G.Ok) {t : Task G} {c : Party G → ℕ}
    {m : CoordRuns G} {z : St (later G g)} {j : Party G} (h : RestInv t c j m z) (hj : j ∈ t.parties \ G.corrupt) {r : Broadcast G}
    {p : Private G} : ∀ y ∈ (step Task.plan (realMode G g) (.reply (c j) r p) z).support, RestInv t c (j + 1) m y.2 := by
  intro y hy
  have hK := keeps G Task.plan hG hρ
  refine ⟨hK.2.1 _ z.1 (y.1, y.2.1) h.1 (hK.2.2 _ _ _ z y hy), h.2.1, fun j' hj' hk => ?_, h.2.2.2⟩
  have hne : c j' ≠ c j := fun e => by
    have := h.2.2.2 j' hj' j hj e
    subst this
    omega
  rw [reply_other keeps hρ hG y hy (c j') hne]
  exact h.2.2.1 j' hj' (by omega)

theorem lookup_grows (keeps : Keeps) (hρ : Fitting (G := G) Task.plan) (hG : G.Ok) {I : SessionId G} {x : Move G}
    {z : St (later G g)} (hz : z.1.Sane Task.plan) (hl : (z.1.tables.lookup I).isSome) :
    ∀ y ∈ (step Task.plan (realMode G g) x z).support, (y.2.1.tables.lookup I).isSome := by
  intro y hy
  obtain ⟨m', hm⟩ := (grows_move hG hρ hz ((keeps G Task.plan hG hρ).2.2 _ _ x z y hy)).tables
  rw [← hm]
  exact Stop.lookup_isSome_append hl

theorem member_three (S : Finset (Party G)) (key : KeyInfo) (K : Size) (i : Party G) :
    ∃ K0, (Task.plan (.batch S key K)).party (.batch S key K) i = .send {} K0 ∧ ∀ r l, ∃ K',
      K0 r l = .send (dealSent (.batch S key K) i) K' ∧ ∀ r' l', ∃ s k, K' r' l' = .send s k := by
  obtain ⟨K0, h0, h1⟩ := member_first (.batch S key K : Task G) i
  refine ⟨K0, h0, fun r l => ?_⟩
  obtain ⟨K', h2⟩ := h1 r l
  refine ⟨K', h2, fun r' l' => ?_⟩
  obtain ⟨s, k, e, -⟩ := member_short (P := Task.plan (.batch S key K)) (t := (.batch S key K : Task G)) (i := i)
    (γ := [(r, l), (r', l')]) le_rfl
  rw [h0, PartySteps.after_fly_cons, h2, PartySteps.after_fly_cons, PartySteps.after_nil] at e
  exact ⟨s, k, e⟩

theorem preWRest_of (keeps : Keeps) (planned : Planned) : PreWRest := by
  intro G g S i key K p₁ h₁ v₁ c m₁ z₁ hG hz ht hpre hfs
  have hρ := planned G hG
  obtain ⟨hlen, hp1, hnon, hridb, -⟩ := hpre
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, h₁.gots = [g₁] := by
    unfold RoundLog.gots
    rcases hf : h₁.rounds with _ | ⟨y, _ | ⟨y', l⟩⟩
    · simp [hf] at hlen
    · exact ⟨_, rfl⟩
    · simp [hf] at hlen
  obtain ⟨K0, hK0, hK1⟩ := member_three S.toFinset key K i
  obtain ⟨K', hK', hK3⟩ := hK1 g₁.1 g₁.2
  have hp : p₁ = .send (dealSent (batchTask S key K) i) K' := by
    rw [hp1, hg₁, hK0]
    show (K0 g₁.1 g₁.2).after [] = _
    rw [PartySteps.after_nil]
    exact hK'
  subst hp
  simp only [earlyTo, hlen, show ¬ (1 = 2) by decide, if_false]
  set t := batchTask S key K with ht_def
  set I := batchRid t c with hI_def
  let Ipre : ℕ → CoordRuns G → St (later G g) → Prop := fun k m z => RestInv t c k m z ∧ z.1.tables.lookup I = none
  let Ipost : ℕ → CoordRuns G → St (later G g) → Prop := fun k m z => RestInv t c k m z ∧ (z.1.tables.lookup I).isSome
  have hz₁ : z₁.1.Sane Task.plan := reaches_sane keeps planned hG hz
  show PG g I (gather t v₁ (decide (1 = 0)) (h₁.hand t v₁ c) >>= _) m₁ z₁ (fun _ _ _ => True) (fun _ _ _ => True)
  refine PG.bind ?_
  unfold gather
  refine PG.bind (PG.mono (PG.each (Ipre := Ipre) (Ipost := Ipost) G.n _ 0 m₁ z₁ ?tp ?ts ?h0) (fun y m' z' hy => ?cpre)
    (fun y m' z' hy => ?cpost))
  case h0 =>
    exact ⟨⟨hz₁, hfs.2.1, fun j hj _ => hfs.2.2.1 j hj, hfs.2.2.2⟩, hfs.1⟩
  case cpre =>
    refine PG.bind (PG.hear ⟨hy.1.1, hy.1.2.1, hy.2⟩ fun a z'' _ => ?_)
    refine PG.bind (PG.modify (PG.pure ?_))
    dsimp only
    simp only [show ¬ ((1 : ℕ) = 0) by decide, if_false]
    split_ifs with hs
    · exact PG.pure trivial
    · simp only [RoundLog.bound, hlen, if_true]
      refine PG.bind (PG.drawn_supp fun h' hh' => ?_)
      have hfl : h'.rounds = h₁.rounds := by
        obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh'
        rfl
      simp only [RoundLog.further, show ¬ (1 = 6) by decide, show ¬ (3 ≤ 1) by decide, and_false, if_false]
      refine PG.bind (PG.pure ?_)
      simp only [show ¬ (1 = 3) by decide, show ¬ (1 = 2) by decide, false_and, or_self, if_false]
      obtain ⟨s₂, k₂, hk⟩ := hK3 (RoundLog.reply t h' a (bodies fun j => if j ∈ a.mute then Response.quiet else if j ∈ G.corrupt then a.said j
        else (y j).1) {} 1).broadcast (RoundLog.reply t h' a (bodies fun j => if j ∈ a.mute then Response.quiet else if j ∈ G.corrupt then a.said j
        else (y j).1) {} 1).broadcast.list
      rw [hk]
      simp only [earlyTo, RoundLog.push, List.length_append, hfl, hlen, List.length_singleton, if_true]
      exact PG.pure trivial
  case cpost =>
    refine SG.bind (SG.hear ⟨hy.1.1, hy.2, hy.1.2.1⟩ fun a z'' _ => ?_)
    refine SG.bind (SG.modify (SG.pure ?_))
    dsimp only
    simp only [show ¬ ((1 : ℕ) = 0) by decide, if_false]
    split_ifs with hs
    · exact SG.pure trivial
    · simp only [RoundLog.bound, hlen, if_true]
      refine SG.bind (SG.drawn_supp fun h' hh' => ?_)
      have hfl : h'.rounds = h₁.rounds := by
        obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh'
        rfl
      simp only [RoundLog.further, show ¬ (1 = 6) by decide, show ¬ (3 ≤ 1) by decide, and_false, if_false]
      refine SG.bind (SG.pure ?_)
      simp only [show ¬ (1 = 3) by decide, show ¬ (1 = 2) by decide, false_and, or_self, if_false]
      obtain ⟨s₂, k₂, hk⟩ := hK3 (RoundLog.reply t h' a (bodies fun j => if j ∈ a.mute then Response.quiet else if j ∈ G.corrupt then a.said j
        else (y j).1) {} 1).broadcast (RoundLog.reply t h' a (bodies fun j => if j ∈ a.mute then Response.quiet else if j ∈ G.corrupt then a.said j
        else (y j).1) {} 1).broadcast.list
      rw [hk]
      simp only [earlyTo, RoundLog.push, List.length_append, hfl, hlen, List.length_singleton, if_true]
      exact SG.pure trivial
  case ts =>
    intro j m z hj
    simp only [Nat.zero_add] at hj ⊢
    split_ifs with hjh
    · refine SG.bind (SG.move trivial fun r hr => ?_)
      rw [look_same r hr]
      refine SG.bind (SG.move trivial fun r₂ hr₂ => ?_)
      have e₂ := after_world hr₂
      simp only [RoundLog.hand, hlen, show ¬ (1 = 0) by decide, if_false]
      have hj₂ : Ipost j m r₂.2 := ⟨hj.1.state e₂, by rw [e₂]; exact hj.2⟩
      refine SG.bind (SG.move (fun a ha _ => ?_) fun r₃ hr₃ => ?_)
      · obtain ⟨a', ha', -, -, h0⟩ := hj₂.1.2.2.1 j hjh le_rfl
        rw [ha'] at ha
        cases ha
        exact ⟨h0, hj₂.2⟩
      have hj₃ : Ipost (j + 1) m r₃.2 := ⟨hj₂.1.reply keeps hρ hG hjh r₃ hr₃,
        lookup_grows keeps hρ hG hj₂.1.1 hj₂.2 r₃ hr₃⟩
      refine SG.bind (SG.move trivial fun r₄ hr₄ => ?_)
      rw [look_same r₄ hr₄]
      refine SG.bind (SG.move trivial fun r₅ hr₅ => ?_)
      have e₅ := after_world hr₅
      refine SG.bind (SG.modify (SG.pure ?_))
      exact ⟨(hj₃.1.state e₅).grow fun n hn => List.mem_append_left _ hn, by rw [e₅]; exact hj₃.2⟩
    · exact SG.pure ⟨hj.1.succ, hj.2⟩
  case tp =>
    intro j m z hj
    simp only [Nat.zero_add] at hj ⊢
    split_ifs with hjh
    · refine PG.bind (PG.move_keep fun r hr => ?_)
      rw [look_same r hr]
      refine ⟨hj.2, ?_⟩
      refine PG.bind (PG.move_keep fun r₂ hr₂ => ?_)
      have e₂ := after_world hr₂
      refine ⟨by rw [e₂]; exact hj.2, ?_⟩
      simp only [RoundLog.hand, hlen, show ¬ (1 = 0) by decide, if_false]
      have hj₂ : Ipre j m r₂.2 := ⟨hj.1.state e₂, by rw [e₂]; exact hj.2⟩
      obtain ⟨a, ha, hseat, htask, h0⟩ := hj₂.1.2.2.1 j hjh le_rfl
      have hrid : (⟨a.transcript.task, v₁.broadcast :: a.transcript.past⟩ : Transcript G).sid = some I := by
        rw [h0, htask]
        simp only [Transcript.sid, List.getLast?_singleton, Option.map_some, hnon, hridb, hI_def, batchRid]
      refine PG.bind ?_
      rcases hh : r₂.2.1.hears (c j) v₁.broadcast (v₁.priv j) with _ | (w | kk)
      · refine PG.move_keep fun y hy => ?_
        have htab : y.2.1.tables = r₂.2.1.tables := by
          rcases Stop.moves_tables ((keeps G Task.plan hG hρ).2.2 _ _ _ r₂.2 y hy) with h | ⟨c', r', p', a', kk, I', T, e, hc', hh', -, -, -⟩
          · exact h
          · cases e
            rw [hh] at hh'
            cases hh'
        refine ⟨by rw [htab]; exact hj₂.2, ?_⟩
        have hj₃ : Ipre (j + 1) m y.2 := ⟨hj₂.1.reply keeps hρ hG hjh y hy, by rw [htab]; exact hj₂.2⟩
        refine PG.bind (PG.move_keep fun r₄ hr₄ => ?_)
        rw [look_same r₄ hr₄]
        refine ⟨hj₃.2, ?_⟩
        refine PG.bind (PG.move_keep fun r₅ hr₅ => ?_)
        have e₅ := after_world hr₅
        refine ⟨by rw [e₅]; exact hj₃.2, ?_⟩
        refine PG.bind (PG.modify (PG.pure ?_))
        exact ⟨(hj₃.1.state e₅).grow fun n hn => List.mem_append_left _ hn, by rw [e₅]; exact hj₃.2⟩
      · refine PG.move_keep fun y hy => ?_
        have htab : y.2.1.tables = r₂.2.1.tables := by
          rcases Stop.moves_tables ((keeps G Task.plan hG hρ).2.2 _ _ _ r₂.2 y hy) with h | ⟨c', r', p', a', kk, I', T, e, hc', hh', -, -, -⟩
          · exact h
          · cases e
            rw [hh] at hh'
            cases hh'
        refine ⟨by rw [htab]; exact hj₂.2, ?_⟩
        have hj₃ : Ipre (j + 1) m y.2 := ⟨hj₂.1.reply keeps hρ hG hjh y hy, by rw [htab]; exact hj₂.2⟩
        refine PG.bind (PG.move_keep fun r₄ hr₄ => ?_)
        rw [look_same r₄ hr₄]
        refine ⟨hj₃.2, ?_⟩
        refine PG.bind (PG.move_keep fun r₅ hr₅ => ?_)
        have e₅ := after_world hr₅
        refine ⟨by rw [e₅]; exact hj₃.2, ?_⟩
        refine PG.bind (PG.modify (PG.pure ?_))
        exact ⟨(hj₃.1.state e₅).grow fun n hn => List.mem_append_left _ hn, by rw [e₅]; exact hj₃.2⟩
      · obtain ⟨K'', rfl⟩ := first_reply hj₂.1.1 ha h0 hh
        refine PG.move_draw ha h0 hh hrid fun T => ?_
        have hmem : (saidDraw r₂.2.1 a v₁.broadcast (v₁.priv j) I T,
            afterDraw r₂.2.1 (c j) a v₁.broadcast (v₁.priv j) I K'' T, r₂.2.2) ∈
            (step Task.plan (realMode G g) (.reply (c j) v₁.broadcast (v₁.priv j)) r₂.2).support := by
          rw [law_draw_real ha h0 hh hrid hj₂.2, PMF.mem_support_map_iff]
          exact ⟨T, by simp [unif], rfl⟩
        have hj₃ : Ipost (j + 1) m (afterDraw r₂.2.1 (c j) a v₁.broadcast (v₁.priv j) I K'' T, r₂.2.2) :=
          ⟨hj₂.1.reply keeps hρ hG hjh _ hmem, by simp [afterDraw, World.flown]⟩
        refine SG.bind (SG.move trivial fun r₄ hr₄ => ?_)
        rw [look_same r₄ hr₄]
        refine SG.bind (SG.move trivial fun r₅ hr₅ => ?_)
        have e₅ := after_world hr₅
        refine SG.bind (SG.modify (SG.pure ?_))
        exact ⟨(hj₃.1.state e₅).grow fun n hn => List.mem_append_left _ hn, by rw [e₅]; exact hj₃.2⟩
    · exact PG.pure ⟨hj.1.succ, hj.2⟩

end MoulinMajority.Find
