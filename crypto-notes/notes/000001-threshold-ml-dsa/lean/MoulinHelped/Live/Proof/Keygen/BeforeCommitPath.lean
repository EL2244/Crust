import Moulin.Proof.Chain.EndAll
import MoulinHelped.Live.Proof.Keygen.BeforeCommitLaw
import MoulinHelped.Live.Proof.NoFinding.BeforeCommit
import MoulinHelped.Live.Proof.NoFinding.Lifetime
import MoulinHelped.Proof.Findings.FamilyJoin
import MoulinHelped.Proof.Findings.Mid
import MoulinHelped.Proof.Programs.All
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority MoulinHelped.Find
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {t : Task G} {h : RoundLog G} {c : Party G → ℕ}
  {s₀ s : FaithfulState G} {i : Party G} {ρ : ℕ} {w : World G}

def TableIs (I : SessionId G) (φ : Table G → Prop) (w : World G) : Prop := ∃ T, w.tables.lookup I = some T ∧ φ T
theorem tableIs_steady (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (I : SessionId G) (φ) :
    Steady (strict G g) fun z => TableIs I φ z.1 := fun x z ⟨T, h1, h2⟩ r hr => by
  refine ⟨T, ?_, h2⟩
  rcases moves_tables' (moves_of hG hρ hr) with e | ⟨I', T', n, e⟩
  · exact e ▸ h1
  · have : (I == I') = false := beq_false_of_ne fun e' => by rw [← e', h1] at n; cases n
    rw [show r.2.1.tables = _ from e, List.lookup, this]; exact h1
theorem digest_rid (tied : Tied t h c m w) (two : 2 ≤ h.rounds.length) (r0 : Rid0 h) : (h.digest t).sid = some (batchRid t c) := by
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[0]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have e : (h.digest t).past.getLast? = some y.2.broadcast := by
    rw [RoundLog.digest, List.getLast?_reverse, List.head?_map, List.head?_eq_getElem?, List.getElem?_dropLast, if_pos (by omega), hy]; rfl
  rw [Rid0, hy] at r0
  rw [Transcript.sid, e, Option.map_some, tied.nonces y hy, show y.2.broadcast.sid = _ from r0]
  rfl
theorem shown_totals (hw : w.Sane Task.plan) (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) (tied : Tied t h c m w) (hf : Follows t s₀ h s)
    (three : 3 ≤ h.rounds.length) (r0 : Rid0 h) (hA : Agree t (h.shownOwn t (shows h c w s))) :
    ∃ T, w.tables.lookup (batchRid t c) = some T ∧ totals t (h.shownOwn t (shows h c w s)) = jointTotals t s.T T := by
  have rid := digest_rid tied (by omega) r0
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, a₀, ha₀, -, d₀, -⟩ := tied.runs j₀ hj₀
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (table_of_rid hw ha₀ (d₀ ▸ rid))
  obtain ⟨y₀, hy₀⟩ : ∃ y, h.rounds[0]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have keys (j) (hj : j ∈ t.parties) : (h.shownOwn t (shows h c w s) j).streams = jointKeys s.T T j := by
    funext x
    by_cases hc : j ∈ G.corrupt
    · simp [RoundLog.shownOwn, shows, jointKeys, hc]
    have hj' := mem_sdiff.2 ⟨hj, hc⟩
    obtain ⟨-, a, ha, sa, da, -, -, nm, -⟩ := tied.runs j hj'
    simp only [RoundLog.shownOwn, shows, if_neg hc, ha, Option.elim, World.own, da, rid, Option.bind_some, hT, Option.getD_some, sa, jointKeys, hc,
      false_or, if_false]
    by_cases hx : x ∈ G.corrupt
    · rw [nm y₀ hy₀ (by omega), hf.named y₀ hy₀ j x hx, if_pos hx, if_pos hx]; rfl
    · rw [named_of (namedOk_of_tied tied (by omega)) hj' ha hx, if_neg hx, if_neg hx]; rfl
  refine ⟨T, hT, funext fun b => funext fun n => ?_⟩
  simp only [jointTotals, totals]
  rw [through_congr fun j hj => points_congr (o' := jointOwn t s.T T j) (keys j (mem_sdiff.1 (core_plain hn hj).2).1) fun x hx => ?_]
  rw [hA.handed b x (dealers_old t x hx) j (mem_sdiff.1 (core_plain hn hj).2).1]
  exact congrFun (entry_keys (keys x (dealers_old t x hx)) b) j
theorem starts_making (r : Row) (kept e : ℕ → Affine) : Starts (keygenProgram r kept e) := by
  unfold keygenProgram
  refine starts_bind (starts_par (starts_bind ?_ _) (.inl (starts_all (by omega) fun c => starts_bind ?_ _))) _
  · unfold trits; exact starts_bind (starts_map (starts_claims _ _ _ _) _) _
  · exact starts_map (starts_claims _ _ _ _) _
theorem run_make (e : ℕ → Affine) (l : ℕ → ℕ) : ∃ c k, (Task.keygen ρ : Task G).plan.program e l = .step c k := by
  have h : (Task.keygen ρ : Task G).plan.program e l = keygenProgram (Task.keygen ρ : Task G).row (cell true) e := by simp only [Task.plan]
  have hst := starts_making (Task.keygen ρ : Task G).row (cell true) e
  rw [h]
  generalize keygenProgram (Task.keygen ρ : Task G).row (cell true) e = p at hst
  cases p with
  | step c k => exact ⟨c, k, rfl⟩
  | _ => exact hst.elim
theorem told_three (hl : 4 ≤ h.rounds.length) {f : Outgoing G (PartyState G)} (hs : h.sentOf (.keygen ρ) i 3 = some f) (o : PartyState G) : (f.body o).toCoordinator = 0 := by
  unfold RoundLog.sentOf at hs
  rcases hf : h.rounds with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, l⟩⟩⟩⟩
  · simp [hf] at hl
  · simp [hf] at hl
  · simp [hf] at hl
  · simp [hf] at hl
  rw [hf] at hs
  change (replayed (require _ >>= _) _)[0]? = some f at hs
  unfold require at hs
  split at hs
  · obtain ⟨c, k, hck⟩ := run_make (G := G) (ρ := ρ) (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n) (candidateOf (.keygen ρ) y2.2.broadcast)
    change (replayed (Plan.openings _ _ _ _ _ _ _ _ >>= _) _)[0]? = some f at hs
    exact (replayed_shows_head _ _ _ hck _ _ _ _ _ _ _ hs o).1
  · cases hs
theorem audit_make (hG : G.Ok) (ht : t = .keygen ρ) (ok : t.Ok) {r : Broadcast G} {b : Party G → Message G} (aud : #r.audited = t.audits)
    (told : ∀ j ∈ t.parties, (b j).toCoordinator = 0) : (h.audit t r b).1 = [] ∧ (h.audit t r b).2 := by
  have a0 : t.audits = 0 := by rw [ht]; rfl
  have on (j) (hj : j ∈ t.holders) : (b j).toCoordinator = curve t.f 0 (G.point j) := by rw [told j (t.holders_subset hj)]; simp [curve]
  obtain ⟨c', hc'⟩ := fit_of_curve on
  have keep : t.holders = t.parties := by rw [ht]; rfl
  have z0 : c' 0 = 0 := fit_unique (keep ▸ (point_injOn hG _).mono (coe_subset.2 ok.1)) (fun a _ => (point_le hG a).2)
    (keep ▸ by have := (f_bounds hG ok (by rw [ht]; rfl)).2; omega) hc' on 0 (Nat.zero_le _)
  refine ⟨List.filter_eq_nil_iff.2 fun j _ e => ?_, c', hc', fun g _ => by simp [a0, z0]⟩
  obtain ⟨-, x, hx, -⟩ := of_decide_eq_true e
  rw [a0, card_eq_zero] at aud
  simp [aud] at hx

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (ht : t = .keygen ρ) (ok : t.Ok) (hi : i ∈ t.parties) (hp : s₀.phase = .early i) (hs₀ : s₀.t = t)
include hG hρ ht ok hi hp hs₀
theorem early_marked (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) m (z : St (later G g)) s, z.1.Sane Task.plan →
    p = (t.plan.party t i).after h.gots → Tied t h c m z.1 → Rid0 h → Follows t s₀ h s →
    GivesF g D (coordBeforeCommit t key p h h.last c) m z s fun y m' z' _ => y.isLeft → m'.missed ⊆ G.corrupt →
      TableIs (batchRid t c) (fun T => Marked t (jointTotals t s.T T)) z'.1 := by
  have hb : Opens t := ⟨ok, by rw [ht]; rfl⟩
  have hk : t.slots = 0 := by rw [ht]; rfl
  induction p with
  | ask x k => exact x.elim
  | done κ => exact fun _ _ _ _ _ _ _ _ _ => GivesF.pure nofun
  | fail =>
    intro h m z s hz e tied r0 hf
    have st := (member_fail hk).1 e.symm
    have three : 3 ≤ h.rounds.length := by
      by_contra hn
      obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
      cases st.symm.trans hσ
    have cl := cleanRule G t h c m z.1 s₀ s hG hρ hb hz hs₀ tied hf three
    have hA := clean_agree hk cl tied.formed (by omega)
    obtain ⟨T, hT, e'⟩ := shown_totals hz hG ok hb.2 tied hf three r0 hA
    have mark : Marked t (jointTotals t s.T T) := by
      rw [← e']
      by_contra n
      have hR := clean_replies hk cl tied.formed fun y hy => by
        rw [← Task.cands_plain hk, ← Task.audits_plain hk]; exact hf.drawn y hy
      subst ht
      exact after_ne_fail _ _ (walk_make (fun _ _ => by exact planned _ ‹_›) hG ok hA hR hi n) (by rw [List.map_map]; exact e.symm)
    exact (GivesF.of (Gives.steady (tableIs_steady hG hρ _ _) ⟨T, hT, mark⟩ fun _ _ _ h => h)).mono fun _ _ _ _ h _ _ => h
  | send f k ih =>
    intro h m z s hz e tied r0 hf
    have fly : ∃ f k, (t.plan.party t i).after h.gots = .send f k := ⟨f, k, e.symm⟩
    have ne : h.rounds.length ≠ 0 := fun e0 => tied.some (List.length_eq_zero_iff.1 e0)
    have al (j) : Alone (h.hand t h.last c j) := by unfold RoundLog.hand; split_ifs <;> exact Alone.move _
    have cl (j) : Clear g (h.hand t h.last c j) := by
      unfold RoundLog.hand
      rw [if_neg ne]
      exact clear_reply hG hρ (last_clean hf tied.some j)
    rw [early_fly_eq]
    refine GivesF.bind (((GivesF.of (hand_rule_o hG hρ hb hz (.inr tied) fly)).and (GivesF.unblamed al cl)).both (sane_steady hG hρ) hz
      fun y m₁ z₁ s₁ hz₁ ⟨⟨_, h1, h2⟩, ⟨w, hsay, ea, ex⟩, clear⟩ => ?_)
    dsimp only at h2 ⊢
    rw [if_neg ne] at h2 ⊢
    obtain ⟨eT, es, ew⟩ := says_hand hf hp hs₀ fly (fun j k d => by
      split_ifs with hj
      exacts [not_shown h1 hj k d, nofun]) hsay
    have t₁ : s₁.t = t := by rw [es]; exact hs₀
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
      exact hf.push hG hb hs₀ fly eT es ew ex e₁ k₁ k₂ aud
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) fun h0 => absurd h0 ne
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    rw [← e₂] at hz₁ tied'
    have au (three : h.rounds.length = 3) : (h₁.audit t h.last.broadcast (bodies y.2.1)).1 = [] ∧ (h₁.audit t h.last.broadcast (bodies y.2.1)).2 := by
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, h.rounds[2]? = some y₂ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine audit_make hG ht ok ?_ fun j hj => ?_
      · rw [show h.last = y₂.2 by rw [RoundLog.last, List.getLast?_eq_getElem?, three, hy₂]; rfl]
        exact (hf.drawn y₂ hy₂).1
      obtain ⟨f', hf₃, y', hy', e'⟩ := (cleanRule G t _ c m₁ z₂.1 s₀ s₁ hG hρ hb hz₁ hs₀ tied' hf' (by simp [ef]; omega)).replay j hj 3
        (by omega) (by rw [ef]; simp [three])
      rw [ef, ← three, List.getElem?_concat_length] at hy'
      cases hy'
      subst ht
      exact (congrArg Message.toCoordinator e').symm.trans (told_three (by rw [ef]; simp [three]) hf₃ _)
    split_ifs with a1 a2
    · exact absurd (au a1.1).1 a1.2
    · exact a2.elim (fun a => absurd (au a.1).2 a.2) fun a => absurd (fun g _ s hs => absurd hs (by omega) : h₁.SquaresOk t (bodies y.2.1)) a.2
    · have := ih _ _ _ m₁ z₂ s₁ hz₁ (by rw [g3, g1, show (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast =
          h.gots by simp [RoundLog.gots, ef], PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) tied'
        (by rw [Rid0, ef, List.getElem?_append_left (by omega)]; exact r0) hf'
      rwa [g4, eT tied.some] at this
end MoulinHelped.Live
