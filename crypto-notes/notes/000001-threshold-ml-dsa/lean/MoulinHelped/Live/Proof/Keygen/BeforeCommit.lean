import MoulinHelped.Live.Proof.Keygen.BeforeCommitPath
import MoulinHelped.Live.Proof.Keygen.Plan
import MoulinMajority.Live.Proof.Means
import MoulinHelped.Live.Proof.NoFinding.Join
open MoulinMajority
open Common.Hop Shared.Gauss Moulin.Base
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority MoulinHelped.Find
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {α : Type}

theorem law_draw_strict {z : St (later G g)} {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {I : SessionId G}
    {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hc : z.1.runs[c]? = some a) (h0 : a.transcript.past = [])
    (hh : z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K))) (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    (hl : z.1.tables.lookup I = none) : step Task.plan (strict G g) (.reply c r p) z = (unif (Table G)).map (fun T =>
      (saidDraw z.1 a r p I T, afterDraw z.1 c a r p I K T, z.2)) := by
  refine Moulin.Base.ext_mean fun f => ?_
  have hD : ¬ Draws a := by simp [Draws, h0]
  simp only [strict, step, answer_reply Task.plan _ z.1 hc hh, World.drawn, hI, hl, Option.isSome_none, Bool.false_eq_true,
    if_false, if_neg hD, settle_fly, StateT.run_bind, StateT.run_map, StateT.run_pure, mode',
    Moulin.Base.mean_map, Moulin.Base.mean_bind', Moulin.Base.mean_pure', Moulin.Base.mean_map']
  rw [show StateT.run ((later G g).pick (unif (Table G))) z.2 = (unif (Table G)).map (·, z.2) from rfl,
    Moulin.Base.mean_map]
  rfl
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem table_chance (I : SessionId G) (φ : Table G → Prop) (P : Prog (Move G) Move.Reply α) : ∀ z : St (later G g), z.1.Sane Task.plan →
    Hop.val (step Task.plan (strict G g)) (fun _ z' => if TableIs I φ z'.1 then 1 else 0) P z ≤
      (z.1.tables.lookup I).elim (earlyChance φ) fun T => if φ T then 1 else 0 := by
  induction P with
  | ret a =>
    intro z _
    rw [Tool.Hyb.val_ret]
    split_ifs with h
    · obtain ⟨T, h1, h2⟩ := h
      rw [h1, Option.elim, if_pos h2]
    · exact zero_le
  | draw p k ih =>
    intro z hz
    rw [Tool.Hyb.val_draw]
    exact (avg_mono_supp _ fun b _ => ih b z hz).trans (Tool.Hyb.avg_const _ _).le
  | ask x k ih =>
    intro z hz
    rw [Tool.Hyb.val_ask]
    refine (avg_mono_supp _ fun r hr => ih r.1 r.2 (sane_steady hG hρ x z hz r hr)).trans ?_
    by_cases same : ∀ r ∈ (step Task.plan (strict G g) x z).support, r.2.1.tables.lookup I = z.1.tables.lookup I
    · exact (avg_mono_supp _ fun r hr => by rw [same r hr]).trans (Tool.Hyb.avg_const _ _).le
    push Not at same
    obtain ⟨r₀, hr₀, ne⟩ := same
    rcases Stop.moves_tables (moves_of hG hρ hr₀) with e | ⟨c, r, p, a, kk, I', T, rfl, hc, hh, hI, hl, e⟩
    · exact absurd (congrArg (·.lookup I) e) ne
    obtain rfl : I' = I := by
      by_contra n
      exact ne (by rw [show r₀.2.1.tables = _ from e, List.lookup, beq_false_of_ne (Ne.symm n)])
    have h0 : a.transcript.past = [] := by
      by_contra n
      have := table_of_rid hz hc ((rid_cons' a.transcript r n).symm.trans hI)
      rw [hl] at this
      cases this
    obtain ⟨K, rfl⟩ := first_reply hz hc h0 hh
    rw [law_draw_strict hc h0 hh hI hl, hl, Option.elim, earlyChance]
    refine (avg_map' _ _ _).le.trans (avg_mono_supp _ fun T _ => le_of_eq ?_)
    show Option.elim (List.lookup I' ((I', T) :: z.1.tables)) _ _ = _
    rw [List.lookup, beq_self_eq_true]; rfl
omit hG hρ

theorem val_hub_bind {β σ : Type} (H : (x : Move G ⊕ CoordRuns G × View G) → σ → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × σ))
    (p : Coordinator G α) (f : α → Coordinator G β) (m : CoordRuns G) (s : σ) (fin : (β × CoordRuns G) × σ → St (later G g) → ℝ≥0∞) (z : St (later G g)) :
    Hop.val (step Task.plan (strict G g)) fin (((p >>= f) m).serve H s) z = avg (lawWith (step Task.plan (strict G g)) ((p m).serve H s) z)
      fun r => Hop.val (step Task.plan (strict G g)) fin ((f r.1.1.1 r.1.1.2).serve H r.1.2) r.2 := by
  rw [show (p >>= f) m = p m >>= fun r => f r.1 r.2 from rfl, Find.serve_bind', Tool.Hyb.val_bind]
  rfl
theorem early_first (t : Task G) (key : KeyInfo) (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) :
    coordBeforeCommit t key (.send {} K) {} {} 0 = gather t {} true (fun j => move (.start j t)) >>= fun y =>
      if (sortMessages t y.2.1 Sends).Nonempty then pure (.inl (sortMessages t y.2.1 Sends)) else
      let c : Party G → ℕ := fun j => (y.2.2 j).1
      let v := RoundLog.reply t {} y.1 (bodies y.2.1) { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 } 0
      coordBeforeCommit t key (K v.broadcast v.broadcast.list) (({} : RoundLog G).push (bodies y.2.1) v) v c := by
  have hhand : RoundLog.hand t ({} : RoundLog G) {} 0 = fun j => move (.start j t) := funext fun j => by simp [RoundLog.hand]
  rw [early_fly_eq, hhand]
  simp only [RoundLog.bound, RoundLog.further, show ({} : RoundLog G).rounds.length = 0 from rfl, show ¬ ((0 : ℕ) = 2) by decide,
    show ¬ ((0 : ℕ) = 1) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 6) by decide,
    show ¬ (3 ≤ (0 : ℕ)) by decide, if_false, false_and, and_false, or_self, if_true, decide_true, pure_bind]
theorem earlyEnds : EarlyEnds (.ofReal (1 / 2 ^ 17)) := by
  intro G g D i z s₀ hG hi hz hp ht hv t
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have ok : t.Ok := ⟨Subset.refl _, ⟨i, hi⟩, ((hG.2 D.committee).2.2.resolve_left (Nonempty.ne_empty ⟨i, hi⟩)).2.1, trivial⟩
  have hb : Opens t := ⟨ok, rfl⟩
  have own : z.1.Sane Task.plan ∧ TabOwn z.1 := (tabOwn_steady hG hρ).free hz ⟨(keeps G Task.plan hG hρ).1, tabOwn_empty⟩
  obtain ⟨K, hK, -⟩ := Find.member_first t i
  have fly : ∃ f k, (t.plan.party t i).after ({} : RoundLog G).gots = .send f k := ⟨_, K, (PartySteps.after_nil _).trans hK⟩
  have sound {β} {p : Coordinator G β} {m z s Q} (h : GivesF g D p m z s Q) (hs : s.phase ≠ .first) :=
    WpF.sound (H := served D) (fun _ _ => rfl) (fun _ _ _ => rfl) h hs
  have first := sound (((GivesF.of (startStep_o (t := t) (m := {}) hG hρ own.1)).and (GivesF.unblamed (D := D) (s := s₀)
    (fun _ => .move _) fun _ => clear_start hG hρ)).both (tabOwn_steady hG hρ) own fun _ _ _ _ a b => And.intro a b) (by rw [hp]; nofun)
  rw [hK, early_first, val_hub_bind]
  refine (avg_mono_supp _ fun r hr => ?_).trans (Tool.Hyb.avg_const _ _).le
  obtain ⟨⟨⟨y, m₁⟩, s₁⟩, z₁⟩ := r
  obtain ⟨⟨hz₁, tab⟩, ⟨_, h1, h2⟩, ⟨w, hsay, ea, ex⟩, clear⟩ := first _ hr
  dsimp only at hz₁ tab h1 h2 hsay ea ex clear ⊢
  obtain ⟨eT, es, ew⟩ := says_hand (h := {}) (follows_nil hv) hp ht fly (fun j k d => by
    split_ifs with hj
    exacts [not_shown h1 hj k d, nofun]) hsay
  have t₁ : s₁.t = t := by rw [es]; exact ht
  by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
  · rw [if_pos hs]
    refine (Tool.Hyb.val_ret ..).le.trans ((if_neg fun ⟨_, hm⟩ => absurd hs (taken_quiet h1 hm (fun j hj => ?_) clear)).le.trans zero_le)
    obtain ⟨f', k', a1⟩ := fly_all hG hb fly j
    rw [ex j (mem_inter.1 hj).2, ew]
    simp only [next_views t₁, a1, firstMessage]
    exact ⟨_, rfl⟩
  rw [if_neg hs]
  set c : Party G → ℕ := fun j => (y.2.2 j).1
  set v := RoundLog.reply t {} y.1 (bodies y.2.1) { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 } 0 with hv'
  set h₁ := ({} : RoundLog G).push (bodies y.2.1) v
  have tied : Tied t h₁ c m₁ z₁.1 := h2 hs h₁ v rfl (reply_formed (h₀ := {}) rfl _ _ _ nofun) (by rw [hv', reply_r]; rfl)
  have hf : Follows t s₀ h₁ s₁ := by
    have := fun σ : Vals => (follows_nil (t := t) hv).push (D := D) hG hb ht fly eT es ew ex (h₁ := {}) rfl (key := s₀.key) (pool := s₀.pool) (σ := σ) nofun (fun _ => rfl)
      (r := { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }) nofun
    have := this y.1.sum
    rwa [show D.act w s₁.T s₀.key s₀.pool y.1.sum = y.1 by rw [ea]; rfl] at this
  have fresh : z₁.1.tables.lookup (batchRid t c) = none := by
    by_contra hne
    obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨c', a', ha', hrid⟩ := tab (batchRid t c, T) (Find.mem_of_lookup hT)
    have hne' : a'.transcript.past ≠ [] := by intro e; simp [Transcript.sid, e] at hrid
    have hn := rid_nonce_own hz₁ ha' hne' hrid
    simp only [batchRid] at hn
    split_ifs at hn with a1 a2
    · obtain ⟨-, a, ha, -, hd, -⟩ := tied.runs a'.party a2
      simp only [Option.some.injEq, Sum.inl.injEq] at hn
      rw [hn, ha'] at ha
      cases ha
      exact hne' (by rw [hd]; rfl)
    · simp at hn
  have walk := sound (early_marked (D := D) hG hρ rfl ok hi hp ht ⟨0, 0, 0, 0, 0⟩ (K v.broadcast v.broadcast.list) h₁ m₁ z₁ s₁ hz₁
    (by rw [hK, show h₁.gots = [(v.broadcast, v.broadcast.list)] from rfl]; simp [PartySteps.after]) tied (by show v.broadcast.sid = _; rw [hv', reply_r]; rfl) hf)
    (by rw [es, hp]; nofun)
  refine le_trans ?_ ((table_chance hG hρ (batchRid t c) (fun T => Marked t (jointTotals t s₁.T T))
    ((coordBeforeCommit t ⟨0, 0, 0, 0, 0⟩ (K v.broadcast v.broadcast.list) h₁ v c m₁).serve (served D) s₁) z₁ hz₁).trans (by
      rw [fresh]; exact marked_chance hG hρ ok))
  refine avg_mono_supp _ fun r hr => ?_
  dsimp only
  split_ifs with a1 a2
  · rfl
  · exact absurd (walk r hr a1.1 a1.2) a2
  · exact zero_le
  · rfl
end MoulinHelped.Live
