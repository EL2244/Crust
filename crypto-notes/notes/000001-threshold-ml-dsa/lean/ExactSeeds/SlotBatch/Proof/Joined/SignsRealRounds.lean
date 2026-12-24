import ExactSeeds.SlotBatch.Proof.Joined.SignsRealHost
/-! # The rounds and the Verdict of the honest batch on the real engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.OnEngine
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Plan Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update)
open Prep.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {ν : J.E.H → J.E.Dg} {src : (s : J.E.S) → J.E.Car s → J.E.Dg × J.E.Out s}
  {lead : J.E.H} {k k' : ℕ} {hid : J.E.Table} {u : Top J} {T₀ : Tb J.E} {v : J.E.View} {e : J.E.Replies} {o : G.H → J.Answer}

/-- The premises on the set-up and the session, with the facts on the program. -/
structure Met (x : J.Session) (A : Mat) (C : Finset G.H) (k k' : ℕ) : Prop where
  setup : J.Fits A C k'
  session : x.Lays C k
  shape : (program x.y).Shape J.X
  separates : (program x.y).Separates
  targets : (program x.y).targets = (program x.y).preparers
/-- The messages in the answers, by holder of the engine. -/
def sent (o : G.H → J.Answer) (l : J.E.H) : J.E.Sent := (o (J.holder.symm l)).engine
theorem sent_holder (j : G.H) : sent o (J.holder j) = (o j).engine := by rw [sent, Equiv.symm_apply_apply]
theorem mem_prep {j : G.H} : j ∈ J.preparers x.y ↔ J.holder j ∈ (program x.y).preparers := mem_filter.trans (and_iff_right (mem_univ _))
variable {A : Mat} (M : Met x A C k k')
include M
theorem Met.target {j : G.H} : J.holder j ∈ (program x.y).targets ↔ j ∈ J.preparers x.y := by rw [M.targets, mem_prep]
theorem Met.honest {j : G.H} (hj : j ∈ J.preparers x.y) : J.holder j ∉ J.E.corrupt := by
  rw [M.setup.sets.2.1]
  simpa using disjoint_left.1 M.session.honest hj
omit M in
theorem sums_reply : sums (plan x ν src lead) v e (sent o) = x.reply o ∨ ∃ z b, (program x.y).IsSum (.prog z) ∧
    (program x.y).bundle z = some b := by
  refine or_iff_not_imp_right.2 fun no => ?_
  have (y : J.E.Spot) : ∑ l, (sent o l).msg y = ∑ j, (o j).engine.msg y := by
    rw [← J.holder.sum_comp]; simp only [sent_holder]
  funext y
  cases y <;> try exact this _
  rename_i z
  show (if _ then _ else _) = _
  split_ifs with c
  · rcases b : (program x.y).bundle z with _ | b'
    · simp only [Session.reply, b, Option.map_none, Option.getD_none]
      exact this (.prog z)
    · exact (no ⟨z, b', c, b⟩).elim
  · exact congrArg (Option.getD _) (this (.prog z))
theorem Met.sums : sums (plan x ν src lead) v e (sent o) = x.reply o :=
  sums_reply.resolve_right fun ⟨z, b, ⟨_, _, _, _, _, _, q, c⟩, d⟩ => by
    cases q
    have := (M.shape.packs z b d).2
    unfold Program.Packs at this
    rw [c] at this
    exact this

variable (x ν src lead hid v e o) in
/-- All preparers wait on their batch and have sent on the view. -/
def Sent (u : Top J) : Prop := (∀ j ∈ J.preparers x.y, Waits (u.1.party j)) ∧ Ready J.X (plan x ν src lead) hid ν v e (sent o) u.2.2

/-- All preparers take a step that ends with their message on a view, which `Q` fixes. -/
theorem sends_all (y : G.H → J.Ask) (B : G.H → Loc J.E → Prop) (Q : J.E.View → Tb J.E → Prop)
    (mono : ∀ v T T', SeedEngine.Proof.Game.Grows T T' → Q v T → Q v T') (one : ∀ v v' T, Q v T → Q v' T → v = v')
    (step : ∀ j ∈ J.preparers x.y, ∀ u : Top J, Glob (plan x ν src lead) hid T₀ u.2.2 → Waits (u.1.party j) →
      B j (loc u.2.2.1 (J.holder j)) → ∃ (c : J.E.Call) (K : Call.Ans J.E c → _),
        host H C a s streams (.inr (y j)) u.1 = engine c >>= K ∧
        ∀ z ∈ (lawWith (orc J.E) (SeedEngine.Setting.engine J.X c u.2.2.1) u.2.2.2).support, ∃ v T w jn, Keeps u.2.2.2 T ∧ Q v T ∧
          ∃ r ∈ (lawWith (orc J.E) (Live.send J.X { (plan x ν src lead).live ν (J.holder j) v with sent := w }
            (u.2.2.1.table (program x.y)) (J.holder j) ()) T).support, (r.1.1 ≠ .stop → K z.1.1 = pure (.batch r.1.1, u.1)) ∧
            z.1.2 = { u.2.2.1 with runs := SeedEngine.Setting.put u.2.2.1.runs (J.holder j) 1 (.live r.1.2), joined := jn } ∧ z.2 = r.2)
    (hs : Glob (plan x ν src lead) hid T₀ u.2.2)
    (hB : ∀ j ∈ J.preparers x.y, Waits (u.1.party j) ∧ B j (loc u.2.2.1 (J.holder j))) :
    ∀ r ∈ (lawWith (top H C a s streams) (toAll (J.preparers x.y) y) u).support,
      Glob (plan x ν src lead) hid T₀ r.2.2.2 ∧ ∃ v, Q v r.2.2.2.2 ∧ Sent x ν src lead hid v e r.1 r.2 := by
  intro r hr
  obtain ⟨g, b⟩ := toAll_support (p := plan x ν src lead) (hid := hid) (T₀ := T₀) _ y (fun j l => Waits l.1 ∧ B j l.2)
    (fun j b l T => Waits l.1 ∧ ∃ v, Q v T ∧ Said J.X (plan x ν src lead) hid ν v e T (J.holder j) b.engine ∧
      Keeping (plan x ν src lead) ν v (J.holder j) b.engine (l.2.2.2 1))
    (fun j b l T T' g ⟨w, v, q, sd, kp⟩ => ⟨w, v, mono _ _ _ g q, by
      unfold Said at sd ⊢
      split_ifs at sd ⊢
      · exact sd.imp fun z k => ⟨k.1, fun a b => (k.2 a b).imp fun _ w => w.mono g⟩
      all_goals exact sd, kp⟩)
    (fun j hj u hs ⟨w, hb⟩ r hr => by
      obtain ⟨c, K, eq, h⟩ := step j hj u hs w hb
      obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr
      obtain ⟨v, T, w', jn, kT, q, r', hr', eK, e₁, e₂⟩ := h z hz
      rw [hs.table, ← show tab (plan x ν src lead) hid (J.holder j) = _ from if_neg (M.honest hj)] at hr'
      obtain ⟨k, sd, kp⟩ := said_of_send (a := e) (M.target.2 hj) w' r' hr'
      have ne : r'.1.1 ≠ .stop := by
        unfold Said at sd
        rw [if_pos (show J.holder j ∈ (plan x ν src lead).prog.targets from M.target.2 hj)] at sd
        split_ifs at sd
        · obtain ⟨_, c, -⟩ := sd; rw [c]; nofun
        · rw [sd]; nofun
      rw [eK ne] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      dsimp only
      rw [e₁, e₂]
      refine ⟨⟨hs.hid, hs.known, hs.store, kT.trans k⟩, ⟨w, v, mono _ _ _ k.1 q, sd, ?_⟩, fun l ne => here_ne' ne fun i ne => ?_⟩
      · simpa only [here, loc, put_self, Answer.engine] using kp
      · exact Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _))) hs hB r hr
  obtain ⟨j₀, h₀⟩ : (J.preparers x.y).Nonempty := by
    obtain ⟨l, hl⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) M.shape.preparers.2)
    exact ⟨J.holder.symm l, mem_prep.2 (by simpa using hl)⟩
  obtain ⟨-, v, q, -⟩ := (b j₀).1 h₀
  refine ⟨g, v, q, fun j hj => ((b j).1 hj).1, fun l => ?_⟩
  obtain ⟨j, rfl⟩ := J.holder.surjective l
  rw [sent_holder]
  by_cases hj : j ∈ J.preparers x.y
  · obtain ⟨-, v', q', sd, kp⟩ := (b j).1 hj
    obtain rfl := one _ _ _ q q'
    exact ⟨sd, fun _ => kp⟩
  · rw [(b j).2 hj]
    exact ⟨(if_neg (mt M.target.1 hj)).mpr rfl, fun c => absurd (M.target.1 c.1) hj⟩

/-- At the last view all preparers pass. -/
theorem verdicts (last : v.len = (program x.y).last) (al : Along (plan x ν src lead) hid v e)
    (hs : Glob (plan x ν src lead) hid T₀ u.2.2) (rd : Sent x ν src lead hid v e o u) :
    ∀ r ∈ (lawWith (top H C a s streams) (x.rounds 0 v.len v.now o) u).support, Passed x r.1 r.2.1 := by
  intro r hr
  obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
  have good : (program x.y).Good x.y.matching (profile x ν src lead) :=
    Prep.Proof.matched _ _ M.setup.design _ _ (shape' M.shape) M.separates
  have gap := gap_zero M.setup.design M.shape (follows_span (p := plan x ν src lead) M.shape al last)
  intro j hj
  refine ((toAll_support (p := plan x ν src lead) (hid := hid) (T₀ := T₀) _ _
    (fun j l => Waits l.1 ∧ ∃ w, l.2.2.2 1 = .live { (plan x ν src lead).live ν (J.holder j) v with sent := w })
    (fun _ _ l _ => ∃ B, l.1.books = [B] ∧ ∃ out ∈ B.out, out.digest = v.now) (fun _ _ _ _ _ _ => id)
    (fun j hj u hs ⟨w, m, hu⟩ r hr => ?_) hs (fun j hj => ⟨rd.1 j hj, ((rd.2 _).2 ⟨M.target.2 hj, M.honest hj⟩).imp fun _ h => h.1⟩)
    r hr').2 j).1 hj
  obtain ⟨K, eq, hK⟩ := host_verdict (H := H) (C := C) (a := a) (s := s) (streams := streams) w (∑ i, (o i).engine.toward (J.holder j))
  obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr
  have hu : u.2.2.1.runs (J.holder j) 1 = _ := hu
  have zero := along_verdict (ν := ν) (o := sent o) M.setup.design.setting good (fits M.setup M.session) al last (fun _ => gap)
    (M.target.2 hj) fun l => by
      have := (rd.2 l).1
      unfold Said at this
      rw [if_neg (show ¬ v.len < (plan x ν src lead).prog.last from last.not_lt)] at this
      split_ifs at this with ht
      · rw [this]; simp only [SeedEngine.Setting.Sent.toward, show J.holder j ∈ (plan x ν src lead).prog.targets from M.target.2 hj, true_and]
        rfl
      · rw [this, if_neg fun c => ht (M.shape.preparers.1 c.1)]; rfl
  rw [tab_honest (M.honest hj), ← hs.table (P := program x.y), ← J.holder.sum_comp] at zero
  simp only [sent_holder] at zero
  simp only [SeedEngine.Setting.engine, hu] at hz
  rw [if_pos ⟨last, fun p c => (nomatch (no_target x.y p).symm.trans c), fun c _ => zero c⟩] at hz
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨z, hz, hy⟩ := mem_engine hy
  obtain rfl := mem_lawWith_pure.1 hz
  simp only [put_self, Run.result] at hy
  obtain ⟨b, q, B, eK, books, out⟩ := hK (some _)
  rw [eK] at hy
  obtain rfl := mem_lawWith_pure.1 hy
  refine ⟨⟨hs.hid, hs.known, hs.store, .refl _⟩, ⟨B, by simpa only [here, put_party] using books, _, out, rfl⟩,
    fun l ne => here_ne ne fun i ne => Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _))⟩

theorem rounds_le (φ : J.E.Dg × Top J → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) (h0 : ∀ r, Passed x r.1 r.2.1 → φ r = 0) (n : ℕ)
    (len : v.len + n = (program x.y).last) (al : Along (plan x ν src lead) hid v e)
    (hs : Glob (plan x ν src lead) hid u.2.2.2 u.2.2) (rd : Sent x ν src lead hid v e o u)
    (new : ∀ r g e, v.len < r → u.2.2.2 (.chain r g e) = none) :
    mean (lawWith (top H C a s streams) (x.rounds n v.len v.now o) u) φ ≤ SeedEngine.Proof.Honest.left (program x.y) v.len := by
  induction n generalizing v o e u with
  | zero => exact mean_le _ fun r hr => (h0 r (verdicts M len al hs rd r hr)).le.trans zero_le
  | succ n ih =>
    have lt : v.len < (program x.y).last := by omega
    have ok := M.setup.design.setting
    have ft := fits (ν := ν) (src := src) (lead := lead) M.setup M.session
    obtain ⟨z, hz, tz⟩ := rd.2.coins lt
    set m := (program x.y).keep (v.len + 1) (sums (plan x ν src lead) v e (sent o)) with hm
    have adv (l : J.E.H) : advance call J.X (program x.y) l v (sent o l).msg (x.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (x.write (v.len + 1) m)) >>= SeedEngine.Proof.Honest.tail (program x.y) l v m :=
      advance_eq (M.session.read _ _ (Nat.le_add_left ..) lt (keep_keep ..)) (keep_keep ..) fun y a b => lists_stand (p := plan x ν src lead) M.shape hz a b
    have free := new (v.len + 1) v.now (x.write (v.len + 1) m) (Nat.lt_succ_self _)
    rw [Session.rounds, ← M.sums (ν := ν) (src := src) (lead := lead) (v := v) (e := e), ← hm]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
    rw [law_hash, mean_map, show orc J.E _ _ = _ from ro_none _ free, mean_map]
    refine le_trans (mean_mono _ (g' := fun b : J.E.Dg × J.E.Coins × J.E.Tail => ind (Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) b.2)) +
      SeedEngine.Proof.Honest.left (program x.y) (v.len + 1)) fun b hb => ?_) ((mean_add_const _ _ _).le.trans (mean_hits M.shape.fair _))
    by_cases hit : Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) b.2)
    · rw [ind_pos hit]
      exact (mean_le_one _ h1).trans le_self_add
    refine le_trans ((mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r hr => ?_)) le_add_self
    set T₁ := update u.2.2.2 (.chain (v.len + 1) v.now (x.write (v.len + 1) m)) (some b) with hT
    have g₁ : SeedEngine.Proof.Game.Grows u.2.2.2 T₁ := grows_update fun _ c => by rw [free] at c; cases c
    obtain ⟨g', v', ⟨T', y, gT, hy, ey, gy⟩, rd'⟩ := sends_all (e := more (plan x ν src lead) v e (sent o)) (T₀ := T₁)
      (u := (u.1, u.2.1, u.2.2.1, T₁)) M _
      (fun j l => Keeping (plan x ν src lead) ν v (J.holder j) (sent o (J.holder j)) (l.2.2 1))
      (fun v' T => ∃ T' y, SeedEngine.Proof.Game.Grows T₁ T' ∧
        y ∈ (lawWith (orc J.E) (SeedEngine.Proof.Honest.tail (program x.y) lead v m b) T').support ∧
        y.1 = some v' ∧ SeedEngine.Proof.Game.Grows y.2 T)
      (fun _ _ _ g ⟨T', y, g₁, hy, ey, g₂⟩ => ⟨T', y, g₁, hy, ey, g₂.trans g⟩)
      (fun _ _ T ⟨_, y, _, hy, ey, g⟩ ⟨_, y', _, hy', ey', g'⟩ => by
        have := (replay (tail_noDraw ..) hy g).symm.trans (replay (tail_noDraw ..) hy' g')
        have := (PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
        exact Option.some.inj (ey.symm.trans ((Prod.mk.inj this).1.trans ey')))
      (fun j hj u' hs' w ⟨w', hu, eu⟩ => by
        obtain ⟨K, eq, hK⟩ := host_round (H := H) (C := C) (a := a) (s := s) (streams := streams) w (x.write (v.len + 1) m)
        refine ⟨_, K, eq, fun z hz => ?_⟩
        have hu' : u'.2.2.1.runs (J.holder j) 1 =
          .live { (plan x ν src lead).live ν (J.holder j) v with sent := (sent o (J.holder j)).msg } := eu lt ▸ hu
        simp only [SeedEngine.Setting.engine, hu'] at hz
        rw [if_pos (show ((plan x ν src lead).live ν (J.holder j) v).view.len <
          ((plan x ν src lead).live ν (J.holder j) v).req.prog.last from lt)] at hz
        obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
        have hy : y ∈ (lawWith (orc J.E) (SeedEngine.Proof.Honest.tail (program x.y) lead v m b) u'.2.2.2).support := by
          rw [tail_eq hit lead (J.holder j)]
          have := adv (J.holder j) ▸ (show y ∈ (lawWith (orc J.E) (advance call J.X (program x.y) (J.holder j) v
            (sent o (J.holder j)).msg (x.write (v.len + 1) m)) u'.2.2.2).support from hy)
          rwa [lawWith_call_seq, show orc J.E _ _ = _ from ro_some _ (hs'.keeps.1 _ _ (update_self ..)), PMF.pure_bind] at this
        obtain ⟨ky, ex, z', -, ey⟩ := tail_support _ _ _ _ _ y hy
        rw [if_neg fun c => c.elim (fun c => c.2 trivial) fun c => hit c.2] at ey
        rw [ey] at hz
        obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
        obtain rfl := mem_lawWith_pure.1 hz
        exact ⟨_, y.2, (sent o (J.holder j)).msg, u'.2.2.1.joined, ky, ⟨_, y, hs'.keeps.1, hy, ey, .refl _⟩, r, hr, hK _, rfl, rfl⟩)
      ⟨hs.hid, hs.known, hs.store, .refl _⟩ (fun j hj => ⟨rd.1 j hj, (rd.2 _).2 ⟨M.target.2 hj, M.honest hj⟩⟩) r hr
    obtain ⟨ky, ex, z', tz', ey'⟩ := tail_support _ _ _ _ _ y hy
    rw [if_neg fun c => c.elim (fun c => c.2 trivial) fun c => hit c.2, ey] at ey'
    obtain rfl := Option.some.inj ey'
    generalize (program x.y).coins (v.len + 1) b.2 = c at *
    have e₁ := len_snoc v ((⟨m, c, ex, z'⟩ : J.E.Step), b.1)
    have e₂ : SeedEngine.Setting.View.now ⟨v.rid, v.steps ++ [((⟨m, c, ex, z'⟩ : J.E.Step), b.1)]⟩ = b.1 := by
      simp [SeedEngine.Setting.View.now]
    have := ih (v := ⟨v.rid, v.steps ++ [(⟨m, c, ex, z'⟩, b.1)]⟩) (by rw [e₁]; omega) (along_step ok (shape' M.shape) ft al hz c ex (fun e4 j hj => ?_) b.1) g'.now rd'
      fun k g e lt' => ?_
    · rwa [e₁, e₂] at this
    · have ht := M.shape.preparers.1 (M.shape.dealers j hj).1
      obtain ⟨d, w⟩ := tz j ht e4 hj
      obtain ⟨d', w'⟩ := tz' e4 j hj
      refine (w'.unique (w.mono (g₁.trans (gT.trans ky.1))) fun i hi => ?_).2
      unfold SeedEngine.Setting.Msg.part
      split_ifs with hd
      · exact lists_stand (p := plan x ν src lead) M.shape hz (by
          simp only [Program.when, show j ∈ (plan x ν src lead).prog.dealers from hj,
            show i < SeedEngine.parts ((plan x ν src lead).prog.layers j) from hi, and_self, if_true, e4]) rfl
      · rfl
    · rw [e₁] at lt'
      rw [g'.keeps.2]
      exact (update_of_ne (fun c => by cases c; omega) _ _).trans (new _ _ _ (by omega))
end ExactSeeds.SlotBatch.Joined.Proof.OnEngine
