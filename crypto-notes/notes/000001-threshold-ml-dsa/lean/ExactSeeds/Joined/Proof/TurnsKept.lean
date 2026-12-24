import ExactSeeds.Joined.Proof.SignsRunKept
import ExactSeeds.Shares.Proof.HonestCalm
/-! # An honest run on shares after earlier runs: what it marks, and what it leaves for later runs -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Turns
open Classical Finset Function Common
open Shares Shares.Engine Shares.Proof Shares.Proof.Trial
open Protocol (Local Started)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono challenges_eq)
open ExactSeeds.Proof.Runs (Ready started took liveOf putAll_in putAll_out)
open TheRun (Later rest run_eq only_rest inv_only Likely.sure)
open scoped ENNReal

section Spares
variable {N : ℕ} {Γ : Profile} {r : RunReq N} {p q w : Local N}
/-- Attempts and gates that the request does not name stay ready and free, and approvals stay. -/
def Spares (r : RunReq N) (p q : Local N) : Prop :=
  (∀ a ∉ r.attempts, p.ready a = true → q.ready a = true) ∧ (∀ y ∉ r.gates, p.hold .gate y = .free → q.hold .gate y = .free) ∧
    q.approves = p.approves
theorem Spares.refl : Spares r p p := ⟨fun _ _ => id, fun _ _ => id, rfl⟩
theorem Spares.trans (h : Spares r p q) (k : Spares r q w) : Spares r p w :=
  ⟨fun a n c => k.1 a n (h.1 a n c), fun y n c => k.2.1 y n (h.2.1 y n c), k.2.2.trans h.2.2⟩
theorem spares_close {l : List Name} (h : l ⊆ r.attempts) : Spares r p (p.close Γ l) :=
  ⟨fun a n c => (if_neg fun d => n (h d)).trans c, fun y _ c => (if_neg fun ⟨_, _, d⟩ => by rw [c] at d; cases d).trans c, rfl⟩
theorem spares_closeRun {n x} (h : x.req = r) : Spares r p (p.closeRun Γ n x) :=
  (spares_close (Γ := Γ) (l := x.req.attempts) (h ▸ List.Subset.refl _)).trans
    ⟨fun _ _ => id, fun y _ c => by simp only [Local.closeRun]; split_ifs; exacts [rfl, c], rfl⟩
theorem spares_act (n v s) : Spares r p (p.act Γ n ⟨r, true, v, true⟩ s) := by
  have spend (g : ℕ) : Spares r p { p with
      runs := p.runs.set n ⟨r, true, v, true⟩
      hold := fun k y => if k = .gate ∧ r.gates[g]? = some y then .gone else p.hold k y } :=
    ⟨fun _ _ => id, fun y no c => (if_neg fun d => no (List.mem_of_getElem? d.2)).trans c, rfl⟩
  have same : Spares r p { p with runs := p.runs.set n ⟨r, true, v, true⟩ } := ⟨fun _ _ => id, fun _ _ => id, rfl⟩
  unfold Local.act
  split
  · refine Spares.trans ?_ (spares_close (List.filter_subset_self _))
    exact ⟨fun _ _ => id, fun y _ c => by simpa using c, rfl⟩
  · split_ifs
    exacts [spend 0, same]
  · split_ifs
    exacts [same, spend _]
  · split_ifs
    exacts [spend _, same]
  · exact same.trans (spares_closeRun rfl)
  · exact same.trans (spares_closeRun rfl)
  · exact same
end Spares

variable {Y : Trial} {r : RunReq Y.Γ.N} {s s' st : Y.St} {i n : ℕ} {j : Y.G.H} {d m : Y.Mem} {T : Y.Tb}
  {old : Protocol.Run Y.Γ.N → Prop}
/-- Each run is number `n` of an honest online party and on the request `r`, or an earlier closed run. All honest online parties have started
`r`, each pair at Release is given, and what `r` does not name is as in `st`. -/
structure Kept (old : Protocol.Run Y.Γ.N → Prop) (r : RunReq Y.Γ.N) (n : ℕ) (st s : Y.St) : Prop where
  only : ∀ j i u, (s.party j).runs[i]? = some u → (i = n ∧ u.req = r ∧ j ∈ r.O \ Y.C) ∨ (u.live = false ∧ old u ∧ u.req ≠ r)
  started : Started Y.Γ Y.C s r.O r
  values : s.values = st.values
  given : ∀ j, ∀ u ∈ (s.party j).runs, u.req = r → ∀ y ∈ Y.scene.givenOf r st.values u.view (Y.scene.stepAt r u.view), y ∈ s.given
  length : ∀ j ∈ r.O \ Y.C, (s.party j).runs.length = n + 1
  spares : ∀ j, Spares r (st.party j) (s.party j)
theorem Kept.live (k : Kept old r n st s) {u} (e : (s.party j).runs[i]? = some u) (l : u.live = true) :
    i = n ∧ u.req = r ∧ j ∈ r.O \ Y.C := (k.only j i u e).resolve_right fun c => by rw [c.1] at l; cases l
theorem Kept.set (k : Kept old r n st s) {p : Local Y.Γ.N} {u u'} (e : s'.party = update s.party j p)
    (was : (s.party j).runs[i]? = some u) (l : u.live = true) (runs : p.runs = (s.party j).runs.set i u') (req : u'.req = u.req)
    (values : s'.values = s.values) (more : s.given ⊆ s'.given) (spares : Spares r (s.party j) p)
    (new : ∀ y ∈ Y.scene.givenOf r st.values u'.view (Y.scene.stepAt r u'.view), y ∈ s'.given) : Kept old r n st s' := by
  obtain ⟨rfl, ur, hj⟩ := k.live was l
  have here : s'.party j = p := by rw [e, update_self]
  have off {v} (c : v ≠ j) : s'.party v = s.party v := by rw [e, update_of_ne c]
  refine ⟨fun v b w hw => ?_, fun v hv hc => ?_, values.trans k.values, fun v w hw q y hy => ?_, fun v hv => ?_, fun v => ?_⟩ <;>
    rcases eq_or_ne v j with rfl | c
  · rw [here, runs] at hw
    by_cases c : i = b
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1] at hw
      cases hw
      exact .inl ⟨rfl, req.trans ur, hj⟩
    · exact k.only v b w ((List.getElem?_set_ne c).symm.trans hw)
  · exact k.only v b w (off c ▸ hw)
  · rw [here, runs]
    exact ⟨u', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1), req.trans ur⟩
  · rw [off c]; exact k.started v hv hc
  · rw [here, runs] at hw
    exact (List.mem_or_eq_of_mem_set hw).elim (fun c => more (k.given v w c q y hy)) fun c => new y (c ▸ hy)
  · exact more (k.given v w (off c ▸ hw) q y hy)
  · rw [here, runs, List.length_set]; exact k.length v hv
  · rw [off c]; exact k.length v hv
  · rw [here]; exact (k.spares v).trans spares
  · rw [off c]; exact k.spares v

theorem kept_approved (k : Kept old r n st s) : Leaves (fun y => Kept old r n st y.2) (Y.side.rules (.approved j i) s) := by
  simp only [side, parties, memory]
  split
  · rename_i r' v hr
    obtain ⟨s', e, e1, -⟩ := settles_eq (Y := Y) r' (Started Y.Γ Y.C s r'.S r') { s with party := update s.party j { s.party j with
      runs := (s.party j).runs.set i ⟨r', true, v, true⟩, tokens := (r'.msg, r'.O, r'.S) :: (s.party j).tokens } }
    refine (congrArg (Leaves _) e).mpr ?_
    exact k.set (u' := ⟨r', true, v, true⟩) (by rw [e1]) hr rfl rfl rfl (by rw [e1]) (by rewrite [e1]; exact List.Subset.refl _)
      (by exact ⟨fun _ _ => id, fun _ _ => id, rfl⟩) fun y hy => by
        rw [e1]; exact k.given j ⟨r', false, v, true⟩ (List.mem_of_getElem? hr) (k.live hr rfl).2.1 y hy
  · exact k
theorem kept_reply (k : Kept old r n st s) (x : Reply) : Leaves (fun y => Kept old r n st y.2) (Y.side.rules (.reply j i x) s) := by
  by_cases c : ∃ r' v, (s.party j).runs[i]? = some ⟨r', true, v, true⟩
  · obtain ⟨r', v, hr⟩ := c
    obtain rfl : r' = r := (k.live hr rfl).2.1
    rw [rules_reply hr fun i hi _ => k.started i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2]
    exact k.set rfl hr rfl (ExactSeeds.Proof.Runs.act_runs ..) rfl rfl (List.subset_append_right _ _) (spares_act ..) fun y hy =>
      List.mem_append_left _ (k.values ▸ hy)
  · simp only [side, parties, memory]
    split
    · rename_i r' v hr; exact absurd ⟨r', v, hr⟩ c
    · exact k
theorem kept_closeRun (k : Kept old r n st s) : Leaves (fun y => Kept old r n st y.2) (Y.side.rules (.closeRun j i) s) := by
  simp only [side, parties, memory, Protocol.host]
  split
  · rename_i u hu
    split_ifs with c
    · exact k.set (u' := { u with live := false }) rfl hu c rfl rfl rfl (List.Subset.refl _) (spares_closeRun (k.live hu c).2.1)
        fun y hy => k.given j u (List.mem_of_getElem? hu) (k.live hu c).2.1 y hy
    · exact k
  · exact k
theorem kept_acts {c} (hc : Later c) (k : Kept old r n st s) : Leaves (fun y => Kept old r n st y.2.2) (Y.acts c (m, s)) := by
  have close (m : Y.Mem) (j i) {s : Y.St} (k : Kept old r n st s) : Leaves (fun y => Kept old r n st y.2.2) (closes Y.side m j i s) :=
    leaves_map (kept_closeRun k) fun _ => id
  have fold (j i) (l : List Reply) (z : Protocol.Answer Y.ρ × Y.St) (k : Kept old r n st z.2) :
      Leaves (fun y => Kept old r n st y.2) (l.foldlM (fun s z => Y.side.rules (.reply j i z) s.2) z) := by
    induction l generalizing z with
    | nil => exact k
    | cons x l ih => rw [List.foldlM_cons]; exact leaves_bind (kept_reply k x) ih
  rcases c with (y | z) | c
  · exact hc.elim
  · exact leaves_then fun _ => k
  cases c <;> try exact hc.elim
  case approved j i y =>
    simp only [acts, front]
    split
    · refine leaves_bind (P := fun y : Prop × Y.St => y.2 = s) (Eq.refl s) fun y e => ?_
      split_ifs
      · exact leaves_bind (kept_approved (e ▸ k)) fun _ k => k
      · exact close _ _ _ (e ▸ k)
    · exact k
  case reply j i e y =>
    simp only [acts, front]
    split
    · split_ifs <;>
        refine leaves_bind (P := fun y : Prop × Y.St => y.2 = s) (by first | exact Eq.refl s | cases y <;> exact Eq.refl s) fun y e => ?_
      all_goals
        split_ifs
        · refine leaves_then fun z => ?_
          split_ifs
          · exact close _ _ _ (e ▸ k)
          · refine leaves_then fun ch => leaves_bind (fold _ _ _ _ (e ▸ k)) fun w k => ?_
            split_ifs <;> exact k
        · exact close _ _ _ (e ▸ k)
    · exact k
theorem kept_play {α : Type} {P : Y.Drive α} (hP : Only Later P) {s : Y.Full} (k : Kept old r n st s.1.2) :
    ∀ y ∈ (lawWith Y.play P s).support, Kept old r n st y.2.1.2 :=
  inv_only (Inv := fun s : Y.Full => Kept old r n st s.1.2) (fun c s hc k y hy => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact lawWith_leaves (kept_acts (m := s.1.1) hc k) _ z hz) hP k
/-- After the starts no party has refused, and the marks are kept. -/
theorem starts_kept (ready : Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (olds : ∀ j, ∀ u ∈ (st.party j).runs, u.live = false ∧ old u ∧ u.req ≠ r) :
    ∀ y ∈ (lawWith Y.play (toAll Y.H Y.E Y.C r.O (.start · r)) ((m, st), T)).support,
      Kept old r n st y.2.1.2 ∧ ∀ j ∈ r.O \ Y.C, (∃ z, y.1 j = .macs z) ∨ ∃ z, y.1 j = .sent z := by
  intro y hy
  obtain ⟨g, -, mv, -, -, -, runs⟩ := Likely.sure (likely_starts ready w agree len) y hy
  have at' {j} (c : j ∈ r.O \ Y.C) : y.2.1.2.party j = started (E := Y.scene) r (st.party j) := by rw [mv.party, putAll_in c]
  have off {j} (c : j ∉ r.O \ Y.C) : y.2.1.2.party j = st.party j := by rw [mv.party, putAll_out c]
  have one j i (u) (hu : (y.2.1.2.party j).runs[i]? = some u) : u ∈ (st.party j).runs ∨
      (i = n ∧ u = ⟨r, !Y.Γ.approval || r.again, [], true⟩ ∧ j ∈ r.O \ Y.C) := by
    by_cases c : j ∈ r.O \ Y.C
    · rw [at' c, started, List.getElem?_append] at hu
      split_ifs at hu with l
      · exact .inl (List.mem_of_getElem? hu)
      · obtain ⟨l', e⟩ := List.getElem?_eq_some_iff.1 hu
        have := ready.length j c
        exact .inr ⟨by simp at l'; omega, by simpa using e.symm, c⟩
    · exact .inl (List.mem_of_getElem? (off c ▸ hu))
  refine ⟨⟨fun j i u hu => (one j i u hu).elim (fun c => .inr (olds j u c)) fun c => .inl ⟨c.1, by rw [c.2.1], c.2.2⟩,
    fun j hj hc => ?_, moved_values mv, fun j u hu q z hz => ?_, fun j hj => ?_, fun j => ?_⟩, fun j hj => ?_⟩
  · exact ⟨⟨r, !Y.Γ.approval || r.again, [], true⟩, by rw [at' (mem_sdiff.2 ⟨hj, hc⟩)]; simp [started], rfl⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
    rw [((one j i u hi).resolve_left fun c => (olds j u c).2.2 q).2.1] at hz
    simp [ExactSeeds.Proof.Runs.Scene.stepAt, step, ExactSeeds.Proof.Runs.Scene.givenOf] at hz
  · rw [at' hj, ← ready.length j hj]; simp [started]
  · by_cases c : j ∈ r.O \ Y.C
    · rw [at' c]
      exact ⟨fun a no k => (if_neg no).trans k, fun z no k => (if_neg fun q => no q.2).trans k, rfl⟩
    · rw [off c]; exact .refl
  · rw [(runs j hj).2.2]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
/-- A coordinator that stops at a refusal ends the run and keeps the marks, but for the toll of the run. -/
theorem likely_turn (ready : Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (olds : ∀ j, ∀ u ∈ (st.party j).runs, u.live = false ∧ old u ∧ u.req ≠ r)
    (calm : Calm T) {K : (Y.G.H → Y.G.Answer Y.ρ) → Y.Drive (Option Sig)}
    (hK : ∀ o, (∀ j ∈ r.O \ Y.C, (∃ z, o j = .macs z) ∨ ∃ z, o j = .sent z) → K o = Prod.fst <$> rest Y r n d o) :
    Y.Likely (Y.toll r) (toAll Y.H Y.E Y.C r.O (.start · r) >>= K) ((m, st), T) fun o s =>
      (∃ v, Over d st r n (o, v) s) ∧ Kept old r n st s.1.2 := by
  refine likely_of_mean (le_trans ?_ (calm_run ready w agree len calm).mean_le)
  rw [run_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨k, o⟩ := starts_kept ready w agree len olds y hy
  rw [hK _ o, mean_lawWith_map]
  exact mean_ind_mono _ fun z hz c ran => c ⟨⟨_, ran⟩, kept_play (only_rest _) k z hz⟩
end ExactSeeds.Joined.Proof.Turns
