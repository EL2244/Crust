import ExactSeeds.Joined.Proof.CarriesRunClerk
/-! # In a later honest run on shares, each party that reaches Release has its pair marked as given -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Second
open Classical Finset Function Common
open Shares Shares.Engine Shares.Proof Shares.Proof.Trial
open Protocol (Local Started)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono challenges_eq)
open ExactSeeds.Proof.Runs (Ready started took liveOf putAll_in putAll_out)
open TheRun (Later rest run_eq only_rest inv_only Likely.sure)
open scoped ENNReal

variable {Y : Trial} {r : RunReq Y.Γ.N} {h : Held Y.ρ} {s s' st : Y.St} {j : Y.G.H} {n : ℕ} {d m : Y.Mem} {T : Y.Tb}
  {old : Protocol.Run Y.Γ.N → Prop}
/-- Each run is on the request `r` or is an earlier closed run, all honest online parties have started `r`, and each pair at Release is
given. -/
structure Kept (old : Protocol.Run Y.Γ.N → Prop) (r : RunReq Y.Γ.N) (h : Held Y.ρ) (s : Y.St) : Prop where
  only : ∀ j, ∀ u ∈ (s.party j).runs, u.req = r ∨ (u.live = false ∧ old u)
  started : Started Y.Γ Y.C s r.O r
  values : s.values = h
  given : ∀ j, ∀ u ∈ (s.party j).runs, u.req = r → ∀ y ∈ Y.scene.givenOf r h u.view (Y.scene.stepAt r u.view), y ∈ s.given
theorem Kept.live (k : Kept old r h s) {u} (e : (s.party j).runs[n]? = some u) (l : u.live = true) : u.req = r :=
  (k.only j u (List.mem_of_getElem? e)).resolve_right fun c => by rw [c.1] at l; cases l
theorem Kept.set (k : Kept old r h s) {p : Local Y.Γ.N} {u u'} (e : s'.party = update s.party j p)
    (was : (s.party j).runs[n]? = some u) (l : u.live = true)
    (runs : p.runs = (s.party j).runs.set n u') (req : u'.req = u.req) (values : s'.values = s.values) (more : s.given ⊆ s'.given)
    (new : ∀ y ∈ Y.scene.givenOf r h u'.view (Y.scene.stepAt r u'.view), y ∈ s'.given) : Kept old r h s' := by
  have back i (w) (hw : w ∈ (s'.party i).runs) : w ∈ (s.party i).runs ∨ w = u' := by
    rw [e] at hw
    by_cases c : i = j
    · subst c
      rw [update_self, runs] at hw
      exact List.mem_or_eq_of_mem_set hw
    · exact .inl (by rwa [update_of_ne c] at hw)
  have ur := k.live was l
  refine ⟨fun i w hw => (back i w hw).elim (k.only i w) fun c => .inl (c ▸ req.trans ur), fun i hi hc => ?_, values.trans k.values,
    fun i w hw q y hy => (back i w hw).elim (fun c => more (k.given i w c q y hy)) fun c => new y (c ▸ hy)⟩
  rw [e]
  by_cases c : i = j
  · subst c
    rw [update_self, runs]
    exact ⟨u', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1), req.trans ur⟩
  · rw [update_of_ne c]; exact k.started i hi hc

theorem kept_approved (k : Kept old r h s) : Leaves (fun y => Kept old r h y.2) (Y.side.rules (.approved j n) s) := by
  simp only [side, parties, memory]
  split
  · rename_i r' v hr
    obtain ⟨s', e, e1, -⟩ := settles_eq (Y := Y) r' (Started Y.Γ Y.C s r'.S r') { s with party := update s.party j { s.party j with
      runs := (s.party j).runs.set n ⟨r', true, v, true⟩, tokens := (r'.msg, r'.O, r'.S) :: (s.party j).tokens } }
    refine (congrArg (Leaves _) e).mpr ?_
    exact k.set (u' := ⟨r', true, v, true⟩) (by rw [e1]) hr rfl rfl rfl (by rw [e1]) (by rewrite [e1]; exact List.Subset.refl _) fun y hy => by
      rw [e1]; exact k.given j ⟨r', false, v, true⟩ (List.mem_of_getElem? hr) (k.live hr rfl) y hy
  · exact k
theorem kept_reply (k : Kept old r h s) (x : Reply) : Leaves (fun y => Kept old r h y.2) (Y.side.rules (.reply j n x) s) := by
  by_cases c : ∃ r' v, (s.party j).runs[n]? = some ⟨r', true, v, true⟩
  · obtain ⟨r', v, hr⟩ := c
    obtain rfl : r' = r := k.live hr rfl
    rw [rules_reply hr fun i hi _ => k.started i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2]
    exact k.set rfl hr rfl (ExactSeeds.Proof.Runs.act_runs ..) rfl rfl (List.subset_append_right _ _) fun y hy =>
      List.mem_append_left _ (k.values ▸ hy)
  · simp only [side, parties, memory]
    split
    · rename_i r' v hr; exact absurd ⟨r', v, hr⟩ c
    · exact k
theorem kept_closeRun (k : Kept old r h s) : Leaves (fun y => Kept old r h y.2) (Y.side.rules (.closeRun j n) s) := by
  simp only [side, parties, memory, Protocol.host]
  split
  · rename_i u hu
    split_ifs with c
    · exact k.set (u' := { u with live := false }) rfl hu c rfl rfl rfl (List.Subset.refl _) fun y hy =>
        k.given j u (List.mem_of_getElem? hu) (k.live hu c) y hy
    · exact k
  · exact k
theorem kept_acts {c} (hc : Later c) (k : Kept old r h s) : Leaves (fun y => Kept old r h y.2.2) (Y.acts c (m, s)) := by
  have close (m : Y.Mem) (j n) {s : Y.St} (k : Kept old r h s) : Leaves (fun y => Kept old r h y.2.2) (closes Y.side m j n s) :=
    leaves_map (kept_closeRun k) fun _ => id
  have fold (j n) (l : List Reply) (z : Protocol.Answer Y.ρ × Y.St) (k : Kept old r h z.2) :
      Leaves (fun y => Kept old r h y.2) (l.foldlM (fun s z => Y.side.rules (.reply j n z) s.2) z) := by
    induction l generalizing z with
    | nil => exact k
    | cons x l ih => rw [List.foldlM_cons]; exact leaves_bind (kept_reply k x) ih
  rcases c with (y | z) | c
  · exact hc.elim
  · exact leaves_then fun _ => k
  cases c <;> try exact hc.elim
  case approved j n y =>
    simp only [acts, front]
    split
    · refine leaves_bind (P := fun y : Prop × Y.St => y.2 = s) (Eq.refl s) fun y e => ?_
      split_ifs
      · exact leaves_bind (kept_approved (e ▸ k)) fun _ k => k
      · exact close _ _ _ (e ▸ k)
    · exact k
  case reply j n e y =>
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
theorem kept_play {α : Type} {P : Y.Drive α} (hP : Only Later P) {s : Y.Full} (k : Kept old r h s.1.2) :
    ∀ y ∈ (lawWith Y.play P s).support, Kept old r h y.2.1.2 :=
  inv_only (Inv := fun s : Y.Full => Kept old r h s.1.2) (fun c s hc k y hy => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact lawWith_leaves (kept_acts (m := s.1.1) hc k) _ z hz) hP k
/-- After the starts no party has refused, and the marks are kept. -/
theorem starts_kept (ready : Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (olds : ∀ j, ∀ u ∈ (st.party j).runs, u.live = false ∧ old u ∧ u.req ≠ r) :
    ∀ y ∈ (lawWith Y.play (toAll Y.H Y.E Y.C r.O (.start · r)) ((m, st), T)).support,
      Kept old r st.values y.2.1.2 ∧ ∀ j ∈ r.O \ Y.C, (∃ z, y.1 j = .macs z) ∨ ∃ z, y.1 j = .sent z := by
  intro y hy
  obtain ⟨g, -, mv, -, -, -, runs⟩ := Likely.sure (likely_starts ready w agree len) y hy
  have one j (u) (hu : u ∈ (y.2.1.2.party j).runs) : u ∈ (st.party j).runs ∨ u = ⟨r, !Y.Γ.approval || r.again, [], true⟩ := by
    rw [mv.party] at hu
    by_cases c : j ∈ r.O \ Y.C
    · rw [putAll_in c] at hu; simpa [started] using hu
    · rw [putAll_out c] at hu; exact .inl hu
  refine ⟨⟨fun j u hu => (one j u hu).elim (fun c => .inr ⟨(olds j u c).1, (olds j u c).2.1⟩) fun c => .inl (by rw [c]),
    fun j hj hc => ?_, moved_values mv, fun j u hu q z hz => ?_⟩, fun j hj => ?_⟩
  · exact ⟨⟨r, !Y.Γ.approval || r.again, [], true⟩, by rw [mv.party, putAll_in (mem_sdiff.2 ⟨hj, hc⟩)]; simp [started], rfl⟩
  · rw [(one j u hu).resolve_left fun c => (olds j u c).2.2 q] at hz
    simp [ExactSeeds.Proof.Runs.Scene.stepAt, step, ExactSeeds.Proof.Runs.Scene.givenOf] at hz
  · rw [(runs j hj).2.2]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
/-- A coordinator that stops at a refusal gives the output of the values and keeps the marks, but for the chance of a node. -/
theorem likely_kept (ready : Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (olds : ∀ j, ∀ u ∈ (st.party j).runs, u.live = false ∧ old u ∧ u.req ≠ r)
    (fresh : Setup.Fresh T 4) {K : (Y.G.H → Y.G.Answer Y.ρ) → Y.Drive (Option Sig × List Reply)}
    (hK : ∀ o, (∀ j ∈ r.O \ Y.C, (∃ z, o j = .macs z) ∨ ∃ z, o j = .sent z) → K o = rest Y r n d o) :
    mean (lawWith Y.play (toAll Y.H Y.E Y.C r.O (.start · r) >>= K) ((m, st), T)) (fun y =>
      ind (¬ (Ran r n st y.1 y.2.1.2 ∧ y.2.1.1.digest = d.digest ∧ Kept old r st.values y.2.1.2))) ≤
      r.attempts.length * .ofReal Y.G.nodeChance := by
  refine le_trans ?_ (((likely_run ready w agree len fresh).mean_le).trans (risk_le _ _))
  rw [run_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨k, o⟩ := starts_kept ready w agree len olds y hy
  rw [hK _ o]
  exact mean_ind_mono _ fun z hz c ran => c ⟨ran.1, ran.2.1.digest, kept_play (only_rest _) k z hz⟩
end ExactSeeds.Joined.Proof.Carry.Second
