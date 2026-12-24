import ExactSeeds.SlotBatch.Proof.Joined.SignsDefs
import ExactSeeds.SlotRuns.Proof.HonestTop
/-! # In an honest run on shares, each party that reaches Release has its pair marked as given -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.TheRun
open Classical Finset Function Common
open SlotRuns SlotRuns.Engine SlotRuns.Proof SlotRuns.Proof.Trial
open Protocol (Local Started)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono challenges_eq)
open ExactSeeds.Proof.Runs (Ready started took liveOf putAll_in putAll_out)
open scoped ENNReal

section Only
variable {Q α β σ : Type} {R : Q → Type} {ok : Q → Prop}
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only ok p) (hf : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem only_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α), (∀ i, Only ok (f i)) → Only ok (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => only_bind (h 0) fun _ => only_bind (only_each n _ fun i => h i.succ) fun _ => trivial
theorem inv_only {g : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
    (hg : ∀ x s, ok x → Inv s → ∀ r ∈ (g x s).support, Inv r.2) {p : Prog Q R α} (hp : Only ok p) {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith g p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp.2 _) (hg x s hp.1 hs y hy) r hb
end Only

variable {Y : Trial} {r : RunReq Y.Γ.N} {h : Held Y.ρ} {s s' st : Y.St} {j : Y.G.H} {n : ℕ} {d m : Y.Mem} {T : Y.Tb}
  {l : Y.G.Plan}
/-- All runs are on the request `r`, all honest online parties have started it, and each pair at Release is given. -/
structure Kept (r : RunReq Y.Γ.N) (h : Held Y.ρ) (s : Y.St) : Prop where
  only : ∀ j, ∀ u ∈ (s.party j).runs, u.req = r
  started : Started Y.Γ Y.C s r.O r
  values : s.values = h
  given : ∀ j, ∀ u ∈ (s.party j).runs, ∀ y ∈ Y.scene.givenOf r h u.view (Y.scene.stepAt r u.view), y ∈ s.given
theorem Kept.set (k : Kept r h s) {p : Local Y.Γ.N} {u u'} (e : s'.party = update s.party j p) (old : (s.party j).runs[n]? = some u)
    (runs : p.runs = (s.party j).runs.set n u') (req : u'.req = u.req) (values : s'.values = s.values) (more : s.given ⊆ s'.given)
    (new : ∀ y ∈ Y.scene.givenOf r h u'.view (Y.scene.stepAt r u'.view), y ∈ s'.given) : Kept r h s' := by
  have back i (w) (hw : w ∈ (s'.party i).runs) : w ∈ (s.party i).runs ∨ w = u' := by
    rw [e] at hw
    by_cases c : i = j
    · subst c
      rw [update_self, runs] at hw
      exact List.mem_or_eq_of_mem_set hw
    · exact .inl (by rwa [update_of_ne c] at hw)
  have ur := k.only j u (List.mem_of_getElem? old)
  refine ⟨fun i w hw => (back i w hw).elim (k.only i w) fun c => c ▸ req.trans ur, fun i hi hc => ?_, values.trans k.values,
    fun i w hw y hy => (back i w hw).elim (fun c => more (k.given i w c y hy)) fun c => new y (c ▸ hy)⟩
  rw [e]
  by_cases c : i = j
  · subst c
    rw [update_self, runs]
    exact ⟨u', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 old).1), req.trans ur⟩
  · rw [update_of_ne c]; exact k.started i hi hc

theorem kept_approved (k : Kept r h s) : Leaves (fun y => Kept r h y.2) (Y.side.rules (.approved j n) s) := by
  simp only [side, parties, memory]
  split
  · rename_i r' v hr
    obtain ⟨s', e, e1, -⟩ := settles_eq (Y := Y) r' (Started Y.Γ Y.C s r'.S r') { s with party := update s.party j { s.party j with
      runs := (s.party j).runs.set n ⟨r', true, v, true⟩, tokens := (r'.msg, r'.O, r'.S) :: (s.party j).tokens } }
    refine (congrArg (Leaves _) e).mpr ?_
    exact k.set (u' := ⟨r', true, v, true⟩) (by rw [e1]) hr rfl rfl (by rw [e1]) (by rewrite [e1]; exact List.Subset.refl _) fun y hy => by
      rw [e1]; exact k.given j ⟨r', false, v, true⟩ (List.mem_of_getElem? hr) y hy
  · exact k
theorem kept_reply (k : Kept r h s) (x : Reply) : Leaves (fun y => Kept r h y.2) (Y.side.rules (.reply j n x) s) := by
  by_cases c : ∃ r' v, (s.party j).runs[n]? = some ⟨r', true, v, true⟩
  · obtain ⟨r', v, hr⟩ := c
    obtain rfl : r' = r := k.only j _ (List.mem_of_getElem? hr)
    rw [rules_reply hr fun i hi _ => k.started i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2]
    exact k.set rfl hr (ExactSeeds.Proof.Runs.act_runs ..) rfl rfl (List.subset_append_right _ _) fun y hy =>
      List.mem_append_left _ (k.values ▸ hy)
  · simp only [side, parties, memory]
    split
    · rename_i r' v hr; exact absurd ⟨r', v, hr⟩ c
    · exact k
theorem kept_closeRun (k : Kept r h s) : Leaves (fun y => Kept r h y.2) (Y.side.rules (.closeRun j n) s) := by
  simp only [side, parties, memory, Protocol.host]
  split
  · rename_i u hu
    split_ifs
    · exact k.set (u' := { u with live := false }) rfl hu rfl rfl rfl (List.Subset.refl _) fun y hy =>
        k.given j u (List.mem_of_getElem? hu) y hy
    · exact k
  · exact k
/-- The calls after the starts of a run. -/
def Later : (Y.W.Q ⊕ Y.G.Hash) ⊕ Y.G.Ask Y.ρ → Prop
  | .inl (.inr _) | .inr (.approved ..) | .inr (.reply ..) => True
  | _ => False
theorem kept_acts {c} (hc : Later c) (k : Kept r h s) : Leaves (fun y => Kept r h y.2.2) (Y.acts c (m, s)) := by
  have close (m : Y.Mem) (j n) {s : Y.St} (k : Kept r h s) : Leaves (fun y => Kept r h y.2.2) (closes Y.side m j n s) :=
    leaves_map (kept_closeRun k) fun _ => id
  have fold (j n) (l : List Reply) (z : Protocol.Answer Y.ρ × Y.St) (k : Kept r h z.2) :
      Leaves (fun y => Kept r h y.2) (l.foldlM (fun s z => Y.side.rules (.reply j n z) s.2) z) := by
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
theorem kept_play {α : Type} {P : Y.Drive α} (hP : Only Later P) {s : Y.Full} (k : Kept r h s.1.2) :
    ∀ y ∈ (lawWith Y.play P s).support, Kept r h y.2.1.2 :=
  inv_only (Inv := fun s : Y.Full => Kept r h s.1.2) (fun c s hc k y hy => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact lawWith_leaves (kept_acts (m := s.1.1) hc k) _ z hz) hP k
theorem only_toAll {ok} (S : Finset Y.G.H) (x : Y.G.H → Y.G.Ask Y.ρ) (hx : ∀ j, ok (.inr (x j))) :
    Only ok (toAll Y.H Y.E Y.C S x) := only_each _ _ fun j => by
  split_ifs
  exacts [⟨hx j, fun _ => trivial⟩, trivial]
theorem only_rounds : ∀ (left : ℕ) (u : Y.G.Sight) y,
    Only Later (rounds (ρ := Y.ρ) Y.H Y.E Y.C Y.pk Y.known Y.points n left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    rw [rounds]
    split
    · trivial
    · trivial
    · refine only_bind (only_toAll _ _ fun _ => trivial) fun o => ?_
      rw [challenges_eq Y.Γ Y.pk (fun _ => rfl), pure_bind]
      exact only_bind ⟨trivial, fun _ => trivial⟩ fun _ => only_rounds left _ _

/-- The MAC toward `v` in an answer. -/
def macOf {Γ : Profile} {G : Engine Γ} {ρ : Rule} (o : G.Answer ρ) (v : G.H) : G.Mac := match o with | .macs y => y v | _ => 0
variable (Y d r n l) in
/-- The run after the starts, which gave the answers `o`. -/
def rest (o : Y.G.H → Y.G.Answer Y.ρ) : Y.Drive (Option Sig × List Reply) := do
  let u := d.first r l (← hashes Y.H Y.E (.name (d.naming r l)))
  let o ← if Y.Γ.approval ∧ !r.again then toAll Y.H Y.E Y.C r.O fun v => .approved v n (∑ j ∈ r.S.erase v,
      if j ∈ Y.C then Y.known.mac u.g j v else macOf (o j) v) else pure o
  rounds Y.H Y.E Y.C Y.pk Y.known Y.points n (8 + r.attempts.length * (Y.G.levels u.one + 7)) u (gather Y.C Y.pk Y.known Y.points u o)
theorem run_eq : run Y.H Y.E Y.C Y.pk Y.known Y.points d r l n = toAll Y.H Y.E Y.C r.O (.start · r l) >>= rest Y r n d l := by
  unfold run rest
  refine congrArg _ (funext fun o => congrArg _ (funext fun g => ?_))
  dsimp only
  split_ifs
  · congr 2
  · rfl
theorem only_rest (o) : Only Later (rest Y r n d l o) := by
  refine only_bind ⟨trivial, fun _ => trivial⟩ fun g => ?_
  dsimp only
  split_ifs
  · exact only_bind (only_toAll _ _ fun _ => trivial) fun _ => only_rounds ..
  · exact only_rounds ..
theorem Likely.sure {α : Type} {P : Y.Drive α} {s : Y.Full} {A : α → Y.Full → Prop} (k : Y.Likely 0 P s A) :
    ∀ y ∈ (lawWith Y.play P s).support, A y.1 y.2 := fun y hy =>
  not_not.1 ((mean_ind_eq_zero _ _).1 (nonpos_iff_eq_zero.1 k.mean_le) y hy)

/-- After the starts no party has refused, and the marks are kept. -/
theorem starts_kept (ready : Ready (E := Y.scene) r 0 st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = 0) (idle : ∀ j, (st.party j).runs = []) :
    ∀ y ∈ (lawWith Y.play (toAll Y.H Y.E Y.C r.O (.start · r l)) ((m, st), T)).support,
      Kept r st.values y.2.1.2 ∧ ∀ j ∈ r.O \ Y.C, (∃ z, y.1 j = .macs z) ∨ ∃ z, y.1 j = .sent z := by
  intro y hy
  obtain ⟨g, -, mv, -, -, -, runs⟩ := Likely.sure (likely_starts ready w agree len) y hy
  have one j (u) (hu : u ∈ (y.2.1.2.party j).runs) : u = ⟨r, !Y.Γ.approval || r.again, [], true⟩ := by
    rw [mv.party] at hu
    by_cases c : j ∈ r.O \ Y.C
    · rw [putAll_in c] at hu; simpa [started, idle] using hu
    · rw [putAll_out c, idle] at hu; cases hu
  refine ⟨⟨fun j u hu => by rw [one j u hu], fun j hj hc => ?_, moved_values mv, fun j u hu z hz => ?_⟩, fun j hj => ?_⟩
  · exact ⟨⟨r, !Y.Γ.approval || r.again, [], true⟩, by rw [mv.party, putAll_in (mem_sdiff.2 ⟨hj, hc⟩)]; simp [started], rfl⟩
  · rw [one j u hu] at hz
    simp [ExactSeeds.Proof.Runs.Scene.stepAt, step, ExactSeeds.Proof.Runs.Scene.givenOf] at hz
  · rw [(runs j hj).2.2]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
/-- A coordinator that stops at a refusal gives the output of the values and keeps the marks, but for the chance of a node. -/
theorem likely_kept (ready : Ready (E := Y.scene) r 0 st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = 0) (idle : ∀ j, (st.party j).runs = []) (fresh : Setup.Fresh T 4)
    {K : (Y.G.H → Y.G.Answer Y.ρ) → Y.Drive (Option Sig)}
    (hK : ∀ o, (∀ j ∈ r.O \ Y.C, (∃ z, o j = .macs z) ∨ ∃ z, o j = .sent z) → K o = Prod.fst <$> rest Y r 0 d l o) :
    mean (lawWith Y.play (toAll Y.H Y.E Y.C r.O (.start · r l) >>= K) ((m, st), T)) (fun y =>
      ind (¬ ((∃ v, Ran r 0 st (y.1, v) y.2.1.2) ∧ Kept r st.values y.2.1.2))) ≤ r.attempts.length * .ofReal Y.G.nodeChance := by
  refine le_trans ?_ (((likely_run (pl := l) ready w agree len fresh).mean_le).trans (risk_le _ _))
  rw [run_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨k, o⟩ := starts_kept ready w agree len idle y hy
  rw [hK _ o, mean_lawWith_map]
  exact mean_ind_mono _ fun z hz c ran => c ⟨⟨_, ran.1⟩, kept_play (only_rest _) k z hz⟩
end ExactSeeds.SlotBatch.Joined.Proof.TheRun
