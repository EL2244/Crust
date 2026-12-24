import MoulinHelped.Live.Proof.NoFinding.CommitEntry
import MoulinHelped.Live.Proof.NoFinding.Plan
import MoulinHelped.Proof.Findings.CleanBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {t : Task G}

def LinedAll (t : Task G) (o : Party G → OutputShares) : Prop := ∃ c : ℕ → OutputShares, ∀ j ∈ t.parties, Function.update (o j) .pad 0 = curve t.f c (G.point j)
theorem LinedAll.on {o : Party G → OutputShares} (h : LinedAll t o) : LinedOn t o := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun j hj x hp _ => by rw [← hc j hj, Function.update_of_ne hp]⟩
theorem lined_entry_all {P : Plan} {out : Outputs Affine} (hout : ∀ x k, Below (if · then P.kept else 0) (out.shared x k)) (r : Broadcast G)
    {o : Party G → PartyState G} (h : ∃ c, ∀ j ∈ t.parties, P.points t j (o j) true = curve t.f c (G.point j)) (pad : Party G → Vals)
    (u : ℕ → Vals) : LinedAll t fun j =>
      Function.update ((P.ended t out r).out j (o j) + Pi.single .pad (pad j)) .key (curve t.f u (G.point j)) := by
  obtain ⟨c, hc⟩ := h
  refine lined_pi fun x => ?_
  by_cases h1 : x = .pad
  · exact ⟨0, fun j _ => by simp [h1, curve]⟩
  by_cases h2 : x = .key
  · exact ⟨u, fun j _ => by subst h2; simp⟩
  simp only [Function.update_of_ne h1, Function.update_of_ne h2, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  refine lined_pi fun k => ?_
  have zero (j : Party G) : (0 : Fq) = ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * 0 := by simp
  have at' (p : Prop) [Decidable p] (n : ℕ) (j) (hj : j ∈ t.parties) : (if p then (P.points t j (o j) true n).2 else 0) =
      ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * if p then (c m n).2 else 0 := by
    split_ifs
    · rw [hc j hj, vals_curve_snd]
    · simp
  cases x
  case tieMask => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 1301) k)
  case nonce τ =>
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' ((out.revealed τ).isSome ∧ k < 2816) (2816 * candidateOf t r τ + k))
  case macKeys =>
    let n : ℕ × ℕ := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (k < n.2) (n.1 + k))
  case tagTest => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 112) (2629 + k))
  all_goals exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) fun j _ => zero j
theorem cut_on_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext i
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

variable {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w : World G} {s₀ s : FaithfulState G}
def joint (h : RoundLog G) (c : Party G → ℕ) (w : World G) (s : FaithfulState G) (j : Party G) : PartyState G :=
  if j ∈ G.corrupt then s.holds (views h) j else (w.runs[c j]?).elim ⟨0, 0, 0⟩ w.own
theorem follows_t (fol : Follows t s₀ h s) (hs : s₀.t = t) : s.t = t := by rw [fol.same]; exact hs
theorem views_gots (h : RoundLog G) : (views h).map (fun v => (v.broadcast, v.broadcast.list)) = h.gots := by simp [views, RoundLog.gots]
theorem fold_views_one (hk : t.slots = 0) (j : Party G) : (views h).zipIdx.foldl (fun x y => t.receives y.2 x (y.1.priv j).received) 0 =
    h.rounds[1]?.elim 0 fun y => (y.2.priv j).received := by
  refine (Find.fold_plain hk (views h) fun v => (v.priv j).received).trans ?_
  simp [views]
  rfl
theorem joint_shown (hk : t.slots = 0) (hs : s₀.t = t) (tied : Tied t h c m w) (fol : Follows t s₀ h s) (three : 3 ≤ h.rounds.length)
    {j : Party G} (hj : j ∈ t.parties) : joint h c w s j = h.shownOwn t (shows h c w s) j := by
  by_cases hc : j ∈ G.corrupt
  · simp only [joint, if_pos hc, FaithfulState.holds, RoundLog.shownOwn, shows, follows_t fol hs]
    congr 1
    · rw [fold_views_one hk]
      exact (Find.fold_plain hk h.rounds fun y => (y.2.priv j).received).symm
    · obtain ⟨y, hy⟩ : ∃ y, h.rounds[1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (fol.bound y hy).2 j hc
      simp [views, hy, this]
  · obtain ⟨-, a, ha, -, -, -, -, -, hh⟩ := tied.runs j (mem_sdiff.2 ⟨hj, hc⟩)
    simp only [joint, if_neg hc, ha, Option.elim, RoundLog.shownOwn, shows, World.own]
    congr 1
    rw [hh, (Find.fold_plain hk h.rounds.dropLast fun y => (y.2.priv j).received : _), (Find.fold_plain hk h.rounds fun y => (y.2.priv j).received : _),
      List.getElem?_dropLast]
    simp [show 1 < h.rounds.length - 1 by omega]
theorem enter_batch {l : List (View G)} {j : Party G} {S key K κ} (hs : s.t = .batch S key K) (hd : s.stepsAfter l j = .done κ) :
    s.commit l j = (Function.update (κ.out j (s.holds l j) + Pi.single .pad (padOver j ((Task.batch S key K).padSet j) (s.holds l j).streams .online)) .key
      (cut (2944, 1280) (s.share j)),
      some <$> openMaskedKey (Task.batch S key K).afterCommit j key (l[if (Task.batch S key K).slots = 0 then 3 else 6]?.elim 0 (·.broadcast.word)) κ.revealed) := by
  unfold FaithfulState.commit
  rw [hd]
  simp only [hs]
theorem next_of_follows (hs : s₀.t = t) (fol : Follows t s₀ h s) (j : Party G) : s.stepsAfter (views h) j = (t.plan.party t j).after h.gots := by
  rw [FaithfulState.stepsAfter, follows_t fol hs, views_gots]
theorem word_views (n : ℕ) : (views h)[n]?.elim 0 (·.broadcast.word) = h.rounds[n]?.elim 0 (·.2.broadcast.word) := by
  simp only [views, List.getElem?_map]; cases h.rounds[n]? <;> rfl

theorem loadDoor_plain (clean : CleanRule) {G : Setup} {g : Oracles} {t : Task G} {i : Party G} {h : RoundLog G} {c : Party G → ℕ}
    {κ : PrepResult G} {m : CoordRuns G} {z : St (later G g)} {s₀ s : FaithfulState G} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (op : Opens t)
    (hz : Reached g z) (hs : s₀.t = t) (tied : Tied t h c m z.1) (done : (t.plan.party t i).after h.gots = .done κ)
    (fol : Follows t s₀ h s) {S key K} {u : ℕ → Vals} (ht : t = .batch S key K) (hk : t.slots = 0)
    (hu : ∀ j ∈ t.parties ∩ G.corrupt, s.share j = curve t.f u (G.point j)) :
    ∃ o d, d.task = t.afterCommit ∧ Door t.afterCommit g o d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none True
      (fun j => some <$> openMaskedKey t.afterCommit j key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z t.parties ∧
      LinedOn t.afterCommit o ∧ (s.commit (views h) i).2 = some <$> openMaskedKey t.afterCommit i key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed ∧
      ∀ j ∈ t.afterCommit.parties ∩ G.corrupt, s.commit (views h) j = (o j, some <$> openMaskedKey t.afterCommit j key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) := by
  have ha : t.afterCommit = t := Task.after_plain hk
  rw [ha, if_pos hk]
  obtain ⟨d, dt, door⟩ := door_load_with hG hρ ht op.1 hk hz tied done u (joint h c z.1 s) (fun j hj => if_neg (mem_sdiff.1 hj).2)
  have sane := (glob hG hρ hz).sane
  have st := (member_done hk).1 done
  have three : 3 ≤ h.rounds.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
    cases st.symm.trans hσ
  have cl := clean G t h c m z.1 s₀ s hG hρ op sane hs tied fol three
  have ag := Find.clean_agree hk cl tied.formed (by omega)
  obtain ⟨cc, hcc⟩ := Find.points_curve hG op.1 op.2 ag true
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (hρ t op.1 hk) op.2 st
  have lin : LinedAll t (loadPoints t κ (joint h c z.1 s) u) := by
    rw [hκ]
    exact lined_entry_all hout r₃ ⟨cc, fun j hj => by
      rw [joint_shown hk hs tied fol three hj]; exact hcc j (by simp [Task.dealtTo, op.2, hj])⟩ _ _
  have hs' : s.t = .batch S key K := (follows_t fol hs).trans ht
  have hd (j : Party G) : s.stepsAfter (views h) j = .done κ := by rw [next_of_follows hs fol]; exact (member_done hk).2 st
  have hk' : (Task.batch S key K).slots = 0 := ht ▸ hk
  have ha' : (Task.batch S key K).afterCommit = t := by rw [Task.after_plain hk', ht]
  have en (j : Party G) : (s.commit (views h) j).2 = some <$> openMaskedKey t j key (h.rounds[3]?.elim 0 (·.2.broadcast.word)) κ.revealed := by
    rw [enter_batch hs' (hd j), ha', if_pos hk', word_views]
  refine ⟨loadPoints t κ (joint h c z.1 s) u, d, dt, door, lin.on, en i, fun j hj => Prod.ext ?_ (en j)⟩
  obtain ⟨hj, hc⟩ := mem_inter.1 hj
  rw [enter_batch hs' (hd j)]
  simp only [loadPoints, joint, if_pos hc, ← ht, hu j (mem_inter.2 ⟨hj, hc⟩), cut_on_curve]
end MoulinHelped.Live
