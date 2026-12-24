import MoulinHelped.Live.Proof.NoFinding.CommitPackedEntry
import MoulinHelped.Live.Proof.NoFinding.CommitPlain
import MoulinHelped.Proof.Packed.FindClean
import MoulinHelped.Proof.Packed.StopRun
open MoulinMajority
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Packed.Call
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {f : ℕ}
theorem lined_ended_all (ok : Ok t) (h3 : Test t γ 3) {o : Party G → PartyState G}
    (h : ∃ c, ∀ j ∈ t.holders, cut (place t true 11, (count t true).2 - 16) (points t j (o j) true) = curve t.f c (G.point j))
    (pad : Party G → Vals) (u : ℕ → Vals) : Live.LinedAll t.afterCommit fun j =>
      Function.update ((ended t γ).out j (o j) + Pi.single .pad (pad j)) .key (curve t.f u (G.point j)) := by
  obtain ⟨c, hc⟩ := h
  have sh := shapes G t ok γ h3
  unfold Live.LinedAll
  rw [Task.after_old, Task.after_f]
  refine lined_pi fun x => ?_
  by_cases h1 : x = .pad
  · exact ⟨0, fun j _ => by simp [h1, curve]⟩
  by_cases h2 : x = .key
  · exact ⟨u, fun j _ => by subst h2; simp⟩
  simp only [Function.update_of_ne h1, Function.update_of_ne h2, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  refine lined_pi fun k => ?_
  have zero (j : Party G) : (0 : Fq) = ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * 0 := by simp
  have low (j) (hj : j ∈ t.holders) := held_on_curve (sh.outs x k) (place_mono t true (by omega)) (hc j hj)
  cases x
  case nonce τ =>
    refine lined_twin (β := fun m => if (coinOf t γ τ).isSome ∧ k < 2816 then (c m (2816 * candidateOf t (γ 3) τ + k)).2 else 0) low fun j hj => ?_
    dsimp only
    split_ifs with p
    · have := congrArg (fun v => (v (2816 * candidateOf t (γ 3) τ + k)).2) (hc j hj)
      have b := live_lt (t := t) (γ 3) τ (by have := (sized ok).units; unfold Task.candidates; omega)
      simp only [cut, vals_curve_snd] at this
      rwa [if_pos (by simp only [count, if_true]; omega)] at this
    · simp
  case macKeys =>
    refine lined_twin (β := fun m => if k < t.macCount.2 then (c m (2816 * t.candidates + k)).2 else 0) low fun j hj => ?_
    dsimp only
    split_ifs with p
    · have := congrArg (fun v => (v (2816 * t.candidates + k)).2) (hc j hj)
      simp only [cut, vals_curve_snd] at this
      rwa [if_pos (by simp only [count, if_true]; omega)] at this
    · simp
  all_goals exact lined_twin low fun j _ => zero j

theorem cut_cut' {a b b' : ℕ} (h : b' ≤ b) (v : Vals) : cut (a, b') (cut (a, b) v) = cut (a, b') v := by
  funext i; simp only [cut]; congr 1
  · split_ifs <;> rfl
  · split_ifs <;> first | rfl | omega
end MoulinHelped.Packed.Call

namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w : World G} {s₀ s : FaithfulState G}
theorem fold_views_eq (t : Task G) (j : Party G) : (views h).zipIdx.foldl (fun x y => t.receives y.2 x (y.1.priv j).received) 0 =
    h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 := by
  simp only [views, List.zipIdx_map, List.foldl_map]
  rfl
theorem joint_shown_packed (hk : t.slots ≠ 0) (hs : s₀.t = t) (tied : Tied t h c m w) (fol : Follows t s₀ h s) (ten : 11 ≤ h.rounds.length)
    {j : Party G} (hj : j ∈ t.parties) : joint h c w s j = h.shownOwn t (shows h c w s) j := by
  by_cases hc : j ∈ G.corrupt
  · simp only [joint, if_pos hc, FaithfulState.holds, RoundLog.shownOwn, shows, follows_t fol hs]
    congr 1
    · exact fold_views_eq t j
    · obtain ⟨y, hy⟩ : ∃ y, h.rounds[1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (fol.bound y hy).2 j hc
      simp [views, hy, this]
  · obtain ⟨-, a, ha, -, -, -, -, -, hh⟩ := tied.runs j (mem_sdiff.2 ⟨hj, hc⟩)
    simp only [joint, if_neg hc, ha, Option.elim, RoundLog.shownOwn, shows, World.own]
    congr 1
    rw [hh]
    obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' h.rounds).resolve_left (by intro e; simp [e] at ten)
    rw [e, List.dropLast_concat]
    refine (Eq.trans ?_ (Find.fold_hands (t := t) l (fun y : (Party G → Message G) × View G => (y.2.priv j).received) y).symm)
    rw [Halt.hands_late hk (by simp [e] at ten; omega)]
theorem loadDoor_packed (clean : CleanRule) {G : Setup} {g : Oracles} {t : Task G} {i : Party G} {h : RoundLog G} {c : Party G → ℕ}
    {κ : PrepResult G} {m : CoordRuns G} {z : St (later G g)} {s₀ s : FaithfulState G} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (op : Opens t)
    (hi : i ∈ t.holders) (hz : Reached g z) (hs : s₀.t = t) (tied : Tied t h c m z.1) (done : (t.plan.party t i).after h.gots = .done κ)
    (fol : Follows t s₀ h s) {S key K} {u : ℕ → Vals} (ht : t = .batch S key K) (hk : t.slots ≠ 0)
    (hu : ∀ j ∈ t.parties ∩ G.corrupt, s.share j = curve t.f u (G.point j)) :
    ∃ o d, d.task = t.afterCommit ∧ Door t.afterCommit g o d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none True
      (fun j => some <$> openMaskedKey t.afterCommit j key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z t.parties ∧
      LinedOn t.afterCommit o ∧ (s.commit (views h) i).2 = some <$> openMaskedKey t.afterCommit i key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed ∧
      ∀ j ∈ t.afterCommit.parties ∩ G.corrupt, s.commit (views h) j = (o j, some <$> openMaskedKey t.afterCommit j key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) := by
  rw [if_neg hk]
  have pok : Ok t := ⟨hG, op.1, hk⟩
  obtain ⟨d, dt, door⟩ := Name.door_load_packed_with hG hρ ht op.1 hk hz tied hi done u (joint h c z.1 s)
    (fun j hj => if_neg (mem_sdiff.1 hj).2)
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG op.1
  obtain ⟨-, -, -, -, -, short, -⟩ := Name.waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨len, go, hκ, doneAt⟩ := Name.lock_done pok e short hi done
  have n18 : h.rounds.length = 18 := by simp [e, len]
  have cl := clean G t h c m z.1 s₀ s hG hρ op sane hs tied fol (by omega)
  have T := Find.clean_true pok cl tied.formed (N := 18) (by omega) (by omega) fun _ => fol.drawn
  obtain ⟨cc, hcc⟩ := trueFit G t pok _ _ 18 (by omega) T true
  have lin : LinedAll t.afterCommit (loadPoints t κ (joint h c z.1 s) u) := by
    rw [hκ]
    refine Call.lined_ended_all pok (go 3 (by omega)) ⟨fun k => cut (place t true 11, (count t true).2 - 16) (cc k),
      fun j hj => ?_⟩ _ _
    have := hcc j (Tru.mem_seats.2 (by simpa using hj))
    rw [joint_shown_packed hk hs tied fol (by omega) (Task.holders_subset _ hj)]
    rw [← Call.cut_cut' (b := (count t true).2) (by omega), ← cut_on_curve]
    exact congrArg _ this
  have hs' : s.t = .batch S key K := (follows_t fol hs).trans ht
  have hd (j : Party G) (hj : j ∈ t.holders) : s.stepsAfter (views h) j = .done κ := by rw [next_of_follows hs fol]; exact doneAt j hj
  have hk' : (Task.batch S key K).slots ≠ 0 := ht ▸ hk
  have en (j : Party G) (hj : j ∈ t.holders) :
      (s.commit (views h) j).2 = some <$> openMaskedKey t.afterCommit j key (h.rounds[6]?.elim 0 (·.2.broadcast.word)) κ.revealed := by
    rw [enter_batch hs' (hd j hj), if_neg hk', word_views, ← ht]
  have ka : t.afterCommit.parties = t.holders := Task.after_old _
  refine ⟨loadPoints t κ (joint h c z.1 s) u, d, dt, door, lin.on, en i hi, fun j hj => Prod.ext ?_ (en j (ka ▸ (mem_inter.1 hj).1))⟩
  obtain ⟨hj, hc⟩ := mem_inter.1 hj
  rw [ka] at hj
  rw [enter_batch hs' (hd j hj)]
  simp only [loadPoints, joint, if_pos hc, ← ht, hu j (mem_inter.2 ⟨Task.holders_subset _ hj, hc⟩), cut_on_curve]

theorem loadDoor_of (clean : CleanRule) : LoadDoor := by
  intro G g t i h c κ m z s₀ s hG hρ op hi hz hs tied done fol S key K u ht hu
  by_cases hk : t.slots = 0
  · exact loadDoor_plain clean hG hρ op hz hs tied done fol ht hk hu
  · exact loadDoor_packed clean hG hρ op hi hz hs tied done fol ht hk hu
end MoulinHelped.Live
