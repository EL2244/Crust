import MoulinHelped.Fallback.Witness.SixSteps
/-! A six-round phase among three honest parties, with the rounds that the coordinator keeps. -/
open MoulinHelped.Packed.CoordinatorWitness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common Fallback
open Moulin.Proof.Box (Ora X)
variable (xs : List (Move T3)) (A : ℕ → CorruptReply T3) (hA : ∀ e, (A e).mute = ∅) (i : Party T3) {S : Finset (Party T3)}
include hA
theorem seen_wave (own : Party T3 → ℕ × OutputShares) (p : Party T3 → ReadyBatch) (D₀ : Transcript T3) (msg : Bytes) (hold : D₀.task.parties = univ) (hf : D₀.task.f = 1)
    (hA0 : ∀ j, (p j).A = 0) (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo fineTable own p D₀ [0] msg j) {cz}
    (hz : fit T3.point D₀.task.parties D₀.task.f (fun j => zPoints (own j).2) = some cz) {v x c m m₁ σ a w at' e w₀ s b}
    (hg : Goes fineTable (listed xs A) (gather D₀.task v true x) m σ (a, w, at') m₁ ((e + 1 : ℕ), (w₀, s)))
    (sy : ∀ j, Says fineTable D₀.task univ (fun j => (own j).2) (waveQ₀ fineTable p D₀ [0] msg) 0 j (w j) ∧ (at' j).2 = b + j)
    (half : LHalfW fineTable D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] msg) (waveQ₀ fineTable p D₀ [0] msg) (fun j => b + j) 0 ∅ s) :
    Can fineTable (listed xs A) (seenAfterCommit D₀.task i S (signing D₀.task i (p i) [0] msg) v x true true c none) m σ fun y σ' =>
      ∃ c' s' r₀ r₁ r₂ r₃ r₄ r₅, y = .inr (none, c', [r₀, r₁, r₂, r₃, r₄, r₅]) ∧ σ' = ((e + 6 : ℕ), (w₀, s')) ∧ s.reports ⊆ s'.reports ∧
      r₁.fitted.getD 0 0 = 0 ∧ (r₄.fitted.getD 0 0 0).1 = 1 ∧ r₅.fitted = some cz ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧
        a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] msg).past ∧ a.log.length = 6 := by
  set g := fineTable
  have hH : ∀ y, g (.h y) = Shared.Gauss.Live.fineOut := fun _ => rfl
  set q₀ := waveQ₀ g p D₀ [0] msg
  set o := fun j => (own j).2
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] msg _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] msg _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ o q₀ n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (show n < 6 by omega) j (wave_nofail_of g own p D₀ [0] msg hgo n hn j)
  have calm := lcalm_ofW D₀.task g o q₀ 5 hq (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at calm
  choose c1 c2 c3 c4 h1 h2 hl h3 h4 ht using hgo
  choose f k fl using hfly
  let γ (n j) := heardAtW g D₀.task univ o q₀ n j
  have use {n j} {P : Outgoing T3 OutputShares → Prop} (u : n ≤ 5) (h : ∃ f k, (walkLogW g (q₀ j) ((List.range n).map (γ · j))).2 = .send f k ∧ P f) : P (f n u j) := by
    obtain ⟨f', k', b, c⟩ := h
    cases (fl n u j).symm.trans ((lqW_walk g D₀.task univ o q₀ n j).trans b)
    exact c
  have kind (n u j) : (waveKinds D₀.task)[n]? = some ((f n u j).echo, (f n u j).spread) := by
    have := kinds_lqW D₀.task g univ o q₀ _ hq hk n j
    rw [fl n u j] at this
    obtain ⟨e, s, ks, a, b, c, -⟩ := this
    rw [b, c, ← List.head?_drop, a]; rfl
  have ne : D₀.task.parties ≠ ∅ := by rw [hold]; exact (univ_nonempty_iff.2 ⟨i⟩).ne_empty
  have sp (n) (u : n < 5) (j) : (f n u.le j).spread = true ↔ lateSpread univ (lqW g D₀.task univ o q₀ n) := by
    obtain ⟨f', k', a, -, b⟩ := calm.fly n u j (mem_univ j)
    cases (fl n u.le j).symm.trans a; exact b
  have lst (n) (u : n < 5) (ns : ∀ j, (f n u.le j).spread = false) : (fun j => ((f n u.le j).body (o j)).entry j) = (γ n i).2 := funext fun j => by
    rw [calm.entry n u j (mem_univ j) _ _ (fl n u.le j) j (mem_univ j)]
    simp only [γ, heardAtW, lateGot, if_neg (mt (sp n u j).2 (by simp [ns j]))]
  have k0 (j) := Prod.mk.inj (Option.some.inj (kind 0 (by omega) j))
  have k1 (j) := Prod.mk.inj (Option.some.inj (kind 1 (by omega) j))
  have k2 (j) := Prod.mk.inj (Option.some.inj (kind 2 (by omega) j))
  have k3 (j) := Prod.mk.inj (Option.some.inj (kind 3 (by omega) j))
  have k4 (j) := Prod.mk.inj (Option.some.inj (kind 4 (by omega) j))
  have k5 (j) := Prod.mk.inj (Option.some.inj (kind 5 (by omega) j))
  have t1 (j) : ((f 1 (by omega) j).body (o j)).toCoordinator = 0 := by
    rw [(use (n := 1) (by omega) (wave_sends_two g D₀.task j (p j) [0] msg _ _)).2, hA0, signW_zero (hnx j)]
    funext k; simp [cut]
  have zero (e) : codeword D₀.task.f (0 : Vals) e = 0 := by funext k; simp [codeword, curve]
  have z1 (j) : c1 j 0 = 0 := fit_zero_at _ _ (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) _
    (by rw [hold, hf, Finset.card_fin]; simp [trio]) (fun l _ => by
      rw [heardW_spread g D₀.task univ o q₀ (mem_univ l) (fl 1 (by omega) l) (k1 l).2.symm j, t1, zero]) (h1 j)
  have tk (j) : takenW g D₀.task (p j) [0] (muAt g (p j) msg) (c2 j) (c4 j) = [0] ∧ (c4 j 0 0).1 = 1 := by
    have ht := ht j
    unfold takenW at ht ⊢
    rw [liveW_fine D₀.task hH] at ht ⊢
    by_cases c : (c4 j 0 (List.idxOf 0 [0])).1 = 1
    · exact ⟨List.filter_cons_of_pos (by simpa using c), c⟩
    · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
  have t5 (j) : ((f 5 le_rfl j).body (o j)).toCoordinator = zPoints (o j) := by
    rw [use (n := 5) le_rfl (wave_sends_six g D₀.task j (p j) [0] msg _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j)), (tk j).1, zPoints]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_fine D₀.task hH]
  obtain ⟨F₁, hF₁, z₁⟩ := fit_at hold hf (l := fun j => ((f 1 (by omega) j).body (o j)).toCoordinator) (c := fun _ => 0) fun j => by rw [t1, curve_zero_vals]
  have any (n) (u : n < 5) {P : Party T3 → Vals} {c} (h : fit T3.point D₀.task.parties D₀.task.f P = some c) :
      ∃ F, (if (f n u.le i).lists then fit T3.point D₀.task.parties D₀.task.f P else some 0) = some F ∧ (c 0 = 0 → F 0 = 0) := by
    split_ifs; exacts [⟨c, h, id⟩, ⟨0, rfl, fun _ => rfl⟩]
  have nx {n} (u : n < 5) {s} (hs : LHalfW g D₀.task univ o (fun j => (own j).1) (waveDg D₀ [0] msg) q₀ (fun j => b + j) n ∅ s) (e) {v : View T3} (r u') (m)
      (c : Party T3 → ℕ) (hc : ∀ j ∈ univ, c j = b + j) :=
    gather_next D₀.task univ o (fun j => (own j).1) (waveDg D₀ [0] msg) q₀ rfl (hon_all hold) (index_inj b) u calm hs xs A e (hA _) (v := v) r u'
      (c := c) hc w₀ m
  have onw {n} (u : n < 5) {y} (h : y = (servedW g (k n u.le i (lateView D₀.task univ o (lqW g D₀.task univ o q₀ n)).broadcast
      (lateGot D₀.task univ o (lqW g D₀.task univ o q₀ n) i))).2) : y = lqW g D₀.task univ o q₀ (n + 1) i :=
    h.trans (congrArg Prod.snd (lq_succ g _ univ o q₀ (fl n u.le i)).symm)
  have at₁ : (fun j => (at' j).2) = fun j : Party T3 => b + j := funext fun j => (sy j).2
  obtain ⟨kw, hw, -⟩ := signing_start D₀.task i (p i) [0] msg
  refine seen_step (φ := fun _ => none) _ i rfl ((congrArg Prod.snd (served_map _ _)).symm.trans (by
      simp only [lqW, lateAtW, q₀, waveQ₀, waveQ, hw]; rfl)) (fl 0 (by omega)) (fun j => (sy j).1.1 _ _ (fl 0 _ j)) (sp 0 (by omega) i)
    ((k0 i).1 ▸ ne) hg (fun _ => rfl) nofun (if_neg (by simp [(use (n := 0) (j := i) (by omega) (open_lists g D₀.task i (p i) [0] msg _)).1]))
    fun p₁ v₁ r₁ u₁ e₁ => ?_
  rw [if_pos rfl, at₁, if_neg (by simp [← (k0 i).2])]
  obtain ⟨w₁, a₁, m₁, s₁, g₁, half₁, sy₁, rp₁, -⟩ := nx (by omega) half e r₁ u₁ m₁ (fun j => (at' j).2) fun j _ => (sy j).2
  obtain ⟨G₁, hG₁, y₁⟩ := any 1 (by omega) hF₁
  refine seen_step _ i rfl (onw (by omega) e₁) (fl 1 (by omega)) (fun j => (sy₁ j (mem_univ _)).1 _ _ (fl 1 _ j)) (sp 1 (by omega) i)
    ((k1 i).1 ▸ ne) g₁ (fun _ => (if_pos (k1 i).2.symm).symm) nofun hG₁ fun p₂ v₂ r₂ u₂ e₂ => ?_
  rw [if_neg Bool.false_ne_true, if_pos (k1 i).2.symm, y₁ z₁]
  obtain ⟨w₂, a₂, m₂, s₂, g₂, half₂, sy₂, rp₂, -⟩ := nx (by omega) half₁ (e + 1) r₂ u₂ m₁ _ fun _ _ => rfl
  obtain ⟨G₂, hG₂, -⟩ := any 2 (by omega) (lst 2 (by omega) (fun j => (k2 j).2.symm) ▸ h2 i)
  refine seen_step _ i rfl (onw (by omega) e₂) (fl 2 (by omega)) (fun j => (sy₂ j (mem_univ _)).1 _ _ (fl 2 _ j)) (sp 2 (by omega) i)
    ((k2 i).1 ▸ ne) g₂ (fun _ => (if_neg (by simp [← (k2 i).2])).symm) (fun d hd j => ?_) hG₂ fun p₃ v₃ r₃ u₃ e₃ => ?_
  · cases hd
    rw [(use (n := 2) (by omega) (wave_sends_three g D₀.task j (p j) [0] msg _ _ _ (h1 j))).2, z1, zero, if_pos (hold ▸ mem_univ j)]
    funext k; simp [cat]
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k2 i).2])]
  obtain ⟨w₃, a₃, m₃, s₃, g₃, half₃, sy₃, rp₃, -⟩ := nx (by omega) half₂ (e + 2) r₃ u₃ m₂ _ fun _ _ => rfl
  obtain ⟨G₃, hG₃, -⟩ := any 3 (by omega) (lst 3 (by omega) (fun j => (k3 j).2.symm) ▸ h3 i)
  refine seen_step _ i rfl (onw (by omega) e₃) (fl 3 (by omega)) (fun j => (sy₃ j (mem_univ _)).1 _ _ (fl 3 _ j)) (sp 3 (by omega) i)
    ((k3 i).1 ▸ ne) g₃ (fun _ => (if_neg (by simp [← (k3 i).2])).symm) nofun hG₃ fun p₄ v₄ r₄ u₄ e₄ => ?_
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k3 i).2])]
  obtain ⟨w₄, a₄, m₄, s₄, g₄, half₄, sy₄, rp₄, -⟩ := nx (by omega) half₃ (e + 3) r₄ u₄ m₃ _ fun _ _ => rfl
  have l4 : (f 4 (by omega) i).lists = true := (use (n := 4) (by omega) (five_lists g D₀.task i (p i) [0] msg _ _ _ _ _ (h1 i) (h2 i) (hl i) (h3 i))).trans
    (decide_eq_true (hold ▸ mem_univ i))
  have hG₄ : (if (f 4 (by omega) i).lists then fit T3.point D₀.task.parties D₀.task.f (fun j => ((f 4 (by omega) j).body (o j)).entry j) else some 0) = some (c4 i) :=
    (if_pos l4).trans (lst 4 (by omega) (fun j => (k4 j).2.symm) ▸ h4 i)
  refine seen_step _ i rfl (onw (by omega) e₄) (fl 4 (by omega)) (fun j => (sy₄ j (mem_univ _)).1 _ _ (fl 4 _ j)) (sp 4 (by omega) i)
    ((k4 i).1 ▸ ne) g₄ (fun _ => (if_neg (by simp [← (k4 i).2])).symm) nofun hG₄ fun p₅ v₅ r₅ u₅ e₅ => ?_
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k4 i).2])]
  obtain ⟨w₅, a₅, m₅, s₅, g₅, half₅, sy₅, rp₅, -⟩ := nx (by omega) half₄ (e + 4) r₅ u₅ m₄ _ fun _ _ => rfl
  refine seen_end _ i (onw (by omega) e₅) (fl 5 le_rfl) (fun j => (sy₅ j (mem_univ _)).1 _ _ (fl 5 _ j)) (k5 i).1.symm g₅ (by rw [funext t5]; exact hz)
    ⟨_, s₅, _, _, _, _, _, _, rfl, rfl, fun _ u => rp₅ (rp₄ (rp₃ (rp₂ (rp₁ u)))), ?_, ?_, rfl, fun j => ?_⟩
  · simp only [roundOf]; split_ifs; exacts [y₁ z₁, rfl]
  · simp only [roundOf, l4, if_true]; exact (tk i).2
  have hr := half₅.runs j (mem_univ _)
  rw [if_neg (notMem_empty j)] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ o (fun j => (own j).1) (waveDg D₀ [0] msg) q₀ 5 j
  refine ⟨_, List.mem_of_getElem? hr, hseat, by rw [hdg, DlW_t]; rfl, by rw [hdg]; rfl, ?_⟩
  simp only [lrunW, fl 0 (by omega), fl 1 (by omega), fl 2 (by omega), fl 3 (by omega), fl 4 (by omega), fl 5 le_rfl, settleRun, List.length_cons, List.length_nil]
end MoulinHelped.Witness.Beside
