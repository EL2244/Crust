import MoulinHelped.Witness.Correct.Full
import MoulinHelped.Witness.PhaseBesideCoordinator.Step
open MoulinMajority MoulinHelped.Packed.CoordinatorWitness
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

section
variable {G : Setup} {g : Oracles} {t : Task G} {own : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)} {N : ℕ} (h : LCalm g t univ own q₀ N)
include h
theorem lateAtW_eq : ∀ n ≤ N, lateAtW g t univ own q₀ n = lateAt g t univ own q₀ n
  | 0, u => funext fun j => served_log _ (h.noask 0 u j (mem_univ j))
  | n + 1, u => funext fun j => by
    have no := h.noask (n + 1) u j (mem_univ j)
    rw [lq, lateAt] at no
    rw [lateAtW, lateAt, lateAtW_eq n (by omega)]
    split
    · rename_i e; rw [e] at no ⊢; exact served_log _ no
    · rename_i e; split
      exacts [(e _ _ ‹_›).elim, rfl]
theorem lqW_eq (n : ℕ) (u : n ≤ N) : lqW g t univ own q₀ n = lq g t univ own q₀ n := by unfold lqW lq; rw [lateAtW_eq h n u]
theorem calmW : LCalmW g t univ own q₀ N :=
  ⟨fun n u => lqW_eq h n u.le ▸ h.fly n u, fun n u => lqW_eq h n u.le ▸ h.echo n u, fun n u => lqW_eq h n u.le ▸ h.entry n u,
    fun n u => lqW_eq h n u ▸ h.noask n u⟩
end
abbrev T3 := trio 1
variable (xs : List (Move T3)) (A : ℕ → CorruptReply T3) (hA : ∀ e, (A e).mute = ∅) (i : Party T3) {S : Finset (Party T3)}
theorem hon_all {t : Task T3} (h : t.parties = univ) : hon t = univ := by rw [hon, h]; exact sdiff_empty
theorem keeps (key : KeyInfo) : ∀ j : Party T3, j ∈ (tb key).signers := by
  show ∀ j : Party T3, j ∈ (tb ⟨0, 0, 0, 0, 0⟩).signers; decide
theorem index_inj (b : ℕ) : Set.InjOn (fun j : Party T3 => b + j.val) (univ : Finset (Party T3)) := fun _ _ _ _ h => Fin.ext (by simpa using h)
theorem fit_at {t : Task T3} (ho : t.parties = univ) (hf : t.f = 1) {l : Party T3 → Vals} {c : ℕ → Vals} (h : ∀ j, l j = curve 1 c (T3.point j)) :
    ∃ F, fit T3.point t.parties t.f l = some F ∧ F 0 = c 0 := by
  rw [ho, hf]
  obtain ⟨F, e⟩ := fit_of_curve (s := univ) fun j _ => h j
  exact ⟨F, e, fit_unique trio_point_inj (fun a _ => trio_point_le a) (by rw [Finset.card_fin]; simp [trio]) e (fun j _ => h j) 0 (Nat.zero_le _)⟩
include hA
theorem hub_load {g : Oracles} {key T δ N} {κ : PrepResult T3} {w' : World T3} {sM : State T3} (base : BatchBase (w', (sM, false)) key)
    (he : BatchEarly key T δ batchReplies N fun _ => κ) (hl : BatchLate g key T δ batchReplies N (fun _ => κ) w'.committed sM 2) {no v x c m m₁ σ a w at' e w₀ s}
    (hg : Goes g (listed xs A) (gather (tb key) v false x) m σ (a, w, at') m₁ ((e + 1 : ℕ), (w₀, s))) :
    let own := keepB T δ batchReplies univ key 4 w'.committed (N - 1) (fun _ => κ) sM; let D₀ := D (tb key) T δ batchReplies N
    let q₀ := fun j => batchQ (tb key) key D₀ κ.revealed j
    (∀ j, Says g (tb key) univ own q₀ 0 j (w j) ∧ (at' j).2 = sM.runs.length + j) →
    LHalfW g (tb key) univ own no D₀ q₀ (fun j => sM.runs.length + j) 0 ∅ s →
    Can g (listed xs A) (coordAfterCommit (tb key) i S (openMaskedKey (tb key) i key (D₀.reply 4).word κ.revealed) v x true false c none) m σ fun y σ' =>
      ∃ p s', y = .inr (some p, fun j => sM.runs.length + j) ∧ lq g (tb key) univ own q₀ 2 i = .done (some p) ∧ σ' = ((e + 3 : ℕ), (w₀, s')) ∧
        LHalfW g (tb key) univ own no D₀ q₀ (fun j => sM.runs.length + j) 2 ∅ s' ∧ s.reports ⊆ s'.reports ∧ s'.attemptsSpent = s.attemptsSpent := by
  intro own D₀ q₀ sy half
  have calm := calmW hl.calm
  have eq := lqW_eq hl.calm
  obtain ⟨K, hK⟩ := keep_curve planned base.1 he base.2.2.2 (share_curve base)
  obtain ⟨K₁, one⟩ := load_one planned g key w' sM base T δ N _ he
  choose c₁ k₁ hc₁ hL₁ h1 hk₁ using one
  have sh (j) : ∃ F k, q₀ j = .send F k ∧ F.spread = true ∧ F.lists = true ∧ F.echo = univ ∧ ∀ o, (F.body o).toCoordinator = cut (2816, 0) (o .key - o .keyMask) :=
    ⟨_, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  choose F k hF sp ls ec tl using sh
  have h0 (j) : lqW g (tb key) univ own q₀ 0 j = .send (F j) (k j) := by simp only [lqW, lateAtW, hF j, servedW]
  have spr : lateSpread univ (lqW g (tb key) univ own q₀ 0) := ⟨i, mem_univ _, _, _, h0 i, sp i⟩
  have ne : (univ : Finset (Party T3)) ≠ ∅ := univ_nonempty_iff.2 ⟨i⟩ |>.ne_empty
  have told (j) : ((F j).body (own j)).toCoordinator = cut (2816, 0) (curve 1 K (T3.point j)) := by rw [tl, ← hK j]
  obtain ⟨F₀, hF₀, z₀⟩ := fit_at (t := tb key) rfl (tb_f key) (c := fun n => cut (2816, 0) (K n)) fun j => (told j).trans (map_curve (cutL (2816, 0)) _ K _)
  have c0 (j) : c₁ j 0 = codeword 1 (cut (2816, 0) (K 0)) (T3.point j) :=
    spread_own trio_point_inj (fun a _ => trio_point_le a) (tb_f key ▸ hc₁ j) (K := univ) subset_rfl (by rw [Finset.card_fin]; simp [trio]) _ K _ fun l _ => by
      rw [← told l, ← eq 0 (by omega)]
      show lateGot (tb key) univ own (lqW g (tb key) univ own q₀ 0) j l = _
      simp only [lateGot, if_pos spr, lateView, honest, formReply, decide_eq_true spr, if_true, h0 l, tb_f]
  have at₁ : (fun j => (at' j).2) = fun j : Party T3 => sM.runs.length + j := funext fun j => (sy j).2
  have h1' (j) : lqW g (tb key) univ own q₀ 1 j = .send (listSent (tb key) j (2816, 0) (c₁ j)) (k₁ j) := by rw [eq 1 (by omega)]; exact h1 j
  have ent (j) : ((listSent (tb key) j (2816, 0) (c₁ j)).body (own j)).entry j = codeword 1 (cut (2816, 0) (K 0)) (T3.point j) := by
    simp only [listSent, show j ∈ (tb key).parties from mem_univ j, if_true, c0 j, tb_f]; exact Run.cat_symbols _ _ _
  obtain ⟨F₁, hF₁, -⟩ := fit_at (t := tb key) rfl (tb_f key) (c := groups 1 (cut (2816, 0) (K 0))) ent
  obtain ⟨F₂, hF₂⟩ : ∃ F, (if (listSent (tb key) i (2816, 0) (c₁ i)).lists then fit T3.point (tb key).parties (tb key).f
      (fun j => ((listSent (tb key) j (2816, 0) (c₁ j)).body (own j)).entry j) else some 0) = some F := by split_ifs; exacts [⟨_, hF₁⟩, ⟨_, rfl⟩]
  obtain ⟨p, hp⟩ := hl.ends i
  refine late_step (φ := some) _ i rfl (congrArg Prod.snd (served_map _ _)).symm h0 (fun j => (sy j).1.1 _ _ (h0 j)) (iff_of_true (sp i) spr) (ec i ▸ ne) hg
    (fun j => (if_pos (sp i)).symm) nofun (by rw [if_pos (ls i)]; exact hF₀) fun p₁ v₁ r₁ u₁ e₁ => ?_
  rw [if_pos rfl, at₁, if_pos (sp i)]
  obtain ⟨w₂, a₂, m₂, s₂, g₂, half₂, sy₂, rp₂, mt₂⟩ := gather_next (tb key) univ own no D₀ q₀ rfl (hon_all rfl) (index_inj _) (by omega : 0 < 2) calm half
    xs A e (hA _) r₁ u₁ (c := fun j => (at' j).2) (fun j _ => (sy j).2) w₀ m₁
  obtain ⟨f', k', a1, -, sp1⟩ := calm.fly 1 (by omega) i (mem_univ _)
  cases (h1' i).symm.trans a1
  refine late_step (φ := some) _ i rfl (e₁.trans (congrArg Prod.snd (lq_succ g _ univ own q₀ (h0 i)).symm)) h1' (fun j => (sy₂ j (mem_univ _)).1 _ _ (h1' j))
    sp1 ne g₂ (fun j => (if_neg Bool.false_ne_true).symm) (fun d hd j => by cases hd; rw [ent, z₀, tb_f]) hF₂ fun p₂ v₂ r₂ u₂ e₂ => ?_
  obtain ⟨w₃, a₃, m₃, s₃, g₃, half₃, sy₃, rp₃, mt₃⟩ := gather_next (tb key) univ own no D₀ q₀ rfl (hon_all rfl) (index_inj _) (by omega : 1 < 2) calm half₂
    xs A (e + 1) (hA _) r₂ u₂ (c := fun j => sM.runs.length + j) (fun _ _ => rfl) w₀ m₂
  refine late_served _ i p₂ ?_
  obtain ⟨p', e', h'⟩ := map_done ((e₂.trans (congrArg Prod.snd (lq_succ g _ univ own q₀ (h1' i)).symm)).trans ((congrFun (eq 2 le_rfl) i).trans hp))
  cases h'
  refine ⟨_, m₃, _, e' ▸ Run.late_done _ i p g₃ (fun j _ i' => ?_) fun j u => ((mem_sdiff.1 u).2 (keeps key j)).elim, p, s₃, rfl, hp, rfl, half₃, fun _ u => rp₃ (rp₂ u), mt₃.trans mt₂⟩
  obtain ⟨pj, hj⟩ := hl.ends j
  exact (sy₃ j (mem_univ _)).2 _ ((congrFun (eq 2 le_rfl) j).trans hj) i'
omit hA in
theorem open_lists {G : Setup} (g : Oracles) (t : Task G) (i p ts m mu) : ∃ f k, (walkLogW g (waveQ t i p ts m mu) []).2 = .send f k ∧
    f.lists = false ∧ f.spread = false := ⟨_, _, rfl, rfl, rfl⟩
theorem hub_wave (own : Party T3 → ℕ × OutputShares) (p : Party T3 → ReadyBatch) (D₀ : Transcript T3) (msg : Bytes) (hold : D₀.task.parties = univ) (hf : D₀.task.f = 1)
    (hA0 : ∀ j, (p j).A = 0) (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo fineTable own p D₀ [0] msg j) {cz}
    (hz : fit T3.point D₀.task.parties D₀.task.f (fun j => zPoints (own j).2) = some cz) {v x c m m₁ σ a w at' e w₀ s b}
    (hg : Goes fineTable (listed xs A) (gather D₀.task v true x) m σ (a, w, at') m₁ ((e + 1 : ℕ), (w₀, s)))
    (sy : ∀ j, Says fineTable D₀.task univ (fun j => (own j).2) (waveQ₀ fineTable p D₀ [0] msg) 0 j (w j) ∧ (at' j).2 = b + j)
    (half : LHalfW fineTable D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] msg) (waveQ₀ fineTable p D₀ [0] msg) (fun j => b + j) 0 ∅ s) :
    Can fineTable (listed xs A) (coordAfterCommit D₀.task i S (signing D₀.task i (p i) [0] msg) v x true true c none) m σ fun y σ' =>
      ∃ c' s', y = .inr (none, c') ∧ σ' = ((e + 6 : ℕ), (w₀, s')) ∧ s.reports ⊆ s'.reports ∧
      ∃ lb cb, fit T3.point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧
        a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] msg).past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆,
          a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = 0 ∧ b₅.entry j = lb j ∧ b₆.toCoordinator = zPoints (own j).2 := by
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
  refine late_step (φ := fun _ => none) _ i rfl ((congrArg Prod.snd (served_map _ _)).symm.trans (by
      simp only [lqW, lateAtW, q₀, waveQ₀, waveQ, hw]; rfl)) (fl 0 (by omega)) (fun j => (sy j).1.1 _ _ (fl 0 _ j)) (sp 0 (by omega) i)
    ((k0 i).1 ▸ ne) hg (fun _ => rfl) nofun (if_neg (by simp [(use (n := 0) (j := i) (by omega) (open_lists g D₀.task i (p i) [0] msg _)).1]))
    fun p₁ v₁ r₁ u₁ e₁ => ?_
  rw [if_pos rfl, at₁, if_neg (by simp [← (k0 i).2])]
  obtain ⟨w₁, a₁, m₁, s₁, g₁, half₁, sy₁, rp₁, -⟩ := nx (by omega) half e r₁ u₁ m₁ (fun j => (at' j).2) fun j _ => (sy j).2
  obtain ⟨G₁, hG₁, y₁⟩ := any 1 (by omega) hF₁
  refine late_step _ i rfl (onw (by omega) e₁) (fl 1 (by omega)) (fun j => (sy₁ j (mem_univ _)).1 _ _ (fl 1 _ j)) (sp 1 (by omega) i)
    ((k1 i).1 ▸ ne) g₁ (fun _ => (if_pos (k1 i).2.symm).symm) nofun hG₁ fun p₂ v₂ r₂ u₂ e₂ => ?_
  rw [if_neg Bool.false_ne_true, if_pos (k1 i).2.symm, y₁ z₁]
  obtain ⟨w₂, a₂, m₂, s₂, g₂, half₂, sy₂, rp₂, -⟩ := nx (by omega) half₁ (e + 1) r₂ u₂ m₁ _ fun _ _ => rfl
  obtain ⟨G₂, hG₂, -⟩ := any 2 (by omega) (lst 2 (by omega) (fun j => (k2 j).2.symm) ▸ h2 i)
  refine late_step _ i rfl (onw (by omega) e₂) (fl 2 (by omega)) (fun j => (sy₂ j (mem_univ _)).1 _ _ (fl 2 _ j)) (sp 2 (by omega) i)
    ((k2 i).1 ▸ ne) g₂ (fun _ => (if_neg (by simp [← (k2 i).2])).symm) (fun d hd j => ?_) hG₂ fun p₃ v₃ r₃ u₃ e₃ => ?_
  · cases hd
    rw [(use (n := 2) (by omega) (wave_sends_three g D₀.task j (p j) [0] msg _ _ _ (h1 j))).2, z1, zero, if_pos (hold ▸ mem_univ j)]
    funext k; simp [cat]
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k2 i).2])]
  obtain ⟨w₃, a₃, m₃, s₃, g₃, half₃, sy₃, rp₃, -⟩ := nx (by omega) half₂ (e + 2) r₃ u₃ m₂ _ fun _ _ => rfl
  obtain ⟨G₃, hG₃, -⟩ := any 3 (by omega) (lst 3 (by omega) (fun j => (k3 j).2.symm) ▸ h3 i)
  refine late_step _ i rfl (onw (by omega) e₃) (fl 3 (by omega)) (fun j => (sy₃ j (mem_univ _)).1 _ _ (fl 3 _ j)) (sp 3 (by omega) i)
    ((k3 i).1 ▸ ne) g₃ (fun _ => (if_neg (by simp [← (k3 i).2])).symm) nofun hG₃ fun p₄ v₄ r₄ u₄ e₄ => ?_
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k3 i).2])]
  obtain ⟨w₄, a₄, m₄, s₄, g₄, half₄, sy₄, rp₄, -⟩ := nx (by omega) half₃ (e + 3) r₄ u₄ m₃ _ fun _ _ => rfl
  obtain ⟨G₄, hG₄, -⟩ := any 4 (by omega) (lst 4 (by omega) (fun j => (k4 j).2.symm) ▸ h4 i)
  refine late_step _ i rfl (onw (by omega) e₄) (fl 4 (by omega)) (fun j => (sy₄ j (mem_univ _)).1 _ _ (fl 4 _ j)) (sp 4 (by omega) i)
    ((k4 i).1 ▸ ne) g₄ (fun _ => (if_neg (by simp [← (k4 i).2])).symm) nofun hG₄ fun p₅ v₅ r₅ u₅ e₅ => ?_
  rw [if_neg Bool.false_ne_true, if_neg (by simp [← (k4 i).2])]
  obtain ⟨w₅, a₅, m₅, s₅, g₅, half₅, sy₅, rp₅, -⟩ := nx (by omega) half₄ (e + 4) r₅ u₅ m₄ _ fun _ _ => rfl
  refine late_end _ i (onw (by omega) e₅) (fl 5 le_rfl) (fun j => (sy₅ j (mem_univ _)).1 _ _ (fl 5 _ j)) (k5 i).1.symm g₅ (by rw [funext t5]; exact hz)
    ⟨_, s₅, rfl, rfl, fun _ u => rp₅ (rp₄ (rp₃ (rp₂ (rp₁ u)))), _, c4 i, h4 i, (tk i).2, fun j => ?_⟩
  have hr := half₅.runs j (mem_univ _)
  rw [if_neg (notMem_empty j)] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ o (fun j => (own j).1) (waveDg D₀ [0] msg) q₀ 5 j
  have hown := lrunW_own g D₀.task univ o (fun j => (own j).1) (waveDg D₀ [0] msg) q₀ (fl 5 le_rfl j)
  refine ⟨_, List.mem_of_getElem? hr, hseat, hown, by rw [(lrunW_fly g D₀.task univ _ _ _ _ (fl 5 le_rfl j)).1]; rfl, by rw [hdg, DlW_t]; rfl, by rw [hdg]; rfl,
    (f 0 (by omega) j).body (o j), _, (f 2 (by omega) j).body (o j), (f 3 (by omega) j).body (o j), _, _, ?_, t1 j,
    congrFun (lst 4 (by omega) fun j => (k4 j).2.symm) j, t5 j⟩
  simp only [lrunW, fl 0 (by omega), fl 1 (by omega), fl 2 (by omega), fl 3 (by omega), fl 4 (by omega), fl 5 le_rfl, settleRun, List.map_cons, List.map_nil]
end MoulinHelped.Witness.Beside
