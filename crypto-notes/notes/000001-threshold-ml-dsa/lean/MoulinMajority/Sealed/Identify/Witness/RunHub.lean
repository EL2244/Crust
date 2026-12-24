import MoulinMajority.Sealed.Identify.Witness.RunLate
import MoulinMajority.Sealed.Witness.Signs
import MoulinMajority.Witness.PhaseBesideCoordinator.Late
/-! # The load and the phase beside the coordinator -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Witness.Beside MoulinMajority.Packed.CoordinatorWitness
open Shared.Games Moulin.Proof
variable {V : Type}

theorem next_eq {G : Setup} {g : Oracles} {t : Task G} (h0 : t.slots = 0) {u q₀ n i s k} (hf : lqW g t univ u q₀ n i = .send s k)
    (hsp : s.spread = true ↔ lateSpread univ (lqW g t univ u q₀ n)) : let b j := Seen.bodyOf (lqW g t univ u q₀ n j) (u j)
    (servedW g (k (common t s.spread b {}) (if s.spread then handedTo t s.spread b i false else (common t s.spread b {}).list))).2 = lqW g t univ u q₀ (n + 1) i := by
  intro b
  have e : s.spread = decide (lateSpread univ (lqW g t univ u q₀ n)) := by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hsp
  rw [← (view_eq (u := u) t h0 _ e i).2, ← (view_eq (u := u) t h0 _ e i).1]
  exact (congrArg Prod.snd (lq_succ g _ univ u q₀ hf)).symm
variable {F : Form T3 V} {o : Tables T3} {a : Answer T3} {z : Request (types T3 V)} {H : Held T3} {σ : Bool} {K : Party T3 × Party T3 → Dig} {dec : Bytes → Inner T3}
  {h : Record T3} {x : Party T3 → Input T3 V} {i : Party T3} {key : KeyInfo}
theorem load_hub (hm : a.mute = ∅) (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) {T δ N} {κ : PrepResult T3} {w' : World T3} {sM : State T3}
    (base : BatchBase (w', (sM, false)) key) (he : BatchEarly key T δ batchReplies N fun _ => κ) (hl : BatchLate (ora o) key T δ batchReplies N (fun _ => κ) w'.committed sM 2)
    {c c₃ c₄ c₅ x₃ x₄ x₅ d y₃ y₄} (hd : 1 < d) (th : h.th = x₃.1) (e : ran o (toAll F 0 x) c = (x₃.2, c₃)) :
    let own := keepB T δ batchReplies univ key 4 w'.committed (N - 1) (fun _ => κ) sM; let D₀ := D (tb key) T δ batchReplies N
    let q₀ := fun j => batchQ (tb key) key D₀ κ.revealed j
    Carried o K dec x₃.1 d x₃.2 (fun j => Seen.bodyOf (lq (ora o) (tb key) univ own q₀ 0 j) (own j)) y₃ → ran o (relay F dec (tb key) true {} x₃) c₃ = (x₄, c₄) →
    Carried o K dec x₄.1 (d + 1) x₄.2 (fun j => Seen.bodyOf (lq (ora o) (tb key) univ own q₀ 1 j) (own j)) y₄ → ran o (relay F dec (tb key) false {} x₄) c₄ = (x₅, c₅) →
    (∀ j, x₅.2 j = .nothing) → Reaches o a z σ c₅ (fun v => ∃ p h', v = .inr (some p, h') ∧ lq (ora o) (tb key) univ own q₀ 2 i = .done (some p))
      (late (fun _ _ _ m => some (dec m)) (tb key) i (fun _ => 0) none (openMaskedKey (tb key) i key (D₀.reply 4).word κ.revealed) h x false none) H σ c := by
  intro own D₀ q₀ ca₃ e₄ ca₄ e₅ qu
  set g := ora o
  have calm := calmW hl.calm
  have eq := lqW_eq hl.calm
  obtain ⟨Ky, hK⟩ := keep_curve planned base.1 he base.2.2.2 (share_curve base)
  obtain ⟨K₁, one⟩ := load_one planned g key w' sM base T δ N _ he
  choose c₁ k₁ hc₁ hL₁ h1 hk₁ using one
  have sh (j) : ∃ F k, q₀ j = .send F k ∧ F.spread = true ∧ F.lists = true ∧ F.echo = univ ∧ ∀ o, (F.body o).toCoordinator = cut (2816, 0) (o .key - o .keyMask) :=
    ⟨_, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  choose f k hF sp ls ec tl using sh
  have h0 (j) : lqW g (tb key) univ own q₀ 0 j = .send (f j) (k j) := by simp only [lqW, lateAtW, hF j, servedW]
  have spr : lateSpread univ (lqW g (tb key) univ own q₀ 0) := ⟨i, mem_univ _, _, _, h0 i, sp i⟩
  have ne : (univ : Finset (Party T3)) ≠ ∅ := univ_nonempty_iff.2 ⟨i⟩ |>.ne_empty
  have told (j) : ((f j).body (own j)).toCoordinator = cut (2816, 0) (curve 1 Ky (T3.point j)) := by rw [tl, ← hK j]
  obtain ⟨F₀, hF₀, z₀⟩ := fit_at (t := tb key) rfl (tb_f key) (c := fun n => cut (2816, 0) (Ky n)) fun j => (told j).trans (map_curve (cutL (2816, 0)) _ Ky _)
  have c0 (j) : c₁ j 0 = codeword 1 (cut (2816, 0) (Ky 0)) (T3.point j) :=
    spread_own trio_point_inj (fun a _ => trio_point_le a) (tb_f key ▸ hc₁ j) (K := univ) subset_rfl (by rw [Finset.card_fin]; simp [trio]) _ Ky _ fun l _ => by
      rw [← told l, ← eq 0 (by omega)]
      show lateGot (tb key) univ own (lqW g (tb key) univ own q₀ 0) j l = _
      simp only [lateGot, if_pos spr, lateView, Witness.honest, formReply, decide_eq_true spr, if_true, h0 l, tb_f]
  have h1' (j) : lqW g (tb key) univ own q₀ 1 j = .send (Witness.listSent (tb key) j (2816, 0) (c₁ j)) (k₁ j) := by rw [eq 1 (by omega)]; exact h1 j
  have ent (j) : ((Witness.listSent (tb key) j (2816, 0) (c₁ j)).body (own j)).entry j = codeword 1 (cut (2816, 0) (Ky 0)) (T3.point j) := by
    simp only [Witness.listSent, show j ∈ (tb key).parties from mem_univ j, if_true, c0 j, tb_f]; exact Run.cat_symbols _ _ _
  obtain ⟨F₁, hF₁, -⟩ := fit_at (t := tb key) rfl (tb_f key) (c := groups 1 (cut (2816, 0) (Ky 0))) ent
  obtain ⟨F₂, hF₂⟩ : ∃ F, (if (Witness.listSent (tb key) i (2816, 0) (c₁ i)).lists then fit T3.point (tb key).parties (tb key).f
      (fun j => ((Witness.listSent (tb key) j (2816, 0) (c₁ j)).body (own j)).entry j) else some 0) = some F := by split_ifs; exacts [⟨_, hF₁⟩, ⟨_, rfl⟩]
  obtain ⟨p, hp⟩ := hl.ends i
  obtain ⟨f', k', a1, -, sp1⟩ := calm.fly 1 (by omega) i (mem_univ _)
  cases (h1' i).symm.trans a1
  rw [← eq 0 (by omega)] at ca₃; rw [← eq 1 (by omega)] at ca₄
  obtain ⟨th₃, w₃⟩ := x₃
  subst th
  refine load_step (φ := some) rfl hm e hδ ((congrArg Prod.snd (served_map _ _)).symm.trans (h0 i)) ca₃ (by omega) (ec i ▸ ne)
    (pts := fun j => ((f j).body (own j)).toCoordinator) (fun j => by rw [if_pos (sp i), h0]; rfl) nofun (by rw [if_pos (ls i)]; exact hF₀) ((sp i).symm ▸ e₄)
    fun H₁ h₁ x₁ p₁ _ t₁ r₁ e₁ => ?_
  rw [if_pos (sp i)]
  obtain ⟨th₄, w₄⟩ := x₄
  subst t₁
  refine load_step (φ := some) rfl hm r₁ hδ ((e₁.trans (next_eq rfl (h0 i) (iff_of_true (sp i) spr))).trans (h1' i)) ca₄ (by omega) ne
    (pts := fun j => ((Witness.listSent (tb key) j (2816, 0) (c₁ j)).body (own j)).entry j) (fun j => by rw [if_neg (by exact Bool.false_ne_true), h1']; rfl)
    (fun d hd j => by cases hd; rw [ent, z₀, tb_f]) hF₂ e₅ fun H₂ h₂ x₂ p₂ _ _ r₂ e₂ => ?_
  refine late_served p₂ ?_
  obtain ⟨p', e', h'⟩ := map_done ((e₂.trans (next_eq rfl (h1' i) sp1)).trans ((congrFun (eq 2 le_rfl) i).trans hp))
  cases h'
  rw [e']
  exact late_done rfl hm r₂ qu ⟨p, h₂, rfl, hp⟩
theorem wave_hub (hm : a.mute = ∅) (ho : ora o = fineTable) (own : Party T3 → ℕ × OutputShares) (p : Party T3 → ReadyBatch)
    (hA0 : ∀ j, (p j).A = 0) (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo fineTable own p ⟨tb key, []⟩ [0] [] j) {cz}
    (hz : fit T3.point univ 1 (fun j => zPoints (own j).2) = some cz) {rd c₀} {c : ℕ → Config (layered F)} {w : ℕ → Party T3 → Word T3} {y : ℕ → Party T3 → Party T3 → Mac}
    (e : ran o (toAll F 0 x) c₀ = (w 0, c 0))
    (hw : ∀ n ≤ 5, ∀ j, w n j = .clear (Seen.bodyOf (lqW fineTable (tb key) univ (fun j => (own j).2) (waveQ₀ fineTable p ⟨tb key, []⟩ [0] []) n j) (own j).2) (y n j))
    (step : ∀ n < 5, ran o (pass F (tb key) (decide (n = 1)) (w n)) (c n) = (w (n + 1), c (n + 1))) :
    Reaches o a z σ (c 5) (fun v => v = .inr (none, h)) (late rd (tb key) i (fun _ => 0) (some 0) (signing (tb key) i (p i) [0] []) h x true none) H σ c₀ := by
  set g := fineTable
  let D₀ : Transcript T3 := ⟨tb key, []⟩
  have hold : D₀.task.parties = univ := rfl
  have hf : D₀.task.f = 1 := tb_f key
  have hH : ∀ y, g (.h y) = Shared.Gauss.Live.fineOut := fun _ => rfl
  set q₀ := waveQ₀ g p D₀ [0] []
  set u := fun j => (own j).2
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] [] _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] [] _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ u q₀ n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (show n < 6 by omega) j (wave_nofail_of g own p D₀ [0] [] hgo n hn j)
  have calm := lcalm_ofW D₀.task g u q₀ 5 hq (fun n hn j _ => hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at calm
  choose c1 c2 c3 c4 h1 h2 hl h3 h4 ht using hgo
  choose f k fl using hfly
  let γ (n j) := heardAtW g D₀.task univ u q₀ n j
  have use {n j} {P : Outgoing T3 OutputShares → Prop} (v : n ≤ 5) (h : ∃ f k, (walkLogW g (q₀ j) ((List.range n).map (γ · j))).2 = .send f k ∧ P f) : P (f n v j) := by
    obtain ⟨f', k', b, c⟩ := h
    cases (fl n v j).symm.trans ((lqW_walk g D₀.task univ u q₀ n j).trans b)
    exact c
  have kind (n v j) : (waveKinds D₀.task)[n]? = some ((f n v j).echo, (f n v j).spread) := by
    have := kinds_lqW D₀.task g univ u q₀ _ hq hk n j
    rw [fl n v j] at this
    obtain ⟨e, s, ks, a, b, c, -⟩ := this
    rw [b, c, ← List.head?_drop, a]; rfl
  have ne : D₀.task.parties ≠ ∅ := (univ_nonempty_iff.2 ⟨i⟩).ne_empty
  have sp (n) (v : n < 5) (j) : (f n v.le j).spread = true ↔ lateSpread univ (lqW g D₀.task univ u q₀ n) := by
    obtain ⟨f', k', a, -, b⟩ := calm.fly n v j (mem_univ j)
    cases (fl n v.le j).symm.trans a; exact b
  have lst (n) (v : n < 5) (ns : ∀ j, (f n v.le j).spread = false) : (fun j => ((f n v.le j).body (u j)).entry j) = (γ n i).2 := funext fun j => by
    rw [calm.entry n v j (mem_univ j) _ _ (fl n v.le j) j (mem_univ j)]
    simp only [γ, heardAtW, lateGot, if_neg (mt (sp n v j).2 (by simp [ns j]))]
  have k0 (j) := Prod.mk.inj (Option.some.inj (kind 0 (by omega) j))
  have k1 (j) := Prod.mk.inj (Option.some.inj (kind 1 (by omega) j))
  have k2 (j) := Prod.mk.inj (Option.some.inj (kind 2 (by omega) j))
  have k3 (j) := Prod.mk.inj (Option.some.inj (kind 3 (by omega) j))
  have k4 (j) := Prod.mk.inj (Option.some.inj (kind 4 (by omega) j))
  have k5 (j) := Prod.mk.inj (Option.some.inj (kind 5 (by omega) j))
  have t1 (j) : ((f 1 (by omega) j).body (u j)).toCoordinator = 0 := by
    rw [(use (n := 1) (by omega) (wave_sends_two g D₀.task j (p j) [0] [] _ _)).2, hA0, signW_zero (hnx j)]
    funext k; simp [cut]
  have zero (e) : codeword D₀.task.f (0 : Vals) e = 0 := by funext k; simp [codeword, curve]
  have z1 (j) : c1 j 0 = 0 := fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _
    (by rw [show (Transcript.task ⟨tb key, []⟩).f = 1 from hf]; show _ ≤ #(univ : Finset (Fin 3)); decide) (fun l _ => by
      rw [heardW_spread g D₀.task univ u q₀ (mem_univ l) (fl 1 (by omega) l) (k1 l).2.symm j, t1, zero]) (h1 j)
  have tk (j) : takenW g D₀.task (p j) [0] (muAt g (p j) []) (c2 j) (c4 j) = [0] := by
    have ht := ht j
    unfold takenW at ht ⊢
    rw [liveW_fine D₀.task hH] at ht ⊢
    by_cases c : (c4 j 0 (List.idxOf 0 [0])).1 = 1
    · exact List.filter_cons_of_pos (by simpa using c)
    · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
  have t5 (j) : ((f 5 le_rfl j).body (u j)).toCoordinator = zPoints (u j) := by
    rw [use (n := 5) le_rfl (wave_sends_six g D₀.task j (p j) [0] [] _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j)), tk j, zPoints]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_fine D₀.task hH]
  obtain ⟨F₁, hF₁, z₁⟩ := fit_at hold hf (l := fun j => ((f 1 (by omega) j).body (u j)).toCoordinator) (c := fun _ => 0) fun j => by rw [t1, curve_zero_vals]
  have any (n) (v : n < 5) {P : Party T3 → Vals} {c} (h : fit T3.point D₀.task.parties D₀.task.f P = some c) :
      ∃ F, (if (f n v.le i).lists then fit T3.point D₀.task.parties D₀.task.f P else some 0) = some F ∧ (c 0 = 0 → F 0 = 0) := by
    split_ifs; exacts [⟨c, h, id⟩, ⟨0, rfl, fun _ => rfl⟩]
  have bd (n v j) : Seen.bodyOf (lqW g D₀.task univ u q₀ n j) (u j) = (f n v j).body (u j) := by rw [fl n v j]; rfl
  have onw {n} (v : n < 5) {s : PostCommit T3 (Option ReadyBatch)} (h : s = (servedW (ora o) (k n v.le i (common D₀.task (f n v.le i).spread (fun j => Seen.bodyOf (lqW g D₀.task univ u q₀ n j) (u j)) {})
      (if (f n v.le i).spread then handedTo D₀.task (f n v.le i).spread (fun j => Seen.bodyOf (lqW g D₀.task univ u q₀ n j) (u j)) i false
        else (common D₀.task (f n v.le i).spread (fun j => Seen.bodyOf (lqW g D₀.task univ u q₀ n j) (u j)) {}).list))).2) : s = .send (f (n + 1) v i) (k (n + 1) v i) := by
    rw [h, ho]; exact (next_eq rfl (fl n v.le i) (sp n v i)).trans (fl (n + 1) v i)
  have st (n) (v : n < 5) (e : decide (n = 1) = (f n v.le i).spread) : ran o (pass F (tb key) (f n v.le i).spread (w n)) (c n) = (w (n + 1), c (n + 1)) := e ▸ step n v
  obtain ⟨kw, hkw, -⟩ := signing_start D₀.task i (p i) [0] []
  refine phase_step (φ := fun _ => none) rfl hm e (s := f 0 (by omega) i) (k := k 0 (by omega) i) ((congrArg Prod.snd (served_map _ _)).symm.trans (Eq.trans (by
      rw [ho]; simp only [lqW, lateAtW, q₀, waveQ₀, waveQ, D₀, hkw]; rfl) (fl 0 (by omega) i))) (hw 0 (by omega)) ((k0 i).1 ▸ ne) (fun _ => rfl) nofun
    (if_neg (by simp [(use (n := 0) (j := i) (by omega) (open_lists g D₀.task i (p i) [0] [] _)).1])) (st 0 (by omega) (k0 i).2) fun H₁ x₁ p₁ _ r₁ e₁ => ?_
  rw [if_neg (by simp [← (k0 i).2])]
  obtain ⟨G₁, hG₁, y₁⟩ := any 1 (by omega) hF₁
  refine phase_step rfl hm r₁ (onw (by omega) e₁) (hw 1 (by omega)) ((k1 i).1 ▸ ne) (fun j => by rw [if_pos (k1 i).2.symm, bd]) nofun hG₁ (st 1 (by omega) (k1 i).2)
    fun H₂ x₂ p₂ _ r₂ e₂ => ?_
  rw [if_pos (k1 i).2.symm, y₁ z₁]
  obtain ⟨G₂, hG₂, -⟩ := any 2 (by omega) (lst 2 (by omega) (fun j => (k2 j).2.symm) ▸ h2 i)
  refine phase_step rfl hm r₂ (onw (by omega) e₂) (hw 2 (by omega)) ((k2 i).1 ▸ ne) (fun j => by rw [if_neg (by simp [← (k2 i).2]), bd]) (fun d hd j => ?_) hG₂
    (st 2 (by omega) (k2 i).2) fun H₃ x₃ p₃ _ r₃ e₃ => ?_
  · cases hd
    rw [(use (n := 2) (by omega) (wave_sends_three g D₀.task j (p j) [0] [] _ _ _ (h1 j))).2, z1, zero, if_pos (hold ▸ mem_univ j)]
    funext k; simp [cat]
  rw [if_neg (by simp [← (k2 i).2])]
  obtain ⟨G₃, hG₃, -⟩ := any 3 (by omega) (lst 3 (by omega) (fun j => (k3 j).2.symm) ▸ h3 i)
  refine phase_step rfl hm r₃ (onw (by omega) e₃) (hw 3 (by omega)) ((k3 i).1 ▸ ne) (fun j => by rw [if_neg (by simp [← (k3 i).2]), bd]) nofun hG₃
    (st 3 (by omega) (k3 i).2) fun H₄ x₄ p₄ _ r₄ e₄ => ?_
  rw [if_neg (by simp [← (k3 i).2])]
  obtain ⟨G₄, hG₄, -⟩ := any 4 (by omega) (lst 4 (by omega) (fun j => (k4 j).2.symm) ▸ h4 i)
  refine phase_step rfl hm r₄ (onw (by omega) e₄) (hw 4 (by omega)) ((k4 i).1 ▸ ne) (fun j => by rw [if_neg (by simp [← (k4 i).2]), bd]) nofun hG₄
    (st 4 (by omega) (k4 i).2) fun H₅ x₅ p₅ _ r₅ e₅ => ?_
  rw [if_neg (by simp [← (k4 i).2])]
  exact phase_end rfl hm r₅ (onw (by omega) e₅) (hw 5 le_rfl) (k5 i).1.symm (f := cz) (by
    rw [show (Seen.whole T3 key 4).f = 1 from hf, ← hz]; exact congrArg _ (funext fun j => (congrArg (·.toCoordinator) (bd 5 le_rfl j)).trans (t5 j))) rfl
end MoulinMajority.Sealed.Identify
