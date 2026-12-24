import MoulinHelped.Witness.Runs.MoreLate
import MoulinHelped.Witness.Runs.MoreSound
import MoulinHelped.Witness.Runs.MoreSpec
import MoulinHelped.Witness.Runs.MoreZero
import MoulinHelped.Witness.Runs.RestQuad
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def firstReplies (t : Task G) : ℕ → Broadcast G := fun n => if n = 0 then
  { nonces := fun j => if j ∈ hon t then .inl (numberedC t 0 j) else .inr 0 } else {}

theorem firstReplies_nonce (t : Task G) : ∀ j ∈ hon t, (firstReplies t 0).nonces j = .inl (numberedC t 0 j) ∧
    ∀ j' i, (firstReplies t 0).nonces j' = .inl i → i < #(hon t) := by
  intro j hj
  refine ⟨by simp [firstReplies, hj], fun j' i h => ?_⟩
  by_cases hj' : j' ∈ hon t
  · simp only [firstReplies, if_true, hj', Sum.inl.injEq] at h
    subst h
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
    rw [length_sort] at this
    simpa only [numberedC, zero_add] using this
  · simp [firstReplies, hj'] at h

theorem early_cut (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j)) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (GameState.init.2, false) = true) (hnb : #(hon t) ≤ G.maxRuns) (hcap : 0 < t.cap.2)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(hon t))
    (he : Enters g t T δ r [] (N - 1) κ ((hon t).sort (· ≤ ·)) GameState.init.2 s') :
    ∃ (z y : Play G) (x : Move G) (ys : List (Move G)) (w' : World G) (j : Party G), Reached g z ∧ Path Task.plan g z [x] y ∧
      Path Task.plan g y ys (w', (s', false)) ∧ z.1.committed = [] ∧ y.1.committed = [(rid₀ t T δ r, 0)] ∧ j ∈ hon t ∧
      HalfC t T δ r (numberedC t 0) (N - 1) {j} y.1 ∧ y.1.runs.length = #(hon t) ∧
      HalfC t T δ r (numberedC t 0) (N - 1) (hon t) w' ∧ w'.runs.length = #(hon t) ∧ w'.committed = [(rid₀ t T δ r, 0)] := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := startsC g t T δ r pins hδ ht (GameState.init.2, false) hs ((hon t).sort (· ≤ ·))
    World.empty (sort_nodup _ _) hsort (by rw [length_sort]; simpa [World.empty] using hnb)
    (fun j _ _ => by simpa [World.empty] using hcap)
  have hlen₁ : w₁.runs.length = #(hon t) := by rw [hr₁]; simp [World.empty]
  have hw₁ : HalfC t T δ r (numberedC t 0) 0 ∅ w₁ :=
    first_halfC t T δ r World.empty w₁ hr₁ (by simp [World.empty]) (by rw [htb₁]; simp [World.empty])
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsC g t T δ r pins hδ (numberedC t 0) (numberedC_inj t _) hne
    hcalm (GameState.init.2, false) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  have hN1 : N - 1 + 1 = N := by omega
  have hpa₂ : w₂.committed = [] := by rw [hq₂, hpa₁]; rfl
  have hnd := sort_nodup (hon t) (· ≤ ·)
  have hall := sort_toFinset (hon t) (· ≤ ·)
  generalize (hon t).sort (· ≤ ·) = l at he hsort hnd hall
  rcases l with _ | ⟨j, l⟩
  · exact absurd hall.symm (by simpa using hne.ne_empty)
  have hj := hsort j List.mem_cons_self
  obtain ⟨y, hy, he'⟩ := he
  obtain ⟨w₃, hst, hw₃, hl₃, hq₃, -⟩ := step_passC g t T δ r (GameState.init.2, false) (numberedC t 0) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm (by simpa using hw₂) hj (notMem_empty _) (fun h => absurd h (by omega))
    (by rw [hN1]; exact hdone j hj) y (by rw [hpa₂]; exact hy)
  have hq : w₃.committed = [(rid₀ t T δ r, 0)] := by rw [hq₃, hpa₂]; simp [passedAfter]
  obtain ⟨xs₄, w₄, hp₄, hw₄, hl₄, hq₄, hq₄', -⟩ := round_passC g t T δ r pins hδ (numberedC t 0) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ false l (insert j ∅) w₃ y.2 s' (List.nodup_cons.1 hnd).2
    (fun i hi => ⟨hsort i (List.mem_cons_of_mem _ hi), by
      simp only [insert_empty_eq, mem_singleton]; rintro rfl; exact (List.nodup_cons.1 hnd).1 hi⟩) hw₃
    (fun h => absurd h (by omega)) (fun i hi => by rw [hN1]; exact hdone i (hsort i (List.mem_cons_of_mem _ hi)))
    (by rw [hq₃, hpa₂]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ _ j κ).symm) l _ _ he')
  refine ⟨(w₂, (GameState.init.2, false)), (w₃, (y.2, false)), _, xs₄, w₄, j, ⟨_, Path.append g hp₁ hp₂⟩,
    Path.single g (pins G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst), hp₄, hpa₂, hq, hj,
    by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_, by rw [hl₄, hl₃, hl₂, hlen₁], ?_⟩
  · have e : insert j ∅ ∪ l.toFinset = hon t := by rw [← hall]; ext i; simp
    rwa [e] at hw₄
  · by_cases hl : l = []
    · rw [hq₄' hl, hq]
    · rw [hq₄ hl, hq]; simp [passedAfter]

theorem runAt_kept {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {n : ℕ} {j : Party G} {κ : PrepResult G}
    (h : after t j (L t T δ r (n + 1)) = .done κ) : (runAt t T δ r (n + 1) j).result = some κ := by
  simp only [runAt, h]

structure Keyed (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (n : ℕ) (key : KeyInfo) (w : World G)
    (s : State G) : Prop where
  long : 2 ≤ n
  half : HalfC t T δ (firstReplies t) (numberedC t 0) n (hon t) w
  count : w.runs.length = #(hon t)
  passed : w.committed = [(rid₀ t T δ (firstReplies t), 0)]
  made : Made w key
  names : ∀ j ∈ hon t, MadeBy w key (runAt t T δ (firstReplies t) (n + 1) j)
  home : key.committee = t.committee
  no : key.runNo = 0
  zero : key.t = 0
  holds : Holds g s key
  line : ∃ c : ℕ → Vals, (MoulinMajority.cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0)) ∧ (∀ j ∈ hon t, (j, key, curve t.f c (G.point j)) ∈ s.stored) ∧
    ∀ x ∈ s.stored, x.1 ∈ hon t ∧ x.2.2 = curve t.f c (G.point x.1)

theorem key_path (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (T : Table G) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hlate : ∀ i j, T i j .online = 0)
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ (z y : Play G) (x : Move G) (ys : List (Move G)) (n : ℕ) (key : KeyInfo) (w : World G) (s : State G), Reached g z ∧
      Path Task.plan g z [x] y ∧ Path Task.plan g y ys (w, (s, false)) ∧ z.1.committed = [] ∧ y.1.committed ≠ [] ∧
      (∃ a ∈ y.1.runs, MadeBy y.1 key a ∧ (a.transcript.task.plan.trace a.transcript).isSome ∧ y.1.Sound Task.plan a.transcript) ∧
      Keyed g t T δ n key w s := by
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hsg n h2).trans (sg0_gate n h1))
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : ZeroKeep t own := zero_out G t ρ _ _ i κ _ own hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  have hnf := (late_goes G g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hA hz).nofail
  obtain ⟨key, hhome, hno, hT0, hst, hrep⟩ := store_T g t (hon t) own (D t T δ r (n + 1)) hG ht hn ⟨i, hi⟩ hA hz
  obtain ⟨c, hc0, htt, hc⟩ := share_zero g t (hon t) own (D t T δ r (n + 1)) hG ht hn hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨z, y, x, ys, w, j, hz', hx, hy, hp0, hp1, hj, hwy, hly, hw, hl, hpw⟩ := early_cut g (.keygen ρ) T δ r hδ ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) _ (fun j _ => rfl) hnb hR (firstReplies_nonce _) hen
  obtain ⟨h2, htrace, hsound⟩ := sound_at hG ht hn hT haud hwy hly (hd j (mem_sdiff.1 hj).1)
  obtain ⟨zs, s, hp, hs, hf⟩ := rounds_stored g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  have hrec : ∀ j ∈ hon (Task.keygen ρ : Task G), (j, key, curve (G.f ρ) c (G.point j)) ∈ s.stored := fun j hj => by
    have := hs.recs j hj 8 (by simp) key _ (hst j)
    rwa [hc j (mem_sdiff.1 hj).1] at this
  have hh : key.committee = ρ := hhome
  have hnames : ∀ w : World G, w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] → ∀ j ∈ hon (Task.keygen ρ : Task G),
      MadeBy w key (runAt (.keygen ρ) T δ r (n + 1) j) := fun w hw j hj =>
    ⟨by rw [runAt_dg, hh]; rfl, by rw [runAt_kept (hd j (mem_sdiff.1 hj).1)]; rfl, _, rid_at (by omega) j, by rw [hw, hno]; rfl⟩
  refine ⟨z, y, x, ys ++ zs, n, key, w, s, hz', hx, Path.append g hy hp, hp0, by simp [hp1], ⟨runAt (.keygen ρ) T δ r (n + 1) j,
    List.mem_of_getElem? (by simpa using hwy.runs j hj), hnames _ hp1 j hj, by rw [runAt_dg]; exact htrace,
    by rw [runAt_dg]; exact hsound⟩, h2, hw, hl, hpw, fun j hj => ?_, hnames _ hpw, hhome, hno, hT0,
      ⟨by rw [hh]; exact ⟨i, hi⟩, fun j hj => ?_,
      whole_tag _ hT0 hc0 htt (by rw [hh]; exact hrec)⟩, c, ⟨hc0, htt⟩, hrec, fun x hx => ?_⟩
  · rw [hh] at hj
    exact ⟨_, List.mem_of_getElem? (by simpa [show j ∈ hon (.keygen ρ) from hj] using hw.runs j hj), runAt_seat ..,
      hnames _ hpw j hj⟩
  · rw [hh] at hj
    exact hs.reports j hj 9 (by simp) key (hrep j)
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · exact ⟨hx1, by rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]⟩
end MoulinHelped.Witness.More
