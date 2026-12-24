import MoulinMajority.Witness.NonzeroKey.KeyGeneration
import MoulinMajority.Witness.Packed.KeyN
import MoulinMajority.Witness.Runs.MoreSigTable
/-! # Tables and key generation beside corrupt parties -/
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More
open MoulinMajority.Packed.Wit (PathW early_cutN rounds_storedN)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- Plain values at will, from streams of the plain deal between honest parties. -/
theorem exists_plainC (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (d : ℕ → Moulin.Fp) :
    ∃ T : Table G, (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ More.Plain T ∧
      ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n := by
  obtain ⟨shift, hu, hmove⟩ := hS G t false hG ht
  let v : Vals := fun n => (d n, 0)
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, 0, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) 0 v
  refine ⟨honestPart (0 + shift v), fun j c hc => by simp [honestPart, hc], fun i j u h1 h2 => ?_, fun n hlt => ?_⟩
  · unfold honestPart
    split_ifs
    · rfl
    · show (0 : Fin (2 ^ 21) → Twin) + shift v i j u = 0
      rw [hu v i j u h1 h2, add_zero]
  have hhon : ∀ j ∉ G.corrupt, (own' t (honestPart (0 + shift v)) δ j).streams = (S.holds (0 + shift v) j).streams := by
    intro j hj; funext i
    by_cases hi : i ∈ G.corrupt <;> simp [SessionView.holds, own', ownOf, honestPart, S, hi, hj]
  have hcor : ∀ j ∈ G.corrupt, (own' t (honestPart (0 + shift v)) δ j).streams = fun _ => (0, 0) := by
    intro j hj; funext i; simp [own', ownOf, honestPart, hj]
  have hzero : ∀ j, (S.holds 0 j).streams = fun _ => (0, 0) := by
    intro j; funext i
    by_cases hi : i ∈ G.corrupt
    · simp only [SessionView.holds, S, hi, if_true]; rfl
    · simp [SessionView.holds, S, hi]
  have hhand : ∀ j, (own' t (honestPart (0 + shift v)) δ j).received false = 0 := by
    intro j; funext i
    have h2 : (own' t (honestPart (0 + shift v)) δ j).received false i =
        t.plan.entry t i (own' t (honestPart (0 + shift v)) δ i) false j := rfl
    rw [h2]
    by_cases hi : i ∈ G.corrupt
    · exact entry_zeroK t t.plan i j _ (hcor i hi) false
    · rw [entry_congr t t.plan i (hhon i hi), (hpts i hi).1]
      exact entry_zeroK t t.plan i j _ (hzero i) false
  have hland : t.land false = t.committee := by cases t <;> rfl
  have hpt : ∀ j ∈ t.core false, t.plan.points t j (own' t (honestPart (0 + shift v)) δ j) false =
      vanishing t.committee j • cut (t.plan.count t false) v := by
    intro j hj
    have hjs : j ∈ t.holders false := List.mem_toFinset.1 (core_sub t false hj)
    have hjC : j ∉ G.corrupt := by
      simp only [Task.core, List.mem_toFinset] at hj
      simpa using (List.mem_filter.1 (List.mem_of_mem_take hj)).2
    rw [points_congr t t.plan j (hhon j hjC) (hhand j), (hpts j hjC).2 hjs,
      points_zeroK t t.plan j _ (hzero j) (fun _ _ => rfl) false, zero_add, hland]
  have hsub : t.core false ⊆ G.members t.committee := fun j hj =>
    ht.1 (((Find.seats_facts hG ht hn).2.2.2.2 false).2.2.2.1 j (List.mem_toFinset.1 (core_sub t false hj)))
  simp only [Find.totals]
  rw [through_congr' G.point hpt, through_Z_smul hG hsub (Find.core_card hG ht hn false).ge]
  simp [cut, hlt, v]

/-- Each honest point of the kept deal is v times the value of the polynomial that is 0 at the corrupt points. -/
theorem exists_flatC (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (T : Table G) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hP : More.Plain T) (v : Vals) :
    ∃ T' : Table G, (∀ j c, c ∈ G.corrupt → T' j c = 0 ∧ T' c j = 0) ∧ (∀ i j, T' i j .rounding = 0) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      (∀ j ∈ G.corrupt, t.plan.points t j (own' t T' δ j) true = 0) ∧ ∀ j ∈ hon t, t.plan.points t j (own' t T' δ j) true = vanishing t.committee j • cut (t.plan.count t true) v := by
  obtain ⟨shift, hu, hmove⟩ := hS G t true hG ht
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have same : ∀ i j u, u ≠ .point true → u ≠ .deal true → honestPart (T + shift v) i j u = T i j u := fun i j u h1 h2 => by
    unfold honestPart
    split_ifs with h
    · rcases h with h | h
      · rw [(hT j i h).2]
      · rw [(hT i j h).1]
    · show T i j u + shift v i j u = _
      rw [hu v i j u h1 h2, add_zero]
  have hhon : ∀ j ∉ G.corrupt, (own' t (honestPart (T + shift v)) δ j).streams = (S.holds (T + shift v) j).streams := by
    intro j hj; funext i
    by_cases hi : i ∈ G.corrupt <;> simp [SessionView.holds, own', ownOf, honestPart, S, hi, hj]
  have hbase : ∀ j, (own' t T δ j).streams = (S.holds T j).streams := by
    intro j; funext i
    by_cases hi : i ∈ G.corrupt
    · simp [SessionView.holds, own', ownOf, S, hi, (hT j i hi).1, (hT j i hi).2]
    · simp [SessionView.holds, own', ownOf, S, hi]
  have hcor : ∀ j ∈ G.corrupt, (own' t (honestPart (T + shift v)) δ j).streams = (own' t T δ j).streams := by
    intro j hj; funext i; simp [own', ownOf, honestPart, hj, (hT i j hj).1, (hT i j hj).2]
  have hhand : ∀ j, (own' t (honestPart (T + shift v)) δ j).received true = (own' t T δ j).received true := by
    intro j; funext i
    show t.plan.entry t i (own' t (honestPart (T + shift v)) δ i) true j = t.plan.entry t i (own' t T δ i) true j
    by_cases hi : i ∈ G.corrupt
    · rw [entry_congr t t.plan i (hcor i hi)]
    · rw [entry_congr t t.plan i (hhon i hi), (hpts i hi).1, entry_congr t t.plan i (hbase i)]
  have hland : t.land true = t.committee := by
    cases t with
    | reshare S key ρ => exact absurd hn (nonempty_iff_ne_empty.1 ht.2.2.2.2.2)
    | _ => rfl
  refine ⟨honestPart (T + shift v), fun j c hc => by simp [honestPart, hc],
    fun i j => (same i j .rounding nofun nofun).trans (hP i j .rounding nofun nofun), fun n => ?_,
    fun j hj => (points_congr' t t.plan j true (fun i u _ => by rw [hcor j hj]; exact ⟨rfl, rfl⟩) (hhand j)).trans (hP.kept ..), fun j hj => ?_⟩
  · have hf (j i : Party G) (u : Use) (hu' : u = .point false ∨ u = .deal false) :
        ((own' t (honestPart (T + shift v)) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (honestPart (T + shift v)) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases hu' with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    simp only [Find.totals]
    rw [through_congr' G.point (s := t.core false) (g := fun j => t.plan.points t j (own' t T δ j) false) fun j _ =>
      points_congr' t t.plan j false (hf j) (funext fun i => congrFun
        (entry_congr' t t.plan i (o := own' t (honestPart (T + shift v)) δ i) (o' := own' t T δ i) false fun l u h => (hf i l u h).1) j)]
  · obtain ⟨hjo, hjC⟩ := mem_sdiff.1 hj
    have hjs : j ∈ t.holders true := by simpa [Task.holders, hn] using hjo
    rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [hhon j hjC]; exact ⟨rfl, rfl⟩) (hhand j),
      (hpts j hjC).2 hjs, hland,
      points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true (fun i u _ => by rw [hbase j]; exact ⟨rfl, rfl⟩) rfl,
      hP.kept, zero_add]

/-- The state after key generation on the key s. -/
structure KeyAt (g : Oracles) (t : Task G) (s : Pair) (key : KeyInfo) (w : World G) (st : State G) : Prop where
  runs : ∀ a ∈ w.runs, a.transcript.task = t
  named : ∀ b ∈ w.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  count : w.runs.length = #(hon t)
  passed : ∀ y ∈ w.committed, y.2 = 0
  home : key.committee = t.committee
  image : Common.image (g (Ora.a key.rho)) s = key.t
  reports : ∀ j ∈ hon t, (j, key) ∈ st.reports
  line : ∃ c : ℕ → Vals, c 0 = keyAndGram t.row s ∧ (∀ j ∈ hon t, (j, key, curve t.f c (G.point j)) ∈ st.stored) ∧
    ∀ x ∈ st.stored, x.2.2 = curve t.f c (G.point x.1)

theorem key_beside (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (g : Oracles) {s : Pair} (hs : InRange s) (hb' : bits t.row s = (true, true)) :
    ∃ xs key w st, PathW g Play.init xs (w, (st, false)) ∧ KeyAt g t s key w st := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hF := planned G hG t ht hk
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, a₀, l₀, hT₀⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then sgKey s n else 0
  obtain ⟨T, hT, same, -, d, hsg⟩ := exists_seen shifts hG t htm ht hF δ T₀ a₀ (sgKey s) fun n h => by
    rw [hT₀ n (by omega), if_pos (by omega)]
  have hlate (i j) : T i j .online = 0 := (same i j .online nofun nofun).trans (l₀ i j)
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := bad_congr d (not_bad_of t ht _
    (fun n h => by rw [hT₀ n (by omega), if_pos h]; exact sgKey_ne n) fun c hc => by rw [hT₀ _ (by omega), if_neg (by omega)])
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_key t ρ htm _ hsg)
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : KeyKeep t own s := key_out (i := i) hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hs hb' hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g t (hon t) own (D t T δ r (n + 1)) hG ht hk ⟨i, hi⟩ hs hz
  obtain ⟨c, hc0, hc⟩ := key_shared g t (hon t) own (D t T δ r (n + 1)) hG ht hk hs hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 5
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨z, y, x, ys, w, j, hz', hx, hy, hp0, hp1, hj, hwy, hly, hw, hl, hpw⟩ := early_cutN g (.keygen ρ) T δ r hδ ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) _ (fun j _ => rfl) hnb hR (firstReplies_nonce _) hen
  obtain ⟨zs, st, hp, hst', hf⟩ := rounds_storedN g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 5 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  obtain ⟨xs₀, hz'⟩ := hz'
  refine ⟨xs₀ ++ [x] ++ (ys ++ zs), key, w, st, PathW.append g (PathW.append g hz' hx) (PathW.append g hy hp), fun a ha => ?_, hw.named, hl,
    fun y hy => by rw [hpw, List.mem_singleton] at hy; rw [hy], hhome, hT0, fun j hj => hst'.reports j hj 5 (by simp) key (hrep j),
    c, hc0, fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, rfl⟩ := run_of_mem hw hl ha
    rw [runAt_dg]; rfl
  · obtain ⟨sh, hm⟩ := hst j
    have := hst'.recs j hj 4 (by simp) key _ hm
    rwa [store_share g _ _ _ _ hm, hc j (mem_sdiff.1 hj).1] at this
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]
end MoulinMajority.Witness.Keyed.Beside
