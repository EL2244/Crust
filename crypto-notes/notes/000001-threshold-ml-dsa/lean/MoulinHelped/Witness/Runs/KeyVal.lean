import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.AlgShiftBase
import MoulinHelped.Proof.Check.Sized
import MoulinHelped.Proof.Findings.DealSum
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.KeyTop
import MoulinHelped.Witness.Runs.ReadyAll
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem through_const {ι : Type} {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (hs : s.Nonempty)
    (c : Vals) (e : ℕ) : MoulinMajority.through x s (fun _ => c) e = c := by
  have h1 := sum_weight_pow hx h128 (m := 0) (card_pos.2 hs) e
  simp only [pow_zero, mul_one] at h1
  simp only [MoulinMajority.through, ← sum_smul, h1, one_smul]

theorem points_congr (t : Task G) (P : Plan) (j : Party G) {o o' : PartyState G} (hk : o.streams = o'.streams)
    (hh : o.received false = o'.received false) : P.points t j o false = P.points t j o' false := by
  simp only [Plan.points, PartyState.curve, hk, hh]

theorem entry_congr (t : Task G) (P : Plan) (i : Party G) {o o' : PartyState G} (hk : o.streams = o'.streams) (b : Bool) :
    P.entry t i o b = P.entry t i o' b := by
  funext j; simp only [Plan.entry, PartyState.curve, hk]

theorem core_sub (t : Task G) (b : Bool) : t.core b ⊆ (t.dealtTo b).toFinset := by
  intro j hj
  simp only [Task.core, List.mem_toFinset] at hj ⊢
  exact (List.mem_filter.1 (List.mem_of_mem_take hj)).1

theorem totals_shift (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t)
    (hcore : (t.core false).Nonempty) (hcoreS : t.core false ⊆ G.members t.committee) (δ : Row → ℕ → Pair) :
    ∃ shift : Vals →ₗ[Twin] Table G, ∀ T v n, Find.totals t (own' t (T + shift v) δ) false n =
      Find.totals t (own' t T δ) false n + (cut (t.plan.count t false) v n).1 := by
  obtain ⟨shift, -, hmove⟩ := hS G t false hG ht
  refine ⟨shift, fun T v n => ?_⟩
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have hhold : ∀ T₁ j, (S.holds T₁ j).streams = (own' t T₁ δ j).streams := by
    intro T₁ j; funext i; simp [SessionView.holds, own', ownOf, hC, S]
  have hZ : ∀ j : Party G, vanishing (G := G) (t.land false) j = 1 := by intro j; simp [vanishing, hC]
  have hpt : ∀ j ∈ t.core false, t.plan.points t j (own' t (T + shift v) δ j) false =
      t.plan.points t j (own' t T δ j) false + cut (t.plan.count t false) v := by
    intro j hj
    have hjs : j ∈ t.dealtTo false := List.mem_toFinset.1 (core_sub t false hj)
    have hjC : j ∉ G.corrupt := by simp [hC]
    obtain ⟨he, hp⟩ := hpts j hjC
    have e1 : t.plan.points t j (own' t (T + shift v) δ j) false = t.plan.points t j (S.holds (T + shift v) j) false := by
      refine points_congr t t.plan j (hhold _ j).symm ?_
      funext i
      have h1 := congrFun (hpts i (by simp [hC])).1 j
      have h2 : (own' t (T + shift v) δ j).received false i = t.plan.entry t i (own' t (T + shift v) δ i) false j := rfl
      have h3 : (S.holds (T + shift v) j).received false i = t.plan.entry t i (own' t T δ i) false j := rfl
      rw [h2, h3, entry_congr t t.plan i (hhold (T + shift v) i).symm, h1, entry_congr t t.plan i (hhold T i)]
    have e2 : t.plan.points t j (S.holds T j) false = t.plan.points t j (own' t T δ j) false :=
      points_congr t t.plan j (hhold _ j) rfl
    rw [e1, hp hjs, hZ, one_smul, e2]
  have hinj : Set.InjOn G.point (t.core false : Set (Party G)) := (point_injOn hG t.committee).mono hcoreS
  simp only [Find.totals]
  rw [through_congr' G.point hpt, through_add_fn, through_const hinj (fun a _ => (point_le hG a).2) hcore]
  rfl

theorem natCast_F4_ne {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3183) : (e : Kp) ≠ 0 := by
  intro h
  have h' : algebraMap Fp Kp (e : Fp) = 0 := by rw [map_natCast]; exact h
  rw [map_eq_zero_iff _ (algebraMap Fp _).injective, ZMod.natCast_eq_zero_iff] at h'
  have hP : 3183 < Moulin.P := by norm_num
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem not_bad_of (t : Task G) (ht : t.Ok) (d : Dealt) (hs : ∀ n < t.plan.signs, d false n ≠ 0)
    (hc : ∀ c < 8, d false (t.plan.signs + t.plan.masks + 16 + c) = 0) : ¬ Find.Bad t d := by
  rintro (⟨n, hn, h0⟩ | ⟨e, he, heq⟩)
  · exact hs n hn h0
  · have hz : (fun c : Fin 8 => d false (t.plan.signs + t.plan.masks + 16 + c)) = 0 := by
      funext c; exact hc c c.2
    rw [hz, map_zero] at heq
    rw [mem_Icc] at he
    exact natCast_F4_ne he.1 (he.2.trans (by have := (Task.sized t ht).2.2.2; omega)) heq.symm

theorem exists_totals (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t)
    (hcore : (t.core false).Nonempty) (hcoreS : t.core false ⊆ G.members t.committee) (δ : Row → ℕ → Pair) (d : ℕ → Fp) :
    ∃ T : Table G, ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n := by
  obtain ⟨shift, h⟩ := totals_shift hS hG hC t ht hF hcore hcoreS δ
  refine ⟨0 + shift (fun n => (d n - Find.totals t (own' t 0 δ) false n, 0)), fun n hn => ?_⟩
  rw [h]; simp [cut, hn]

def honestPart (T : Table G) : Table G := fun i j => if i ∈ G.corrupt ∨ j ∈ G.corrupt then 0 else T i j

theorem through_Z_smul (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #s) (V : Vals) :
    MoulinMajority.through G.point s (fun j => vanishing ρ j • V) 0 = V := by
  have h : ∑ j ∈ s, MoulinMajority.weight G.point s j 0 * vanishing ρ j = 1 :=
    (through_deg ((point_injOn hG ρ).mono hs) (fun j _ => (point_le hG j).2) hf (zAt_deg hG ρ) 0).trans (zAt_zero ρ)
  show ∑ j ∈ s, MoulinMajority.weight G.point s j 0 • vanishing ρ j • V = V
  simp only [smul_smul]; rw [← sum_smul, h, one_smul]

theorem points_congr' (t : Task G) (P : Plan) (j : Party G) {o o' : PartyState G} (b : Bool)
    (hk : ∀ i u, u = .point b ∨ u = .deal b → (o.streams i).1 u = (o'.streams i).1 u ∧ (o.streams i).2 u = (o'.streams i).2 u)
    (hh : o.received b = o'.received b) : P.points t j o b = P.points t j o' b := by
  simp only [Plan.points, PartyState.curve, hh, fun i => (hk i _ (.inl rfl)).1, fun i => (hk i _ (.inl rfl)).2,
    fun i => (hk i _ (.inr rfl)).2]
theorem entry_congr' (t : Task G) (P : Plan) (i : Party G) {o o' : PartyState G} (b : Bool)
    (hk : ∀ j u, u = .point b ∨ u = .deal b → (o.streams j).1 u = (o'.streams j).1 u) : P.entry t i o b = P.entry t i o' b := by
  funext j; simp only [Plan.entry, PartyState.curve, fun i => hk i _ (.inl rfl), fun i => hk i _ (.inr rfl)]

theorem exists_kept (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (T : Table G) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (e : ℕ → Fp) :
    ∃ T' : Table G, (∀ j c, c ∈ G.corrupt → T' j c = 0 ∧ T' c j = 0) ∧
      (∀ i j u, u ≠ .point true → u ≠ .deal true → T' i j u = T i j u) ∧
      ((∀ i j u k, (T i j u k).2 = 0) → ∀ i j u k, (T' i j u k).2 = 0) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      ∀ n < (t.plan.count t true).1, Find.totals t (own' t T' δ) true n = Find.totals t (own' t T δ) true n + e n := by
  obtain ⟨shift, hu, hmove⟩ := hS G t true hG ht
  let v : Vals := fun n => (e n, 0)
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
  refine ⟨honestPart (T + shift v), fun j c hc => by simp [honestPart, hc], same, fun hq i j u k => ?_, fun n => ?_, fun n hlt => ?_⟩
  · unfold honestPart
    split_ifs
    · rfl
    · have e1 : ((1, 0) : Twin) • v = v := funext fun n => Prod.ext (by simp) (by simp [v])
      show (T i j u k).2 + (shift v i j u k).2 = 0
      rw [hq, ← e1, map_smul]
      simp
  · have hf (j i : Party G) (u : Use) (hu' : u = .point false ∨ u = .deal false) :
        ((own' t (honestPart (T + shift v)) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (honestPart (T + shift v)) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases hu' with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    simp only [Find.totals]
    rw [through_congr' G.point (s := t.core false) (g := fun j => t.plan.points t j (own' t T δ j) false) fun j _ =>
      points_congr' t t.plan j false (hf j) (funext fun i => congrFun
        (entry_congr' t t.plan i (o := own' t (honestPart (T + shift v)) δ i) (o' := own' t T δ i) false fun l u h => (hf i l u h).1) j)]
  · have hpt : ∀ j ∈ t.core true, t.plan.points t j (own' t (honestPart (T + shift v)) δ j) true =
        t.plan.points t j (own' t T δ j) true + vanishing t.committee j • cut (t.plan.count t true) v := by
      intro j hj
      have hjs : j ∈ t.dealtTo true := List.mem_toFinset.1 (core_sub t true hj)
      have hjC : j ∉ G.corrupt := by
        simp only [Task.core, List.mem_toFinset] at hj
        simpa using (List.mem_filter.1 (List.mem_of_mem_take hj)).2
      rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [hhon j hjC]; exact ⟨rfl, rfl⟩) (hhand j),
        (hpts j hjC).2 hjs, hland,
        points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true (fun i u _ => by rw [hbase j]; exact ⟨rfl, rfl⟩) rfl]
    have hsub : t.core true ⊆ G.members t.committee := fun j hj =>
      ht.1 (((Find.seats_facts hG ht hn).2.2.2.2 true).2.2.2.1 j (List.mem_toFinset.1 (core_sub t true hj)))
    simp only [Find.totals]
    rw [through_congr' G.point hpt, through_add_fn, through_Z_smul hG hsub (Find.core_card hG ht hn true).ge]
    simp [cut, hlt, v]

def seen (d : Dealt) (n : ℕ) : Fp := if n < 30984 then d false n else d true (33 + (n - 30984))
theorem seen_sign (d : Dealt) {n : ℕ} (h : n < 30984) : seen d n = d false n := if_pos h
theorem seen_cube (d : Dealt) (j : ℕ) : seen d (30984 + j) = d true (33 + j) := by
  rw [seen, if_neg (by omega), Nat.add_sub_cancel_left]

theorem exists_seen (hS : Shifts) (hG : G.Ok) (t : Task G) {ρ} (htm : t = .keygen ρ) (ht : t.Ok) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (T : Table G) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (sg : ℕ → Fp)
    (hs : ∀ n < 30984, Find.totals t (own' t T δ) false n = sg n) :
    ∃ T' : Table G, (∀ j c, c ∈ G.corrupt → T' j c = 0 ∧ T' c j = 0) ∧
      (∀ i j u, u ≠ .point true → u ≠ .deal true → T' i j u = T i j u) ∧
      ((∀ i j u k, (T i j u k).2 = 0) → ∀ i j u k, (T' i j u k).2 = 0) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      ∀ n < 36616, seen (Find.totals t (own' t T' δ)) n = sg n := by
  obtain ⟨T', a, b, c, d, e⟩ := exists_kept hS hG t ht (by rw [htm]; rfl) hF δ T hT fun k =>
    if 33 ≤ k ∧ k < 11265 then sg (30984 + (k - 33)) - Find.totals t (own' t T δ) true k else 0
  refine ⟨T', a, b, c, d, fun n hn => ?_⟩
  by_cases h : n < 30984
  · rw [seen_sign _ h, d, hs n h]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
    have hc : 5665 ≤ (t.plan.count t true).1 := by subst htm; show 5665 ≤ _ + _; show 5665 ≤ 13171 + _; omega
    rw [seen_cube, e _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, add_sub_cancel]
theorem bad_congr {t : Task G} {d d' : Dealt} (h : ∀ n, d' false n = d false n) (hb : ¬ Find.Bad t d) : ¬ Find.Bad t d' := by
  unfold Find.Bad at hb ⊢; simp only [h]; exact hb

abbrev mk0 : Task (trio 1) := .keygen 0

theorem mk0_ok : mk0.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
  · show (trio 1).threshold 0 ≤ #((trio 1).members 0); rw [trio_on_zero, Finset.card_fin]; rfl

theorem make_values (hS : Shifts) (hF : mk0.plan.Fits mk0) (δ : Row → ℕ → Pair) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) :
    ∃ T : Table (trio 1), ¬ Find.Bad mk0 (Find.totals mk0 (own' mk0 T δ)) ∧
      ∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n := by
  have hcore : (mk0.core false).Nonempty := by
    refine ⟨⟨0, by simp [trio]⟩, ?_⟩
    have hold : mk0.parties = univ := trio_on_zero
    have hh : mk0.holders = univ := hold
    simp only [Task.core, Task.dealtTo, Task.dealers, Task.degree, hold, hh, Fin.sort_univ, List.mem_toFinset]
    rw [List.filter_eq_self.2 (fun x _ => by simp only [decide_eq_true_eq]; exact notMem_empty x)]
    refine List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩
    · simp [trio]
    · simp
  obtain ⟨T, hT⟩ := exists_totals hS (trio_ok 1) rfl mk0 mk0_ok hF hcore
    (by intro j _; rw [show mk0.committee = 0 from rfl, trio_on_zero]; exact mem_univ _) δ
    (fun n => if n < mk0.plan.signs then sg n else 0)
  have hlen : mk0.plan.signs + mk0.plan.masks + 24 ≤ (mk0.plan.count mk0 false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T', -, -, -, d, e⟩ := exists_seen hS (trio_ok 1) mk0 rfl mk0_ok hF δ T (fun _ _ h => absurd h (notMem_empty _)) sg
    fun n hn => by have : mk0.plan.signs = 30984 := rfl; rw [hT n (by omega), if_pos (by omega)]
  refine ⟨T', bad_congr d (not_bad_of _ mk0_ok _ (fun n hn => ?_) fun c hc => ?_), e⟩
  · rw [hT n (by omega), if_pos hn]; exact hsg n
  · rw [hT _ (by omega), if_neg (by omega)]
end MoulinHelped.Witness
