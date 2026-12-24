-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.ChainAlg`.
import MoulinMajority.Adaptive.Static.Proof.AlgSeats
import MoulinMajority.Adaptive.Static.Proof.Check.Fit
import MoulinMajority.Adaptive.Static.Proof.Check.Roots
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainLock
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainProd
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {w : World G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.rootsP_mem {d : Transcript G} {l : List OpenedRelation} {γ : List (Broadcast G)} (hP : ¬ w.FitP ρ d) {r : Kp}
    (h : ∀ b, ∀ j ∈ d.task.holders b, j ∉ G.corrupt → (wide (fitSum ((ρ d.task).weighs d.task b) (r, 0) (w.err ρ d b j))).1 = 0) :
    r ∈ w.badP ρ d l γ 0 := by
  have e : w.badP ρ d l γ 0 = w.rootsP ρ d := if_neg hP
  rw [e]
  simp only [World.rootsP, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h
theorem Stop.rootsQ_mem {d : Transcript G} (hQ : ¬ w.FitQ ρ d) {r : Kq}
    (h : ∀ j ∈ d.task.holders true, j ∉ G.corrupt → (wide (fitSum ((ρ d.task).weighs d.task true) (0, r) (w.err ρ d true j))).2 = 0) :
    r ∈ w.badQ ρ d := by
  have e : w.badQ ρ d = w.rootsQ ρ d := if_neg hQ
  rw [e]
  simp only [World.rootsQ, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h
theorem Stop.bad_of_checked' (hG : G.Ok) (_hw : w.Sane ρ) {d : Transcript G} {out : Outputs Affine}
    {seen : List OpenedRelation} {γ : List (Broadcast G)} (hd : (ρ d.task).trace d = some (out, seen, γ))
    (hc : Stop.Checked (ρ d.task) d.task out (d.reply 3) seen γ) (ht : d.task.Ok) (hk0 : d.task.slots = 0) (hnew : d.task.receivers = ∅)
    (hl : let P := ρ d.task; let t := d.task; let o (j : Party G) := w.holds d j
      let r₀ := (Stop.coinSeen t γ 0); let τ₂ := Stop.sumsSeen γ 1; let r₁ := (Stop.coinSeen t γ 2).1
      let τ₄ := Stop.sumsSeen γ 3; let r₂ := (Stop.coinSeen t γ 4).1
      (∀ j ∈ t.dealers.toFinset \ G.corrupt, (γ.getD 0 {}).list j = narrow (P.coin (P.dealt t j (o j)) 0, (wide (P.points t j (o j) false)).2) ∧
        (γ.getD 2 {}).list j = narrow (P.coin (P.dealt t j (o j)) 1, 0) ∧ (γ.getD 4 {}).list j = narrow (P.coin (P.dealt t j (o j)) 2, 0)) ∧
      ∀ j ∈ t.parties \ G.corrupt, (γ.getD 5 {}).list j = (let e := P.ends (P.dealt t j (o j)) seen r₀.1 τ₂ r₁ τ₄ r₂
        cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t j (o j) true))
          (if j ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![e 0, e 1, e 2,
            (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t j (o j) false))).1]))) else 0)))
    (hS : ¬ w.Sound ρ d) :
    ∃ v < 4, if v < 3 then w.coinP ρ d v ∈ w.badP ρ d seen γ v else w.coinQ ρ d ∈ w.badQ ρ d := by
  obtain ⟨hl₁, hl₂⟩ := hl
  have h6 : γ.length = 6 := Stop.checked_length hc
  obtain ⟨y₀, y₁, y₂, y₃, y₄, y₅, rfl⟩ : ∃ y₀ y₁ y₂ y₃ y₄ y₅, γ = [y₀, y₁, y₂, y₃, y₄, y₅] := by
    match γ, h6 with
    | [y₀, y₁, y₂, y₃, y₄, y₅], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄, x₅, hx, hok⟩, -, -⟩ := checkStage_lock hc
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hx
  obtain ⟨R₀, R₁, R₂, v, h0, h2, h4, hcond, hv, hp, ho⟩ := hok
  have hseats : ∀ b, ∀ j ∈ d.task.holders b, j ∈ (if b then d.task.parties else d.task.dealers.toFinset) := by
    intro b j hj
    cases b with
    | true => simpa [Task.holders, hnew] using hj
    | false => simpa [Task.holders] using hj
  have hKD : d.task.core false ⊆ d.task.dealers.toFinset \ G.corrupt := by simpa [Task.holders] using Stop.core_sub d.task false
  have hKc : #(d.task.core false) = d.task.f + 1 := Find.core_card hG ht hnew false
  have hDon : d.task.dealers.toFinset ⊆ G.members d.task.committee := (dealers_subset _).trans ht.1
  have hco : ∀ (y : Broadcast G) (R : Kp × Kq), d.task.coinOf (y, y.list) = some R →
      ∃ c, fit G.point d.task.dealers.toFinset d.task.f y.list = some c ∧ wide (c 0) = R := by
    intro y R h
    simp only [Task.coinOf, Option.map_eq_some_iff] at h
    exact h
  have hlist : ∀ (y : Broadcast G) (c : ℕ → Vals) (X : Party G → Vals),
      fit G.point d.task.dealers.toFinset d.task.f y.list = some c → (∀ j ∈ d.task.dealers.toFinset \ G.corrupt, y.list j = X j) →
        c 0 = through G.point (d.task.core false) X 0 := fun y c X hc hX =>
    (Stop.interp hG hDon (fun j hj => (Finset.mem_sdiff.1 (hKD hj)).1) hKc (fit_spec hc) (fun j hj => hX j (hKD hj))).2
  have hcoinP : ∀ v, w.coinP ρ d v = ∑ a ∈ d.task.core false, (weight G.point (d.task.core false) a 0).1 •
      (ρ d.task).coin ((ρ d.task).dealt d.task a (w.holds d a)) v := by
    intro v
    show (ρ d.task).coin (fun b n => (w.dealt ρ d b n).1) v = _
    rw [Stop.coin_eq (ρ d.task) (w.dealt ρ d) v]
    simp only [World.dealt]
    rw [(Stop.wide_skip_through _ _ _ _).1]
    refine sum_congr rfl fun a _ => ?_
    show _ = _ • (ρ d.task).coin (fun b n => ((ρ d.task).points d.task a (w.holds d a) b n).1) v
    rw [Stop.coin_eq (ρ d.task) (fun b => (ρ d.task).points d.task a (w.holds d a) b) v]
    rfl
  have hcoinQ : w.coinQ ρ d = ∑ a ∈ d.task.core false, (weight G.point (d.task.core false) a 0).2 •
      (wide ((ρ d.task).points d.task a (w.holds d a) false)).2 := by
    simp only [World.coinQ, World.dealt]
    rw [(Stop.wide_skip_through _ _ 0 _).2]
    rfl
  have hR₀ : (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0) = (w.coinP ρ d 0, w.coinQ ρ d) := by
    obtain ⟨c₀, hc₀, -⟩ := hco y₀ R₀ h0
    have hcs : Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0 = wide (c₀ 0) := by simp [Stop.coinSeen, hc₀]
    rw [hcs, hlist y₀ c₀ _ hc₀ (fun j hj => (hl₁ j hj).1), Stop.wide_through_narrow, hcoinP, hcoinQ]
  have hR₁ : (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 2).1 = w.coinP ρ d 1 := by
    obtain ⟨c₂, hc₂, -⟩ := hco y₂ R₁ h2
    have hcs : Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 2 = wide (c₂ 0) := by simp [Stop.coinSeen, hc₂]
    rw [hcs, hlist y₂ c₂ _ hc₂ (fun j hj => (hl₁ j hj).2.1), Stop.wide_through_narrow, hcoinP]
  have hR₂ : (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 4).1 = w.coinP ρ d 2 := by
    obtain ⟨c₄, hc₄, -⟩ := hco y₄ R₂ h4
    have hcs : Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 4 = wide (c₄ 0) := by simp [Stop.coinSeen, hc₄]
    rw [hcs, hlist y₄ c₄ _ hc₄ (fun j hj => (hl₁ j hj).2.2), Stop.wide_through_narrow, hcoinP]
  have hKO : d.task.core true ⊆ d.task.parties \ G.corrupt := by simpa [Task.holders, hnew] using Stop.core_sub d.task true
  have hKOc : #(d.task.core true) = d.task.f + 1 := Find.core_card hG ht hnew true
  have hkept : ∀ j ∈ d.task.parties \ G.corrupt, fitSum ((ρ d.task).kept, (ρ d.task).keptModQ) (w.coinP ρ d 0, w.coinQ ρ d) (w.err ρ d true j) = 0 := by
    obtain ⟨c₅, hc₅⟩ := Option.isSome_iff_exists.1 ho
    have hL : ∀ j ∈ d.task.parties \ G.corrupt, cut (8, 16) (y₅.list j) =
        fitSumL ((ρ d.task).kept, (ρ d.task).keptModQ) (w.coinP ρ d 0, w.coinQ ρ d) (w.points ρ d true j) := by
      intro j hj
      have e := hl₂ j hj
      simp only [List.getD_cons_succ, List.getD_cons_zero] at e
      rw [e, hR₀]
      simp only [cut_cat, cut_fitSum (m := (8, 16)) le_rfl le_rfl, fitSumL_apply]
      rfl
    have hI := (Stop.interp hG ht.1 (fun j hj => (Finset.mem_sdiff.1 (hKO hj)).1) hKOc (fit_spec hc₅)
      (X := fun a => fitSumL ((ρ d.task).kept, (ρ d.task).keptModQ) (w.coinP ρ d 0, w.coinQ ρ d) (w.points ρ d true a))
      (fun j hj => hL j (hKO hj))).1
    intro j hj
    have h1 := hI j (Finset.mem_sdiff.1 hj).1
    rw [hL j hj, Stop.through_mapL] at h1
    simp only [World.err, fitSum_sub]
    rw [← fitSumL_apply, ← fitSumL_apply, h1, sub_self]
  have htail : ∀ j ∈ d.task.dealers.toFinset \ G.corrupt, skip (8, 16) (y₅.list j) = cut (32, 0) (ofP (flatten (nth
      ![(ρ d.task).ends ((ρ d.task).dealt d.task j (w.holds d j)) seen (w.coinP ρ d 0) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 1)
          (w.coinP ρ d 1) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 3) (w.coinP ρ d 2) 0,
        (ρ d.task).ends ((ρ d.task).dealt d.task j (w.holds d j)) seen (w.coinP ρ d 0) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 1)
          (w.coinP ρ d 1) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 3) (w.coinP ρ d 2) 1,
        (ρ d.task).ends ((ρ d.task).dealt d.task j (w.holds d j)) seen (w.coinP ρ d 0) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 1)
          (w.coinP ρ d 1) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 3) (w.coinP ρ d 2) 2,
        (wide (fitSumL ((ρ d.task).weighs d.task false) (w.coinP ρ d 0, w.coinQ ρ d) ((ρ d.task).points d.task j (w.holds d j) false))).1]))) := by
    intro j hj
    have hjO : j ∈ d.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨dealers_subset _ (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
    have e : y₅.list j = _ := hl₂ j hjO
    rw [e, hR₀, hR₁, hR₂]
    simp only [skip_cat, if_pos (Finset.mem_sdiff.1 hj).1, fitSumL_apply]
    rfl
  obtain ⟨v₅, hv₅⟩ : ∃ v₅, fit G.point d.task.dealers.toFinset d.task.f (fun j => skip (8, 16) (y₅.list j)) = some v₅ := ⟨v, hv⟩
  have hI₅ := (Stop.interp hG hDon (fun j hj => (Finset.mem_sdiff.1 (hKD hj)).1) hKc (fit_spec hv₅)
    (X := fun j => skip (8, 16) (y₅.list j)) (fun j _ => rfl))
  have hplain : ∀ j ∈ d.task.dealers.toFinset \ G.corrupt,
      (wide (fitSum ((ρ d.task).weighs d.task false) (w.coinP ρ d 0, w.coinQ ρ d) (w.err ρ d false j))).1 = 0 := by
    intro j hj
    have h1 := congrArg (fun u => (wide (skip (8 * (3 : Fin 4).val, 0) u)).1) (hI₅.1 j (Finset.mem_sdiff.1 hj).1)
    rw [(Stop.wide_skip_through _ _ _ _).1, htail j hj, Stop.quads_read] at h1
    rw [Finset.sum_congr rfl fun a ha => by rw [htail a (hKD ha), Stop.quads_read]] at h1
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h1
    rw [← Stop.wide_through_fst, Stop.through_mapL] at h1
    simp only [World.err, fitSum_sub, wide_sub, Prod.fst_sub]
    rw [← fitSumL_apply, ← fitSumL_apply]
    rw [sub_eq_zero]
    exact h1
  have hplainq : ∀ j ∈ d.task.dealers.toFinset \ G.corrupt, ∀ n, (w.err ρ d false j n).2 = 0 := by
    obtain ⟨c₀, hc₀, -⟩ := hco y₀ R₀ h0
    have hI := (Stop.interp hG hDon (fun j hj => (Finset.mem_sdiff.1 (hKD hj)).1) hKc (fit_spec hc₀)
      (fun j hj => (hl₁ j (hKD hj)).1)).1
    have hcut : ∀ a n, 16 ≤ n → (w.points ρ d false a n).2 = 0 := by
      intro a n hn
      show ((ρ d.task).points d.task a (w.holds d a) false n).2 = 0
      have hnot : ¬ ∃ S key ρ', d.task = .reshare S key ρ' := by
        rintro ⟨S, key, ρ', e⟩
        have := ht.2.2.2
        rw [e] at this hnew
        simp only [Task.receivers] at hnew
        exact absurd hnew (Finset.nonempty_iff_ne_empty.1 this.2.2)
      simp only [Plan.points, Plan.outputs]
      split_ifs
      · rcases e : d.task with ρ' | ⟨S, key, K⟩ | ⟨S, key, ρ'⟩
        · simp [Plan.count, cut]; omega
        · simp [Plan.count, cut]; omega
        · exact absurd ⟨S, key, ρ', e⟩ hnot
      · rfl
    intro j hj n
    by_cases hn : n < 16
    · have h1 := hI j (Finset.mem_sdiff.1 hj).1
      have e : y₀.list j = narrow ((ρ d.task).coin ((ρ d.task).dealt d.task j (w.holds d j)) 0,
          (wide ((ρ d.task).points d.task j (w.holds d j) false)).2) := (hl₁ j hj).1
      rw [e] at h1
      have h2 := congrArg (fun u => (wide u).2) h1
      simp only [Stop.wide_through_narrow, wide_narrow] at h2
      rw [← (Stop.wide_skip_through (d.task.core false) (fun a => (ρ d.task).points d.task a (w.holds d a) false) 0 _).2] at h2
      have h3 : (wide (w.err ρ d false j)).2 = 0 := by
        simp only [World.err, wide_sub, Prod.snd_sub]
        rw [sub_eq_zero]
        exact h2
      have h4 := congrArg (fun z => coordsq z ⟨n, hn⟩) h3
      simpa [wide] using h4
    · simp only [World.err, Pi.sub_apply, Prod.snd_sub]
      rw [hcut j n (by omega)]
      simp only [through, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
      rw [Finset.sum_eq_zero fun a _ => by rw [hcut a n (by omega), mul_zero]]
      simp
  have hprod : ∀ e : Fin 3 → Kp, e = (ρ d.task).ends (w.dealtP ρ d) seen (w.coinP ρ d 0) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 1)
      (w.coinP ρ d 1) (Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 3) (w.coinP ρ d 2) → w.FitP ρ d → w.FitQ ρ d → e 0 * e 1 = e 2 := by
    rintro e rfl hP -
    refine Stop.prod_total hG ht hnew hP hv hp ?_
    intro j hj i
    show (wide (skip (8 * i.val, 0) (skip (8, 16) (y₅.list j)))).1 = _
    rw [htail j hj]
    fin_cases i
    · exact Stop.quads_read _ 0
    · exact Stop.quads_read _ 1
    · exact Stop.quads_read _ 2
  have hfit : w.FitP ρ d → w.FitQ ρ d → ∀ b, ∃ c, ∀ j ∈ d.task.holders b, j ∉ G.corrupt → w.points ρ d b j = curve d.task.f c (G.point j) := by
    intro hP hQ b
    have hKs : d.task.core b ⊆ G.members d.task.committee := fun a ha => by
      have := (Finset.mem_sdiff.1 (Stop.core_sub d.task b ha)).1
      have h2 := hseats b a (List.mem_toFinset.1 this)
      cases b with
      | true => exact ht.1 h2
      | false => exact hDon h2
    obtain ⟨c, hc⟩ := Stop.through_is_curve hG hKs (Find.core_card hG ht hnew b) (w.points ρ d b)
    refine ⟨c, fun j hj hjC => ?_⟩
    rw [← hc]
    funext n
    have h1 := hP b j hj hjC n
    have h2 : (w.err ρ d b j n).2 = 0 := by
      cases b with
      | true => exact hQ j hj hjC n
      | false => exact hplainq j (Finset.mem_sdiff.2 ⟨by simpa using hseats false j hj, hjC⟩) n
    simp only [World.err, Pi.sub_apply] at h1 h2
    ext
    · exact sub_eq_zero.1 h1
    · exact sub_eq_zero.1 h2
  by_cases hP : w.FitP ρ d
  · by_cases hQ : w.FitQ ρ d
    · have hmet : ¬ Met (w.dealtP ρ d) seen := fun hm => hS ⟨fun _ _ => ⟨hfit hP hQ, fun y hy => by
        rw [hd] at hy; cases hy; exact hm⟩, fun e => absurd hk0 e⟩
      have hbad := Plan.bad_of_pass (P := ρ d.task) (v := w.dealtP ρ d) (l := seen) (r₀ := w.coinP ρ d 0)
        (τ₂ := Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 1) (r₁ := w.coinP ρ d 1) (τ₄ := Stop.sumsSeen [y₀, y₁, y₂, y₃, y₄, y₅] 3)
        (r₂ := w.coinP ρ d 2) hmet (hprod _ rfl hP hQ)
      rcases hbad with h | h | h
      · refine ⟨0, by omega, ?_⟩
        have e : w.badP ρ d seen [y₀, y₁, y₂, y₃, y₄, y₅] 0 = (ρ d.task).Bad0 (w.dealtP ρ d) seen := by
          show (if w.FitP ρ d then _ else _) = _
          rw [if_pos hP]
        rw [if_pos (show (0 : ℕ) < 3 by norm_num), e]
        exact h
      · refine ⟨1, by omega, ?_⟩
        have e : (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0).1 = w.coinP ρ d 0 := by rw [hR₀]
        rw [if_pos (show (1 : ℕ) < 3 by norm_num)]
        show w.coinP ρ d 1 ∈ (ρ d.task).Bad1 (w.dealtP ρ d) seen (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0).1 _
        rw [e]
        exact h
      · refine ⟨2, by omega, ?_⟩
        have e : (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0).1 = w.coinP ρ d 0 := by rw [hR₀]
        rw [if_pos (show (2 : ℕ) < 3 by norm_num)]
        show w.coinP ρ d 2 ∈ (ρ d.task).Bad2 (w.dealtP ρ d) seen (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 0).1 _
          (Stop.coinSeen d.task [y₀, y₁, y₂, y₃, y₄, y₅] 2).1 _
        rw [e, hR₁]
        exact h
    · refine ⟨3, by omega, ?_⟩
      rw [if_neg (show ¬ (3 : ℕ) < 3 by norm_num)]
      refine Stop.rootsQ_mem hQ ?_
      intro j hj hjC
      have hj' : j ∈ d.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨by simpa using hseats true j hj, hjC⟩
      have := congrArg (fun u => (wide u).2) (hkept j hj')
      simp only [wide_zero, Prod.snd_zero] at this
      rw [Plan.weighs, if_pos rfl]
      rw [fitSum_snd] at this ⊢
      exact this
  · refine ⟨0, by omega, ?_⟩
    rw [if_pos (show (0 : ℕ) < 3 by norm_num)]
    refine Stop.rootsP_mem hP ?_
    intro b j hj hjC
    cases b with
    | true =>
      have hj' : j ∈ d.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨by simpa using hseats true j hj, hjC⟩
      have := congrArg (fun u => (wide u).1) (hkept j hj')
      simp only [wide_zero, Prod.fst_zero] at this
      rw [Plan.weighs, if_pos rfl]
      rw [fitSum_fst] at this ⊢
      exact this
    | false =>
      have hj' : j ∈ d.task.dealers.toFinset \ G.corrupt := Finset.mem_sdiff.2 ⟨by simpa using hseats false j hj, hjC⟩
      have := hplain j hj'
      rw [fitSum_fst] at this ⊢
      exact this
end MoulinMajority.Adaptive
