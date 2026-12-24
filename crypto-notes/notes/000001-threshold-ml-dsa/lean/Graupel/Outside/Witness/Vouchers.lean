import Graupel.Outside.Witness.VouchersSpec
import Graupel.Outside.Proof.TagsGuess
/-! # Proofs of the witnesses and controls on vouchers -/
noncomputable section
namespace Graupel.Outside.Witness
open Classical Finset Function Common
open scoped ENNReal
variable {S : Type} (W : Vouchers S) (bad : Finset Member) (C : Finset Party) (e : Member) (i : Party) (s s' : S)

theorem false_test {b : List (Member × S)} {w : W.Word} {ok : Prop} :
    (Vouchers.Book.note (b, []) (.test e i s w) ok).False bad C ↔ ok ∧ e ∉ bad ∧ i ∉ C ∧ (e, s) ∉ b := by
  by_cases h : ok <;> simp [Vouchers.Book.note, Vouchers.Book.False, h]
theorem run_test {f : (c : W.Use) → Prog G G.Ans c.Ans} {w : W.Word} {ok : Prop} (h : f (.test e i s w) = pure ok) (b T) :
    mean (lawWith (W.hostOf f) ((fun _ => ()) <$> call (Vouchers.Use.test e i s w)) ((b, []), T)) (fun r => ind (r.2.1.False bad C)) =
      ind (ok ∧ e ∉ bad ∧ i ∉ C ∧ (e, s) ∉ b) := by
  rw [mean_lawWith_map, lawWith_call, Vouchers.hostOf_pure W h, mean_pure]
  exact ind_congr (false_test W bad C e i s)
theorem forged_deal (X : W.Forger) : W.forged bad C X = (mean (lawWith (ro G.dist) W.deal fun _ => none) fun d =>
    mean (lawWith (W.hostOf (W.answer d.1)) (X (W.shown (· ∈ bad) (· ∈ C) d.1)) (([], []), d.2)) fun r => ind (r.2.1.False bad C)).toReal := by
  rw [Vouchers.forged_eq, mean_lawWith_seq]
  exact congrArg _ (congrArg _ (funext fun d => Vouchers.mean_run _ _ _ _ (·.False bad C) ind))
theorem forged_tester (w : W.Shown → W.Word) (he : e ∉ bad) (hi : i ∉ C) : W.forged bad C (tester W e i s w) =
    (mean (lawWith (ro G.dist) W.deal fun _ => none) fun d =>
      ind (W.test d.1.1 (d.1.2.2 i) e i s (w (W.shown (· ∈ bad) (· ∈ C) d.1)))).toReal := by
  rw [forged_deal]
  refine congrArg _ (congrArg _ (funext fun d => (run_test W bad C e i s rfl _ _).trans (ind_congr (by simp [he, hi]))))
theorem forged_relay : W.forged bad C (relay W e i s s') = (mean (lawWith (ro G.dist) W.deal fun _ => none) fun d =>
    ind ((∃ w ∈ W.vouch (d.1.2.1 e) e s i, W.test d.1.1 (d.1.2.2 i) e i s' w) ∧ e ∉ bad ∧ i ∉ C ∧ s' ≠ s)).toReal := by
  rw [forged_deal]
  refine congrArg _ (congrArg _ (funext fun d => ?_))
  rw [relay, mean_lawWith_call_seq, Vouchers.hostOf_pure W (c := .vouch e s) rfl, mean_pure]
  cases h : W.vouch (d.1.2.1 e) e s i with
  | none => simp [h, Vouchers.Book.note, Vouchers.Book.False]
  | some w =>
    simp only [h, Option.elim]
    exact (run_test W bad C e i s' rfl _ _).trans (ind_congr (by simp))
theorem one_of_all {α : Type} (l : PMF α) {P : α → Prop} (h : ∀ a ∈ l.support, P a) : (mean l fun a => ind (P a)).toReal = 1 := by
  rw [mean_congr l (g' := fun _ => 1) fun a ha => ind_pos (h a ha), mean_const]; rfl
theorem mem_deal {α : Type} {p : Prog G G.Ans α} {d : α} (h : d ∈ ((Env.random G.dist).law p).support) :
    ∃ T, (d, T) ∈ (lawWith (ro G.dist) p fun _ => none).support := by
  rw [Env.law_random, lazy_eq_lawWith, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r.2, hr⟩
theorem mem_dealTags {P} {d : Records} {T} (h : (d, T) ∈ (lawWith (ro G.dist) (dealTags P) fun _ => none).support) :
    ∃ r y, d = records r y := by
  rw [dealTags_eq, mem_lawWith_seq] at h
  obtain ⟨x, -, h⟩ := h
  rw [mem_lawWith_seq] at h
  obtain ⟨y, -, h⟩ := h
  rw [mem_lawWith_pure] at h
  exact ⟨_, _, congrArg Prod.fst h⟩
theorem mem_each {α : Type} {n : ℕ} {p : PMF α} {v : Fin n → α} (h : v ∈ (each n fun _ => p).support) (j : Fin n) : v j ∈ p.support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact prod_ne_zero_iff.1 h j (mem_univ _)
theorem honestPasses : HonestPasses := by
  refine ⟨fun S tag pair d hd e i s hp => ?_, fun S Γ members encode listed hc d hd e he hl i s => ⟨rfl, fun w hw => ?_⟩, fun S W bad C e i s => ?_⟩
  · obtain ⟨T, h⟩ := mem_deal hd
    obtain ⟨r, y, rfl⟩ := mem_dealTags h
    exact ⟨_, if_pos hp, hp, rfl⟩
  · obtain ⟨T, h⟩ := mem_deal hd
    obtain ⟨k, hk, h⟩ := (mem_lawWith_map (p := sample (allKeys Γ)) (f := keysDealt Γ members encode listed)).1 h
    obtain rfl : keysDealt Γ members encode listed k.1 = d := congrArg Prod.fst h
    exact ⟨he, by simpa only [keysDealt, hl] using hc _ (mem_each (mem_lawWith_sample.1 hk).1 e) (encode s) w hw⟩
  · rw [forged_relay]; simp
theorem two_256 : ((2 ^ 256 : ℝ≥0∞)⁻¹).toReal = 1 / 2 ^ 256 := by simp
theorem key_chance' (k : Key) : mean (unif Key) (fun a => ind (k = a)) = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  simp only [eq_comm (a := k)]; exact key_chance k
theorem guessedTag : GuessedTag := fun S pair bad C e i s w hp he hi => by
  intro tag X
  have one (val d T) : mean (run tag pair bad C X val d T) (fun y => ind (y.2.1.False bad C)) = ind (w = val e i s) :=
    (run_test (tagged tag pair) bad C e i s rfl _ _).trans (ind_congr (by simp [hp, he, hi]))
  have fix (f : TagInput S → Key) : mean (fixed f (toTagPrf bad C tag pair X)) (fun b => ind (b = true)) = ind (w = f (e, i, s)) := by
    simp only [fixed_toTagPrf, one, if_pos (And.intro he hi), mean_const]
  constructor
  · simp only [tagged_eq, one, mean_const]
    rw [mean_pair e i fun k : Key => ind (w = k), key_chance', two_256]
  · have ideal : mean (lazy (fun _ => unif Key) (toTagPrf bad C tag pair X) fun _ => none) (fun b => ind (b = true)) =
        mean (lazy (fun _ => unif Key) (call (e, i, s) : Tagging S Key) fun _ => none) fun v => ind (w = v) :=
      le_antisymm (lazy_le_of_fixed _ _ _ _ _ fun f => (fix f).trans_le (Eq.ge (mean_pure _ _)))
        (lazy_le_of_fixed _ _ _ _ _ fun f => (mean_pure _ _).trans_le (fix f).ge)
    rw [advantage, chance_real, chance_ideal, ideal]
    simp only [fix]
    rw [mean_pair e i fun k : Key => ind (w = k),
      show lazy (fun _ => unif Key) (call (e, i, s) : Tagging S Key) (fun _ => none) = unif Key from PMF.bind_pure _]
    simp
theorem guessedString : GuessedString := fun S tag pair bad C e i s r₀ hp he hi => by
  rw [tagged_eq, ← two_256, ← key_chance r₀, ← mean_pair e i fun k : Key => ind (k = r₀)]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    (mean_mono _ fun r _ => le_mean _ fun K _ => le_mean _ fun h _ => ?_)
  by_cases hr : r e i = r₀
  · rw [run, reader, mean_lawWith_call_seq, host_label, ro_some (z := G.key r₀ e i) (v := K e i) _ (by simp [tab, hp, hr]),
      PMF.pure_map, mean_pure]
    refine le_trans (ind_mono fun _ => ?_) (run_test (tagged tag pair) bad C e i s rfl _ _).ge
    simp [hp, he, hi]
  · rw [ind_neg hr]; exact zero_le
theorem oneLabel_falls : OneLabel := fun S tag pair bad C e i s hp he hi => by
  rw [forged_tester _ _ _ _ _ _ _ he hi]
  refine one_of_all _ fun d hd => ?_
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hd
  exact ⟨hp, rfl⟩
theorem flag_keys {b : Bool} {members} {encode : S → Bytes} {listed} {d : (signed (flag b) members encode listed).Dealt × Tab G.Ans}
    (h : d ∈ (lawWith (ro G.dist) (signed (flag b) members encode listed).deal fun _ => none).support) : d.1.1 = listed fun _ => b := by
  obtain ⟨k, hk, rfl⟩ := (mem_lawWith_map (p := sample (allKeys (flag b))) (f := keysDealt (flag b) members encode listed)).1 h
  refine congrArg listed (funext fun e => ?_)
  exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 (mem_each (mem_lawWith_sample.1 hk).1 e))
theorem accepting : Accepting := fun e i s => by
  intro W
  have h : W.forged ∅ ∅ (tester W e i s fun _ => ()) = 1 := by
    refine (forged_tester W _ _ _ _ _ _ (notMem_empty _) (notMem_empty _)).trans ?_
    exact one_of_all _ fun d hd => ⟨mem_singleton_self _, congrFun (flag_keys hd) e⟩
  refine ⟨h, le_antisymm (Env.pr_le_one _ _) ?_⟩
  have := signed_le (flag true) {e} id id ∅ ∅ (tester W e i s fun _ => ()) injective_id fun _ _ _ => rfl
  rwa [sdiff_empty, sum_singleton, h] at this
theorem twoReadings : TwoReadings := fun e i => by
  intro W
  constructor
  · rw [forged_relay]
    exact one_of_all _ fun d hd => ⟨⟨(), rfl, mem_singleton_self _, congrFun (flag_keys hd) e⟩, notMem_empty _, notMem_empty _, by simp⟩
  · rw [euf_eq, ENNReal.toReal_eq_zero_iff]
    refine .inl (le_antisymm (mean_le _ fun k₀ _ => mean_le _ fun k _ => le_of_eq ?_) zero_le)
    let d := planted (flag true) {e} (fun _ : Bool => []) id e k₀.1 k
    let h := under (eufLow (flag true) k₀.2) (W.noting (eufAnswer (flag true) {e} (fun _ : Bool => []) id e d))
    have grows (x u) (hu : [] ∈ u.2.2.1.map Prod.fst) : ∀ r ∈ (h (.test e i false x) u).support, [] ∈ r.2.2.2.1.map Prod.fst := by
      intro r hr
      obtain ⟨b, t⟩ := u
      have e1 : h (.test e i false x) (b, t) = _ := under_pure (eufLow (flag true) k₀.2) (x := Vouchers.Use.test e i false x)
        (k := W.noting (eufAnswer (flag true) {e} (fun _ : Bool => []) id e d)) rfl t
      rw [e1, PMF.mem_support_pure_iff] at hr
      subst hr
      exact hu
    have first : h (.vouch e true) (([], []), (fun _ => none), [], ()) =
        .pure (fun _ => some (), ([(e, true)], []), (fun _ => none), [([], some ())], ()) := by
      refine (under_call (eufLow (flag true) k₀.2) (y := .inl (.inr [])) (j := fun σ => (fun _ => σ, ([(e, true)], [])))
        (by simp only [Vouchers.noting, eufAnswer, if_true]; rfl) _).trans ?_
      rw [low_sign, PMF.pure_map]; rfl
    refine (mean_ind_eq_zero _ _).2 fun r hr ⟨_, hn⟩ => hn ?_
    have hr' : r ∈ ((h (.vouch e true) (([], []), (fun _ => none), [], ())).bind fun y => lawWith h
      ((y.1 i).elim (pure ()) fun w => (fun _ => ()) <$> call (Vouchers.Use.test e i false w)) y.2).support := hr
    rw [first, PMF.pure_bind] at hr'
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr'
    rw [lawWith_call] at hy
    have out (b) : (eufOut (flag true) {e} (fun _ : Bool => []) id e b).1 = [] := by
      unfold eufOut; cases List.find? _ b.2 <;> rfl
    rw [out]
    exact grows _ _ (by simp) y hy
theorem otherKey : OtherKey := by
  refine ⟨fun B => ?_, fun e i s => ?_⟩
  · unfold Signing.euf SigScheme.euf
    rw [Env.pr_eq_mean, ENNReal.toReal_eq_zero_iff]
    refine .inl ((mean_pure _ _).trans ((mean_lawWith_sample_seq _ _ (flag false).keygen _ _).trans ((mean_pure _ _).trans
      ((mean_lawWith_seq _ _ _ _ _).trans (le_antisymm (mean_le _ fun r _ => le_of_eq ?_) zero_le)))))
    exact (mean_pure _ _).trans (ind_neg fun h => Bool.false_ne_true h.1)
  · intro W
    refine (forged_tester W _ _ _ _ _ _ (notMem_empty _) (notMem_empty _)).trans ?_
    exact one_of_all _ fun d hd => ⟨mem_singleton_self _, congrFun (flag_keys hd) e⟩
end Graupel.Outside.Witness
