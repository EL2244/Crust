import Gyre.Engine.Proof.SoundFold
/-! # The check of a batch is sound -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {κ α : Type}
namespace Sound

theorem sum_blocks (n m : ℕ) (F : ℕ → K) : ∑ s ∈ range (n * m), F s = ∑ s ∈ range m, ∑ j ∈ range n, F (j + n * s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp [add_comm]

theorem regroup (n m m' : ℕ) (a F : ℕ → K) (h0 : a 0 = 1) (hm : m ≤ (n + 1) * m') (hF : ∀ s, m ≤ s → F s = 0) :
    ∑ s ∈ range m, a (s % (n + 1)) * F s =
      ∑ s ∈ range m', F ((n + 1) * s) + ∑ j ∈ range n, a (j + 1) * ∑ s ∈ range m', F (j + 1 + (n + 1) * s) := by
  rw [sum_subset (range_subset_range.2 hm) (fun s _ hs => by rw [hF s (by simpa using hs), mul_zero]), sum_blocks, sum_comm,
    sum_range_succ', add_comm]
  congr 1
  · exact sum_congr rfl fun s _ => by simp [h0]
  · refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := mem_range.1 hj; omega)]

theorem read_ends (F G E : Ext Fq) : let v := List.ofFn F ++ List.ofFn G ++ List.ofFn E
    Ext.read (v.getD · 0) 0 = F ∧ Ext.read (v.getD · 0) 16 = G ∧ Ext.read (v.getD · 0) 32 = E := by
  have h := fun u hu c => getD_blocks 3 (fun u => if u = 0 then F else if u = 1 then G else E) u hu c
  have e : ((List.range 3).flatMap fun u => List.ofFn (if u = 0 then F else if u = 1 then G else E)) =
      List.ofFn F ++ List.ofFn G ++ List.ofFn E := by simp [List.range_succ]
  rw [e] at h
  exact ⟨funext fun c => h 0 (by omega) c, funext fun c => h 1 (by omega) c, funext fun c => h 2 (by omega) c⟩

theorem safe_last (τ : ℕ → Fq) (k : κ → Plan Fq) (X Y : ℕ → Ext Fq) (Z : Ext Fq) :
    Safe p ((X 0).ev * (Y 0).ev = Z.ev) fun c => fold 2 1 0 (fun u => .read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock (k c) else .stop := by
  refine (safe_fold 2 1 (by omega) (by omega) 0 _ _ _ Z _ fun r Z' => ?_).mono (by simp)
  by_cases hr : r = 0
  · simp only [if_pos hr]; exact safe_stop _
  · simp only [if_neg hr]
    refine (safe_ends _ (fun o : List Fq => Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32) k).mono
      fun h => ?_
    obtain ⟨h1, h2, h3⟩ := read_ends (interpolate 2 (fun j => if j + 2 * 0 = 0 then X 0 else .read τ 2912) r)
      (interpolate 2 (fun j => if j + 2 * 0 = 0 then Y 0 else .read τ 2928) r) Z'
    rw [h1, h2, h3] at h
    rw [sum_range_one, ← h, Ext.ev_mul]

theorem safe_folds (τ : ℕ → Fq) (k : κ → Plan Fq) (i m : ℕ) (w X Y : ℕ → Ext Fq) (Z : Ext Fq) (hm : m ≤ 16 ^ i)
    (hw : (w 0).ev = 1) (hX : ∀ s, m ≤ s → X s = 0) :
    Safe p (∑ s ∈ range m, (w (s % 16)).ev * ((X s).ev * (Y s).ev) = Z.ev) fun c => folds τ (k c) i m w X Y Z := by
  have base : m ≤ 1 → (X 0).ev * (Y 0).ev = Z.ev → ∑ s ∈ range m, (w (s % 16)).ev * ((X s).ev * (Y s).ev) = Z.ev := fun h1 h => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | rfl
    · rw [← h, hX 0 le_rfl]; simp
    · simpa [hw] using h
  induction i generalizing m w X Y Z with
  | zero => exact (safe_last τ k X Y Z).mono (base (by simpa using hm))
  | succ i ih =>
    match m, hm, hX, base with
    | 0, _, _, base => exact (safe_last τ k X Y Z).mono (base (by omega))
    | 1, _, _, base => exact (safe_last τ k X Y Z).mono (base (by omega))
    | m + 2, hm, hX, _ =>
      have hz : ∀ r s, (m + 17) / 16 ≤ s → interpolate 16 (fun j => X (j + 16 * s)) r = 0 := fun r s hs => by
        refine sum_eq_zero fun j _ => Ext.ev_eq_zero ?_
        beta_reduce
        rw [Ext.ev_act, hX _ (by omega)]; simp
      have hle : (m + 17) / 16 ≤ 16 ^ i := by rw [pow_succ] at hm; omega
      refine (safe_fold 16 ((m + 17) / 16) (by omega) (by omega) w _ X Y Z
        (fun c _ => folds τ (k c) i ((m + 17) / 16) fun _ => .of 1) fun r Z' => ?_).mono fun h => ?_
      · refine (ih _ _ _ _ Z' hle (by simp) (hz r) fun h1 h => ?_).mono (by simp)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with e | e
        · omega
        · rw [e]; simpa using h
      · rw [← h]
        exact regroup 15 (m + 2) _ (fun j => (w j).ev) (fun s => (X s).ev * (Y s).ev) hw (by omega) fun s hs => by
          rw [hX s hs]; simp

theorem safe_check (τ : ℕ → Fq) (cs : List (Claim Fq)) (k : κ → Plan Fq) :
    Safe p (∀ cl ∈ cs, cl.1 * cl.2.1 = cl.2.2) fun c => check τ cs (k c) := by
  unfold check
  by_cases hl : 16 ^ 6 < cs.length
  · simp only [if_pos hl]; exact safe_stop _
  simp only [if_neg hl]
  have step := fun γ : Ext Fq => safe_folds (p := p) τ k 6 cs.length γ.pow
    (fun s => (γ.pow (16 * (s / 16))).act (.of (cs.getD s 0).1)) (fun s => .of (cs.getD s 0).2.1)
    (∑ s ∈ range cs.length, (γ.pow s).act (.of (cs.getD s 0).2.2)) (by omega) (by simp) fun s hs =>
      Ext.ev_eq_zero (by rw [List.getD_eq_default _ _ hs]; simp)
  by_cases hall : ∀ cl ∈ cs, cl.1 * cl.2.1 = cl.2.2
  · exact safe_coin step ∅ (by simp) fun _ _ _ => hall
  set P : K[X] := ∑ s ∈ range cs.length,
    monomial s (algebraMap Fq K ((cs.getD s 0).1 * (cs.getD s 0).2.1 - (cs.getD s 0).2.2)) with hP
  have hne : P ≠ 0 := fun h0 => hall fun cl hcl => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    have := congrArg (coeff · i) h0
    simp only [hP, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range, hi, if_true, coeff_zero] at this
    have h2 := (algebraMap Fq K).injective (this.trans (map_zero _).symm)
    rwa [List.getD_eq_getElem _ _ hi, sub_eq_zero] at h2
  have hd : P.natDegree ≤ 16 ^ 6 := natDegree_sum_le_of_forall_le _ _ fun s hs =>
    (natDegree_monomial_le _).trans (by have := mem_range.1 hs; omega)
  obtain ⟨T, hT, hm⟩ := exists_roots_ext hne hd
  refine safe_coin step T hT fun γ hγ hQ => (hγ (hm γ ?_)).elim
  simp only [Ext.ev_sum, Ext.ev_act, Ext.ev_pow, Ext.ev_of] at hQ
  rw [hP, eval_finsetSum]
  simp only [eval_monomial]
  simp only [map_sub, map_mul, sub_mul, sum_sub_distrib]
  rw [sub_eq_zero, sum_congr rfl fun s _ => mul_comm (algebraMap Fq K (cs.getD s 0).2.2) _, ← hQ]
  refine sum_congr rfl fun s _ => ?_
  conv_lhs => rw [← Nat.mod_add_div s 16, pow_add, Nat.mod_add_div s 16]
  ring

theorem safe_bySums (τ : ℕ → Fq) (k : κ → α → Plan Fq) (c : Circ Fq α) (cs : List (Claim Fq)) :
    Safe p (∀ cl ∈ cs, cl.1 * cl.2.1 = cl.2.2) fun x => bySums (fun a cs => check τ cs (k x a)) c cs := by
  induction c generalizing cs with
  | ret a => exact safe_check τ cs fun x => k x a
  | ask r c ih =>
    refine safe_sum (fun o => ih o _) fun o hl h => ⟨fun cl hcl => h cl (List.mem_append_left _ hcl), ?_⟩
    refine List.ext_getElem hl fun i h1 h2 => ?_
    have hi : i < (gatesOf r).length := by simpa using h2
    have := h _ (List.mem_append_right _ (List.getElem_mem (l := (gatesOf r).mapIdx fun i g =>
      (g.1, g.2.1, held (o.getD i 0) g.2.2)) (n := i) (by simpa using hi)))
    simp only [List.getElem_mapIdx, held, smul_eq_mul, mul_one, List.getD_eq_getElem _ _ h1] at this
    rw [List.getElem_map, this, add_sub_cancel_right]
end Sound

theorem checkSound : CheckSound := fun p α τ c => by
  obtain ⟨-, bad, hc, hb⟩ := Sound.safe_bySums (p := p) τ (fun k : α → Plan Fq => k) c []
  exact ⟨bad, hc, fun k V h1 h2 h3 h4 => (hb k V ⟨h1, h2, h3, h4⟩).2⟩

variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem exists_badCoin (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) :
    ∃ bad : View p → Finset (Ext Fq), (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ s1 V, (clear Γ H E ω sid D h s1).LocksAt V →
      (clear Γ H E ω sid D h s1).Sized V → (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
      (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) →
      (clear Γ H E ω sid D h s1).True V := by
  suffices hs : Sound.Safe p True fun s1 => clear Γ H E ω sid D h s1 by
    obtain ⟨-, bad, hc, hb⟩ := hs
    exact ⟨bad, hc, fun k V h1 h2 h3 h4 => (hb k V ⟨h1, h2, h3, h4⟩).2⟩
  obtain ⟨task, M⟩ := sid
  cases task with
  | keygen =>
    simp only [clear, programIn]
    split_ifs
    · exact (Sound.safe_bySums _ (fun (_ : Vec 5 Fq) (k : Option (Material Fq)) => k.elim .stop fun k => .echo <|
        byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) _ []).mono fun _ => trivial
    · exact Sound.safe_stop _
  | sign name w B =>
    simp only [clear, programIn]
    split_ifs
    · unfold sign
      exact (Sound.safe_bySums _ _ _ []).mono fun _ => trivial
    · exact Sound.safe_stop _
theorem badCoin_card (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (V : View p) :
    #(badCoin Γ H E ω sid D h V) ≤ 16 ^ 6 := (epsilon_spec (exists_badCoin Γ H E ω sid D h)).1 V
theorem badCoin_spec (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq)
    (V : View p) (hlock : (clear Γ H E ω sid D h s1).LocksAt V) (hsize : (clear Γ H E ω sid D h s1).Sized V)
    (hluck : ∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ badCoin Γ H E ω sid D h V₀)
    (hends : ∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) :
    (clear Γ H E ω sid D h s1).True V := (epsilon_spec (exists_badCoin Γ H E ω sid D h)).2 s1 V hlock hsize hluck hends
end Gyre.Engine
