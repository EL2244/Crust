import Refine.Aggregate.Proof.Layers.Arr
import Refine.Aggregate.Proof.Layers.MathWeight
import Rust.AggregateVerify.Funs.OuterLincheck
open aggregate_verify aggregate_verify.outer.keccak_layers

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
variable {F E : Type} [Field E] {I : subfield.Fe F} {φ : F → E}

@[step] theorem pow_f_spec (h : FeOk I φ) (a : F) (n : Usize) :
    pow_f I a n ⦃ p => φ p = powLoop (φ a) n.val ⦄ := by
  unfold pow_f pow_f_loop
  step as ⟨o, ho⟩
  apply range_loop _ _ (fun k p => φ p = powLoop (φ a) k)
  · intro it it' p hp hx
    simp only [pow_f_loop.body, hx, bind_tc_ok]
    simpa using hp
  · intro k it it' p hk hp hx
    simp only [pow_f_loop.body, hx, bind_tc_ok]
    step as ⟨p1, h1⟩
    exact Or.inl ⟨_, rfl, by rw [h1, hp, powLoop]⟩
  · simp
  · simpa [powLoop] using ho

theorem gam_powers_spec (h : FeOk I φ) (eta p : F) (ep : Array F 5#usize) (hp : φ p = 1) :
    gam_table_loop0 I ⟨0#usize, 5#usize⟩ eta ep p ⦃ a => ∀ x < 5, tab φ a.val x = powLoop (φ eta) (x + 1) ⦄ := by
  unfold gam_table_loop0
  apply range_loop _ _ (fun k (s : Array F 5#usize × F) =>
    (∀ x < k, tab φ s.1.val x = powLoop (φ eta) (x + 1)) ∧ φ s.2 = powLoop (φ eta) k)
  · rintro it it' ⟨a, q⟩ hs hx
    simp only [gam_table_loop0.body, hx, bind_tc_ok]
    simpa using hs.1
  · rintro k it it' ⟨a, q⟩ hk ⟨ha, hq⟩ hx
    simp only [gam_table_loop0.body, hx, bind_tc_ok]
    have hk' : k.val < 5 := by simpa using hk
    step as ⟨p1, h1⟩
    step with arr_set φ as ⟨b, hb⟩
    have e : φ p1 = powLoop (φ eta) (k.val + 1) := by rw [h1, powLoop]; exact congrArg (· * φ eta) hq
    exact Or.inl ⟨_, rfl, fill_step hb ha e, e⟩
  · simp
  · simpa [powLoop] using hp

@[step] theorem gam_table_spec (h : FeOk I φ) (eta : F) (e : Array F 8#usize) :
    gam_table I eta e ⦃ g => ∀ l < 25, tab φ g.val l = gamTab (φ eta) (tab φ e.val) l ⦄ := by
  unfold gam_table
  step as ⟨z, hz⟩
  step as ⟨o, ho⟩
  step with gam_powers_spec h as ⟨ep, hep⟩
  step as ⟨z1, hz1⟩
  unfold gam_table_loop1
  apply range_loop _ _ (fun k (g : Array F 25#usize) => ∀ l < k, tab φ g.val l = gamTab (φ eta) (tab φ e.val) l)
  · intro it it' g hg hx
    simp only [gam_table_loop1.body, hx, bind_tc_ok]
    simpa using hg
  · intro l it it' g hl hg hx
    simp only [gam_table_loop1.body, hx, bind_tc_ok]
    have hl' : l.val < 25 := by simpa using hl
    step as ⟨i, hi⟩
    step with arr_get φ as ⟨t, ht⟩
    step as ⟨i1, hi1⟩
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨t2, h2⟩
    step with arr_set φ as ⟨a, ha⟩
    refine Or.inl ⟨_, rfl, fill_step ha hg ?_⟩
    rw [h2, ht, h1, hi, hi1, gamTab, hep _ (Nat.mod_lt _ (by norm_num))]
  · simp
  · simp

@[step] theorem pi_spec (l : Usize) (hl : l.val < 25) : outer.keccak_layers.pi l ⦃ p => p.val = piR l.val ∧ p.val < 25 ⦄ := by
  unfold outer.keccak_layers.pi
  step*
  simp only [piR]
  scalar_tac

theorem rc_table : ∀ n < 24, shake.RC.val[n]?.map (·.val) = some (RC.getD n 0) := by
  unfold shake.RC
  decide

theorem rho_table : ∀ n < 25, shake.RHO.val[n]?.map (·.val) = some (rhoR n) := by
  unfold shake.RHO
  decide

@[step] theorem rc_spec (j i : Usize) (hj : j.val < 2) (hi : i.val < 6) :
    outer.keccak_layers.rc j i ⦃ w => w.val = Keccak.rc j.val i.val ⦄ := by
  unfold outer.keccak_layers.rc
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨w, hw⟩
  have hlt : i3.val < shake.RC.val.length := by simp; omega
  have := rc_table i3.val (by omega)
  rw [List.getElem?_eq_getElem hlt] at this
  rw [hw, Keccak.rc, show 12 + 6 * j.val + i.val = i3.val by omega]
  exact Option.some.inj this

theorem rho_spec (l : Usize) (hl : l.val < 25) :
    shake.RHO.index_usize l ⦃ x => x.val = rhoR l.val ∧ x.val < 64 ⦄ := by
  step as ⟨x, hx⟩
  have hlt : l.val < shake.RHO.val.length := by simpa using hl
  have := rho_table l.val hl
  rw [List.getElem?_eq_getElem hlt] at this
  have e : x.val = rhoR l.val := hx ▸ Option.some.inj this
  have b : ∀ n < 25, rhoR n < 64 := by decide
  exact ⟨e, e ▸ b _ hl⟩

theorem theta_own_spec (h : FeOk I φ) (gam : Array F 25#usize) (rr : Array F 64#usize) (own : Array F 25#usize) :
    theta_terms_loop0 I ⟨0#usize, 25#usize⟩ gam rr own ⦃ o =>
      ∀ l < 25, tab φ o.val l = ownTab (tab φ gam.val) (tab φ rr.val) l ⦄ := by
  unfold theta_terms_loop0
  apply range_loop _ _ (fun k (o : Array F 25#usize) => ∀ l < k, tab φ o.val l = ownTab (tab φ gam.val) (tab φ rr.val) l)
  · intro it it' o ho hx
    simp only [theta_terms_loop0.body, hx, bind_tc_ok]
    simpa using ho
  · intro l it it' o hl ho hx
    simp only [theta_terms_loop0.body, hx, bind_tc_ok]
    have hl' : l.val < 25 := by simpa using hl
    step as ⟨i, hi, hi'⟩
    step with arr_get φ as ⟨t, ht⟩
    step with rho_spec as ⟨i1, h1, h1'⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = i1.val := by scalar_tac
    step as ⟨i3, h3⟩
    step with arr_get φ as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step with arr_set φ as ⟨a, ha⟩
    refine Or.inl ⟨_, rfl, fill_step ha ho ?_⟩
    rw [ht2, ht, ht1, hi, h3, e2, h1, ownTab]
  · simp
  · simp

theorem theta_sum_spec (h : FeOk I φ) (gam : Array F 25#usize) (rr : Array F 64#usize) (own : Array F 25#usize)
    (ho : ∀ l < 25, tab φ own.val l = ownTab (tab φ gam.val) (tab φ rr.val) l) (x : Usize) (hx : x.val < 5) (z : F)
    (hz : φ z = 0) :
    theta_terms_loop1_loop0 I ⟨0#usize, 5#usize⟩ gam rr own x z ⦃ t =>
      φ t = colLoop (tab φ gam.val) (tab φ rr.val) x.val 5 ⦄ := by
  unfold theta_terms_loop1_loop0
  apply range_loop _ _ (fun k t => φ t = colLoop (tab φ gam.val) (tab φ rr.val) x.val k)
  · intro it it' t ht hn
    simp only [theta_terms_loop1_loop0.body, hn, bind_tc_ok]
    simpa using ht
  · intro y it it' t hy ht hn
    simp only [theta_terms_loop1_loop0.body, hn, bind_tc_ok]
    have hy' : y.val < 5 := by simpa using hy
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨l, hl⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have el : l.val = (x.val + 4) % 5 + 5 * y.val := by omega
    have e6 : i6.val = (x.val + 1) % 5 + 5 * y.val := by omega
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨t2, h2⟩
    step as ⟨i7, h7, h7'⟩
    step with arr_get φ as ⟨t3, h3⟩
    step with rho_spec as ⟨i8, h8, h8'⟩
    step as ⟨i9, h9⟩
    have e9 : i9.val = i8.val := by scalar_tac
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step with arr_get φ as ⟨t4, h4⟩
    step as ⟨t5, h5⟩
    step as ⟨t6, h6⟩
    refine Or.inl ⟨_, rfl, ?_⟩
    rw [h6, h5, h4, h3, h2, h1, ht, ho _ (by omega), h11, h10, e9, h8, h7, e6, el, colLoop, movedTab]
  · simp
  · simpa [colLoop] using hz

@[step] theorem theta_terms_spec (h : FeOk I φ) (gam : Array F 25#usize) (rr : Array F 64#usize) :
    theta_terms I gam rr ⦃ own col =>
      (∀ l < 25, tab φ own.val l = ownTab (tab φ gam.val) (tab φ rr.val) l) ∧
      ∀ x < 5, tab φ col.val x = colLoop (tab φ gam.val) (tab φ rr.val) x 5 ⦄ := by
  have hcol : ∀ own : Array F 25#usize, (∀ l < 25, tab φ own.val l = ownTab (tab φ gam.val) (tab φ rr.val) l) →
      ∀ col, theta_terms_loop1 I ⟨0#usize, 5#usize⟩ gam rr own col ⦃ c =>
        ∀ x < 5, tab φ c.val x = colLoop (tab φ gam.val) (tab φ rr.val) x 5 ⦄ := by
    intro own ho col
    unfold theta_terms_loop1
    apply range_loop _ _ (fun k (c : Array F 5#usize) =>
      ∀ x < k, tab φ c.val x = colLoop (tab φ gam.val) (tab φ rr.val) x 5)
    · intro it it' c hc hn
      simp only [theta_terms_loop1.body, hn, bind_tc_ok]
      simpa using hc
    · intro x it it' c hx hc hn
      simp only [theta_terms_loop1.body, hn, bind_tc_ok]
      have hx' : x.val < 5 := by simpa using hx
      step as ⟨z, hz⟩
      step with theta_sum_spec h gam rr own ho x hx' z hz as ⟨t, ht⟩
      step with arr_set φ as ⟨a, ha⟩
      exact Or.inl ⟨_, rfl, fill_step ha hc ht⟩
    · simp
    · simp
  unfold theta_terms
  step as ⟨z, hz⟩
  step with theta_own_spec h as ⟨own, ho⟩
  step as ⟨z1, hz1⟩
  step with hcol own ho as ⟨col, hc⟩
  exact ⟨ho, hc⟩

theorem low_sum_spec (h : FeOk I φ) (gam rr : ℕ → E) (ps : E) (e : Array F 8#usize) (own : Array F 25#usize)
    (ho : ∀ l < 25, tab φ own.val l = ownTab gam rr l) (x : Usize) (hx : x.val < 5) (z : F)
    (hz : φ z = ps * colLoop gam rr x.val 5) :
    low_weight_loop0_loop0 I ⟨0#usize, 5#usize⟩ e own x z ⦃ t => φ t = lowLoop gam rr (tab φ e.val) ps x.val 5 ⦄ := by
  unfold low_weight_loop0_loop0
  apply range_loop _ _ (fun k t => φ t = lowLoop gam rr (tab φ e.val) ps x.val k)
  · intro it it' t ht hn
    simp only [low_weight_loop0_loop0.body, hn, bind_tc_ok]
    simpa using ht
  · intro y it it' t hy ht hn
    simp only [low_weight_loop0_loop0.body, hn, bind_tc_ok]
    have hy' : y.val < 5 := by simpa using hy
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = x.val + 5 * y.val := by omega
    step with arr_get φ as ⟨t2, h2⟩
    step as ⟨t3, h3⟩
    step as ⟨t4, h4⟩
    refine Or.inl ⟨_, rfl, ?_⟩
    rw [h4, h3, h2, h1, ht, ho _ (by omega), e1, lowLoop]
  · simp
  · simpa [lowLoop] using hz

@[step] theorem low_weight_spec (h : FeOk I φ) (gam : Array F 25#usize) (rr : Array F 64#usize) (e : Array F 8#usize) :
    low_weight I gam rr e ⦃ w => ∀ x < 5, tab φ w.val x = lowLoop (tab φ gam.val) (tab φ rr.val) (tab φ e.val)
      (tab φ e.val 0 + tab φ e.val 1 + tab φ e.val 2 + tab φ e.val 3 + tab φ e.val 4) x 5 ⦄ := by
  unfold low_weight
  step with arr_get φ as ⟨t0, h0⟩
  step with arr_get φ as ⟨t1, h1⟩
  step as ⟨t2, h2⟩
  step with arr_get φ as ⟨t3, h3⟩
  step as ⟨t4, h4⟩
  step with arr_get φ as ⟨t5, h5⟩
  step as ⟨t6, h6⟩
  step with arr_get φ as ⟨t7, h7⟩
  step as ⟨s, hs⟩
  have es : φ s = tab φ e.val 0 + tab φ e.val 1 + tab φ e.val 2 + tab φ e.val 3 + tab φ e.val 4 := by
    rw [hs, h7, h6, h5, h4, h3, h2, h1, h0]
  rw [← es]
  step as ⟨own, col, ho, hc⟩
  step as ⟨z, hz⟩
  unfold low_weight_loop0
  apply range_loop _ _ (fun k (w : Array F 5#usize) =>
    ∀ x < k, tab φ w.val x = lowLoop (tab φ gam.val) (tab φ rr.val) (tab φ e.val) (φ s) x 5)
  · intro it it' w hw hn
    simp only [low_weight_loop0.body, hn, bind_tc_ok]
    simpa using hw
  · intro x it it' w hx hw hn
    simp only [low_weight_loop0.body, hn, bind_tc_ok]
    have hx' : x.val < 5 := by simpa using hx
    step with arr_get φ as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step with low_sum_spec h _ _ (φ s) e own ho x hx' u1 (by rw [hu1, hu, hc _ hx']) as ⟨u2, hu2⟩
    step with arr_set φ as ⟨a, ha⟩
    exact Or.inl ⟨_, rfl, fill_step ha hw hu2⟩
  · simp
  · simp

@[step] theorem first_six_spec (r : Slice F) (hr : 6 ≤ r.length) :
    first_six I r ⦃ a => a.val = r.val.take 6 ⦄ := by
  unfold first_six
  step*
  subst_vars
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < 6 := by simpa using h1
  interval_cases i <;> simp [Array.make]

end Refine.Aggregate.Layers
