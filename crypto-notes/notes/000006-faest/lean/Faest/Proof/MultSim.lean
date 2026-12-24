import Faest.Proof.SimBad
import Faest.Proof.MultPot
import Faest.Spec.Capped
/-! Seven simulated signatures rarely share an IV. -/
namespace Faest
open Prog
namespace Mult
open SimBad
variable {C : Ctx}

def ivs (st : Ctx.St C) : List (BitVec 128) := st.recs.map (·.masks.iv)

/-- Seven records share an IV. -/
def Many (st : Ctx.St C) : Prop := ∃ v, 7 ≤ (ivs st).count v

abbrev rho (C : Ctx) : Rat := C.P.lam / 2 ^ 128

theorem rho_nonneg : 0 ≤ rho C := nd_nonneg _ _

noncomputable def pot (H : D4 C → C.Ans) (l : List (BitVec 128)) (r : Nat) : Rat :=
  ind (Fat H) + ind (¬Fat H) * G (rho C) 6 l r

noncomputable def Psi (N : Nat) (l : List (BitVec 128)) (c : Cache C.P.M) : Rat :=
  avgFun (enc4 C) c fun H => pot H l (N - l.length)

theorem pot_step (H : D4 C → C.Ans) (mu : C.Mu) (l r) :
    avg (fun p : BitVec 128 => pot H ((H (p, mu)).setWidth 128 :: l) r) ≤ pot H l (r + 1) := by
  unfold pot
  rw [avg_add, avg_const, avg_mul_left]
  refine add_le_add' Rat.le_refl ?_
  by_cases h : Fat H
  · rw [ind_false (p := ¬Fat H) (fun h' => h' h)]; simp
  · refine Rat.mul_le_mul_of_nonneg_left (G_step rho_nonneg _ (fun v => ?_) l r 6) (ind_nonneg _)
    simpa [h] using avg_iv H mu v

theorem Psi_step {N : Nat} {l : List (BitVec 128)} (hl : l.length + 1 ≤ N) (mu : C.Mu) (c : Cache C.P.M) :
    avg (fun p : BitVec 128 => avgFun (enc4 C) c fun H =>
      pot H ((H (p, mu)).setWidth 128 :: l) (N - (l.length + 1))) ≤ Psi N l c := by
  rw [← avgFun_avg_comm]
  refine avgFun_mono fun H _ => ?_
  have : N - l.length = N - (l.length + 1) + 1 := by omega
  rw [this]; exact pot_step H mu l _

theorem Psi_final {N : Nat} {st : Ctx.St C} (c : Cache C.P.M) : ind (Many st) ≤ Psi N (ivs st) c := by
  refine le_avgFun fun H _ => ?_
  have hG := G_nonneg (rho_nonneg (C := C)) 6 (ivs st) (N - (ivs st).length)
  unfold pot
  by_cases h : Fat H
  · rw [ind_true h, ind_false (p := ¬Fat H) (fun h' => h' h), Rat.zero_mul, Rat.add_zero]
    exact ind_le_one _
  · rw [ind_false h, ind_true h, Rat.zero_add, Rat.one_mul]
    exact ind_le_of hG fun ⟨v, hv⟩ => one_le_G rho_nonneg hv _

theorem Psi_init (hP : Ctx.ParamsOK C.P) (N : Nat) : Psi N [] ([] : Cache C.P.M) ≤ C.epsMult N := by
  unfold Psi pot Ctx.epsMult
  rw [avgFun_nil, avg_add, G_nil, Rat.add_comm]
  refine add_le_add' (avg_le fun H => ?_) (avg_fat hP)
  have h0 : (0 : Rat) ≤ (N : Rat) ^ 7 * rho C ^ 6 :=
    Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg rho_nonneg)
  have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (¬Fat H)) h0
  simpa using this

theorem Psi_const {α} (p : Prog C.O α) (N l c) : wp p c (fun r => Psi N l r.2) = Psi N l c :=
  wp_avgFun_const enc4_inj p c _

theorem body_Psi {N : Nat} {l : List (BitVec 128)} (hl : l.length + 1 ≤ N) (pk mu δ ch1 ch2 c0) :
    wp (C.simBody pk mu δ ch1 ch2) c0 (fun r => Psi N (r.1.iv :: l) r.2) ≤ Psi N l c0 := by
  refine Rat.le_trans (wp_simBody_le pk mu δ ch1 ch2 c0 (fun _ _ r => Psi N (r.1.1 :: l) r.2)
    fun _ _ _ _ => Rat.le_refl) (Rat.le_trans (avg_mono fun ivpre => ?_) (Psi_step hl mu c0))
  refine avg_le fun nodes => avg_le fun coms => avg_le fun c => avg_le fun cmult => avg_le fun _ => ?_
  rw [← wp_avgFun_const enc4_inj (tail C mu δ ivpre nodes.toList coms c cmult) c0]
  refine wp_mono_on (all_tail _ _ _ _ _ _ _ _) fun r ⟨_, a, ha, hiv⟩ => ?_
  refine avgFun_mono fun H hH => ?_
  rw [hH _ _ ha, ← hiv]; exact Rat.le_refl

theorem all_logged (q : Query) (st : Ctx.St C) (c) :
    All (fun r => r.1.2.prog = st.prog ∧ r.1.2.recs = st.recs) (run (C.logged (ask (S := C.O)) q st) c) := by
  unfold Ctx.logged; split
  · exact ⟨rfl, rfl⟩
  · exact all_run_bind.2 (all_of_forall (fun _ => ⟨rfl, rfl⟩) _)

theorem ivs_same {st st' : Ctx.St C} (h : st'.recs = st.recs) : ivs st' = ivs st := by simp [ivs, h]

theorem sign_inv' {st : Ctx.St C} (c pk msg rho) (h : ProgOK st) :
    All (fun r => ProgOK r.1.2 ∧ r.1.2.recs.length ≤ st.recs.length + 1)
      (run (C.simSign (ask (S := C.O)) pk (body C pk) msg rho st) c) := by
  obtain ⟨δ, F, hF, he⟩ := simSign_eq pk msg rho st
  rw [he, all_run_bind]
  refine (all_quiet (quiet_h20 _ _) h.loud c).mono fun r ⟨hs, _⟩ => ?_
  have hs2 := hs.trans (same_signed _ (msg :: r.1.2.signed))
  have h2 := h.same hs2.prog hs2.recs
  split
  · exact ⟨h2, by have := congrArg List.length hs2.recs; simp only at this ⊢; omega⟩
  · refine all_run_bind.2 (all_bits fun a1 => all_run_bind.2 (all_bits fun a2 => all_run_bind.2 ?_))
    refine (all_sampleUntil _ _).mono fun x hx => all_run_bind.2 ?_
    rw [hx]
    refine (all_quiet (quiet_simBody _ _ _ _ _) h2.loud _).mono fun y ⟨hs', _⟩ => ?_
    have hf := hF r.1.1 a1 a2 x.1 y.1
    obtain ⟨_, _, hr⟩ := hf.recs
    refine ⟨hf.ok (h2.same hs'.prog hs'.recs), ?_⟩
    change (F _ _ _ _ _).2.recs.length ≤ _
    rw [hr, (hs2.trans hs').recs]; exact Nat.le_refl _

theorem sign_Psi {N : Nat} {st : Ctx.St C} (c pk msg rho) (h : ProgOK st) (hl : st.recs.length + 1 ≤ N) :
    wp (C.simSign (ask (S := C.O)) pk (body C pk) msg rho st) c (fun r => Psi N (ivs r.1.2) r.2) ≤
      Psi N (ivs st) c := by
  obtain ⟨δ, F, hF, he⟩ := simSign_eq pk msg rho st
  rw [he, wp_bind]
  refine Rat.le_trans (wp_quiet_le (quiet_h20 _ _) h.loud c (g := fun r => Psi N (ivs st) r.2)
    fun mu st1 c' hs _ => ?_) (by rw [Psi_const]; exact Rat.le_refl)
  have hs2 := hs.trans (same_signed _ (msg :: st1.signed))
  have h2 := h.same hs2.prog hs2.recs
  dsimp only
  split
  · simp only [wp_pure]; rw [ivs_same hs2.recs]; exact Rat.le_refl
  · rw [wp_bind, wp_bits]
    refine avg_le fun a1 => ?_
    rw [wp_bind, wp_bits]
    refine avg_le fun a2 => ?_
    rw [wp_bind, ← wp_const (C.sampleUntil (S := C.O) (2 ^ 32)) c' (Psi N _ _)]
    refine wp_mono_on (all_sampleUntil _ _) fun r hr => ?_
    rw [hr, wp_bind]
    simp only [wp_pure]
    refine Rat.le_trans (wp_quiet_le (quiet_simBody _ _ _ _ _) h2.loud c'
      (g := fun r => Psi N (r.1.iv :: ivs st) r.2) fun t st2 c2 hs' _ => ?_)
      (body_Psi (by simpa [ivs] using hl) _ _ _ _ _ _)
    obtain ⟨_, _, hr⟩ := (hF mu a1 a2 r.1 (t, st2)).recs
    have : ivs (F mu a1 a2 r.1 (t, st2)).2 = t.iv :: ivs st := by
      simp only [ivs, hr, List.map_cons, (hs2.trans hs').recs]; rfl
    dsimp only; rw [this]; exact Rat.le_refl

theorem many_bound (hP : Ctx.ParamsOK C.P) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    wp (C.simGame A pk) [] (fun r => ind (Many r.1.2)) ≤ C.epsMult qs := by
  have h := potential_wp (S := C.AdvSig) (h := C.simOracles (ask (S := C.O)) pk (body C pk))
    ([] : List Unit) (fun _ => C.isSign) (fun _ => 0) (fun _ => Rat.le_refl)
    (fun st _ n => ProgOK st ∧ st.recs.length + n () ≤ qs) (fun st c => Psi qs (ivs st) c)
    (fun x s c n hI hn => by
      cases x with
      | ro x =>
        refine (all_logged x s c).mono fun r hr => ⟨hI.1.same hr.1 hr.2, ?_⟩
        rw [hr.2]; simpa [decBudget, Ctx.isSign] using hI.2
      | sign msg rho =>
        refine (sign_inv' c pk msg rho hI.1).mono fun r hr => ⟨hr.1, ?_⟩
        have := hn () rfl; have := hr.2; have := hI.2
        simp only [decBudget, Ctx.isSign, ite_true]; omega)
    (fun x s c n hI hn => by
      simp only [lsum, Rat.add_zero]
      cases x with
      | ro x =>
        rw [← Psi_const (C.logged (ask (S := C.O)) x s)]
        exact wp_mono_on (all_logged x s c) fun r hr => by rw [ivs_same hr.2]; exact Rat.le_refl
      | sign msg rho => exact sign_Psi c pk msg rho hI.1 (by have := hn () rfl; have := hI.2; omega))
    (A := withVerify A pk) (n := fun _ => qs) (fun _ => withVerify_atMost hA pk .sg) (s := {}) (c := [])
    ⟨⟨fun _ h => (by cases h), Nat.le_refl _, fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simp⟩
  rw [simGame_eq]
  simp only [lsum, Rat.add_zero] at h
  exact Rat.le_trans (wp_mono _ _ fun r => Psi_final r.2) (Rat.le_trans h (Psi_init hP qs))

end Mult
end Faest
