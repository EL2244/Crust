import Faest.Proof.SimBadBody
/-! The invariant and the potential for the simulated oracles. -/
namespace Faest
open Prog
namespace SimBad
variable {C : Ctx}

inductive Cl | sg | r1 | r2 | r3
  deriving DecidableEq

def cls (C : Ctx) : Cl → Ctx.AdvQ C → Bool
  | .sg => C.isSign
  | .r1 => C.isRO .H21
  | .r2 => C.isRO .H22
  | .r3 => C.isRO .H23

def lc (t : Tag) (l : List Query) : Nat := l.countP fun q => q.tag = t

structure ProgOK (st : Ctx.St C) : Prop where
  loud : ProgLoud st
  p1 : count .H21 st.prog ≤ st.recs.length
  p2 : ∀ e ∈ st.prog, e.1.tag = .H22 → ∃ r ∈ st.recs, ofBits _ e.1.inp = r.ch1
  p3 : ∀ e ∈ st.prog, e.1.tag = .H23 → ∃ r ∈ st.recs, ofBits _ e.1.inp = r.ch2

structure Inv (N : Cl → Nat) (st : Ctx.St C) (c : Cache C.P.M) (n : Cl → Nat) : Prop where
  ok : ProgOK st
  recs : st.recs.length + n .sg ≤ N .sg
  l1 : lc .H21 st.log + n .r1 ≤ N .r1
  l2 : lc .H22 st.log + n .r2 ≤ N .r2
  l3 : lc .H23 st.log + n .r3 ≤ N .r3
  c1 : count .H21 c + n .r1 ≤ N .r1
  c2 : count .H22 c + n .r2 ≤ N .r2

def B (st : Ctx.St C) (c : Cache C.P.M) : Prop := st.bad = true ∨ C.Chain st c

noncomputable def Phi (st : Ctx.St C) (c : Cache C.P.M) : Rat :=
  avgFun (enc4 C) c fun H => ind (Fat H ∨ B st c)

theorem mem_same {α} {p : α → Bool} {l l' : List α} (h : l'.filter p = l.filter p) {a} (hp : p a = true) :
    a ∈ l' ↔ a ∈ l := by
  have : a ∈ l'.filter p ↔ a ∈ l.filter p := by rw [h]
  simpa [hp] using this

theorem countP_same {α} {p q : α → Bool} {l l' : List α} (h : l'.filter p = l.filter p)
    (hq : ∀ a, q a = true → p a = true) : l'.countP q = l.countP q := by
  have key : ∀ l : List α, l.countP q = (l.filter p).countP q := fun l => by
    rw [List.countP_filter]; congr 1; funext a; cases h : q a <;> simp [h, hq a]
  rw [key l', key l, h]

theorem ProgOK.same {st st' : Ctx.St C} (h : ProgOK st) (hp : st'.prog = st.prog) (hr : st'.recs = st.recs) :
    ProgOK st' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ProgLoud; rw [hp]; exact h.loud
  all_goals rw [hp, hr]
  · exact h.p1
  · exact h.p2
  · exact h.p3

theorem Inv.same {N n} {st st' : Ctx.St C} {c c'} (h : Inv N st c n) (hs : StSame st st') (hc : CSame c c') :
    Inv N st' c' n := by
  have hl : ∀ t, loud ⟨t, []⟩ = true → lc t st'.log = lc t st.log := fun t ht =>
    countP_same hs.log fun a ha => by simp [loud] at *; grind
  have hk : ∀ t, loud ⟨t, []⟩ = true → count t c' = count t c := fun t ht =>
    countP_same hc fun a ha => by simp [loud] at *; grind
  exact ⟨h.ok.same hs.prog hs.recs, hs.recs ▸ h.recs, hl .H21 rfl ▸ h.l1, hl .H22 rfl ▸ h.l2,
    hl .H23 rfl ▸ h.l3, hk .H21 rfl ▸ h.c1, hk .H22 rfl ▸ h.c2⟩

theorem chain_same {st st' : Ctx.St C} {c c'} (hr : st'.recs = st.recs) (hc : CSame c c')
    (h : C.Chain st' c') : C.Chain st c := by
  obtain ⟨e, he, r, hr', h⟩ := h
  exact ⟨e, (mem_same hc (by rcases h with h | h <;> simp [loud, h.1])).1 he, r, hr ▸ hr', h⟩

theorem B_same {st st' : Ctx.St C} {c c'} (hs : StSame st st') (hc : CSame c c') (h : B st' c') : B st c :=
  h.imp (fun h => hs.bad ▸ h) (chain_same hs.recs hc)

/-! ### Random-oracle queries -/

theorem ro_inv {N n} {st : Ctx.St C} {c} (q : Query) (h : Inv N st c n)
    (hn : ∀ i, cls C i (.ro q) → 1 ≤ n i) :
    All (fun r => Inv N r.1.2 r.2 (decBudget (S := C.AdvSig) (cls C) (.ro q) n))
      (run (C.logged (ask (S := C.O)) q st) c) := by
  have h1 := hn .r1; have h2 := hn .r2; have h3 := hn .r3
  obtain ⟨ok, a, b1, b2, b3, d1, d2⟩ := h
  simp only [cls, Ctx.isRO, decide_eq_true_eq] at h1 h2 h3
  unfold Ctx.logged; split
  · refine ⟨ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [decBudget] <;> split <;> omega
  · rw [all_run_bind]
    refine all_run_ask (fun _ _ => ?_) fun _ _ => ?_
    all_goals
      refine ⟨ok.same rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [decBudget, cls, Ctx.isRO, Ctx.isSign, lc, count, List.countP_cons, decide_eq_true_eq] at * <;>
        grind

def eps (C : Ctx) (N : Cl → Nat) : Cl → Rat
  | .sg => (N .r1 + N .sg : Nat) * (1 / 2 ^ C.P.ell) + (N .r1 + N .r2 + N .sg : Nat) / 2 ^ (8 * C.P.lam + 64)
      + (N .r2 + N .r3 + N .sg : Nat) / 2 ^ (3 * C.P.lam + 64)
      + N .sg * (C.P.lam / 2 ^ 128 * (C.P.nmult / 2 ^ C.P.lam))
  | .r1 => N .sg / 2 ^ (8 * C.P.lam + 64)
  | .r2 => N .sg / 2 ^ (3 * C.P.lam + 64)
  | .r3 => 0

def allCl : List Cl := [.sg, .r1, .r2, .r3]

theorem pw_pos (n : Nat) : (0 : Rat) ≤ 2 ^ n := Rat.le_of_lt (Rat.pow_pos (by decide))
theorem nd_nonneg (a n : Nat) : (0 : Rat) ≤ a / 2 ^ n := by
  have := div_le_div_right' (pw_pos n) (Rat.natCast_nonneg (a := a)); simpa [Rat.div_def] using this
theorem nd_le {a b : Nat} (h : a ≤ b) (n : Nat) : (a : Rat) / 2 ^ n ≤ b / 2 ^ n :=
  div_le_div_right' (pw_pos n) (Rat.natCast_le_natCast.2 h)
theorem od_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by simpa using nd_nonneg 1 n

theorem eps_nonneg (N : Cl → Nat) (i : Cl) : 0 ≤ eps C N i := by
  cases i
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (od_nonneg _))
      (nd_nonneg _ _)) (nd_nonneg _ _))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (nd_nonneg _ _) (nd_nonneg _ _)))
  · exact nd_nonneg _ _
  · exact nd_nonneg _ _
  · exact Rat.le_refl

theorem ch2_le : 3 * C.P.lam + 64 ≤ C.P.M := by unfold Params.M; omega
theorem ch1_le : 8 * C.P.lam + 64 ≤ C.P.M := Nat.le_refl _

theorem avgFun_ind_or {c : Cache C.P.M} {P P' : (D4 C → C.Ans) → Prop} {E : Prop}
    (h : ∀ H, P' H → P H ∨ E) :
    avgFun (enc4 C) c (fun H => ind (P' H)) ≤ avgFun (enc4 C) c (fun H => ind (P H)) + ind E := by
  rw [← avgFun_const (enc := enc4 C) (c := c) (ind E), ← avgFun_add]
  exact avgFun_mono fun H _ => Rat.le_trans (ind_mono (h H)) (ind_or_le _ _)

theorem ro_phi {N n} {st : Ctx.St C} {c} (q : Query) (h : Inv N st c n) :
    wp (C.logged (ask (S := C.O)) q st) c (fun r => Phi r.1.2 r.2) ≤
      Phi st c + lsum allCl fun i => if cls C i (.ro q) then eps C N i else 0 := by
  have h0 : 0 ≤ lsum allCl fun i => if cls C i (.ro q) then eps C N i else 0 :=
    lsum_nonneg fun i _ => by split; exact eps_nonneg _ _; exact Rat.le_refl
  unfold Ctx.logged; split
  · simp only [wp_pure]; grind
  rw [wp_bind]
  cases hq : c.lookup q with
  | some a => rw [wp_ask_hit hq]; change Phi st c ≤ _; grind
  | none =>
    rw [wp_ask_miss hq]
    let E (a : C.Ans) : Prop := (q.tag = .H21 ∧ a.setWidth _ ∈ st.recs.map (·.ch1)) ∨
      (q.tag = .H22 ∧ a.setWidth _ ∈ st.recs.map (·.ch2))
    have step : ∀ a, Phi { st with log := q :: st.log } ((q, a) :: c) ≤ avgFun (enc4 C) ((q, a) :: c)
        (fun H => ind (Fat H ∨ B st c)) + ind (E a) := by
      intro a
      unfold Phi
      refine avgFun_ind_or fun H hH => ?_
      rcases hH with hH | hH | ⟨e, he, r, hr, hH⟩
      · exact .inl (.inl hH)
      · exact .inl (.inr (.inl hH))
      · rcases List.mem_cons.1 he with rfl | he
        · exact .inr (hH.imp (fun h => ⟨h.1, List.mem_map.2 ⟨r, hr, h.2.symm⟩⟩)
            fun h => ⟨h.1, List.mem_map.2 ⟨r, hr, h.2.symm⟩⟩)
        · exact .inl (.inr (.inr ⟨e, he, r, hr, hH⟩))
    simp only [wp_pure]
    refine Rat.le_trans (avg_mono step) ?_
    rw [avg_add, avgFun_cons_fresh enc4_inj hq]
    refine Rat.add_le_add_left.2 ?_
    have hl : st.recs.length ≤ N .sg := Nat.le_trans (Nat.le_add_right _ _) h.recs
    by_cases t1 : q.tag = .H21
    · have := Rat.le_trans (avg_ind_setWidth_mem ch1_le (st.recs.map (·.ch1))) (nd_le (b := N .sg) (by simpa) _)
      simpa [E, t1, allCl, cls, Ctx.isRO, Ctx.isSign, eps, lsum] using this
    by_cases t2 : q.tag = .H22
    · have := Rat.le_trans (avg_ind_setWidth_mem ch2_le (st.recs.map (·.ch2))) (nd_le (b := N .sg) (by simpa) _)
      simpa [E, t2, allCl, cls, Ctx.isRO, Ctx.isSign, eps, lsum] using this
    · simpa [E, t1, t2, ind_false not_false] using h0

end SimBad
end Faest
