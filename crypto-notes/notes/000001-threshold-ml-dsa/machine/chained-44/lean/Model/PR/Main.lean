import Model.PR.Sound
namespace E2E.PR
open Lean.Grind MM Fields Classical Skel
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' view Par.step unifT

def badP (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Prop := ∃ o cs f, (R.step ω t x).1 = .pass o cs f ∧ OldOk R t ∧
  ¬ ∀ n, Fit ptP R.f' (R.hon R.N) (fun j => (newSh R ω (R.step ω t x).2 cs j).p n) ((R.kappa t).p n)
def badQ (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Prop := ∃ o cs f, (R.step ω t x).1 = .pass o cs f ∧ OldOk R t ∧
  ¬ ∀ n, Fit ptQ R.f' (R.hon R.N) (fun j => (newSh R ω (R.step ω t x).2 cs j).q n) ((R.kappa t).q n)

theorem rare {Ω E : Type} [FinT Ω] [FinT E] [Field E] (bad : Ω → Prop) (act : E → Ω → Ω)
    (hinj : ∀ δ a b, act δ a = act δ b → a = b) (hadd : ∀ a b ω, act a (act b ω) = act (b + a) ω) (d : Nat)
    (h : ∀ ω, bad ω → cnt (fun δ => bad (act δ ω)) ≤ d) : PrLe bad d (card E) := by
  refine averaging bad act hinj d fun ω => ?_
  by_cases c : ∃ δ, bad (act δ ω)
  · obtain ⟨δ₀, h0⟩ := c
    have := h _ h0
    rw [← cnt_shift (fun δ => bad (act δ ω)) δ₀]
    simpa only [hadd] using this
  · rw [cnt_eq_zero fun δ hδ => c ⟨δ, hδ⟩]; exact Nat.zero_le _

variable {R : Par} (hR : R.Ok) (hk : R.kind = .reshare)
include hR hk
theorem hN {j : Id} (hj : j ∈ R.hon R.N) : j ∈ R.hon R.places :=
  mem_hon.2 ⟨List.mem_append_right _ (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩

theorem sound_P (D : Det RunIn RunOut) : PrLe (fun ω => (mR R).Hit (badP R) ω .init ((mR R).path ω D .init)) 2176 (card EP') := by
  refine rare _ (fun a => mvC R a 0) (fun _ _ _ => tr_inj _ _) (fun a b ω => by rw [mvC_add, Semiring.add_zero]) _ ?_
  rintro ω ⟨l, x, r, e, o, cs, f, hp, ho, hb⟩
  obtain ⟨t₁, z, ⟨k1, k2, k3, k4⟩, hc⟩ := core hR hk e hp
  have hh := hon_len hR hk
  refine Nat.le_trans (cnt_mono fun a ⟨l', x', r', e', o', cs', f', hp', _⟩ => (hc a 0 ⟨l', x', r', e', o', cs', f', hp'⟩).1)
    (few_coins' XP' ((ptsP hR hk).S.filter _) ((ptsP hR hk).N.filter _) hh.1 hh.2.1 _ _ (fun t i => (Par.keyAt t₁ i).p t)
      (fun t j => shP R ω t₁ j (.inr t)) (R.kappa t₁).p (z.p.getD · 0) _ _ (fun t ht => ?_) fun hg => hb fun n => ?_)
  · have := (ho.1 t).add (fit_ell (ptsP hR hk).ne hR.S_cor ((R.kappa t₁).p t))
    rw [show Sec.zero.p t + (R.kappa t₁).p t = (R.kappa t₁).p t by simp only [Sec.zero]; grind] at this
    refine this.congr fun j hj => ?_
    simp only [zk, Sec.vec, Vec.sec, tab_getD, if_pos ht, Sec.sub, Sec.at, k1, k2 j hj]; grind
  · rw [k1]
    by_cases c : n < 2176
    · exact (hg n c).congr fun j hj => by rw [newSh_p hk, if_pos c, k3, (k4 j (hN hR hk hj)).1]
    · rw [kappa_p _ c]; exact (Fit.const _ _ _ 0).congr fun j _ => by rw [newSh_p hk, if_neg c]

theorem sound_Q (D : Det RunIn RunOut) : PrLe (fun ω => (mR R).Hit (badQ R) ω .init ((mR R).path ω D .init)) 1024 (card EQ') := by
  refine rare _ (fun b => mvC R 0 b) (fun _ _ _ => tr_inj _ _) (fun a b ω => by rw [mvC_add, Semiring.add_zero]) _ ?_
  rintro ω ⟨l, x, r, e, o, cs, f, hp, ho, hb⟩
  obtain ⟨t₁, z, ⟨k1, k2, k3, k4⟩, hc⟩ := core hR hk e hp
  have hh := hon_len hR hk
  refine Nat.le_trans (cnt_mono fun a ⟨l', x', r', e', o', cs', f', hp', _⟩ => (hc 0 a ⟨l', x', r', e', o', cs', f', hp'⟩).2)
    (few_coins' XQ' ((ptsQ hR hk).S.filter _) ((ptsQ hR hk).N.filter _) hh.1 hh.2.1 _ _ (fun t i => (Par.keyAt t₁ i).q t)
      (fun t j => shQ R ω t₁ j (.inr t)) (R.kappa t₁).q (z.q.getD · 0) _ _ (fun t ht => ?_) fun hg => hb fun n => ?_)
  · have := (ho.2 t).add (fit_ell (ptsQ hR hk).ne hR.S_cor ((R.kappa t₁).q t))
    rw [show Sec.zero.q t + (R.kappa t₁).q t = (R.kappa t₁).q t by simp only [Sec.zero]; grind] at this
    refine this.congr fun j hj => ?_
    simp only [zk, Sec.vec, Vec.sec, tab_getD, if_pos ht, Sec.sub, Sec.at, k1, k2 j hj]; grind
  · rw [k1]
    by_cases c : n < 1024
    · exact (hg n c).congr fun j hj => by rw [newSh_q hk, if_pos c, k3, (k4 j (hN hR hk hj)).2]
    · rw [kappa_q _ c]; exact (Fit.const _ _ _ 0).congr fun j _ => by rw [newSh_q hk, if_neg c]

theorem sound (D : Det RunIn RunOut) : PrLe (fun ω => (mR R).Hit (badR R) ω .init ((mR R).path ω D .init)) 1 (2 ^ 530) := by
  refine (MM.Reshare.union_530 (sound_P hR hk D) (sound_Q hR hk D)).mono ?_
  rintro ω ⟨l, x, r, e, o, cs, f, hp, ho, hb⟩
  by_cases c : ∀ n, Fit ptP R.f' (R.hon R.N) (fun j => (newSh R ω (R.step ω ((mR R).after ω .init l) x).2 cs j).p n)
      ((R.kappa ((mR R).after ω .init l)).p n)
  · exact .inr ⟨l, x, r, e, o, cs, f, hp, ho, fun h => hb ⟨c, h⟩⟩
  · exact .inl ⟨l, x, r, e, o, cs, f, hp, ho, c⟩

omit hR hk in
theorem guard_step (s : Om × RunSt) (x : RunIn) (g : RunOut × Om × RunSt → Rat) :
    (if badZ R s.1 s.2 x then Dist.zero else Dist.pure (((mZ R).step s.1 s.2 x).1, (s.1, ((mZ R).step s.1 s.2 x).2))).E g
    = ((R.stepR s.1 s.2 x).map fun r => (r.1, (s.1, r.2))).E g := by
  unfold Par.stepR badZ OldOk newSh
  simp only [mZ]
  unfold zk
  generalize R.step s.1 (Par.rekey s.2 fun j => ((Par.keyAt s.2 j).sub ((R.kappa s.2).at R.cOld j)).vec) x = r
  obtain ⟨a, u⟩ := r
  cases a with
  | pass o cs f =>
    dsimp only
    split
    · rename_i h
      obtain ⟨_, _, _, e, h1, h2⟩ := h
      cases e
      rw [if_neg fun c => h2 (c h1)]; simp
    · rename_i h
      rw [if_pos fun h1 => Classical.byContradiction fun h2 => h ⟨_, _, _, rfl, h1, h2⟩]; simp [addOut]
  | _ => rw [if_neg fun ⟨_, _, _, e, _⟩ => nomatch e]; simp [addOut]

theorem close_530 : SysClose (1 / 2 ^ 530) (engAt R) (engR R) := by
  intro α T
  have a := (mR R).close_guard (badR R) (a := 1) (b := 2 ^ 530) (Nat.pow_pos (by decide)) (sound hR hk) α T
  have b := move_close hR hk α T
  have c : Dist.Eqv (T.out ((mZ R).guard (badZ R))) (T.out (engR R)) := fun g => by
    unfold Prog.out
    rw [Dist.E_map, Dist.E_map, Dist.E_bind, Dist.E_bind]
    exact Dist.E_congr _ fun s => Prog.run_congr (st := ((mZ R).guard (badZ R)).step) (st' := (engR R).step)
      (guard_step (R := R)) T s _
  have := (a.trans b).congr (Dist.Eqv.refl _) c
  refine Close.mono this (le_of_eq' ?_)
  rw [Rat.add_zero, Rat.natCast_pow]; rfl
end E2E.PR

namespace E2E
open Skel
theorem hopER : StmtER := fun _ hR hk α T => (PR.close_530 hR hk α T).mono (by decide +kernel)
end E2E
