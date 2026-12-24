import RimeCapped.Proof.Any.End.Keeps
import RimeCapped.Proof.Any.End.Sound
import RimeCapped.Proof.Any.End.Arm
import RimeCapped.Proof.Any.End.Unwrite
import RimeCapped.Proof.Basics
/-! # Any T of N: the flip of one coin

Wins at an input that the team m wrote, and for which its member i sent no set flag, are bounded by wins at an input at which the team was aimed
with all coins set but that of i. -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro hro_none)
open scoped ENNReal
variable {G : Sharing} {x φ : Centre} {g : Bytes → Out} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {m : Name G} {i : Party G}

def Heads (m : Name G) (i : Party G) (s : Sim.State G) (_ y : Bytes) : Prop := ∃ t I, s.log.teams m = some t ∧ t.aim = some (I, y) ∧
  t.val.o.isSome ∧ i ∈ t.S.honest ∧ ¬ ∃ v, s.log.attempts (i, t.num i) = some v ∧ Sent v.stage
def Tails (m : Name G) (i : Party G) (s : Sim.State G) (_ y : Bytes) : Prop := s.written y = none ∧ ∃ t I, s.log.teams m = some t ∧
  t.aim = some (I, y) ∧ i ∈ t.S.honest ∧ ∀ l ∈ t.S.honest, (t.val.coins l ↔ l ≠ i)
section
variable {S : Source G}
theorem mem_finish {f : Forgery} {s : Sim.State G} {T : Table} {r} (h : r ∈ (lawWith hro (finish a f s) T).support) (v : r.1.2.2) :
    ¬ s.lost ∧ ∃ w, r.1.2.1 = r.1.1 ++ w1Encode w := by
  unfold finish at h
  cases e : s.key <;> rw [e] at h
  · rw [mem_lawWith_pure.1 h] at v; exact v.elim
  · simp only [Option.elim_some, mem_lawWith_seq, mem_lawWith_pure] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact ⟨v.1, _, rfl⟩
theorem val_none {E : Sim.State G → Bytes → Bytes → Prop} {z : Joint S × Table} (h : ¬ z.1.s.lost → ∀ mu y, ¬ E z.1.s mu y) (f : Forgery) :
    val a shown img E (.ret f) z = 0 := by
  rw [val_ret, mean_ind_eq_zero]
  exact fun r hr v => h (mem_finish hr v.1).1 _ _ v.2
theorem val_void (p : Core.Player G) {z : Joint S × Table} (hs : Sound g z) (h : Void m i z.1) {b} : val a shown img (Heads m i) p z ≤ b := by
  rw [val_eq]
  refine (mean_le _ fun r hr => le_of_eq ?_).trans bot_le
  have k := lawWith_inv (Inv := fun z => Sound g z ∧ Void m i z.1)
    (fun c z h r hr => ⟨h.1.step hr, h.2.move h.1 (move_of_mem h.1 hr)⟩) p ⟨hs, h⟩ r hr
  refine val_none (fun l mu y ⟨t, I, e, _, eo, ei, es⟩ => ?_) _
  obtain f | f | f := (k.2.resolve_left l).2 t e
  · rw [f] at eo; cases eo
  · exact f ei
  · exact es f
end

/-- The toss with the coin of i at 0 and no value. -/
def tails (i : Party G) (τ : Sim.Toss G) : Sim.Toss G := ⟨update τ.coins i false, none, τ.c⟩
theorem after {t : Team G} {I y o} (hy : y.length ≠ 48) (ha : t.aim = some (I, y)) (hi : i ∈ t.S.honest) (hc : ∀ l ∈ t.S.honest, t.val.coins l)
    (p : Core.Player G) : ∀ (u : Joint (own G x φ)) T, Sound g (u, T) → u.s.log.teams m = some t → u.s.written y = some o →
    val a shown img (Heads m i) p (u, T) ≤ val a shown img (Tails m i) p (unwrite y o (arms m t (tails i t.val) none u, T)) := by
  induction p with
  | ret f =>
    intro u T _ ht hw
    rw [val_ret, val_ret]
    refine le_trans ?_ (finish_unwrite a (u := arms m t (tails i t.val) none u) hw f T
      fun d => ind (d.2.2 ∧ Tails m i (blank y (arms m t (tails i t.val) none u)).s d.1 d.2.1)).ge
    refine mean_mono _ fun r _ => ind_mono fun ⟨v, t', I', e, ea, _⟩ => ⟨v, ?_⟩
    cases ht.symm.trans e
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans ea))
    rw [← e]
    refine ⟨update_self _ _ _, _, I, update_self _ _ _, ha, hi, fun l hl => ?_⟩
    by_cases el : l = i
    · subst el; simp [tails]
    · simp [tails, el, hc l hl]
  | draw l k ih => intro u T hs ht hw; rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b u T hs ht hw
  | ask c k ih =>
    intro u T hs ht hw
    by_cases hu : ∃ v, u.s.log.attempts (i, t.num i) = some v ∧ Sent v.stage
    · exact val_void _ hs (.inr ⟨hs.name_lt ht, fun t' e => by cases ht.symm.trans e; exact .inr (.inr hu)⟩)
    rw [val_ask, val_ask]
    by_cases h1 : ∀ n aim z, c = .reveal n aim → aiming a.2 u.s.log n aim = some z → z.y ≠ y
    swap
    · simp only [not_forall, not_not] at h1
      obtain ⟨n, aim, z, rfl, e, rfl⟩ := h1
      refine mean_le _ fun r hr => val_void _ (hs.step hr) (.inl ?_)
      rw [step_reveal a shown img u T hs.loaded, e] at hr
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simpa [Joint.aimed] using .inr (hs.met m t _ ht ha)
    by_cases h2 : ∀ z, c = .flag (i, t.num i) → u.s.log.member (i, t.num i) .shown = some z → flagOf z.2.2.1.1 z.2.1.val i = false
    swap
    · simp only [not_forall, Bool.not_eq_false] at h2
      obtain ⟨z, rfl, e, f⟩ := h2
      refine mean_le _ fun r hr => val_void _ (hs.step hr) ?_
      rw [step_flag, e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
      refine .inr ⟨hs.name_lt ht, fun t' e' => ?_⟩
      cases ht.symm.trans e'
      exact .inr (.inr ⟨_, update_self _ _ _, by simp [Sent, f]⟩)
    have unaimed {n aim z} (e : aiming a.2 u.s.log n aim = some z) : z.m ≠ m := by
      rintro rfl
      cases ht.symm.trans (aiming_some e).2.2.2.1
      cases ha.symm.trans (aiming_some e).2.2.2.2.1
    have b : Blind m t (tails i t.val) none a.2 c u := by
      refine ⟨ht, fun n aim z _ e => unaimed e, fun n z ec e et => ?_, fun _ _ _ _ _ => ⟨rfl, rfl, (i, t.num i), ⟨hi, rfl⟩, fun v ev f => hu ⟨v, ev, f⟩⟩⟩
      by_cases en : n.1 = i
      · obtain ⟨e1, -, ⟨m', e2, e3⟩, -⟩ := member_some e
        cases et.symm.trans e2
        obtain ⟨t', e4, hn⟩ := hs.team n _ m e1 et
        cases ht.symm.trans e4
        obtain rfl : n = (i, t.num i) := Prod.ext en (en ▸ hn.2)
        rw [Option.some.inj (ht.symm.trans e3), h2 z ec e]
        simp [flagOf, tails]
      · simp only [flagOf, tails, update_of_ne en]
    rw [step_unwrite a shown img hs.loaded (u := arms m t (tails i t.val) none u) hw hy fun n aim z ec e => ?_,
      step_arms a shown img hs b, mean_map, mean_map]
    · refine mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hr) ?_ (((move_of_mem hs hr).written h1).trans hw)
      obtain e | ⟨n, aim, z, -, -, e, em, -⟩ := (move_of_mem hs hr).team (hs.name_lt ht)
      exacts [e.trans ht, (unaimed e em).elim]
    · obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 ((aiming_toss ht _ n aim).symm.trans e)
      exact h1 n aim z' ec e'

theorem before {t : Team G} (ha : t.aim = none) (hi : i ∈ t.S.honest) {coins : Party G → Bool} (hc : ∀ l ∈ t.S.honest, coins l) (c₀)
    (arm : Out → Option (Box.Arm G)) (p : Core.Player G) : ∀ (u : Joint (own G x φ)) T, Sound g (u, T) → u.s.log.teams m = some t →
    (∀ o, Sound g (arms m t ⟨coins, some o, ball g o⟩ (arm o) u, T)) →
    (mean (unif Out) fun o => val a shown img (Heads m i) p (arms m t ⟨coins, some o, ball g o⟩ (arm o) u, T)) ≤
      val a shown img (Tails m i) p (arms m t ⟨update coins i false, none, c₀⟩ none u, T) := by
  induction p with
  | ret f =>
    intro u T _ _ _
    refine mean_le _ fun o _ => (val_none (fun _ _ y ⟨t', I, e, ea, _⟩ => ?_) f).trans_le bot_le
    cases (update_self _ _ _).symm.trans e
    cases ha.symm.trans ea
  | draw l k ih =>
    intro u T hs ht h
    simp only [val_draw]; rw [mean_comm]; exact mean_mono _ fun b _ => ih b u T hs ht h
  | ask c k ih =>
    intro u T hs ht h
    simp only [val_ask]
    by_cases h1 : ∀ n aim z, c = .reveal n aim → aiming a.2 u.s.log n aim = some z → z.m ≠ m
    · have no {n s z} (e : u.s.log.member n s = some z) (et : z.1.team = some m) : False := by
        obtain ⟨-, -, ⟨m', e2, e3⟩, e4⟩ := member_some e
        cases et.symm.trans e2
        rw [← Option.some.inj (ht.symm.trans e3), ha] at e4; cases e4
      have b (τ arm) : Blind m t τ arm a.2 c u := ⟨ht, h1, fun _ _ _ e et => (no e et).elim, fun _ _ _ e et => (no e et).elim⟩
      simp only [step_arms a shown img hs (b _ _), mean_map]
      rw [mean_comm]
      refine mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hr) ?_ fun o => ?_
      · obtain e | ⟨n, aim, z, -, ec, e, em, -⟩ := (move_of_mem hs hr).team (hs.name_lt ht)
        exacts [e.trans ht, (h1 n aim z ec e em).elim]
      · refine (h o).step (a := a) (shown := shown) (img := img) (c := c) (r := (r.1, _, r.2.2)) ?_
        rw [step_arms a shown img hs (b _ _)]
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
    simp only [not_forall, not_not] at h1
    obtain ⟨n, aim, z, rfl, e, rfl⟩ := h1
    obtain ⟨-, -, -, e4, -, e6, w, e7⟩ := aiming_some e
    cases ht.symm.trans e4
    have hy : z.y.length ≠ 48 := by rw [e7, List.length_append, e6]; omega
    have s (τ arm) := step_reveal a shown img (arms z.m z.t τ arm u) T hs.loaded n aim
    simp only [show ∀ τ arm, (arms z.m z.t τ arm u).s.log = retoss z.m z.t τ u.s.log from fun _ _ => rfl, aiming_toss ht, e, Option.map_some,
      if_true, Option.elim_some, challenge] at s
    have sound (o) := @Sound.step _ _ _ shown (.reveal n aim) a img _ (h o)
    simp only [s, Option.isSome_some, if_true, PMF.pure_map, mean_pure, Option.isSome_none, Bool.false_eq_true, if_false, mean_map] at sound ⊢
    replace sound := fun o => sound o ((PMF.mem_support_pure_iff _ _).2 rfl)
    by_cases hm : z.y ∈ u.s.met
    · exact mean_le _ fun o _ => val_void _ (sound o) (.inl (by simpa [Joint.aimed] using .inr hm))
    have hw : u.s.written z.y = none := Option.not_isSome_iff_eq_none.1 fun w =>
      let ⟨m', t', _, e1, e2, _⟩ := (hs.written _ w).2; hm (hs.met m' t' _ e1 e2)
    rw [look, show (arms z.m z.t _ none u).s.written z.y = none from hw, Option.elim_none,
      hro_none (Option.not_isSome_iff_eq_none.1 fun w => hm (hs.table _ hy w)), mean_map]
    refine mean_mono _ fun o _ => (after (m := z.m) (o := o) (I := z.k.I)
      (t := { z.t with aim := some (z.k.I, z.y), val := ⟨coins, some o, ball g o⟩ }) hy rfl hi hc _ _ T (sound o)
      (update_self _ _ _) (update_self _ _ _)).trans_eq ?_
    refine congrArg (fun v => val a shown img (Tails z.m i) _ (v, update T z.y (some o))) ?_
    simp only [blank, arms, retoss, Joint.aimed, tails, update_idem, Option.elim_some, Option.elim_none,
      show update u.s.written z.y none = u.s.written from update_eq_self_iff.2 hw.symm]
    exact congrArg _ (rearm_rearm rfl rfl ..)
end RimeCapped.Any.End
