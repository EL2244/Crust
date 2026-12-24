import RimeCapped.Levers.Proof.Any.End.Keeps
import RimeCapped.Levers.Proof.Any.End.Arm
import RimeCapped.Levers.Proof.Any.End.Unwrite
/-! # Any T of N: wins after a team was aimed

A run in which the team m has written a value is compared with the run in which H holds this value, the team is not armed, and a member has the coin 0. -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro Loaded ball)
open Levers.End (Tidy fill fill_off len_input ball_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {m : Name G} {t : Team G}

def Heads (m : Name G) (u : Joint S) (_ y : Bytes) : Prop := y ∉ u.s.log.flagged ∧ (u.s.written y).isSome ∧ u.owner y = some m
def Tails (m : Name G) (u : Joint S) (_ y : Bytes) : Prop := u.s.written y = none ∧ u.owner y = some m
/-- The win is at the input z. -/
def At (z : Bytes) (_ : Joint S) (_ y : Bytes) : Prop := y = z
/-- The attempt n sent no set flag. -/
def Unsent (n : Name G) (u : Joint S) : Prop := ¬ ∃ v, u.s.log.attempts n = some v ∧ Sent v.stage
theorem mem_finish {f : Forgery} {s : Sim.State G} {T : Table} {r} (h : r ∈ (lawWith hro (finish a f s) T).support) (v : r.1.2.2) :
    ¬ s.lost ∧ ∃ w, r.1.2.1 = r.1.1 ++ w1Encode w := by
  unfold finish at h
  cases e : s.key <;> rw [e] at h
  · rw [mem_lawWith_pure.1 h] at v; exact v.elim
  · simp only [Option.elim_some, mem_lawWith_seq, mem_lawWith_pure] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact ⟨v.1, _, rfl⟩
theorem val_none {E : Joint S → Bytes → Bytes → Prop} {x : Joint S × Table} (h : ¬ x.1.s.lost → ∀ mu y, ¬ E x.1 mu y) (f : Forgery) :
    val a shown img E (.ret f) x = 0 := by
  rw [val_ret, mean_ind_eq_zero]
  exact fun r hr v => h (mem_finish hr v.1).1 _ _ v.2
theorem sum_at {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (F : Finset (Fin n)) (p : Core.Player G) (x : Joint S × Table) :
    ∑ j ∈ F, val a shown img (At (y j)) p x ≤ val a shown img (fun _ _ z => z ∈ y '' F) p x := by
  unfold val
  rw [← mean_sum]
  refine mean_mono _ fun r _ => ?_
  by_cases c : ∃ j ∈ F, r.1.2.2.1 = y j
  · obtain ⟨j, hj, e⟩ := c
    rw [sum_eq_single_of_mem j hj fun j' _ ne => ind_neg fun v => ne (hy (v.2.symm.trans e))]
    exact ind_mono fun v => ⟨v.1, j, hj, e.symm⟩
  · exact (sum_eq_zero fun j hj => ind_neg fun v => c ⟨j, hj, v.2⟩).le.trans zero_le
theorem val_false (p : Core.Player G) (x : Joint S × Table) : val a shown img (fun _ _ _ => False) p x = 0 := (mean_ind_eq_zero ..).2 fun _ _ v => v.2

variable (hp : Tidy G.ρ)
include hp
/-- An event that implies another under a property that all moves keep. -/
theorem val_le {E E' : Joint S → Bytes → Bytes → Prop} {Inv : Joint S → Prop} (keeps : ∀ c u T x, Sound (u, T) → Inv u → Move shown c u T x → Inv x.1)
    (imp : ∀ u T, Sound (u, T) → Inv u → ¬ u.s.lost → ∀ mu y, E u mu y → E' u mu y) (p : Core.Player G) {x : Joint S × Table} (hs : Sound x) (h : Inv x.1) :
    val a shown img E p x ≤ val a shown img E' p x := by
  rw [val_eq, val_eq a shown img E']
  refine mean_mono _ fun r hr => ?_
  have k := lawWith_inv (Inv := fun x => Sound x ∧ Inv x.1)
    (fun c x h r hr => ⟨h.1.step hp hr, keeps c _ _ _ h.1 h.2 (move_of_mem hp h.1 hr)⟩) p ⟨hs, h⟩ r hr
  rw [val_ret, val_ret]
  exact mean_mono _ fun d hd => ind_mono fun v => ⟨v.1, imp _ _ k.1 k.2 (mem_finish hd v.1).1 _ _ v.2⟩
theorem val_void (p : Core.Player G) {x : Joint S × Table} (hs : Sound x) (h : Only m ∅ x.1) : val a shown img (Heads m) p x = 0 :=
  le_antisymm ((val_le hp (fun _ _ _ _ s h mv => Only.move h s mv) (fun _ _ _ h l _ y e => (h.resolve_left l).2.2 y e.2.2 e.2.1) p hs h).trans
    (val_false p x).le) zero_le
theorem heads_le {y} (p : Core.Player G) {x : Joint S × Table} (hs : Sound x) (h : Only m {y} x.1) :
    val a shown img (Heads m) p x ≤ val a shown img (fun u _ z => z = y ∧ y ∉ u.s.log.flagged) p x :=
  val_le hp (fun _ _ _ _ s h mv => Only.move h s mv) (fun _ _ _ h l _ z e => have e' : z = y := (h.resolve_left l).2.2 z e.2.2 e.2.1; ⟨e', e' ▸ e.1⟩) p hs h
theorem le_tails {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (F : Finset (Fin n)) (p : Core.Player G) {x : Joint S × Table} (hs : Sound x)
    (h : Owned m (y '' F) x.1) : ∑ j ∈ F, val a shown img (At (y j)) p x ≤ val a shown img (Tails m) p x :=
  (sum_at hy F p x).trans (val_le hp (fun _ _ _ _ _ h mv => Owned.move h mv) (fun _ _ _ h _ _ z e => ⟨(h z e).2.1, (h z e).1⟩) p hs h)
/-- If the input of an aimed team was not flagged, some member sent no set flag. -/
theorem unflagged_le {I y} (ha : t.aim = some (I, y)) (p : Core.Player G) {x : Joint S × Table} (hs : Sound x) (ht : x.1.s.log.teams m = some t) (h : Shut t x.1) :
    val a shown img (fun u _ z => z = y ∧ y ∉ u.s.log.flagged) p x ≤ ∑ i ∈ t.S.honest, val a shown img (fun u _ z => z = y ∧ Unsent (i, t.num i) u) p x := by
  refine (val_le hp (E' := fun u _ z => ∃ i ∈ t.S.honest, z = y ∧ Unsent (i, t.num i) u) (Inv := fun u => u.s.log.teams m = some t ∧ Shut t u)
    (fun _ _ _ _ s h mv => ⟨h.2.team s h.1 mv, h.2.move s mv⟩) (fun u T s h _ _ z e => ?_) p hs ⟨ht, h⟩).trans ?_
  · by_contra c
    exact e.2 (s.flagged m t _ h.1 ha fun n hn => by_contra fun f => c ⟨n.1, hn.1, e.1, hn.2 ▸ f⟩)
  · unfold val
    exact (mean_ind_mono _ fun r _ ⟨v, i, hi, e⟩ => ⟨i, hi, v, e⟩).trans (mean_ind_exists_le ..)

theorem after {x φ : Centre} {y o i} {b : Party G → Bool} (hy : y.length ≠ 48) (hi : i ∈ t.S.honest) (hb : b i = false)
    (hc : ∀ l ∈ t.S.honest, l ≠ i → b l = t.val.coins l) (p : Core.Player G) : ∀ (u : Joint (own G x φ)) T, Sound (u, T) → u.s.log.teams m = some t →
    Shut t u → u.s.written y = some o → Unsent (i, t.num i) u →
    val a shown img (fun u _ z => z = y ∧ Unsent (i, t.num i) u) p (u, T) ≤ val a shown img (At y) p (unwrite y o (arms m t ⟨none, b, t.val.c⟩ none u, T)) ∧
    (t.val.coins i = false → ∀ z, val a shown img (At z) p (unwrite y o (arms m t ⟨none, b, t.val.c⟩ none u, T)) = val a shown img (At z) p (u, T)) := by
  induction p with
  | ret r =>
    intro u T _ _ _ hw _
    have e (z) : val a shown img (At z) (.ret r) (unwrite y o (arms m t ⟨none, b, t.val.c⟩ none u, T)) = val a shown img (At z) (.ret r) (u, T) := by
      rw [val_ret, val_ret]
      exact finish_unwrite a (u := arms m t ⟨none, b, t.val.c⟩ none u) hw r T fun d => ind (d.2.2 ∧ d.2.1 = z)
    refine ⟨?_, fun _ z => e z⟩
    rw [e, val_ret, val_ret]
    exact mean_mono _ fun r _ => ind_mono fun v => ⟨v.1, v.2.1⟩
  | draw l k ih =>
    intro u T hs ht h hw hu
    simp only [val_draw]
    exact ⟨mean_mono _ fun β _ => (ih β u T hs ht h hw hu).1, fun c z => mean_congr _ fun β _ => (ih β u T hs ht h hw hu).2 c z⟩
  | ask c k ih =>
    intro u T hs ht h hw hu
    simp only [val_ask]
    have mine {n g z} (e : u.s.log.member n g = some z) (et : z.1.team = some m) : z.2.1 = t ∧ Member t n := by
      obtain ⟨e1, -, ⟨m', e2, e3⟩, -⟩ := member_some e
      cases et.symm.trans e2
      exact ⟨Option.some.inj (e3.symm.trans ht), (hs.member_iff ht e1).2 et⟩
    by_cases hf : c = .flag (i, t.num i) ∧ ∃ z, u.s.log.member (i, t.num i) .shown = some z ∧ flagOf z.2.2.1.1 z.2.1.val i
    · obtain ⟨rfl, z, e, f⟩ := hf
      have ez := (mine e ((hs.member_iff ht (member_some e).1).1 ⟨hi, rfl⟩)).1
      refine ⟨mean_le _ fun r hr => ?_, fun n => ?_⟩
      · refine (val_le hp (Inv := fun u => ¬ Unsent (i, t.num i) u) (fun _ _ _ _ s h mv => not_not.2 (mv.sent s (not_not.1 h))) (fun _ _ _ h _ _ _ e => h e.2)
          _ (hs.step hp hr) ?_).trans ((val_false ..).le.trans zero_le)
        rw [step_flag, e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
        exact not_not.2 ⟨_, update_self .., by simp [Sent, f]⟩
      · simp [flagOf, ez, n] at f
    have bl : Blind m t ⟨none, b, t.val.c⟩ none c u := by
      refine ⟨ht, fun n aim z _ e => h.not_aimed hs ht (aimedAt_some e).1, fun n z ec e et => ?_,
        fun _ _ _ _ _ => ⟨rfl, rfl, (i, t.num i), ⟨hi, rfl⟩, fun v ev f => hu ⟨v, ev, f⟩⟩⟩
      obtain ⟨ez, hn⟩ := mine e et
      by_cases en : n.1 = i
      · obtain rfl : n = (i, t.num i) := Prod.ext en (en ▸ hn.2)
        rw [← ez, Bool.eq_false_iff.2 fun f => hf ⟨ec, z, e, f⟩]
        simp [flagOf, hb]
      · simp only [flagOf, hc _ hn.1 en]
    have hm := (hs.written y (by rw [hw]; rfl)).1
    rw [step_unwrite a shown img hp hs.loaded (u := arms m t ⟨none, b, t.val.c⟩ none u) hs.table hw hm hy, step_arms a shown img hs hp bl]
    simp only [mean_map]
    have next (r) (hr : r ∈ (step a shown img c (u, T)).support) := have mv := move_of_mem hp hs hr
      ih r.1 r.2.1 r.2.2 (hs.step hp hr) (h.team hs ht mv) (h.move hs mv) ((mv.met hm).2.1.trans hw) fun ⟨w, ew, s⟩ => by
        obtain ⟨v, ev, -⟩ := h (i, t.num i) ⟨hi, rfl⟩
        obtain ⟨v', ev', f⟩ := mv.stage hs ev
        cases ew.symm.trans ev'
        exact f.elim (fun f => hu ⟨v, ev, f ▸ s⟩) fun f => (f.2.2 s).elim (fun s => hu ⟨v, ev, s⟩) hf
    exact ⟨mean_mono _ fun r hr => (next r hr).1, fun n z => mean_congr _ fun r hr => (next r hr).2 n z⟩
end RimeCapped.Levers.Any.End
