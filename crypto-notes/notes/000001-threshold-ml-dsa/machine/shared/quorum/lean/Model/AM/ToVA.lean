import Model.AM.SChain
import Model.AB.EngV
/-! The ideal engine in two parts: key generations and batches. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD.UB E2E.AB
open E2E.PE (mem_hon IsPass)
attribute [local irreducible] Par.step unifT tab

section
variable {σ σ' τ τ' Q A B α : Type}
def Dom (Rl : σ → σ' → Prop) (d : Dist (A × σ)) (d' : Dist (A × σ')) : Prop :=
  ∀ F F', (∀ a u u', Rl u u' → F (a, u) ≤ F' (a, u')) → (∀ r, 0 ≤ F' r) → d.E F ≤ d'.E F'
variable {Rl : σ → σ' → Prop}
theorem dom_zero (d' : Dist (A × σ')) : Dom Rl .zero d' := fun _ _ _ h => by rw [E_zero_dist]; exact E_nonneg _ h
theorem dom_pure {a : A} {u u'} (h : Rl u u') : Dom Rl (.pure (a, u)) (.pure (a, u')) := fun _ _ e _ => by
  rw [E_pure, E_pure]; exact e _ _ _ h
theorem run_dom {st : Step σ Q A} {st' : Step σ' Q A} (h : ∀ s s' q, Rl s s' → Dom Rl (st s q) (st' s' q)) {g : α → Rat} (hg : ∀ x, 0 ≤ g x)
    (T : Skel.Prog Q A α) {s s'} (r : Rl s s') : (T.run st s).E (fun r => g r.1) ≤ (T.run st' s').E fun r => g r.1 := by
  induction T generalizing s s' with
  | ret x => simp only [Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono _ fun b => ih b r
  | ask q k ih => simp only [Prog.run, E_bind]; exact h s s' q r _ _ (fun a _ _ => ih a) fun _ => E_nonneg _ fun _ => hg _
def someD : Option α → Dist α | some x => .pure x | none => .zero
end

variable {R : Par} {v w : Om} {t u : RunSt} {i : Id}
theorem blank_blank (t : RunSt) : blankT (blankT t) = blankT t := blankT_rekey t _
theorem blank_some (e : blankT u = blankT t) (j : Id) : (u.join j).isSome = (t.join j).isSome := by
  have := congrArg (fun s : RunSt => (s.join j).isSome) e
  simpa only [blankT, rekey_join, Option.isSome_map] using this
theorem hon_blank (e : blankT u = blankT t) (h : Hon R t) : Hon R u := fun j J a =>
  let ⟨J', b⟩ := Option.isSome_iff_exists.1 ((blank_some e j).symm.trans (by rw [a]; rfl)); h j J' b
theorem release_blank (C : Id → Bool) : release C w (blankT t) i = blankT (release C w t i) :=
  st_ext (funext fun j => by
    simp only [release, blankT, rekey_join]; split
    · rfl
    · cases t.join j <;> rfl) rfl rfl rfl
theorem go_eq {b : LR} (e : b.t = blankT u) (z : Id → Vec) (x : RunIn)
    (hk : b.R.kind ≠ .reshare ∨ Par.actor x ∉ b.R.S ∨ ∀ J, u.join (Par.actor x) = some J → z (Par.actor x) = J.key) :
    b.go z x = ((b.R.step b.v u x).1, { b with t := blankT (b.R.step b.v u x).2 }) := by
  have := step_blank (R := b.R) b.v (t := u) (t' := Par.rekey b.t z) (x := x) (x' := blankIn x)
    (by rw [blankT_rekey, e, blank_blank]) (by cases x <;> rfl) (hk.imp id (Or.imp id fun y => by
      rw [e, rekey_join, blankT, rekey_join]
      cases c : u.join (Par.actor x) with
      | none => rfl
      | some J => simp only [Option.map_some, y J c]))
  simp only [LR.go, this.1, this.2]
theorem load_eq (z : VS) (x : RunIn) : load z x = (z.1, { z.2 with key := (load z x).2.key }) := by
  cases x <;> simp only [load]
  split <;> rfl
theorem blank_reads (R : Par) (t : RunSt) : (∀ w, R.viewAt w (blankT t) = R.viewAt w t) ∧ (∀ w cs, R.outAt w (blankT t) cs = R.outAt w t cs) ∧
    ∀ w cs a, R.fresh w (blankT t) cs a = R.fresh w t cs a := by
  have v : ∀ w, R.viewAt w (blankT t) = R.viewAt w t := fun w => funext (FB.viewAt_rekey R w t _)
  have s : ∀ w, R.xsh w (blankT t) = R.xsh w t := fun w => funext fun j => (FB.alike_rekey R w t _ j).xsh
  refine ⟨v, fun w cs => funext (FB.outAt_rekey _ cs), fun w cs a => ?_⟩
  have x : R.xkn w (blankT t) cs a = R.xkn w t cs a := by funext n; simp only [Par.xkn, v, s]
  have y : R.ykn w (blankT t) cs a = R.ykn w t cs a := by funext n; simp only [Par.ykn, v, s]
  unfold Par.fresh; rw [x, y, v]
theorem fit_ext (h : R.Ok) {o : Id → Sec} (c : (∀ n, Cons ptP R.f (R.hon R.S) fun j => (o j).p n) ∧ ∀ n, Cons ptQ R.f (R.hon R.S) fun j => (o j).q n) :
    FitS R.f olds (extS (R.hon R.S) o) (secOf (R.hon R.S) o) :=
  ⟨fun n => ⟨_, PP.cons_poly (honS_facts h big_P).1 (honS_facts h big_P).2 (c.1 n), fun _ _ => rfl, rfl⟩,
   fun n => ⟨_, PP.cons_poly (honS_facts h big_q).1 (honS_facts h big_q).2 (c.2 n), fun _ _ => rfl, rfl⟩⟩
noncomputable def bodyV (s : VS) (x : RunIn) : Dist (RunOut × VS) :=
  match (s.1.go (keys s) x).1 with
  | .pass o cs f => passV lawV ((s.1.go (keys s) x).2, s.2) (Par.actor x) o cs f
  | o => .pure (o, (s.1.go (keys s) x).2, s.2)
theorem actV_eq {s : VS} {x : RunIn} (h : ¬ (s.1.Turn x ∧ ¬ s.1.All)) : actV lawV s x = bodyV (mode (load s x) x) x := if_neg h

def FxK (z : VS) : Option (FixS × Kept) → Prop
  | none => z.1.cs = none
  | some y => z.1.cs = some y.1.cs ∧ z.1.lead = y.1.lead ∧ z.1.F = y.2.F ∧ z.2.O = y.2.O ∧ z.2.W = y.2.W ∧ z.2.lt = y.1.lt ∧
      ∀ j : Id, j.val < 128 → (y.2.O j).sub (z.1.A j) = y.1.D j
structure RelK (s : SS) (z : VS) : Prop where
  ok : s.1.Ok
  k : s.1.kind ≠ .reshare
  hon : Hon s.1 s.2.2.1
  eR : z.1.R = s.1
  ev : z.1.v = s.2.1
  et : z.1.t = blankT s.2.2.1
  md : z.1.md = none
  fx : FxK z s.2.2.2

attribute [local irreducible] Par.outAt Par.fresh Par.viewAt Par.priv firstOf privAt secOf extS zeroS
theorem RelK.act {s : SS} {z : VS} (r : RelK s z) (x : RunIn) :
    Dom RelK ((drawS s x).bind fun y => someD (actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2)) (actV lawV z x) := by
  obtain ⟨R, v, t, fx⟩ := s
  obtain ⟨⟨R', v', t', cz, m', A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, e4, f⟩ := r
  dsimp only at e1 e2 e3 e4; subst R' v' t' m'
  dsimp only at ok k hon f
  rw [actV_eq fun y => k y.1.1, load_eq, mode, if_pos fun y => k y.1, bodyV, go_eq (u := t) rfl _ _ (.inl k)]
  generalize (load _ x).2.key = ky
  have hon' := hon_adv (ω := v) hon x
  simp only [drawS, actS]
  generalize R.step v t x = q at hon'
  obtain ⟨o, u⟩ := q
  obtain ⟨b1, b2, b3⟩ := blank_reads R u
  have al : Joined R u → ∀ j ∈ R.hon R.places, ((blankT u).join j).isSome := fun a j hj => (blank_some (blank_blank u) j).trans (a j hj)
  intro F F' le nn
  cases o with
  | pass o cs e =>
    cases fx with
    | some y =>
      simp only [E_bind, E_pure]
      split
      · rename_i c
        obtain ⟨rfl, f2, f3, f4, f5, f6⟩ := f
        simp only [passV, LR.All, LR.side, if_neg k, c.2, if_true, E_map, E_pure, someD, Kept.pass, ← f3, ← f4, ← f5]
        rw [if_neg fun n => n ⟨al c.1.1, c.1.2⟩]
        simp only [E_map, E_pure]
        exact le _ _ _ ⟨ok, k, hon', rfl, rfl, rfl, rfl, rfl, f2, f3, f4, f5, f6⟩
      · exact dom_zero _ F F' le nn
    | none =>
      obtain rfl : cz = none := f
      simp only [E_bind, E_map]
      split
      · rename_i c
        simp only [passV, LR.All, LR.side, LR.ext, LR.a0, lawV, if_neg k, b2, b3, someD, E_pure]
        rw [if_neg fun n => n ⟨al c.1.1, c.1.2⟩, if_pos (fit_ext ok ⟨fun n => (c.2.1 n).cons, fun n => (c.2.2 n).cons⟩)]
        simp only [E_map, E_bind]
        refine E_mono _ fun d => E_mono _ fun y => ?_
        have m : RelK (R, v, u, some (fixS R (cs.take (R.k + 6)) (secOf (R.hon R.S) (R.outAt v u (cs.take (R.k + 6)))) d y,
            kept R v u (fixS R (cs.take (R.k + 6)) (secOf (R.hon R.S) (R.outAt v u (cs.take (R.k + 6)))) d y)))
            (fixed (⟨R, v, blankT u, none, none, A, lead, Fz⟩, { hr with key := ky }) (cs.take (R.k + 6)) d y) := by
          refine ⟨ok, k, hon', rfl, rfl, rfl, rfl, rfl, rfl, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_, rfl, fun j _ => ?_⟩
          · simp only [fixed, LR.fixK, kept, fixS]; unfold firstOf; simp only [b1, b2]
          · simp only [fixed, LR.vis, LR.ext, LR.a0, LR.side, if_neg k, b2, kept, fixS]
            refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add] <;> grind
          · simp only [fixed, LR.own, LR.side, if_neg k, b1, kept, fixS]
          · simp only [fixed, LR.fixK, LR.ext, LR.side, if_neg k, b2, kept, fixS]
            refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add, Sec.sub] <;> grind
        have g := m.fx
        rw [Kept.pass, ← g.2.2.1, ← g.2.2.2.1, ← g.2.2.2.2.1]
        exact le _ _ _ m
      · simp only [someD, E_zero_dist, E_zero]; exact E_nonneg _ nn
  | _ =>
    simp only [E_bind, E_pure, someD]
    exact le _ _ _ ⟨ok, k, hon', rfl, rfl, rfl, rfl, by cases fx <;> exact f⟩

theorem slice_shown (C : Id → Bool) (lt) : slice C i (shown R v (AW.slice i lt)) = slice C i (shown R v lt) ∧
    (¬ i.val < 128 → slice C i (shown R v lt) = slice C i v) := by
  have a : ∀ x : Ix, touches C i x = true → x.2.2.1 = i ∨ x.2.2.2.1 = i := fun x h => by
    simp only [touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; exact h.imp (·.1) (·.1)
  unfold shown; split
  · refine ⟨slice_congr (fun x h => ⟨?_, rfl⟩) fun _ _ => rfl, fun c => slice_congr (fun x h => ⟨?_, rfl⟩) fun _ _ => rfl⟩
    · simp only [PE.setL, PE.swapL, AW.slice, if_pos (a x h)]
    · simp only [PE.setL, PE.swapL]
      rw [if_neg (c := _ ∧ _) fun y => c ((a x h).elim (· ▸ y.1) (· ▸ y.2)), ite_self]
  · exact ⟨rfl, fun _ => rfl⟩
theorem RelK.corruption {X : Explain} {s : SS} {z : VS} (r : RelK s z) (c : Corruptible s.1 i) :
    (corruptionV X z i).1 = shows s.1 i (corruptionS X s i).1 ∧ RelK (corruptionS X s i).2 (corruptionV X z i).2 := by
  obtain ⟨R, v, t, fx⟩ := s
  obtain ⟨⟨R', v', t', cz, m', A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, e4, f⟩ := r
  dsimp only at e1 e2 e3 e4; subst R' v' t' m'
  dsimp only at ok k hon f c
  by_cases n : i.val < 128
  · have fr : far R i = false := by simp [far, show ¬ 128 ≤ i.val by omega]
    have nf : ¬ (R.kind ≠ .reshare ∧ 128 ≤ i.val) := fun y => by omega
    cases fx with
    | none =>
      obtain rfl : cz = none := f
      simp only [corruptionV, LR.corruption, if_neg nf, LR.Moves, if_neg k, Option.isSome_none, Bool.false_eq_true, not_false_eq_true, if_true, if_false,
        corruptionS, shows, fr]
      exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, rfl, rfl⟩
    | some y =>
      obtain ⟨x, g⟩ := y
      obtain ⟨rfl, rfl, f3, f4, f5, f6, f7⟩ := f
      dsimp only at f3 f4 f5 f6 f7
      have d : overR ((g.O i).sub (A i)) R i = over (x.D i) R i := by rw [f7 i n, overR, AD.side, if_pos n]; rfl
      simp only [corruptionV, LR.corruption, if_neg nf, LR.Moves, if_neg k, Option.isSome_some, _root_.not_true, if_true, if_false, Option.getD_some,
        corruptionS, shows, fr, Bool.false_eq_true, tgt, k, false_and, f4, f6, d, n, FixS.at]
      refine ⟨(slice_shown _ _).1, c.2, k, hon_release hon, rfl, rfl, (release_blank _).trans
        (congrArg blankT (release_eqs hon (slice_shown _ _).1)), rfl, rfl, rfl, f3, f4, f5, f6, fun j hj => ?_⟩
      simp only [FixS.corruption, mAt, AD.side, if_pos hj, ← f7 j hj]
      refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add, Sec.sub] <;> grind
  · have fr : far R i = true := by simp [far, k, show 128 ≤ i.val by omega]
    have nf : R.kind ≠ .reshare ∧ 128 ≤ i.val := ⟨k, by omega⟩
    simp only [corruptionV, LR.corruption, if_pos nf, shows, fr, if_true]
    cases fx with
    | none => exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, rfl, f⟩
    | some y =>
      obtain ⟨x, g⟩ := y
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f
      simp only [corruptionS, if_neg n]
      refine ⟨trivial, c.2, k, hon_release hon, rfl, rfl, (release_blank _).trans
        (congrArg blankT (release_eqs hon ((slice_shown _ _).2 n)).symm), rfl, f1, f2, f3, f4, f5, f6, fun j hj => (f7 j hj).trans ?_⟩
      refine secx (fun m => ?_) fun m => ?_ <;> simp only [FixS.corruption, mAt, Sec.sub, cOld_addC_new nf.2] <;> grind

end E2E.AD
