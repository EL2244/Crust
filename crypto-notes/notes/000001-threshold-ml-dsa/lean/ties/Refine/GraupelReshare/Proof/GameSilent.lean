import Refine.GraupelReshare.Proof.GameSeat
import Refine.GraupelReshare.Proof.Base
/-! # The steps of resharing that the relay answers itself -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop} {r : ℕ}
  {y : Command D.τ ⊕ Input ⊕ Msg Capsule} {next : Output ⊕ Reply Capsule → D.Record}
/-- A message that the claims call encoded is due. -/
theorem due_of {pub hv ha} {c : Core D.E D.L} {q me fresh} {b : Bytes} {z : Msg Capsule} (round : Round)
    (hr : (D.setting W pub hv ha).role c r = some ⟨q, me, fresh⟩) (he : (D.setting W pub hv ha).Encodes c r b z)
    (hk : match round, z with
      | .two, .greetings .. | .three, .tags _ | .six, .tags _ | .four, .points .. | .five, .bytes _ | .seven, .lists _ => True
      | _, _ => False) : D.Due q me b round z := by
  obtain ⟨o, ho, he⟩ := he
  obtain rfl : o = ⟨q, me, fresh⟩ := (Option.some.inj (hr.symm.trans ho)).symm
  cases round <;> cases z <;> first | exact hk.elim | exact he
theorem encodes_of {pub hv ha} {c : Core D.E D.L} {q me fresh} {b : Bytes} {z : Msg Capsule} {round : Round}
    (hr : (D.setting W pub hv ha).role c r = some ⟨q, me, fresh⟩) (hd : D.Due q me b round z) :
    (D.setting W pub hv ha).Encodes c r b z :=
  ⟨_, hr, by cases round <;> cases z <;> first | exact hd.elim | exact hd⟩
/-- Bytes that are not due end the run in the crate. -/
theorem advance_malformed (h : D.SeatRel W s m x w started) (hR : Participants) {q me round} (hr : w.runs s r = some (q, me, round))
    (v : Slice U8) (hn : ∀ z, ¬ D.Due q me (bytes v.val) round z) :
    D.advance W r v m = ((none, []), { m with runs := update m.runs r .idle }) := by
  have ha := h.apart (r := r) (by simp [hr])
  have rel := h.runs r ha
  obtain ⟨-, -, h2, h3, h4, h5, h6, h7⟩ := hR.1 (D.setting W w.pub h.valid ha) x.1 x.2.1 r h.table
  have err {σ : Type} {call : Result (core.result.Result σ graupel.Abort)} {f : σ → D.Outcome} {e : D.Outcome} {k}
      (hc : call ⦃ out => out = .Err k ⦄) : after call f e = e := by
    obtain ⟨out, e', rfl⟩ := spec_imp_exists hc
    exact after_err e'
  rw [hr] at rel
  unfold advance
  simp only [h.loaded]
  cases hm : m.runs r <;> rw [hm] at rel <;> cases round <;> simp only [RunRel] at rel <;> obtain ⟨a, ⟨fresh, b⟩, e⟩ := rel
  · exact err ((h2.1 _ v a).2 fun z ⟨⟨_, _, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · exact err ((h3 _ v a).2 fun z ⟨⟨_, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · exact err ((h2.2 _ v a).2 fun z ⟨⟨_, _, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · exact err ((h4 _ v a).2 fun z ⟨⟨_, _, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · exact err ((h5 _ v a).2 fun z ⟨⟨_, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · exact err (((h6 _ v).2 a).2 fun z ⟨⟨_, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
  · have s1 : s.1 = q.new := h.seat ▸ e.1
    have inside : s.2.val < D.L.n s.1 := by
      obtain ⟨o, rid, view, share, u, j1, j2, -⟩ := a
      have hb : o = ⟨q, me, fresh⟩ := by unfold Setting.role at b; erw [j1] at b; exact Option.some.inj b
      subst hb
      have := j2.1.2.2.2.2.1
      rw [e.2, h.seat] at this
      rw [s1]; exact s1 ▸ new_mem.1 this
    exact err ((h7 _ _ v _ a (s1 ▸ h.stands ha inside) b).2 fun z ⟨⟨_, e⟩, d⟩ => hn z (D.due_of W _ b d (by subst e; trivial)))
theorem kept_of (h : D.SeatRel W s m x w started) (hr : w.runs s r ≠ none) : m.runs r ≠ .idle := fun e => by
  have := h.runs r (h.apart hr)
  rw [e] at this
  rcases hw : w.runs s r with _ | o
  · exact hr hw
  · rw [hw] at this; exact this
/-- An offered handle, and a time-out or bytes of the wrong shape in a run of resharing. -/
theorem run_silent (h : D.SeatRel W s m x w started) (hR : Participants) (z : Sent) (hz : (∃ d, z = .offer d) ∨ w.runs s r ≠ none)
    {w' : D.Record} (ha : act w s r (.inr z) = .silent w') (seed : Seed) :
    (D.step W s r (.inr z) seed m).1 = (none, []) ∧ D.SeatRel W s (D.step W s r (.inr z) seed m).2 x w' started := by
  unfold act at ha
  dsimp only at ha
  split at ha
  · cases ha
  rcases z with b | _ | d
  · have hr : w.runs s r ≠ none := hz.resolve_left (by simp)
    obtain ⟨⟨q, me, round⟩, hw⟩ := Option.ne_none_iff_exists'.1 hr
    have hk := D.kept_of W h hr
    have e : D.step W s r (.inr (.bytes b)) seed m =
        (Refine.Graupel.Deployment.vector b).elim ((none, []), m) fun v => D.advance W r v.deref m := by
      unfold step; cases hm : m.runs r <;> first | exact absurd hm hk | rfl
    rw [e]
    simp only [hw] at ha
    split at ha
    · obtain rfl := Act.silent.inj ha
      rw [Refine.Graupel.Deployment.vector, dif_neg (by omega)]
      exact ⟨rfl, h⟩
    · have hv : ∃ v, Refine.Graupel.Deployment.vector b = some v ∧ bytes v.deref.val = b :=
        ⟨_, dif_pos (by omega), by simp [alloc.vec.Vec.deref]⟩
      obtain ⟨v, hv, hb⟩ := hv
      rcases hd : some' (D.Due q me b round) with _ | z <;> rw [hd] at ha
      · obtain rfl := Act.silent.inj ha
        rw [hv, Option.elim, D.advance_malformed W h hR hw _ (hb ▸ some'_none.1 hd)]
        exact ⟨rfl, h.drop hr⟩
      · cases ha
  · have hr : w.runs s r ≠ none := hz.resolve_left (by simp)
    obtain ⟨o, hw⟩ := Option.ne_none_iff_exists'.1 hr
    have hk := D.kept_of W h hr
    have e : D.step W s r (.inr .timeout) seed m = ((none, []), { m with runs := update m.runs r .idle }) := by
      unfold step; cases hm : m.runs r <;> first | exact absurd hm hk | rfl
    simp only [hw] at ha
    obtain rfl := Act.silent.inj ha
    rw [e]
    exact ⟨rfl, h.drop hr⟩
  · have e : D.step W s r (.inr (.offer d)) seed m = ((none, []), { m with offered := d }) := by
      unfold step; cases m.runs r <;> rfl
    obtain rfl := Act.silent.inj ha
    rw [e]
    exact ⟨rfl, { h with offered := (update_self s d w.offered).symm }⟩
end Deployment
end Refine.GraupelReshare
