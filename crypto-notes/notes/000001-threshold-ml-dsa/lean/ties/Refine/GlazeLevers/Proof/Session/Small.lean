import Refine.GlazeLevers.Proof.Session.Gate
import Refine.GlazeSamples.Proof.Params
/-! # Members, marks and pads of a session -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64 text)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big wrap wrap_eq)


theorem others_at {σ : Sess} {k} (hk : k < σ.others.length) : σ.others[k]! < σ.size ∧ σ.others[k]! ≠ σ.pairs.place :=
  others_mem.1 (by rw [getElem!_pos _ k hk]; exact List.getElem_mem hk)
theorem others_count {σ : Sess} (hp : σ.pairs.place < σ.size) : σ.others.length + 1 = σ.size := others_length hp
theorem partners_at {σ : Sess} {k} (hk : k < σ.others.length) : σ.partners[k]! = σ.pairs.set[σ.others[k]!]! := by simp [Sess.partners, hk]
theorem keyed_val : glaze_lasting_samples.params.Form.SAMPLES.keyed ⦃ r => r.val = 8192 ⦄ := GlazeSamples.Params.claim.2.2.2.2.2.2.1
theorem admits_inside {l : Loaded} {load set} (h : l.admits load set = .ok ()) : load = l.load ∧ ∀ j ∈ set, j < l.store.n := by
  unfold GlazeSamples.Loaded.admits need at h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  exact ⟨‹_›, ‹_›⟩
/-- What a store that admits the set holds toward a partner. -/
theorem toward_part [S : GlazeSamples.Load.Laws] {L l p π} (hl : IsLoaded L l) (hp : PairsIs p π) (inside : ∀ j ∈ π.set, j < l.store.n) (own : l.store.party = π.party)
    {k} (hk : k < π.set.length) (ne : k ≠ π.place) (j : Usize) (hj : j.val = π.set[k]!) : L.toward j ⦃ r =>
      GlazeSamples.IsToward r.1 (l.partner j.val) ∧ GlazeSamples.IsOn r.2 (l.partner j.val) ∧ (l.partner j.val).tags.Ok ∧
        ((l.partner j.val).digits.length = 20 ∧ ∀ x ∈ (l.partner j.val).digits, -1024 ≤ x ∧ x < 1024) ∧ (l.partner j.val).keys.Ok ⦄ := by
  have pl := hp.2.2.2.2.1
  refine spec_mono (S.toward j hl (inside _ (by rw [hj, getElem!_pos π.set k hk]; exact List.getElem_mem hk)) fun c => ne ?_) ?_
  · rw [hj, own, Pairs.party, getElem!_pos π.set k hk, getElem!_pos π.set _ pl] at c
    exact (List.Nodup.getElem_inj_iff (hp.2.1.imp ne_of_lt)).1 c
  · rintro r ⟨a, ha, h1, h2⟩
    have ea : l.partner j.val = a := by simp [GlazeSamples.Loaded.partner, List.getElem!_eq_getElem?_getD, Option.mem_def.1 ha]
    rw [ea]
    exact ⟨h1, h2, hl.store.fine.parts a (List.mem_of_getElem? ha)⟩
variable [X : glaze_lasting_levers.Ext] {s : session.Session} {σ : Sess}
section
variable [Streams.Laws] (hp : PairsIs s.pairs σ.pairs)
include hp
theorem others_spec : s.others ⦃ v => nats v.val = σ.others ⦄ := by
  have := hp.2.2.2.1; have q := PairsIs.at hp
  unfold session.Session.others session.Session.others_loop
  refine spec_bind (Streams.Laws.len hp) fun _ _ => spec_bind (Streams.Laws.len hp) fun n hn => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length ≤ k ∧ nats v.val = (List.range k).erase σ.pairs.place) _ _ _ _ (by simp)
    (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [session.Session.others_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [erase_succ]
    split
    · next c =>
      have : ¬ i.val = σ.pairs.place := fun d => by rw [← q.2.1] at d; simp [UScalar.eq_of_val_eq d] at c
      exact spec_bind (push_val _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw]; omega, by simp [hw, ← h2, this, nats]⟩
    · next c =>
      have : i.val = σ.pairs.place := by rw [← q.2.1]; simpa using c
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [h2, this]⟩
  · rintro it it' v e ⟨-, h2⟩
    simp only [session.Session.others_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, hn]; rfl⟩
theorem partners_spec : s.partners ⦃ v => nats v.val = σ.partners ⦄ := by
  have q := PairsIs.at hp
  unfold session.Session.partners session.Session.partners_loop
  refine spec_bind (others_spec hp) fun o ho => ?_
  have lo := nats_length ho
  refine set_loop (fun v : alloc.vec.Vec Usize => v.val) (fun i x => x.val = σ.partners[i]!) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' t hi e _ len same
    have hi : i.val < o.val.length := by simpa using hi
    have len : t.val.length = o.val.length := by simpa using len
    simp only [session.Session.partners_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    have ex : x.val = σ.others[i.val]! := by
      rw [← nats_get ho hi, hx, ← getElem!_pos t.val i.val (by omega), same, getElem!_pos o.val i.val hi]
    have := others_at (σ := σ) (lo ▸ hi); unfold Sess.size at this
    step as ⟨y, hy⟩
    step as ⟨z, back, hz, hback⟩
    exact ⟨_, y, rfl, by simp [hback], by rw [hy, PairsIs.get hp, ex, partners_at (lo ▸ hi)]⟩
  · intro it it' t e _ len all
    simp only [session.Session.partners_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have len : t.val.length = o.val.length := by simpa using len
    refine (spec_ok _).2 ⟨_, rfl, (map_of_get (f := UScalar.val) len fun i hi => all i (by simpa using hi)).trans ?_⟩
    refine List.ext_getElem (by simp [Sess.partners, lo]) fun i h1 h2 => by simp [h2]
end

/-! ## Marks -/
section
variable [S : GlazeSamples.Load.Laws] {L l} (hp : PairsIs s.pairs σ.pairs) (hn : s.load.id = σ.load) (hl : IsLoaded L l)
include hp hn hl
omit X in
theorem admitted_spec : s.admitted L ⦃ r => outcome id r = σ.admitted l ⦄ := by
  unfold session.Session.admitted Sess.admitted
  rw [← hn, ← (PairsIs.at hp).1]
  simpa only [deref_val] using S.admits s.load s.pairs.set.deref hl
omit X in
theorem passed_spec (x : U64) (b : Bool) (hx : x.val = 0 ↔ b = false) : s.passed L x ⦃ r => outcome id r = σ.passed l b ⦄ := by
  unfold session.Session.passed Sess.passed
  refine spec_bind (admitted_spec hp hn hl) fun r hr => ?_
  have e : decide (x = 0#u64) = !b := by cases b <;> simp_all <;> scalar_tac
  rw [← hr]
  rcases r with _ | a
  · cases b <;> simp [e, check_eq, branch_ok, branch_err, residual_err, outcome]
  · cases a <;> cases b <;> simp [e, check_eq, branch_ok, branch_err, residual_err, outcome]
end

omit X in
theorem toward_spec (hq : planOf s.plan = σ.plan) (hf : σ.plan.groups ≤ 64) (hs : σ.size ≤ 32) (hd : AreZ s.pads.val σ.pads) (ld : σ.pads.length = σ.size * σ.plan.pads)
    (j g : Usize) (hj : j.val < σ.size) (hg : g.val < σ.plan.groups) : s.toward j g ⦃ v => AreZ v.val (σ.toward j.val g.val) ∧ v.val.length = 10 ⦄ := by
  have := big_size; have len := hd.length
  have ep : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl
  have a : σ.plan.pads * (j.val + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ hj
  have c : σ.plan.pads * σ.size ≤ 646 * 32 := Nat.mul_le_mul (by omega) hs
  rw [Nat.mul_succ] at a; rw [Nat.mul_comm] at ld
  unfold session.Session.toward session.CLAIMS session.LANES
  refine spec_bind (Sums.pads_spec _ (by rw [← hq] at hf; exact hf)) fun i hi => ?_
  rw [hq] at hi
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨t, ht⟩
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
  step as ⟨v, hv, hl⟩
  have et : t.val = σ.plan.pads * j.val + 6 + 10 * g.val := by rw [ht, h3, h1, h5, h4, h2, hi]
  refine ⟨?_, by scalar_tac⟩
  rw [hv, List.slice, show i7.val - t.val = 10 by omega, et]
  exact (hd.drop _).take _

end Refine.GlazeLevers.Session
