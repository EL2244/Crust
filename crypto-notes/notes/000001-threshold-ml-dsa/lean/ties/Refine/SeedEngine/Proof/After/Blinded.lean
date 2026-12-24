import Refine.SeedEngine.Proof.After.Close
import Refine.SeedEngine.Proof.Run.Blinded
/-! # A run after the message: tested wires times blinds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Verdict
variable {r : run.Run} {f : Folds} {m : Mem} {w : terms.Weight} {v : ℕ} {tested : Vec}

theorem slots_le {t : keys.Terms} (h : Valid t) : t.slots.val ≤ 16 ∧ t.n.val ≤ 31 := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := h; omega

variable (W : Words64) (h : Running r.plan) (ok : DueOk r.plan f) (small : IsSmall r.small (deg r.plan)) (me : r.me.val < r.plan.terms.n.val)
  (hv : v < r.plan.terms.n.val) (S : Stands r.plan r.store m) (B : BlindsThere f m) (hw : IsWeight r.plan.terms (preparers r.plan) r.me.val 0 w)
include W h ok small me hv S B hw

omit W ok hv S B hw in
theorem slot_weight_at (U : U32) (s : Usize) (hU : U.val < 2 ^ r.plan.terms.n.val) (hs : s.val < r.plan.terms.slots.val) :
    run.Run.slot_weight r U s ⦃ y => elK y = weightE r.plan.terms U.val r.me.val s.val ⦄ := by
  unfold run.Run.slot_weight
  have := (degree_of h.terms).2
  have := slots_le h.terms
  step with slot_spec _ s h.terms hs as ⟨a, ha⟩
  step with lagrange_atE_spec r.plan.terms.n.val r.small U r.me a small ha (by unfold deg; omega) hU me (by omega) as ⟨b, hb⟩
  exact spec_mono (embedK_spec r.small b small hb) fun y hy => by rw [hy]; rfl

theorem blinded_k_at (e : f.ring = .K) (t : Slice k.K) (a : Usize) (ha : a.val = f.tested.val * v) (ht : elsK t.val = tested.ks)
    (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_k r f t a w ⦃ p => IsPart .K 1 p (blindSum r.plan m r.me.val f tested v) ⦄ := by
  have um := umax W
  obtain ⟨-, -, -, -, -, c2, -, c1, wires⟩ := ok
  have sl := slots_le h.terms
  unfold run.Run.blinded_k blindSum
  dsimp only
  rw [if_pos e]
  step as ⟨n, hn⟩
  have hn : n.val = 1 + f.further.val.length := by simpa using hn
  rw [← hn, ← ht]
  let g (s : ℕ) : K := dot ((m.points (nats (f.blinds :: f.further.val))[s]!).ks.drop
    (f.tested.val * v)) (((elsK t.val).drop (f.tested.val * s)).take f.tested.val) * weightE r.plan.terms (preparers r.plan) r.me.val s
  apply spec_bind (Pₘ := fun z => elK z = ∑ s ∈ Finset.range n.val, g s)
  · unfold run.Run.blinded_k_loop
    refine index_loop _ (fun j z => elK z = ∑ s ∈ Finset.range j, g s) _ _ _ _ (by simp) (by simp [elK_zero]) ?_ ?_
    · intro s it it' z hs e' I
      simp only [run.Run.blinded_k_loop.body, e', bind_tc_ok]
      apply spec_bind (Pₘ := fun y => elK y = weightE r.plan.terms (preparers r.plan) r.me.val s.val)
      · split <;> rename_i c
        · rw [c]; exact (spec_ok _).2 hw.k
        · exact hw.place.1 ▸ slot_weight_at h small me w.panel s (hw.place.1 ▸ h.parties.1) (by omega)
      intro y hy
      refine spec_bind (blinds_spec f s (by omega)) fun b ⟨b1, b2⟩ => ?_
      obtain ⟨i1, i2, i3⟩ := wires b b1
      refine spec_bind (point_is S b i1) fun d hd => spec_bind (dataK_spec d) fun u hu => ?_
      rw [i2, i3, e] at hd
      obtain ⟨d1, d2⟩ := hd.ksOf
      refine cuts W u t f.tested s a (by omega) (hn ▸ hs) (by omega) (hu ▸ d2 (B b b1)) ha hv hl fun p q hp hq hpq => ?_
      step with blinds_holds.1 p q hpq as ⟨y1, h1⟩
      step as ⟨y2, h2⟩
      step as ⟨y3, h3⟩
      refine ⟨_, rfl, ?_⟩
      rw [Finset.sum_range_succ, h3, I, h2, h1, hy, hp, hq]
      simp only [g, ← b2, ← d1, hu, elsK, List.map_drop, List.map_take]
    · intro it it' z e' I
      simp only [run.Run.blinded_k_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  intro z hz
  step with encodeK_spec z (.with_capacity U8 32#usize) (by simp [um]) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) wipedK fun _ _ => ?_
  exact (spec_ok _).2 (Terms.isPart_k rfl (by simp [ho, hz, g]))

omit small in
theorem blinded_f_at (e : f.ring = .F) (t : Slice fq.F) (a : Usize) (ha : a.val = f.tested.val * v) (ht : elsF t.val = tested.fs)
    (rt : RedF t.val) (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_f r f t a w ⦃ p => IsPart .F 1 p (blindSum r.plan m r.me.val f tested v) ⦄ := by
  have um := umax W
  obtain ⟨-, -, -, -, -, c2, -, c1, wires⟩ := ok
  have sl := slots_le h.terms
  unfold run.Run.blinded_f blindSum
  dsimp only
  rw [if_neg (by simp [e]), if_neg (by simp [e])]
  step as ⟨n, hn⟩
  have hn : n.val = 1 + f.further.val.length := by simpa using hn
  rw [← hn, ← ht]
  let g (s : ℕ) : F := dot ((m.points (nats (f.blinds :: f.further.val))[s]!).fs.drop
    (f.tested.val * v)) (((elsF t.val).drop (f.tested.val * s)).take f.tested.val) * inF (weightQ (preparers r.plan) r.me.val s)
  apply spec_bind (Pₘ := fun z => IsF z (∑ s ∈ Finset.range n.val, g s))
  · unfold run.Run.blinded_f_loop
    refine index_loop _ (fun j (z : run.Run × fq.F) => z.1 = r ∧ IsF z.2 (∑ s ∈ Finset.range j, g s)) _ _ _ _ (by simp)
      ⟨rfl, by simpa using isF_zero⟩ ?_ ?_
    · rintro s it it' ⟨r', z⟩ hs e' ⟨er, I⟩
      obtain rfl : r = r' := er.symm
      simp only [run.Run.blinded_f_loop.body, e', bind_tc_ok]
      apply spec_bind (Pₘ := fun y => y.1 = r ∧ IsQ y.2 (weightQ (preparers r.plan) r.me.val s.val))
      · split <;> rename_i c
        · rw [c]; exact (spec_ok _).2 ⟨rfl, hw.residue⟩
        · step with lagrange_atQ_spec w.panel r.me s (by omega) (by omega) as ⟨y, hy⟩
          rw [hw.place.1] at hy
          exact hy
      rintro ⟨r', y⟩ ⟨er, hy⟩
      obtain rfl : r = r' := er.symm
      refine spec_bind (blinds_spec f s (by omega)) fun b ⟨b1, b2⟩ => ?_
      obtain ⟨i1, i2, i3⟩ := wires b b1
      refine spec_bind (point_is S b i1) fun d hd => spec_bind (dataF_spec d) fun u hu => ?_
      rw [i2, i3, e] at hd
      obtain ⟨d1, d0, d2⟩ := hd.fsOf
      refine cuts W u t f.tested s a (by omega) (hn ▸ hs) (by omega) (hu ▸ d2 (B b b1)) ha hv hl fun p q hp hq hpq => ?_
      step with blinds_holds.2 p q hpq (fun z hz => d0 z (hu ▸ List.mem_of_mem_drop (hp ▸ hz)))
        (fun z hz => rt z (List.mem_of_mem_drop (List.mem_of_mem_take (hq ▸ hz)))) as ⟨y1, h1⟩
      step with scaleF_spec y1 y h1.1 hy.1 as ⟨y2, h2⟩
      step with plusF_spec z y2 I.1 h2.1 as ⟨y3, h3⟩
      refine ⟨_, rfl, rfl, h3.1, ?_⟩
      rw [Finset.sum_range_succ, h3.2, I.2, h2.2, h1.2, hy.2, hp, hq]
      simp only [g, ← b2, ← d1, hu, elsF, List.map_drop, List.map_take]
    · rintro it it' ⟨_, z⟩ e' I
      simp only [run.Run.blinded_f_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I.2⟩
  intro z hz
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) wipedF fun _ _ => ?_
  rw [← hz.2]
  exact (spec_ok _).2 (Terms.isPart_f (x := [z]) (l := o) rfl (by simpa [RedF] using hz.1) (by simp [ho]))

theorem blinded_at (one : f.by_slot.val = []) (hr : Late f.ring) (d : store.Data) (k : Usize) (hk : k.val = v) (hd : IsVec (deg r.plan) 1 f.ring (Check.testedCount f) d tested)
    (t : tested.There) : run.Run.blinded r f d k w ⦃ p => IsPart f.ring 1 p (blindSum r.plan m r.me.val f tested v) ⦄ := by
  have := umax W
  have := Nat.mul_le_mul ok.2.2.2.2.2.1 (show k.val ≤ 31 by have := slots_le h.terms; omega)
  rw [ok.2.2.2.2.2.2.1] at hd
  unfold run.Run.blinded
  step as ⟨a, ha⟩
  rw [empty_true one]
  simp only [bind_tc_ok, if_true]
  rcases hr with e | e | e <;> rw [e] at hd ⊢ <;> dsimp only
  · step as ⟨s, hs⟩
    exact blinded_k_at W h ok small me hv S B hw e s a (hk ▸ ha) (hs ▸ hd.ksOf.1) (hs ▸ hd.ksOf.2 t)
  · step as ⟨s, hs⟩
    exact blinded_f_at W h ok me hv S B hw e s a (hk ▸ ha) (hs ▸ hd.fsOf.1) (hs ▸ hd.fsOf.2.1) (hs ▸ hd.fsOf.2.2 t)
  · step as ⟨s, hs⟩
    obtain ⟨-, -, -, -, -, c2, -, c1, wires⟩ := ok
    have := slots_le h.terms
    refine spec_mono (blinded_p_at W r S f s a w (by omega) (by omega) (by omega) hv (hk ▸ ha) (hs ▸ hd.p26Of.2.1) (hs ▸ hd.p26Of.2.2 t)
      fun b hb => ⟨e ▸ wires b hb, B b hb⟩) fun p hp => ?_
    simpa only [blindSum, e, reduceCtorEq, if_false, if_true, ← hd.p26Of.1, hs, hw.place.1] using hp

end Refine.SeedEngine.Batch.Proof.After
