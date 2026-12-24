import Refine.GlazeLasting.Statement.Session
import Refine.GlazeLasting.Proof.Session.Base
import Refine.GlazeLasting.Proof.Use.Code
/-! # The small calls of a session -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64 text)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open MoulinUnaided.Engine (push_loop set_loop push_val)

theorem secret_mut {T : Type} (i : moulin_core.secret.Wipe T) (v : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun t => t) := rfl
theorem to_vec_val {T : Type} (i : core.clone.Clone T) (hc : ∀ x, i.clone x = ok x) (s : Slice T) : alloc.slice.Slice.to_vec i s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec i s fun _ _ => hc _)
  simp [e]
theorem erase_succ (i j : ℕ) : (List.range (i + 1)).erase j = (List.range i).erase j ++ if i = j then [] else [i] := by
  rw [List.range_succ]
  by_cases h : j < i
  · rw [List.erase_append_left _ (List.mem_range.2 h), if_neg (by omega)]
  · rw [List.erase_append_right _ (by simpa using h), List.erase_of_not_mem (l := List.range i) (by simpa using h)]
    split <;> simp_all
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp
theorem big_size : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem clone_vec {T : Type} (i : core.clone.Clone T) (hc : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun _ _ => hc _)
  simp [alloc.vec.CloneVec.clone, e, ← h]

/-! ## Plans -/
section
variable {p : session.Plan} (h : (planOf p).Fits)
theorem plan_clone (p) : session.Plan.Insts.CoreCloneClone.clone p = .ok p := by
  simp [session.Plan.Insts.CoreCloneClone.clone, clone_vec core.clone.CloneBool fun _ => rfl, lift]
theorem fits_spec (p) : session.Plan.fits p ⦃ b => b = true ↔ (planOf p).Fits ⦄ := by
  unfold session.Plan.fits Plan.Fits Plan.n planOf
  have := degree_val; have := most_slots_val; have := most_groups_val
  dsimp only
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < p.opened.val.length ∧ 256 ∣ p.opened.val.length ∧ p.opened.val.length ≤ 16384) ?_ fun b hb => ?_
  · split
    · step as ⟨i, hi⟩
      split <;> simp only [spec_ok, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero] <;> scalar_tac
    · simp only [spec_ok]; scalar_tac
  · split_ifs <;> simp only [spec_ok, decide_eq_true_eq] <;> simp_all <;> scalar_tac
include h
theorem sizes : p.lanes.val ≤ 5 ∧ p.groups.val ≤ 64 ∧ p.opened.val.length ≤ 16384 := ⟨h.small.1, h.2.2.2.1, h.2.2.1⟩
theorem first_spec (g : Usize) (hg : g.val ≤ 64) : session.Plan.first p g ⦃ r => r.val = (planOf p).first g.val ⦄ := by
  have := sizes h; have := big_size; have := masks_val
  have : 2 * p.lanes.val * g.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hg
  unfold session.Plan.first Plan.first planOf
  step as ⟨i, hi⟩; rw [← hi] at this; step*
theorem rows_spec : session.Plan.rows p ⦃ r => r.val = (planOf p).rows ⦄ := by
  unfold session.Plan.rows
  refine spec_bind (first_spec h _ (sizes h).2.1) fun i hi => ?_
  have := width_val
  step*
  simp_all [Plan.rows, planOf]
theorem cover_spec (g e : Usize) (hg : g.val ≤ 64) (he : e.val < 2) : session.Plan.cover p g e ⦃ r => r.val = (planOf p).cover g.val e.val ⦄ := by
  unfold session.Plan.cover Plan.cover
  refine spec_bind (rows_spec h) fun i hi => ?_
  have := h.small; have := big_size
  step*
theorem places_spec : session.Plan.cover p p.groups 0#usize ⦃ r => r.val = (planOf p).places ⦄ := cover_spec h _ _ (sizes h).2.1 (by simp)
theorem pads_spec : session.Plan.pads p ⦃ r => r.val = (planOf p).pads ⦄ := by
  have := sizes h; have := big_size
  have : 2 * p.lanes.val * p.groups.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) (by omega)
  unfold session.Plan.pads Plan.pads planOf
  step as ⟨i, hi⟩; rw [← hi] at this; step*
theorem hidden_spec (j s : Usize) (hs : 0 < s.val) : session.Plan.hidden p j s ⦃ v => nats v.val = (planOf p).hidden j.val s.val ⦄ := by
  have := sizes h; have := big_size
  unfold session.Plan.hidden session.Plan.hidden_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length ≤ k ∧
    nats v.val = (List.range k).filter fun i => !p.opened.val[i]! ∧ i % s.val = j.val) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < p.opened.val.length := by simpa using hi
    simp only [session.Plan.hidden_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩
    have hb : p.opened.val[i.val]! = b := by rw [hb, getElem!_pos p.opened.val i.val hi]
    split
    · next c => exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [List.range_succ, List.filter_append, ← h2, List.filter_singleton, hb]; simp [c]⟩
    · next c =>
      step as ⟨m, hm⟩
      split
      · next d =>
        refine spec_bind (push_val _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw]; omega, ?_⟩
        rw [List.range_succ, List.filter_append, ← h2, List.filter_singleton, hb, ← hm]; simp [hw, c, d, nats]
      · next d =>
        have : ¬ i.val % s.val = j.val := fun q => d (by scalar_tac)
        exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [List.range_succ, List.filter_append, h2, this]⟩
  · rintro it it' v e ⟨-, h2⟩
    simp only [session.Plan.hidden_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Plan.hidden, Plan.n, planOf] using h2⟩
end

theorem scaled_spec [Arith.Laws] {a c x X y Y} (ha : IsZ a c) (hx : IsCols x X) (hy : IsCols y Y) :
    session.scaled a x y ⦃ r => IsCols r (c • X + Y) ⦄ := by
  unfold session.scaled session.scaled_loop
  have := columns_val
  refine spec_mono (fill_loop _ (fun i v => ∀ h : i < 31, IsZ v ((c • X + Y) ⟨i, h⟩)) _ _ y (by simp) (by simp) ?_ ?_) fun r hr =>
    IsCols.of_get fun k => hr.1 k (by simp) (by simp) k.2
  · intro i it it' out _ hi e _ same
    have hi : i.val < 31 := by omega
    simp only [session.scaled_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨z, back, hz, hback⟩
    step as ⟨z1, hz1⟩
    have h1 : IsZ z1 (X ⟨i, hi⟩) := by have := hx.get' hi; rwa [getElem!_pos _ _ (by scalar_tac), ← hz1] at this
    have h0 : IsZ z (Y ⟨i, hi⟩) := by have := hy.get' hi; rwa [← same i (.inr le_rfl), getElem!_pos _ _ (by scalar_tac), ← hz] at this
    refine spec_bind (Arith.Laws.mul ha h1) fun z2 h2 => spec_bind (Arith.Laws.add_assign h0 h2) fun z3 h3 => (spec_ok _).2 ⟨z3, fun _ => h3.congr ?_, by rw [hback]⟩
    simp [add_comm]
  · intro it it' out e
    simp only [session.scaled_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

/-! ## Members -/
theorem PairsIs.at {p π} (h : PairsIs p π) : nats p.set.val = π.set ∧ p.place.val = π.place ∧ p.set.val.length = π.set.length := by
  rw [h.1]; simp [nats]
theorem PairsIs.get {p π} (h : PairsIs p π) {i} (hi : i < p.set.val.length) : (p.set.val[i]).val = π.set[i]! := get_of_map (f := UScalar.val) (PairsIs.at h).1 hi
theorem nats_get {v : List Usize} {l} (h : nats v = l) {i} (hi : i < v.length) : (v[i]).val = l[i]! := get_of_map (f := UScalar.val) h hi
theorem nats_length {v : List Usize} {l} (h : nats v = l) : v.length = l.length := by simp [← h, nats]
variable [X : glaze_lasting.Ext] {s : session.Session} {σ : Sess}
omit X in
theorem others_at (hp : σ.pairs.place < σ.size) {k} (hk : k < σ.others.length) : σ.others[k]! < σ.size ∧ σ.others[k]! ≠ σ.pairs.place :=
  others_mem.1 (by rw [getElem!_pos _ k hk]; exact List.getElem_mem hk)
omit X in
theorem others_count (hp : σ.pairs.place < σ.size) : σ.others.length + 1 = σ.size := others_length hp
omit X in
theorem partners_at {k} (hk : k < σ.others.length) : σ.partners[k]! = σ.pairs.set[σ.others[k]!]! := by simp [Sess.partners, hk]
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
    have := others_at (σ := σ) hp.2.2.2.2.1 (lo ▸ hi); unfold Sess.size at this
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
variable [Store.Laws] {L l} (hp : PairsIs s.pairs σ.pairs) (hn : s.load.id = σ.load) (hl : IsLoaded L l)
include hp hn hl
theorem admitted_spec : s.admitted L ⦃ r => outcome id r = σ.admitted l ⦄ := by
  unfold session.Session.admitted Sess.admitted
  rw [← hn, ← (PairsIs.at hp).1]
  simpa only [deref_val] using Store.Laws.admits s.load s.pairs.set.deref hl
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
/-- A store that admits the set holds a part for each partner. -/
theorem admits_inside {l : Loaded} {load set} (h : l.admits load set = .ok ()) : load = l.load ∧ ∀ j ∈ set, j < l.store.n := by
  unfold Loaded.admits need at h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  exact ⟨‹_›, ‹_›⟩
theorem toward_part [Store.Laws] {L l p π} (hl : IsLoaded L l) (hp : PairsIs p π) (inside : ∀ j ∈ π.set, j < l.store.n) (own : l.store.party = π.party)
    {k} (hk : k < π.set.length) (ne : k ≠ π.place) (j : Usize) (hj : j.val = π.set[k]!) : L.toward j ⦃ r =>
      Trees.IsProver r.1 (l.prover j.val) ∧ Trees.IsVerifier r.2 (l.verifier j.val) ∧ (l.prover j.val).tags.length = 683 ∧ (l.verifier j.val).keys.length = 683 ⦄ := by
  have pl := hp.2.2.2.2.1
  refine spec_mono (Store.Laws.toward j hl (inside _ (by rw [hj, getElem!_pos π.set k hk]; exact List.getElem_mem hk)) fun c => ne ?_) ?_
  · rw [hj, own, Pairs.party, getElem!_pos π.set k hk, getElem!_pos π.set _ pl] at c
    exact (List.Nodup.getElem_inj_iff (hp.2.1.imp ne_of_lt)).1 c
  · rintro r ⟨a, ha, b, hb, h1, h2⟩
    have ea : l.prover j.val = a := by simp [Loaded.prover, List.getElem!_eq_getElem?_getD, Option.mem_def.1 ha]
    have eb : l.verifier j.val = b := by simp [Loaded.verifier, List.getElem!_eq_getElem?_getD, Option.mem_def.1 hb]
    rw [ea, eb]
    exact ⟨h1, h2, (hl.store.fine.provers a (List.mem_of_getElem? ha)).2, (hl.store.fine.verifiers b (List.mem_of_getElem? hb)).2⟩

/-! ## Pads -/
section
variable (hq : planOf s.plan = σ.plan) (hf : σ.plan.Fits) (hs : σ.size ≤ 32) (hd : AreZ s.pads.val σ.pads) (ld : σ.pads.length = σ.size * σ.plan.pads)
  (j g : Usize) (hj : j.val < σ.size) (hg : g.val < σ.plan.groups)
include hq hf hs hd ld hj hg
omit X in
theorem toward_spec : s.toward j g ⦃ v => AreZ v.val (σ.toward j.val g.val) ∧ v.val.length = 2 * σ.plan.lanes ⦄ := by
  have f : (planOf s.plan).Fits := hq ▸ hf
  have el : s.plan.lanes.val = σ.plan.lanes := congrArg Plan.lanes hq
  have sm := hf.small; have := big_size; have len := hd.length
  have a : σ.plan.pads * (j.val + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ hj
  have b : σ.plan.lanes * (g.val + 1) ≤ σ.plan.lanes * σ.plan.groups := Nat.mul_le_mul_left _ hg
  have c : σ.plan.pads * σ.size ≤ 641 * 32 := Nat.mul_le_mul (by omega) hs
  rw [Nat.mul_succ] at a b; rw [Nat.mul_comm] at ld
  unfold session.Session.toward
  refine spec_bind (pads_spec f) fun i hi => ?_
  rw [hq] at hi
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
  have m : i3.val * g.val = 2 * (σ.plan.lanes * g.val) := by rw [h3, el]; ring
  step as ⟨i4, h4⟩; step as ⟨t, ht⟩
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  step as ⟨v, hv, hl⟩
  have et : t.val = σ.plan.pads * j.val + 1 + 2 * σ.plan.lanes * g.val := by rw [ht, h2, h1, h4, h3, hi, el]
  refine ⟨?_, by scalar_tac⟩
  rw [hv, List.slice, show i6.val - t.val = 2 * σ.plan.lanes by omega, et]
  exact (hd.drop _).take _
theorem held_spec [Arith.Laws] (hm : AreZ s.masks.val σ.masks) (lm : σ.masks.length = σ.plan.lanes * σ.plan.groups) :
    s.held j g ⦃ v => AreZ v.val (σ.held j.val g.val) ∧ v.val.length = 2 * σ.plan.lanes ⦄ := by
  have el : s.plan.lanes.val = σ.plan.lanes := congrArg Plan.lanes hq
  have sm := hf.small; have := big_size; have len := hm.length
  have b : σ.plan.lanes * (g.val + 1) ≤ σ.plan.lanes * σ.plan.groups := Nat.mul_le_mul_left _ hg
  rw [Nat.mul_succ] at b
  unfold session.Session.held session.Session.held_loop
  refine spec_bind (toward_spec hq hf hs hd ld j g hj hg) fun t ⟨ht, lt⟩ => spec_bind (to_vec_val _ (fun _ => rfl) t) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  have lT : (σ.toward j.val g.val).length = 2 * σ.plan.lanes := ht.length ▸ lt
  refine index_loop _ (fun k (w : alloc.vec.Vec zq.Zq) => AreZ w.val ((σ.toward j.val g.val).mapIdx fun l x =>
    if l < k then x + σ.masks[σ.plan.lanes * g.val + l]! else x)) _ _ _ _ (by simp) (by simpa [hv, List.mapIdx_eq_zipIdx_map, Function.comp_def] using ht) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < σ.plan.lanes := el ▸ hi
    have lw : w.val.length = 2 * σ.plan.lanes := by simpa [lT] using hw.length
    simp only [session.Session.held_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_mut, secret_deref]
    step as ⟨z, back, hz, hback⟩
    step as ⟨i1, h1⟩
    rw [el] at h1
    step as ⟨i2, h2⟩; step as ⟨z1, hz1⟩
    refine spec_bind (Arith.Laws.add_assign (hz ▸ hw.get (by omega)) (hz1 ▸ hm.get (by omega))) fun z2 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hw.set h3 i.val).congr ?_
    refine (List.ext_getElem (by simp) fun k p q => ?_)
    have q : k < 2 * σ.plan.lanes := by simpa [lT] using q
    by_cases c : i.val = k
    · subst c; simp [h2, h1, lT, q]
    · simp [List.getElem_set_ne c, show k ≤ i.val ↔ k < i.val by omega]
  · intro it it' w e hw
    simp only [session.Session.held_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [el] at hw; exact hw, by simpa [lT] using hw.length⟩
end

end Refine.GlazeLasting.Session
