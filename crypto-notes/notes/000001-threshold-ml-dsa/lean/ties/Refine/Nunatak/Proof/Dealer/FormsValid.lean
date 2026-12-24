import Refine.Nunatak.Proof.Dealer.FormsPlan
/-! # What a valid plan is -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

/-- The numbers are below 64, and no nonce is named twice. -/
def Numbered (l : List nunatak.engine.OldNonce) : Prop := (∀ o ∈ l, o.number.val < 64) ∧ l.Nodup
theorem ok_iff (r : nunatak.engine.Plan) : (∃ p, IsPlan r p ∧ p.Ok) ↔ RolesOk r.roles ∧ r.fresh.val ≤ 64 ∧
    r.old.val.length ≤ 64 ∧ r.attempts.val ≠ [] ∧ r.attempts.val.length ≤ 64 ∧
    Numbered r.old.val ∧
    (∀ a ∈ r.attempts.val, a.val < r.fresh.val + r.old.val.length) ∧
    ∀ j < r.fresh.val + r.old.val.length, ∃ a ∈ r.attempts.val, a.val = j := by
  have c : cap = 64 := rfl
  constructor
  · rintro ⟨p, h, a, b, d, e, f, g⟩
    have lo : r.old.val.length = p.old.length := by simpa using congrArg List.length h.old
    have la : r.attempts.val.length = p.attempts.length := by simpa using congrArg List.length h.attempts
    obtain ⟨r₁, r₂, r₃⟩ := h.roles
    have := third p.roles; have := (p.roles 0).isLt; have := (p.roles 1).isLt; have := (p.roles 2).isLt
    have := h.fresh
    refine ⟨?_, by omega, by omega, fun x => e (by rw [← h.attempts, x]; rfl), by omega, ⟨fun o ho => ?_, ?_⟩, fun x hx => ?_,
      fun j hj => ?_⟩
    · have u : (p.roles 0).val ≠ (p.roles 2).val := fun e => absurd (p.roles.injective (Fin.ext e)) (by decide)
      have v : (p.roles 1).val ≠ (p.roles 2).val := fun e => absurd (p.roles.injective (Fin.ext e)) (by decide)
      simp only [RolesOk]; omega
    · obtain ⟨o', -, x⟩ := List.mem_map.1 (h.old ▸ List.mem_map_of_mem (f := fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val)) ho :
        _ ∈ p.old.map fun o => (b64Bytes o.1, o.2.val))
      have := o'.2.isLt; have := (Prod.mk.inj x).2; omega
    · refine List.Nodup.of_map (fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val)) (h.old ▸ h.once.map fun x y e => ?_)
      simp only [Prod.mk.injEq] at e; exact Prod.ext (b64Bytes_inj e.1) (Fin.ext e.2)
    · have := f x.val (h.attempts ▸ List.mem_map_of_mem hx); simp only [Plan.nonces] at this; omega
    · exact List.mem_map.1 (h.attempts ▸ g j (by simp only [Plan.nonces]; omega) : j ∈ nats r.attempts.val)
  · rintro ⟨⟨v₁, v₂, v₃, v₄, v₅, v₆⟩, a, b, d, e, ⟨n, once⟩, f, g⟩
    let ρ : Role → Party := ![⟨_, v₁⟩, ⟨_, v₂⟩, ⟨_, v₃⟩]
    have inj : Function.Injective ρ := fun x y h => by
      have := congrArg Fin.val h
      fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; simp [ρ] at this; omega)
    let p : Plan := ⟨.ofBijective ρ (Finite.injective_iff_bijective.1 inj), r.fresh.val,
      r.old.val.map fun o => (toB64 (bytes o.sid.val), toCap o.number.val), nats r.attempts.val⟩
    have lo : p.nonces = r.fresh.val + r.old.val.length := by simp [p, Plan.nonces]
    refine ⟨p, ⟨⟨rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_⟩, a, by simpa [p] using b, by simpa [p] using e, by simpa [p, nats] using d,
      fun x hx => ?_, fun j hj => ?_⟩
    · simp only [p, List.map_map]
      refine List.map_congr_left fun o ho => ?_
      simp only [Function.comp, toCap, b64Bytes_toB64 (show (bytes o.sid.val).length = 64 by simp), Nat.mod_eq_of_lt (n o ho)]
    · refine once.map_on fun x hx y hy e => ?_
      simp only [Prod.mk.injEq, toCap, Fin.mk.injEq] at e
      have s := congrArg b64Bytes e.1
      rw [b64Bytes_toB64 (by simp), b64Bytes_toB64 (by simp)] at s
      have t : x.number.val = y.number.val := by
        have := n x hx; have := n y hy; have := e.2; simp only [c] at this; omega
      obtain ⟨xs, xn⟩ := x; obtain ⟨ys, yn⟩ := y
      rw [(Std.Array.ext _ _ (bytes_injective s : xs.val = ys.val) : xs = ys), (UScalar.eq_of_val_eq t : xn = yn)]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact lo ▸ f y hy
    · exact List.mem_map.2 (g j (lo ▸ hj))
theorem once_loop (v : alloc.vec.Vec nunatak.engine.OldNonce) (o : Usize) (ho : o.val < v.val.length) (s : Bool) :
    nunatak.engine.Plan.valid_loop0_loop0 ⟨0#usize, o⟩ v s o ⦃ b => b = true ↔ s = true ∧ ∀ j < o.val, v.val[j]? ≠ v.val[o.val]? ⦄ := by
  unfold nunatak.engine.Plan.valid_loop0_loop0
  refine WP.spec_mono (all_loop _ (fun j => v.val[j]? ≠ v.val[o.val]?) _ _ s (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro i it it' y _ hi en
    have hi' : i.val < v.val.length := by omega
    simp only [nunatak.engine.Plan.valid_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem ho, ← ha, ← hb]
    split
    · rename_i e
      step as ⟨a', ha'⟩
      simp only [Std.lift, bind_tc_ok]
      step as ⟨b', hb'⟩
      simp only [equal_decide, bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← ha] at ha'; rw [← hb] at hb'; subst ha' hb'
      obtain ⟨xs, xn⟩ := a'; obtain ⟨ys, yn⟩ := b'
      obtain rfl : xn = yn := e
      have : xs.val = ys.val ↔ xs = ys := ⟨Std.Array.ext _ _, fun e => e ▸ rfl⟩
      simp [Array.to_slice, this]
    · rename_i e
      simp only [bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      have : a ≠ b := fun w => e (w ▸ rfl)
      simp [this]
  · intro it it' y en
    simp [nunatak.engine.Plan.valid_loop0_loop0.body, en]
theorem numbers_loop (v : alloc.vec.Vec nunatak.engine.OldNonce) :
    nunatak.engine.Plan.valid_loop0 ⟨0#usize, v.len⟩ v true ⦃ b => b = true ↔ Numbered v.val ⦄ := by
  unfold nunatak.engine.Plan.valid_loop0
  have m : nunatak.engine.MOST.val = 64 := by simp [global_simps]
  refine WP.spec_mono (all_loop _ (fun j => (∀ o ∈ v.val[j]?, o.number.val < 64) ∧ ∀ k < j, v.val[k]? ≠ v.val[j]?) _ _ true
    (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' y _ hi en
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nunatak.engine.Plan.valid_loop0.body, en, bind_tc_ok]
    step as ⟨o, ho⟩
    step as ⟨c, hc⟩
    have : c.val = o.number.val := by rw [hc]; scalar_tac
    step with once_loop v i hi as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hz]; simp [hi, ← ho, UScalar.lt_equiv, m, this, and_assoc]⟩
  · intro it it' y en
    simp [nunatak.engine.Plan.valid_loop0.body, en]
  · rw [hr, Numbered, List.nodup_iff_getElem?_ne_getElem?]
    refine ⟨fun h => ⟨fun o ho => ?_, fun i j l hj => (h.2 j (Nat.zero_le _) (by simpa using hj)).2 i l⟩,
      fun h => ⟨rfl, fun j _ hj => ⟨fun o ho => h.1 o (List.mem_of_getElem? ho), fun k l => h.2 k j l (by simpa using hj)⟩⟩⟩
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem ho
    exact (h.2 j (Nat.zero_le _) (by simpa using l)).1 _ (List.getElem?_eq_getElem l)
theorem places_loop (v : alloc.vec.Vec Usize) (n : Usize) (used : alloc.vec.Vec Bool) (hu : used.val = List.replicate n.val false) :
    nunatak.engine.Plan.valid_loop1 ⟨0#usize, v.len⟩ v n used true ⦃ w all => w.val.length = n.val ∧
      (all = true ↔ ∀ a ∈ v.val, a.val < n.val) ∧ ∀ j < n.val, w.val[j]! = true ↔ ∃ a ∈ v.val, a.val = j ⦄ := by
  unfold nunatak.engine.Plan.valid_loop1
  refine index_loop (fun y : Span × alloc.vec.Vec Bool × Bool => nunatak.engine.Plan.valid_loop1.body v n y.1 y.2.1 y.2.2)
    (fun i y => y.1.val.length = n.val ∧ (y.2 = true ↔ ∀ a ∈ v.val.take i, a.val < n.val) ∧
      ∀ j < n.val, y.1.val[j]! = true ↔ ∃ a ∈ v.val.take i, a.val = j) _ _ _ _ (by simp)
    ⟨by simp [hu], by simp, fun j hj => by simp [hu, hj]⟩ ?_ ?_
  · rintro i it it' ⟨w, all⟩ hi en ⟨p1, p2, p3⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok] at p1 p2 p3 ⊢
    step as ⟨a, ha⟩
    simp only [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
      or_and_right, exists_or, exists_eq_left, ← ha]
    by_cases c : a.val < n.val
    · rw [if_pos (by scalar_tac)]
      step as ⟨a', ha'⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, p1], by simp only [p2, c, and_true], fun j hj => ?_⟩
      rw [← ha] at ha'
      simp only [hb, alloc.vec.Vec.set_val_eq, ha']
      rw [set_at _ _ _ _ (by omega)]
      by_cases e : j = a.val
      · simp [e]
      · simp only [if_neg e, p3 j hj, Ne.symm e, or_false]
    · rw [if_neg (by scalar_tac)]
      exact (WP.spec_ok _).2 ⟨_, rfl, p1, by simp [c], fun j hj => by
        simp only [p3 j hj, show a.val ≠ j by omega, or_false]⟩
  · rintro it it' ⟨w, all⟩ en h
    simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem covered_loop (n : Usize) (used : alloc.vec.Vec Bool) (all : Bool) (hu : used.val.length = n.val) :
    nunatak.engine.Plan.valid_loop2 ⟨0#usize, n⟩ used all ⦃ r => r = true ↔ all = true ∧ ∀ j < n.val, used.val[j]! = true ⦄ := by
  unfold nunatak.engine.Plan.valid_loop2
  refine WP.spec_mono (all_loop _ (fun j => used.val[j]! = true) _ _ all (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro i it it' y _ hi en
    simp only [nunatak.engine.Plan.valid_loop2.body, en, bind_tc_ok]
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [getElem!_pos used.val _ (by omega), ← hb]; simp⟩
  · intro it it' y en
    simp [nunatak.engine.Plan.valid_loop2.body, en]
theorem plan_takes : PlanTakes := fun r => by
  simp only [ok_iff]
  have m : nunatak.engine.MOST.val = 64 := by simp [global_simps]
  unfold nunatak.engine.Plan.valid
  step with roles_valid _ as ⟨b, hb⟩
  cases b
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => hb.2 h.1⟩
  simp only [if_true]
  by_cases c₁ : 64 < r.fresh.val
  · rw [if_pos (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨by simp, fun h => by omega⟩
  rw [if_neg (by scalar_tac)]
  by_cases c₂ : 64 < r.old.val.length
  · rw [if_pos (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨by simp, fun h => by omega⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨e, he⟩
  cases e
  swap
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => absurd (by simpa using he) h.2.2.2.1⟩
  simp only [Bool.false_eq_true, if_false]
  by_cases c₃ : 64 < r.attempts.val.length
  · rw [if_pos (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨by simp, fun h => by omega⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨n, hn⟩
  step with numbers_loop r.old as ⟨o, ho⟩
  cases o
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => ho.2 h.2.2.2.2.2.1⟩
  simp only [if_true]
  step as ⟨used, hu⟩
  step with places_loop r.attempts n used hu as ⟨w, all, q₁, q₂, q₃⟩
  have en : n.val = r.fresh.val + r.old.val.length := by simpa using hn
  refine WP.spec_mono (covered_loop n w all q₁) fun x hx => ?_
  rw [hx, q₂, ← en]
  exact ⟨fun h => ⟨hb.1 rfl, by omega, by omega, by simpa using he, by omega, ho.1 rfl, h.1, fun j hj => (q₃ j hj).1 (h.2 j hj)⟩,
    fun h => ⟨h.2.2.2.2.2.2.1, fun j hj => (q₃ j hj).2 (h.2.2.2.2.2.2.2 j hj)⟩⟩

end Refine.Nunatak.Engine
