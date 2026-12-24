import Refine.SeedEngine.Proof.Bundle.Weights
/-! # The keys for covers in the order of their weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof

namespace Cover
theorem empties {T : Type} (i : core.clone.Clone T) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec i) (alloc.vec.Vec.new T) n ⦃ r => r.val = List.replicate n.val (alloc.vec.Vec.new T) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (by
    obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) nofun)
    simp [alloc.vec.CloneVec.clone, e, ← h])) fun _ h => h.1

/-- List a holds the numbers under n with the weight a. -/
def Sorted (wt : ℕ → ℕ) (n : ℕ) (v : List (alloc.vec.Vec Usize)) : Prop :=
  v.length = 256 ∧ ∀ a < 256, nats (v[a]!).val = (List.range n).filter fun b => wt b = a

theorem sort_spec (t : keys.Terms) (j : Usize) (crews : alloc.vec.Vec U32) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (wt : ℕ → ℕ)
    (hw : ∀ b < crews.val.length, bundle.word t crews.val[b]! j ⦃ r => r.val = wt b ⦄) (hv : Sorted wt 0 v.val) :
    bundle.cover_loop0 ⟨0#usize, crews.len⟩ t j crews v ⦃ r => Sorted wt crews.val.length r.val ⦄ := by
  have big : crews.val.length ≤ Usize.max := crews.property
  unfold bundle.cover_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec Usize)) => Sorted wt k x.val) _ _ _ _ (by simp) hv ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < crews.val.length := by simpa using hi
    simp only [bundle.cover_loop0.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    have := hw _ hi
    rw [getElem!_pos crews.val _ hi, ← hc] at this
    step with this as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    have ea : a'.val = wt i.val := by rw [ha', U8.cast_Usize_val_eq, ha]
    have lt : a'.val < 256 := by rw [ea, ← ha]; exact a.hBounds
    step as ⟨u, back, hu, hb⟩
    have eu := h2 _ lt
    rw [getElem!_pos x.val _ (by omega), ← hu] at eu
    have lu : u.val.length ≤ i.val := by
      rw [← nats_length, eu]; exact (List.length_filter_le ..).trans (by simp)
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, by simp [hb, h1], fun a ha => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.range_succ, List.filter_append]
    by_cases c : a = a'.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hu', nats_append, eu]
      simp [nats, ea]
    · have : (x.val.set a'.val u')[a]! = x.val[a]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this, h2 a ha]
      simp [← ea, Ne.symm c]
  · rintro it it' x e h
    simp only [bundle.cover_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem perm_succ (wt : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    (l.filter (fun b => wt b < a) ++ l.filter fun b => wt b = a).Perm (l.filter fun b => wt b < a + 1) := by
  refine .trans (.of_eq ?_) (List.filter_append_perm (fun b => wt b < a) _)
  rw [List.filter_filter, List.filter_filter]
  congr 1 <;> refine List.filter_congr fun b _ => ?_ <;> simp only [← Bool.decide_and, ← decide_not, decide_eq_decide] <;> omega

theorem join_spec (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (order : alloc.vec.Vec Usize) (weights : alloc.vec.Vec U8) (wt : ℕ → ℕ) (n : ℕ)
    (hn : n ≤ Usize.max) (hw : ∀ b < n, wt b < 256) (hv : Sorted wt n v.val) (ho : order.val = []) (hs : weights.val = []) :
    bundle.cover_loop1 ⟨0#usize, 256#usize⟩ v order weights ⦃ o s => (nats o.val).Perm (List.range n) ∧ nats s.val = (nats o.val).map wt ⦄ := by
  unfold bundle.cover_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec U8) =>
    (nats x.1.val).Perm ((List.range n).filter fun b => wt b < k) ∧ nats x.2.val = (nats x.1.val).map wt) _ _ _ _ (by simp)
    (by simp [ho, hs, nats]) ?_ ?_
  · rintro a it it' ⟨o, s⟩ ha e ⟨h1, h2⟩
    dsimp only at h1 h2
    have ha : a.val < 256 := by simpa using ha
    have lv := hv.1
    simp only [bundle.cover_loop1.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have eu := hv.2 _ ha
    rw [getElem!_pos v.val _ (by omega), ← hu] at eu
    have p : (nats o.val ++ nats u.val).Perm ((List.range n).filter fun b => wt b < a.val + 1) :=
      eu ▸ (h1.append_right _).trans (perm_succ wt _ _)
    have len : o.val.length + u.val.length ≤ n := by
      have := p.length_eq
      rw [List.length_append, nats_length, nats_length] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    step with extend_spec' core.clone.CloneUsize (fun _ => rfl) o u.deref (by simp; omega) as ⟨o', ho'⟩
    step as ⟨b, hb⟩
    have eb : b.val = a.val := by rw [hb, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt ha
    step as ⟨s', hs'⟩
    have ls : s.val.length = o.val.length := by simpa using congrArg List.length h2
    refine ⟨_, rfl, by simpa [ho'] using p, ?_⟩
    dsimp only
    rw [hs', ho', nats_append, List.map_append, ← h2, deref_val, eu]
    have lu : u.val.length = ((List.range n).filter fun b => wt b = a.val).length := by rw [← eu, nats_length]
    rw [List.resize, vec_len_val, ho', List.length_append, deref_val, ← ls, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      if_pos (Nat.zero_le _), nats_append, lu]
    congr 1
    rw [nats, List.map_replicate, eb, eq_comm, List.eq_replicate_iff]
    refine ⟨by simp, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact of_decide_eq_true (List.mem_filter.1 hy).2
  · rintro it it' ⟨o, s⟩ e ⟨h1, h2⟩
    simp only [bundle.cover_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
    rwa [List.filter_eq_self.2 fun b hb => decide_eq_true (by simpa using hw b (List.mem_range.1 hb))] at h1
end Cover

end Refine.SeedEngine.Batch.Proof
