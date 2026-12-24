import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import MoulinMajority.Proof.CallWalkTake
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {α β : Type} {p : Usize}
namespace Rc

def Yields (X : Tables) (q : Mo α) (b : α) : Prop := ∃ l, Runs X q.run l (some b) ∧ Clean X l
variable {X : Tables}
theorem ref_of {r : Result α} {q : Mo β} {R : α → β → Prop} (h : ∀ b, Yields X q b → r ⦃ a => R a b ⦄) : Ref X r q R :=
  fun l b u v => h b ⟨l, u, v⟩
theorem Yields.bind {q : Mo α} {f : α → Mo β} {b} (h : Yields X (q >>= f) b) : ∃ a, Yields X q a ∧ Yields X (f a) b := by
  obtain ⟨l, u, v⟩ := h
  obtain ⟨l₁, _ | a, u₁⟩ := runs_total (X := X) q.run
  · cases (u.unique (runs_bind_none u₁)).2
  · obtain ⟨l₂, o, u₂⟩ := runs_total (X := X) (f a).run
    obtain ⟨rfl, rfl⟩ := u.unique (runs_bind u₁ u₂)
    exact ⟨a, ⟨l₁, u₁, fun z hz => v z (List.mem_append_right _ hz)⟩, l₂, u₂, fun z hz => v z (List.mem_append_left _ hz)⟩
theorem Yields.pure {a b : α} (h : Yields X (Pure.pure a) b) : b = a := by
  obtain ⟨l, u, -⟩ := h; exact Option.some.inj (u.unique (runs_pure a)).2
theorem Yields.failure {b : α} (h : Yields X Alternative.failure b) : False := by
  obtain ⟨l, u, -⟩ := h; cases (u.unique runs_failure).2
theorem Yields.map {q : Mo α} {f : α → β} {b} (h : Yields X (f <$> q) b) : ∃ a, Yields X q a ∧ b = f a := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, u, v⟩ := h.bind
  exact ⟨a, u, v.pure⟩
theorem Yields.compute {q : Prg α} {a b} (h : Yields X (Coordinator.compute q) b) (u : Computes X q a) : b = a := by
  obtain ⟨l, v, -⟩ := h; exact Option.some.inj (v.unique (runs_compute u)).2
theorem Yields.onTape {q : Prg α} {tape b} (h : Yields X (Coordinator.onTape q tape) b) :
    b = exec X q.run (taped tape) ∧ Clean X (asked X q.run (taped tape)) := by
  obtain ⟨l, v, w⟩ := h
  obtain ⟨rfl, e⟩ := v.unique (runs_onTape q tape)
  exact ⟨Option.some.inj e, w⟩

theorem nodup (t : MoulinMajority.Task G) : t.partyList.Nodup := Finset.sort_nodup ..
theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := Finset.mem_sort _
theorem at_lt (h : At t p j) : p.val < t.partyList.length := (List.getElem?_eq_some_iff.1 h).1
theorem at_get (h : At t p j) : t.partyList[p.val]'(at_lt h) = j := (List.getElem?_eq_some_iff.1 h).2
theorem at_mem (h : At t p j) : j ∈ t.partyList := List.mem_of_getElem? h
theorem at_idx (h : At t p j) : t.partyList.idxOf j = p.val := by rw [← at_get h]; exact (nodup t).idxOf_getElem ..
theorem at_of_lt (h : p.val < t.partyList.length) : At t p t.partyList[p.val] := List.getElem?_eq_getElem h
theorem at_of_idx (h : j ∈ t.partyList) (e : p.val = t.partyList.idxOf j) : At t p j := by
  show t.partyList[p.val]? = _; rw [e]; exact List.getElem?_idxOf h
theorem map_at {γ δ : Type} {l : List γ} {g : γ → δ} {y : Party G → δ} (e : l.map g = t.partyList.map y) (h : At t p j) :
    ∃ u : p.val < l.length, g l[p.val] = y j := by
  have n : l.length = t.partyList.length := by simpa using congrArg List.length e
  refine ⟨n ▸ at_lt h, ?_⟩
  have := congrArg (·[p.val]?) e
  simp only [List.getElem?_map, show t.partyList[p.val]? = some j from h, List.getElem?_eq_getElem (n ▸ at_lt h : p.val < l.length)] at this
  exact Option.some.inj this
theorem map_set {δ : Type} (y : Party G → δ) (v : δ) (h : At t p j) : (t.partyList.map y).set p.val v = t.partyList.map (Function.update y j v) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < t.partyList.length := by simpa using h2
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  split_ifs with e
  · subst e; rw [at_get h, Function.update_self]
  · rw [Function.update_of_ne fun u => e ?_]
    rw [← at_idx h, ← u]; exact (nodup t).idxOf_getElem ..
theorem take_succ {k : ℕ} (h : k < t.partyList.length) : t.partyList.take (k + 1) = t.partyList.take k ++ [t.partyList[k]] := List.take_succ_eq_append_getElem h
theorem olds_le (h : QuorumFits c t) : t.partyList.length ≤ 128 := by
  rw [Task.partyList, Finset.length_sort]
  have := Finset.card_le_card_of_injOn (s := t.parties) (t := Finset.Icc 1 128) G.point (fun j _ => by simpa using h.ok.1 j)
    ((h.ok.2 t.committee).1.injOn.mono (Finset.coe_subset.2 h.batch.1.1))
  simpa using this
theorem attempts_le (h : QuorumFits c t) : t.attempts ≤ 32 := by
  obtain ⟨S, key, K, rfl⟩ := h.batch.form
  exact h.batch.1.2.2.2.2.1
theorem partners_sub (h : QuorumFits c t) : (t.partners i).Sublist t.partyList := by
  obtain ⟨S, key, K, rfl⟩ := h.batch.form
  unfold Task.partners
  rw [h.batch.news, List.append_nil]
  split_ifs
  exacts [List.erase_sublist, List.erase_sublist.trans (List.take_sublist ..)]
theorem partners_le (h : QuorumFits c t) : (t.partners i).length ≤ 128 := (partners_sub h).length_le.trans (olds_le h)
theorem many_le (h : QuorumFits c t) : many t i ≤ 64 := by have := attempts_le h; unfold many Task.candidates Task.audits; split_ifs <;> omega
theorem lt_iff {p' : Usize} (h : At t p i) (h' : At t p' j) : p.val < p'.val ↔ i < j := by
  have s : t.partyList.Pairwise (· < ·) := (Finset.sortedLT_sort t.parties).pairwise
  rw [← at_get h, ← at_get h']
  refine ⟨fun u => List.pairwise_iff_getElem.1 s _ _ _ _ u, fun u => not_le.1 fun v => ?_⟩
  rcases v.lt_or_eq with v | v
  · exact lt_asymm u (List.pairwise_iff_getElem.1 s _ _ _ _ v)
  · simp only [v, lt_irrefl] at u
theorem big : 2 ^ 32 - 1 ≤ Usize.max := Code.usize_big
theorem huge (h : QuorumFits c t) : 2 ^ 60 ≤ Usize.max := by
  have := h.wide; simp only [Usize.max, Usize.numBits, UScalarTy.numBits, this]; norm_num
theorem deref_arc (a : alloc.sync.Arc α) (A : Type) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A a = ok a.val := rfl
theorem clone_arc {A : Type} (a : alloc.sync.Arc α) (I : core.alloc.AllocatorClone A) : alloc.sync.Arc.Insts.CoreCloneClone.clone I a = ok a := rfl
theorem run_key : link.RUN_KEY.val = 64 := by unfold link.RUN_KEY; rfl

theorem clone_bytes (v : alloc.vec.Vec U8) : (core.clone.CloneallocvecVec core.clone.CloneU8).clone v = ok v := Code.vec_clone v
theorem clone_vec {T : Type} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, u⟩ := spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← u]
end Rc
end Refine.MoulinMajorityFull.Coordinator
