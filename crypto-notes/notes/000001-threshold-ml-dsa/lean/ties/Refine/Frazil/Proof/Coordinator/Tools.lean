import Refine.Frazil.Proof.Coordinator.Base
/-! # Two tools on lists and loops -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

omit X in
theorem mapM_isSome {α β : Type} (f : α → Option β) (l : List α) : (l.mapM f).isSome ↔ ∀ x ∈ l, (f x).isSome := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases f a <;> cases l.mapM f <;> simp
omit X in
theorem mapM_eq {α β : Type} {f : α → Option β} {l : List α} {k : List β} (h : l.mapM f = some k) : l.map f = k.map some := by
  induction l generalizing k with
  | nil => simp_all
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases e : f a with _ | y <;> rcases e' : l.mapM f with _ | z <;> simp [e, e'] at h
    subst h; simp [e, ih e']
omit X in
theorem mapM_range_isSome {β : Type} (f : ℕ → Option β) (n : ℕ) : ((List.range n).mapM f).isSome ↔ ∀ g < n, (f g).isSome := by
  simp [mapM_isSome]
omit X in
theorem mapM_range_get {β : Type} {f : ℕ → Option β} {n : ℕ} {k : List β} (h : (List.range n).mapM f = some k) (j : ℕ) :
    k[j]? = if j < n then f j else none := by
  have e := mapM_eq h
  have l : k.length = n := by simpa using (congrArg List.length e).symm
  split_ifs with c
  · have := congrArg (·[j]?) e
    simp only [List.getElem?_map, List.getElem?_range c, Option.map_some, List.getElem?_eq_getElem (l ▸ c : j < k.length)] at this ⊢
    simpa using this.symm
  · simp; omega
omit X in
theorem mapIdx_id {α : Type} (l : List α) : l.mapIdx (fun _ y => y) = l := List.ext_getElem (by simp) (by simp)
omit X in
/-- A loop that changes each string of a list in turn, and keeps its length. -/
theorem each_loop (body : Span × Messages → Result (ControlFlow (Span × Messages) Messages)) (g : ℕ → Bytes → Bytes) (m : Messages)
    (hs : ∀ (j : Usize) it it' (s : Messages) (hj : j.val < s.val.length), s.val.length = m.val.length → nextOf it = ok (some j, it') →
      body (it, s) ⦃ r => ∃ y, r = .cont (it', s.set j y) ∧ bytes y.val = g j.val (bytes s.val[j.val].val) ∧
        y.val.length = s.val[j.val].val.length ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = .done s ⦄) :
    loop body (⟨0#usize, m.len⟩, m) ⦃ v => owned v.val = (owned m.val).mapIdx g ∧ v.val.map (·.val.length) = m.val.map (·.val.length) ⦄ := by
  refine index_loop _ (fun k s => owned s.val = (owned m.val).mapIdx (fun j y => if j < k then g j y else y) ∧
      s.val.map (·.val.length) = m.val.map (·.val.length)) _ _ _ m (by simp) ⟨by simp [mapIdx_id], rfl⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < m.val.length := by simpa using hi
    have hl : s.val.length = m.val.length := by simpa using congrArg List.length h2
    refine spec_mono (hs i it it' s (by omega) hl e) ?_
    rintro _ ⟨y, rfl, k1, k2⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · have a := congrArg (·[i.val]?) h1
      simp only [owned, Slice.set_val_eq, List.map_set, k1] at h1 a ⊢
      rw [h1]
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp only [List.getElem_set, List.getElem_mapIdx]
      split_ifs <;> try first | rfl | omega
      subst_vars
      simp only [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi : i.val < s.val.length),
        Option.map_some, lt_irrefl, if_false, Option.some.injEq] at a
      rw [a, List.getElem_map]
    · rw [← h2, Slice.set_val_eq, List.map_set, k2]
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp only [List.getElem_set, List.getElem_map]
      split_ifs
      · subst_vars; rfl
      · rfl
  · rintro it it' s e ⟨h1, h2⟩
    refine spec_mono (hd it it' s e) ?_
    rintro _ rfl
    refine ⟨_, rfl, ?_, h2⟩
    rw [h1]
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp only [List.getElem_mapIdx]
    rw [if_pos (by simpa [owned] using h2)]
omit X in
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
omit X in
theorem strings_clone (v : alloc.vec.Vec (alloc.vec.Vec U8)) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8) v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU8).clone) (s := v.slice)
    fun x _ => vec_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
omit X in
theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right two_pos ?_))
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
omit X in
theorem wide_bytes_spec (count bits : Usize) (h : count.val * bits.val + 7 ≤ Usize.max) :
    seed_engine.wire.bytes count bits ⦃ r => r.val = (count.val * bits.val + 7) / 8 ⦄ := by
  unfold seed_engine.wire.bytes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]; rfl
omit X in
theorem _root_.Refine.Frazil.Desk.IsLive.fields {r f} (h : IsLive r f) : ident r.coin = f.coin ∧ pairs r.positions.val = f.positions ∧
    bytes r.first.val = f.first ∧ bytes r.d.val = f.d ∧ bytes r.shown.val = f.shown ∧ r.chains.val.map (bytes ·.val) = f.chains ∧
    r.named.val = f.named ∧ r.asked.val = f.asked ∧ r.opened.val = f.opened := by
  have e := h.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
omit X in
theorem _root_.Refine.Frazil.Desk.IsLive.cut {r f} (h : IsLive r f) : r.index = f.index ∧ owned r.due.val = f.due := by
  have e := h.2
  refine ⟨?_, ?_⟩ <;> rw [e]
/-- The lists differ in their chains alone. -/
structure Rechained (r r' : coordinator.Run) : Prop where
  eq : r' = { r with chains := r'.chains }
omit X in
theorem Rechained.next {r r' : coordinator.Run} (h : Rechained r r') (v) : Rechained r { r' with chains := v } := ⟨by rw [h.eq]⟩
omit X in
theorem Rechained.trans {r r' r'' : coordinator.Run} (h : Rechained r r') (k : Rechained r' r'') : Rechained r r'' := ⟨by rw [k.eq, h.eq]⟩
omit X in
theorem Rechained.live {r r' f} (h : Rechained r r') (k : IsLive r f) : IsLive r' { f with chains := r'.chains.val.map (bytes ·.val) } := by
  obtain ⟨a, b, c, d, e, -, g, i, j⟩ := k.fields
  rw [h.eq]
  exact ⟨k.1, by simp only [a, b, c, d, e, g, i, j, k.cut.1, k.cut.2]⟩

end Refine.Frazil.Desk.Proof
