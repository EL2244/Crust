import Refine.Nunatak.Proof.Game.PrepFits
import Refine.Nunatak.Proof.Game.Act
/-! # After a batch: old names keep their places, and the relations carry over -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

variable {M : Names} {roles : Roles} {sid : Bytes} {plan : nunatak.engine.Plan}
theorem grown_batch {b} (h : b ∈ M.batches) : (grown M roles sid plan).batch b = M.batch b := by
  simp [grown, Names.batch, List.idxOf_append_of_mem h]
theorem grown_nonce {id : Name} (h : id ∈ M.nonces.map (·.1)) : (grown M roles sid plan).nonce id = M.nonce id := by
  simp only [grown, Names.nonce, List.map_append]; rw [List.idxOf_append_of_mem h]
theorem grown_attempt {id : Name} (h : id ∈ M.attempts) : (grown M roles sid plan).attempt id = M.attempt id := by
  simp [grown, Names.attempt, List.idxOf_append_of_mem h]
theorem mem_of_lt {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : l.idxOf a < l.length) : a ∈ l :=
  List.idxOf_lt_length_iff.1 h
theorem batch_mem {st : MState} (hl : M.batches.length = st.batches.length) {b B} (h : st.batches[M.batch b]? = some B) :
    b ∈ M.batches := mem_of_lt (by have := (List.getElem?_eq_some_iff.1 h).1; unfold Names.batch at this; omega)
theorem nonce_mem {st : MState} (hl : M.nonces.map (·.2) = st.nonces.map (·.roles)) {id : Name} {k}
    (h : st.nonces[M.nonce id]? = some k) : id ∈ M.nonces.map (·.1) := by
  refine mem_of_lt ?_
  have := (List.getElem?_eq_some_iff.1 h).1
  have e := congrArg List.length hl
  simp only [List.length_map] at e
  unfold Names.nonce at this; simp only [List.length_map]; omega
theorem attempt_mem {st : MState} (hl : M.attempts.length = st.attempts.length) {id : Name} {r}
    (h : st.attempts[M.attempt id]? = some r) : id ∈ M.attempts :=
  mem_of_lt (by have := (List.getElem?_eq_some_iff.1 h).1; unfold Names.attempt at this; omega)
theorem app_batches {st : MState} {i : ℕ} (h : i < st.batches.length) (bs ns rs) :
    (app st bs ns rs).batches[i]? = st.batches[i]? := by simp [app, List.getElem?_append_left h]
theorem app_nonces {st : MState} {i : ℕ} (h : i < st.nonces.length) (bs ns rs) :
    (app st bs ns rs).nonces[i]? = st.nonces[i]? := by simp [app, List.getElem?_append_left h]
theorem app_attempts {st : MState} {i : ℕ} (h : i < st.attempts.length) (bs ns rs) :
    (app st bs ns rs).attempts[i]? = st.attempts[i]? := by simp [app, List.getElem?_append_left h]
theorem app_find {st : MState} {j : ℕ} {r} (h : st.find j = some r) (bs ns rs) : (app st bs ns rs).find j = some r := by
  obtain ⟨a, b⟩ := find_iff.1 h
  refine find_iff.2 ⟨by rw [app_attempts (List.getElem?_eq_some_iff.1 a).1]; exact a, ?_⟩
  rw [app_nonces (List.getElem?_eq_some_iff.1 b).1]; exact b

/-- What a new batch brings, over names and records that the names list. -/
structure Brings (M : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (st : MState) (B : BatchRec)
    (ns : List NRec) (rs : List ARec) : Prop where
  run : Runnable M roles sid plan
  fits : Fits M roles sid plan B ns rs
  lengths : M.batches.length = st.batches.length ∧ M.nonces.map (·.2) = st.nonces.map (·.roles) ∧
    M.attempts.length = st.attempts.length
  origin : (∀ y ∈ M.nonces, y.1.1 ∈ M.batches) ∧ ∀ id ∈ M.attempts, id.1 ∈ M.batches
variable {st : MState} {B : BatchRec} {ns : List NRec} {rs : List ARec} {p : Party} {n : Note}
theorem Brings.nonces_len (h : Brings M roles sid plan st B ns rs) : st.nonces.length = M.nonces.length := by
  simpa using (congrArg List.length h.lengths.2.1).symm
theorem Brings.names (h : Brings M roles sid plan st B ns rs) (nd : M.batches.Nodup ∧ (M.nonces.map (·.1)).Nodup ∧ M.attempts.Nodup) :
    let G := grown M roles sid plan
    let st' := app st [B] ns rs
    G.batches.Nodup ∧ (G.nonces.map (·.1)).Nodup ∧ G.attempts.Nodup ∧ G.batches.length = st'.batches.length ∧
      G.nonces.map (·.2) = st'.nonces.map (·.roles) ∧ G.attempts.length = st'.attempts.length := by
  obtain ⟨run, fits, ⟨l₁, l₂, l₃⟩, o₁, o₂⟩ := h
  have fresh : ∀ id ∈ (List.range plan.fresh.val).map (sid, ·), id.1 = sid := by simp
  have fresh' : ∀ id ∈ (List.range plan.attempts.val.length).map (sid, ·), id.1 = sid := by simp
  have nd' (n : ℕ) : ((List.range n).map (sid, ·)).Nodup := List.nodup_range.map fun x y e => by simpa using e
  refine ⟨?_, ?_, ?_, by simp [grown, app, l₁], ?_, by simp [grown, app, l₃, fits.attempts.length_eq]⟩
  · simp only [grown]; exact List.nodup_append.2 ⟨nd.1, by simp, fun x hx y hy e => run.2.1 (by simp at hy; rw [← hy, ← e]; exact hx)⟩
  · simp only [grown, List.map_append, List.map_map, Function.comp_def, List.map_id']
    refine List.nodup_append.2 ⟨nd.2.1, by simpa using nd' plan.fresh.val, fun x hx y hy e => run.2.1 ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have := o₁ z hz
    obtain ⟨w, -, hw⟩ := List.mem_map.1 hy
    rw [e, ← hw] at this; exact this
  · simp only [grown]
    refine List.nodup_append.2 ⟨nd.2.2, nd' _, fun x hx y hy e => run.2.1 ?_⟩
    have := o₂ x hx
    rw [e, fresh' y hy] at this; exact this
  · simp only [grown, app, List.map_append, l₂, List.map_map, Function.comp_def]
    congr 1
    refine List.ext_getElem (by simp [fits.nonces.1]) fun i a b => ?_
    simp only [List.getElem_map]
    exact ((fits.nonces.2 _ (List.getElem_mem _)).1).symm
theorem Sound.grow (h : Sound p n M st) (A : Brings M roles sid plan st B ns rs) :
    Sound p n (grown M roles sid plan) (app st [B] ns rs) := by
  have nd := A.names ⟨h.names.1, h.names.2.1, h.names.2.2.1⟩
  have l₁ := A.lengths.1; have l₂ := A.lengths.2.1; have l₃ := A.lengths.2.2
  refine ⟨nd, h.apart, h.counts, fun m hm => ?_, fun t a ha => ?_, fun z hz => ?_, fun k r hk i j x y => ?_⟩
  · obtain ⟨k, hk, rest⟩ := h.nonces m hm
    have mem := nonce_mem l₂ hk
    exact ⟨k, by rw [grown_nonce mem, Option.mem_def, app_nonces (List.getElem?_eq_some_iff.1 hk).1]; exact hk, rest⟩
  · obtain ⟨m, hm, r, hr, rest⟩ := h.attempts t a ha
    have mem := attempt_mem l₃ hr
    obtain ⟨k, hk, -⟩ := h.nonces m (List.mem_of_getElem? hm)
    exact ⟨m, hm, r, by rw [grown_attempt mem, Option.mem_def, app_attempts (List.getElem?_eq_some_iff.1 hr).1]; exact hr,
      by rw [grown_nonce (nonce_mem l₂ hk)]; exact rest⟩
  · obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := h.session z hz
    refine ⟨v₁, v₂, v₃, v₄, fun u hu t ht => ?_⟩
    obtain ⟨w₁, w₂, w₃, r, f, F⟩ := v₅ u hu t ht
    have mem := attempt_mem l₃ (find_iff.1 f).1
    rw [grown_attempt mem]
    exact ⟨w₁, w₂, w₃, r, app_find f _ _ _, F⟩
  · by_cases lk : k < st.nonces.length
    · have hk' : st.nonces[k]? = some r := by rw [← app_nonces lk [B] ns rs]; exact hk
      obtain ⟨z, hz, u, hu, t, ht, e, g⟩ := h.live k r hk' i j x y
      obtain ⟨r₀, hr₀, -⟩ := Option.map_eq_some_iff.1 g
      have mem := attempt_mem l₃ (e ▸ hr₀)
      refine ⟨z, hz, u, hu, t, ht, by rw [grown_attempt mem]; exact e, ?_⟩
      rw [e, app_attempts (List.getElem?_eq_some_iff.1 (e ▸ hr₀)).1]; exact e ▸ g
    · have : r ∈ ns := by
        have := hk; simp only [app, List.getElem?_append_right (Nat.le_of_not_lt lk)] at this
        exact List.mem_of_getElem? this
      rw [(A.fits.nonces.2 r this).2.1 i] at y; cases y
theorem some_lt {α : Type} {l : List α} {i : ℕ} {a} (h : l[i]? = some a) : i < l.length := (List.getElem?_eq_some_iff.1 h).1
theorem Brings.nonce_back (A : Brings M roles sid plan st B ns rs) {id : Name} {k}
    (h : (app st [B] ns rs).nonces[(grown M roles sid plan).nonce id]? = some k) :
    st.nonces[M.nonce id]? = some k ∨ k ∈ ns := by
  by_cases m : id ∈ M.nonces.map (·.1)
  · have l : M.nonce id < st.nonces.length := by
      have := List.idxOf_lt_length_iff.2 m; rw [A.nonces_len]; simpa [Names.nonce] using this
    rw [grown_nonce m, app_nonces l] at h; exact .inl h
  · have l : st.nonces.length ≤ (grown M roles sid plan).nonce id := by
      simp only [grown, Names.nonce, List.map_append]; rw [List.idxOf_append_of_notMem m, A.nonces_len]; simp
    simp only [app, List.getElem?_append_right l] at h
    exact .inr (List.mem_of_getElem? h)
theorem Brings.attempt_back (A : Brings M roles sid plan st B ns rs) {id : Name} {r}
    (h : (app st [B] ns rs).attempts[(grown M roles sid plan).attempt id]? = some r) :
    st.attempts[M.attempt id]? = some r ∨ r ∈ rs := by
  by_cases m : id ∈ M.attempts
  · have l : M.attempt id < st.attempts.length := A.lengths.2.2 ▸ List.idxOf_lt_length_iff.2 m
    rw [grown_attempt m, app_attempts l] at h; exact .inl h
  · have l : st.attempts.length ≤ (grown M roles sid plan).attempt id := by
      simp only [grown, Names.attempt]; rw [List.idxOf_append_of_notMem m, ← A.lengths.2.2]; simp
    simp only [app, List.getElem?_append_right l] at h
    exact .inr (List.mem_of_getElem? h)
theorem Brings.new (A : Brings M roles sid plan st B ns rs) (nd : (M.nonces.map (·.1)).Nodup) {r} (hr : r ∈ rs) :
    r.batch = B ∧ PristineR r ∧ ∃ k ∈ (app st [B] ns rs).nonces[r.nonce]?, B.roles = k.roles := by
  obtain ⟨t, lt, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨a, b, c⟩ := (List.forall₂_iff_get.1 A.fits.attempts).2 t lt (A.fits.attempts.length_eq ▸ lt)
  refine ⟨a, c, ?_⟩
  have := nonce_exists (st := st) (ns := ns) A.run A.lengths.2.1 nd A.origin.1 A.fits.batch
    ⟨A.fits.nonces.1, fun n hn => ⟨(A.fits.nonces.2 n hn).1.trans A.fits.batch.symm, (A.fits.nonces.2 n hn).2⟩⟩
    (List.get_mem plan.attempts.val ⟨t, A.fits.attempts.length_eq ▸ lt⟩)
  rw [← b] at this
  exact this
theorem find_app_back {j r k bs} (found : ∀ r ∈ st.attempts, r.nonce < st.nonces.length)
    (f : (app st bs ns rs).find j = some (r, k)) : st.find j = some (r, k) ∨ r ∈ rs ∧ (app st bs ns rs).nonces[r.nonce]? = some k := by
  obtain ⟨a, b⟩ := find_iff.1 f
  by_cases l : j < st.attempts.length
  · rw [app_attempts l] at a
    rw [app_nonces (found r (List.mem_of_getElem? a))] at b
    exact .inl (find_iff.2 ⟨a, b⟩)
  · simp only [app, List.getElem?_append_right (Nat.le_of_not_lt l)] at a
    exact .inr ⟨List.mem_of_getElem? a, b⟩
theorem Listed.brings {link} (L : Listed M link st) (run : Runnable M roles sid plan) (F : Fits M roles sid plan B ns rs) :
    Brings M roles sid plan st B ns rs := ⟨run, F, L.names.2.2.2, L.origin.1, fun id h => (L.origin.2 id h).1⟩
theorem Listed.grow {link} (L : Listed M link st) (run : Runnable M roles sid plan) (F : Fits M roles sid plan B ns rs)
    {key : Bytes} (hk : key.length = 32) : Listed (grown M roles sid plan) (update link sid key) (app st [B] ns rs) := by
  have A := L.brings run F
  obtain ⟨-, few', -, few, inside⟩ := plan_valid run.2.2.2.1
  have sub {y} (h : y ∈ M.nonces) : y ∈ (grown M roles sid plan).nonces := List.mem_append_left _ h
  refine ⟨A.names ⟨L.names.1, L.names.2.1, L.names.2.2.1⟩, ⟨by simp [grown, L.count.1], ?_⟩, fun b hb => ?_, ⟨fun y hy => ?_,
    fun id h => ?_⟩, fun j ⟨r, k⟩ f => ?_, fun r hr => ?_,
    by have := L.sizes; simp only [grown, List.length_append, List.length_map, List.length_range, List.length_singleton]; omega⟩
  · have := run.2.2.1; simp only [grown, List.length_append, List.length_singleton]; omega
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨a₁, a₂, ρ, pl, B₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := L.batch b hb
      have ne : b ≠ sid := fun e => run.2.1 (e ▸ hb)
      refine ⟨a₁, by rw [update_of_ne ne]; exact a₂, ρ, pl, B₀, ?_, ?_, b₃, b₄, b₅, fun j h => sub (b₆ j h),
        fun o h => sub (b₇ o h), fun t a ha => ?_⟩
      · rw [grown_batch hb]; simp only [grown]; rw [List.getElem?_append_left (some_lt b₁)]; exact b₁
      · rw [grown_batch hb, app_batches (some_lt b₂)]; exact b₂
      · obtain ⟨r, hr, x, y⟩ := b₈ t a ha
        refine ⟨r, by rw [grown_attempt (attempt_mem L.names.2.2.2.2.2 hr), Option.mem_def, app_attempts (some_lt hr)]; exact hr,
          x, ?_⟩
        have := L.found r (List.mem_of_getElem? hr)
        rw [grown_nonce (nonce_mem L.names.2.2.2.2.1 (List.getElem?_eq_getElem (y ▸ this)))]; exact y
    · obtain rfl : b = sid := by simpa using hb
      have at' : (grown M roles b plan).batch b = M.batches.length := by
        simp [grown, Names.batch, List.idxOf_append_of_notMem run.2.1]
      refine ⟨run.1, by simpa using hk, roles, plan, B, by rw [at', ← L.count.1]; simp [grown],
        by simp [at', app, L.names.2.2.2.1], F.batch, run.2.2.2.1, run.2.2.2.2.1, fun j h => ?_,
        fun o h => sub (run.2.2.2.2.2 o h), fun t a ha => ?_⟩
      · exact List.mem_append_right _ (by simpa using h)
      · have lt := some_lt ha
        have nm : (b, t) ∉ M.attempts := fun x => run.2.1 (L.origin.2 _ x).1
        have ix : (grown M roles b plan).attempt (b, t) = st.attempts.length + t := by
          simp only [grown, Names.attempt]
          rw [List.idxOf_append_of_notMem nm, idxOf_range_map b lt, L.names.2.2.2.2.2]
        have lt' : t < rs.length := F.attempts.length_eq ▸ lt
        obtain ⟨x, y, -⟩ := (List.forall₂_iff_get.1 F.attempts).2 t lt' lt
        refine ⟨rs[t], by simp [ix, app, lt'], x, ?_⟩
        rw [← (List.getElem?_eq_some_iff.1 ha).2]; exact y
  · rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ (L.origin.1 y hy)
    · simp only [List.mem_map] at hy
      obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hy
      simp [grown]
  · rcases List.mem_append.1 h with h | h
    · exact ⟨List.mem_append_left _ (L.origin.2 id h).1, (L.origin.2 id h).2⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact ⟨by simp [grown], (List.mem_range.1 hj).trans_le few⟩
  · rcases find_app_back L.found f with f | ⟨hr, e⟩
    · exact L.roles j _ f
    · obtain ⟨x, -, k', hk', y⟩ := A.new L.names.2.1 hr
      obtain rfl : k' = k := Option.some.inj (hk'.symm.trans e)
      exact x ▸ y
  · rcases List.mem_append.1 hr with hr | hr
    · exact (L.found r hr).trans_le (by simp [app])
    · obtain ⟨-, -, k, hk', -⟩ := A.new L.names.2.1 hr
      exact some_lt hk'

section Oracles
variable {mac : Mac} {pair : Party → Bytes} {link : Bytes → Bytes} {key : Bytes} {bs : List BatchRec}
theorem oracles_batch (ne : sid ∉ M.batches) {b B₀} (h : st.batches[M.batch b]? = some B₀) (m : b ∈ M.batches) (k) :
    let O := oracles mac pair M link st
    let O' := oracles mac pair (grown M roles sid plan) (update link sid key) (app st bs ns rs)
    O'.chi k b = O.chi k b ∧ O'.keyMasks k b = O.keyMasks k b ∧ O'.link k b = O.link k b := by
  have e : (app st bs ns rs).batches[(grown M roles sid plan).batch b]? = st.batches[M.batch b]? := by
    rw [grown_batch m, app_batches (some_lt h)]
  have d : b ≠ sid := fun x => ne (x ▸ m)
  simp only [oracles, e, update_of_ne d, and_self]
theorem oracles_nonce {id : Name} {k₀} (h : st.nonces[M.nonce id]? = some k₀) (m : id ∈ M.nonces.map (·.1)) (k) :
    (oracles mac pair (grown M roles sid plan) (update link sid key) (app st bs ns rs)).nonce k id.1 id.2 =
      (oracles mac pair M link st).nonce k id.1 id.2 := by
  have e : (app st bs ns rs).nonces[(grown M roles sid plan).nonce (id.1, id.2)]? = st.nonces[M.nonce (id.1, id.2)]? := by
    rw [grown_nonce m, app_nonces (some_lt h)]
  simp only [oracles, e]
theorem oracles_attempt {b n r₀} (h : st.attempts[M.attempt (b, n)]? = some r₀) (m : (b, n) ∈ M.attempts) (k) :
    let O := oracles mac pair M link st
    let O' := oracles mac pair (grown M roles sid plan) (update link sid key) (app st bs ns rs)
    O'.attempt k b n = O.attempt k b n ∧ O'.eta k b n = O.eta k b n ∧ O'.etaKey k b n = O.etaKey k b n ∧
      O'.masks k b n = O.masks k b n := by
  have e : (app st bs ns rs).attempts[(grown M roles sid plan).attempt (b, n)]? = st.attempts[M.attempt (b, n)]? := by
    rw [grown_attempt m, app_attempts (some_lt h)]
  simp only [oracles, e, and_self]
end Oracles

end Refine.Nunatak.Code
