import Refine.Serac.Proof.Coordinator.Messages
import Refine.NunatakCores.Proof.Coordinator.Sums.Add
/-! # Sums over the blocks of a stage -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.NunatakCores (block)
open Refine.NunatakCores.Proof.Coord.Sums (map_loop ext_nats nats_get unpackQ_lt get_lt is_ok_spec)
variable {p : Profile} {S : ℕ}
abbrev Parts := Slice (Usize × Usize × U32)
/-- The sizes of the first b parts that j opens. -/
def before (size : Part → ℕ) (P : List Part) (b j : ℕ) : ℕ := (((P.take b).filter (·.2.2.testBit j)).map size).sum
theorem before_succ (size : Part → ℕ) {P : List Part} {b : ℕ} (j : ℕ) (hb : b < P.length) :
    before size P (b + 1) j = before size P b j + if P[b].2.2.testBit j then size P[b] else 0 := by
  unfold before
  rw [List.take_succ_eq_append_getElem hb, List.filter_append, List.map_append, List.sum_append]
  split <;> simp [*]
theorem before_le (size : Part → ℕ) (P : List Part) (b j : ℕ) : before size P b j ≤ ((P.filter (·.2.2.testBit j)).map size).sum :=
  (((List.take_sublist b P).filter _).map size).sum_le_sum (by simp)
theorem flat_length {β : Type} {size : Part → ℕ} {F : Part × ℕ → List β} (l : List (Part × ℕ)) (h : ∀ x ∈ l, (F x).length = size x.1) :
    (l.flatMap F).length = ((l.map (·.1)).map size).sum := by
  rw [List.length_flatMap, List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

/-- A loop over the parts, which rewrites the run of each part. -/
theorem walk_loop {α β : Type} (rd : α → β) (body : Span × Slice α × Usize × Usize → Result (ControlFlow (Span × Slice α × Usize × Usize) (Slice α)))
    (P : List Part) (size : Part → ℕ) (j : ℕ) (F F' : Part × ℕ → List β) (n : Usize) (s : Slice α) (hn : n.val = P.length)
    (h0 : s.val.map rd = P.zipIdx.flatMap F) (hF : ∀ x ∈ P.zipIdx, (F x).length = size x.1) (hF' : ∀ x ∈ P.zipIdx, (F' x).length = size x.1)
    (hs : ∀ (b : Usize) it it' (t : Slice α) (a o : Usize) (hb : b.val < P.length) A B, nextOf it = ok (some b, it') →
      a.val = before size P b.val j → o.val = ((P.take b.val).map size).sum → A.length = o.val → (F (P[b.val], b.val)).length = size P[b.val] →
      t.val.map rd = A ++ F (P[b.val], b.val) ++ B → body (it, t, a, o) ⦃ r => ∃ t' a' o', r = .cont (it', t', a', o') ∧
        a'.val = a.val + (if P[b.val].2.2.testBit j then size P[b.val] else 0) ∧ o'.val = o.val + size P[b.val] ∧
        t'.val.map rd = A ++ F' (P[b.val], b.val) ++ B ⦄)
    (hd : ∀ it it' t a o, nextOf it = ok (none, it') → body (it, t, a, o) ⦃ r => r = .done t ⦄) :
    loop body (⟨0#usize, n⟩, s, 0#usize, 0#usize) ⦃ r => r.val.map rd = P.zipIdx.flatMap F' ⦄ := by
  refine index_loop _ (fun k (x : Slice α × Usize × Usize) => x.2.1.val = before size P k j ∧ x.2.2.val = ((P.take k).map size).sum ∧
    x.1.val.map rd = (P.zipIdx.take k).flatMap F' ++ (P.zipIdx.drop k).flatMap F) _ _ _ _ (by simp) ⟨by simp [before], by simp, by simpa using h0⟩ ?_ ?_
  · rintro b it it' ⟨t, a, o⟩ hb e ⟨h1, h2, h3⟩
    have hb : b.val < P.length := by omega
    have hz : b.val < P.zipIdx.length := by simpa using hb
    have ez : P.zipIdx[b.val] = (P[b.val], b.val) := by simp
    dsimp only at h1 h2 h3
    rw [List.drop_eq_getElem_cons hz, List.flatMap_cons, ez, ← List.append_assoc] at h3
    refine spec_mono (hs b it it' t a o hb _ _ e h1 h2 ?_ (hF _ (ez ▸ List.getElem_mem hz)) h3) ?_
    · rw [flat_length _ fun x m => hF' x (List.mem_of_mem_take m), h2, List.map_take, List.zipIdx_map_fst]
    rintro _ ⟨t', a', o', rfl, e1, e2, e3⟩
    refine ⟨_, rfl, by rw [before_succ size j hb, ← h1]; exact e1, by rw [sum_succ size P hb, ← h2]; exact e2, ?_⟩
    rw [List.take_succ_eq_append_getElem hz, List.flatMap_append, ez]
    simpa using e3
  · rintro it it' ⟨t, a, o⟩ e ⟨-, -, h3⟩
    refine spec_mono (hd it it' t a o e) fun _ h => ⟨_, h, ?_⟩
    dsimp only at h3
    rw [h3, hn, List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]; simp
theorem mid_slice {α β : Type} (rd : α → β) {t : List α} {A M B : List β} {o n : ℕ} (h : t.map rd = A ++ M ++ B) (ha : A.length = o)
    (hm : M.length = n) : o + n ≤ t.length ∧ (t.slice o (o + n)).map rd = M ∧
      ∀ u : List α, u.length = n → (t.setSlice! o u).map rd = A ++ u.map rd ++ B := by
  have l := congrArg List.length h
  simp only [List.length_map, List.length_append] at l
  refine ⟨by omega, ?_, fun u hu => ?_⟩
  · simp [List.slice, List.map_take, List.map_drop, h, ← ha, ← hm]
  · simp only [List.setSlice!, List.map_append, List.map_take, List.map_drop, h, hu, l]
    rw [show min n (A.length + M.length + B.length - o) = n by omega, List.take_of_length_le (l := u.map rd) (by simp [hu])]
    simp [← ha, ← hm]
theorem bit_iff {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b = 1#u32 ↔ U.val.testBit j = true := by
  have := Batch.Proof.bit_one ha hb
  rw [UScalar.eq_equiv, this]; cases U.val.testBit j <;> simp

theorem opens_spec (parts : Parts) (j : Usize) (h : Row p) (hp : parts.val.map part = blocks p S) (hj : j.val < 32) :
    coordinator.opens parts j ⦃ r => r.val = opened (blocks p S) j.val ⦄ := by
  unfold coordinator.opens coordinator.opens_loop
  have := @usize_big
  have := h.cores.block_eq
  have top := opened_le (S := S) h j.val
  have hlen : parts.val.length = (blocks p S).length := by simpa using congrArg List.length hp
  refine index_loop _ (fun k (s : Usize) => s.val = before (·.2.1) (blocks p S) k j.val) _ _ _ _ (by simp) (by simp [before]) ?_ ?_
  · intro b it it' s hb e hs
    have hb : b.val < parts.val.length := by simpa using hb
    have eb : (blocks p S)[b.val] = part parts.val[b.val] := by simp [← hp]
    have e1 := before_succ (·.2.1) j.val (hlen ▸ hb)
    have l1 : _ ≤ opened (blocks p S) j.val := before_le (·.2.1) (blocks p S) (b.val + 1) j.val
    simp only [coordinator.opens_loop.body, e, bind_tc_ok]
    step as ⟨x, y, o, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have bit := Batch.Proof.bit_one hi2 hi3
    step as ⟨i4, hi4⟩
    step as ⟨x', y', o', hx'⟩
    obtain ⟨-, rfl, -⟩ : x' = x ∧ y' = y ∧ o' = o := by simpa using hx'.trans hx.symm
    rw [eb, ← hx] at e1
    have e4 : i4.val * y'.val = if (part (x, y', o)).2.2.testBit j.val then (part (x, y', o)).2.1 else 0 := by
      have : i4.val = i3.val := by rw [hi4]; scalar_tac
      rw [this, bit]; by_cases c : o.val.testBit j.val <;> simp [part, c]
    rw [← e4] at e1
    step as ⟨i5, hi5⟩
    step as ⟨u, hu⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' s e hs
    simp only [coordinator.opens_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hs, before, show parts.len.val = (blocks p S).length by simpa using hlen, List.take_length]; rfl⟩

/-! ## The top -/
theorem xor_spec (s t : Slice U8) (h : s.val.length = t.val.length) :
    coordinator.xor s t ⦃ r => r.val.length = s.val.length ∧ bytes r.val = xorBytes (bytes s.val) (bytes t.val) ⦄ := by
  unfold coordinator.xor coordinator.xor_loop
  refine spec_mono (map_loop (·.val) _ (fun k (x : U8) => x.val = (s.val[k]!).val ^^^ (t.val[k]!).val) _ s (by simp) ?_ ?_) ?_
  · intro k it it' x hk e h0 h3
    have hk : k.val < s.val.length := by simpa using hk
    have h0 : x.val.length = s.val.length := by simpa using h0
    simp only [coordinator.xor_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    step as ⟨d, ed⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine ⟨_, y, rfl, by rw [ez]; simp, ?_⟩
    rw [ey, UScalar.val_xor, ← h3, ed, ec, getElem!_pos x.val _ (by omega), getElem!_pos t.val _ (by omega)]
  · intro it it' x e; simp [coordinator.xor_loop.body, e]
  · rintro r ⟨h3, h4⟩
    have h3 : r.val.length = s.val.length := by simpa using h3
    refine ⟨h3, List.ext_getElem (by simp [xorBytes]; omega) fun k k1 k2 => Fin.ext ?_⟩
    have k1 : k < s.val.length := by simpa [h3] using k1
    have := h4 k (by simpa using k1)
    rw [getElem!_pos r.val _ (by omega), getElem!_pos s.val _ (by omega), getElem!_pos t.val _ (by omega)] at this
    have lt : (r.val[k]'(by omega)).val < 256 := by scalar_tac
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt lt).symm

theorem add_top_spec (W : Words64) (top : Slice U8) (L : view.Limits) (parts : Parts) (j : Usize) (a : Slice U8) (F : Part × ℕ → Bytes)
    (h : Row p) (hL : IsLimits L p) (hp : parts.val.map part = blocks p S) (hj : j.val < 32)
    (ha : bare p (blocks p S) 0 j.val ≤ a.val.length) (h0 : bytes top.val = (blocks p S).zipIdx.flatMap F)
    (hF : ∀ x ∈ (blocks p S).zipIdx, (F x).length = topBytes p x.1) :
    coordinator.add_top top L parts j a ⦃ r => bytes r.val = (blocks p S).zipIdx.flatMap fun x => if x.1.2.2.testBit j.val then
      xorBytes (F x) (((bytes a.val).drop (offset p S (topBytes p) x.2 j.val)).take (topBytes p x.1)) else F x ⦄ := by
  unfold coordinator.add_top coordinator.add_top_loop
  have hlen : parts.val.length = (blocks p S).length := by simpa using congrArg List.length hp
  have room (b : ℕ) (hb : b < (blocks p S).length) (c : (blocks p S)[b].2.2.testBit j.val) :
      before (topBytes p) (blocks p S) b j.val + topBytes p (blocks p S)[b] ≤ a.val.length := by
    have := before_succ (topBytes p) j.val hb
    have := before_le (topBytes p) (blocks p S) (b + 1) j.val
    simp only [bare, if_true] at ha
    rw [if_pos c] at *; omega
  refine walk_loop byte _ (blocks p S) (topBytes p) j.val F _ _ top (by simpa using hlen) h0 hF (fun x m => ?_) ?_ ?_
  · obtain ⟨hb, e⟩ := List.mem_zipIdx' m
    split
    · rename_i c
      have := room x.2 hb (e ▸ c)
      simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, bytes_length, hF x m, offset]
      unfold before at this; rw [← e] at this; omega
    · exact hF x m
  · intro b it it' t i o hb A B e hi ho hA hM ht
    have hb' : b.val < parts.val.length := hlen ▸ hb
    have eb : (blocks p S)[b.val] = part parts.val[b.val] := by simp [← hp]
    obtain ⟨m1, m2, m3⟩ := mid_slice byte ht hA hM
    have := t.property
    have := a.property
    simp only [coordinator.add_top_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    refine spec_bind (top_bytes_spec W z h hL (hz ▸ (part_at h hp hb').2)) fun n hn => ?_
    rw [hz, ← eb] at hn
    step as ⟨x, y, u, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have bit : i3 = 1#u32 ↔ (blocks p S)[b.val].2.2.testBit j.val = true := by rw [eb, ← hx]; exact bit_iff hi2 hi3
    split <;> rename_i c
    · have c' := bit.1 c
      have := room b.val hb c'
      step as ⟨i4, hi4⟩
      step as ⟨s, s1, s2, s3⟩
      obtain ⟨s, back⟩ := s
      dsimp only at s1 s2 s3 ⊢
      step as ⟨i5, hi5⟩
      step as ⟨w, w1, w2⟩
      step with xor_spec s w (by simp only [Slice.length] at s2 w2; omega) as ⟨r, r1, r2⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      refine ⟨_, _, _, rfl, by rw [if_pos c']; omega, by omega, ?_⟩
      rw [s3, Slice.setSlice!_val, m3 r.val (by simp only [Slice.length] at s2; omega), if_pos c']
      show _ ++ bytes r.val ++ _ = _
      rw [r2, s1, w1, hi4, hi5, hn, show bytes _ = _ from m2, List.slice, bytes_take, bytes_drop, hi, Nat.add_sub_cancel_left]; rfl
    · have c' := mt bit.2 c
      step as ⟨i7, hi7⟩
      exact ⟨_, _, _, rfl, by rw [if_neg c']; rfl, by omega, by rw [if_neg c']; exact ht⟩
  · intro it it' t i o e; simp [coordinator.add_top_loop.body, e]

theorem zip_succ {α β : Type} {a : List α} {b : List β} {k : ℕ} (ha : k < a.length) (hb : k < b.length) :
    (a.zip b).take (k + 1) = (a.zip b).take k ++ [(a[k], b[k])] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
/-- The signers and their answers, with the lengths g. -/
structure Heard (S : ℕ) (g : ℕ → ℕ) (signers : Slice Usize) (answers : Messages) : Prop where
  who : nats signers.val = listed S
  small : ∀ j ∈ signers.val, j.val < 32
  sizes : (strings answers.val).map List.length = (listed S).map g
theorem Heard.count {g signers answers} (h : Heard S g signers answers) :
    answers.val.length = (listed S).length ∧ signers.val.length = (listed S).length :=
  ⟨by simpa [strings] using congrArg List.length h.sizes, by simpa using congrArg List.length h.who⟩
theorem Heard.at {g signers answers} (h : Heard S g signers answers) {k : ℕ} (hk : k < answers.val.length) :
    ∃ h1 : k < signers.val.length, signers.val[k].val < 32 ∧ answers.val[k].val.length = g signers.val[k].val ∧
      ((listed S).zip (strings answers.val)).take (k + 1) =
        ((listed S).zip (strings answers.val)).take k ++ [(signers.val[k].val, bytes answers.val[k].val)] := by
  obtain ⟨c1, c2⟩ := h.count
  have e : (listed S)[k]'(by omega) = (signers.val[k]'(by omega)).val := by simp [← h.who, nats]
  refine ⟨by omega, h.small _ (List.getElem_mem _), ?_, ?_⟩
  · have := congrArg (·[k]?) h.sizes
    simpa [strings, hk, c1 ▸ hk, e] using this
  · rw [zip_succ (by omega) (by simpa [strings] using hk), e]; simp [strings]
theorem heard_all (answers : Messages) :
    ((listed S).zip (strings answers.val)).take answers.len.val = (listed S).zip (strings answers.val) :=
  List.take_of_length_le (by simp [strings])

theorem tops_spec (W : Words64) (L : view.Limits) (parts : Parts) (signers : Slice Usize) (answers : Messages) (h : Row p) (hL : IsLimits L p)
    (hp : parts.val.map part = blocks p S) (ha : Heard S (bare p (blocks p S) 0) signers answers) :
    coordinator.tops L parts signers answers ⦃ r => bytes r.val = topReply p S (strings answers.val) ∧ r.val.length ≤ 2 ^ 13 ⦄ := by
  unfold coordinator.tops coordinator.tops_loop
  refine spec_bind (reply_bytes_spec W parts _ h hL hp) fun n hn => ?_
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨v, hv, _⟩
  let G (k : ℕ) (x : Part × ℕ) : Bytes := ((((listed S).zip (strings answers.val)).take k).filter (x.1.2.2.testBit ·.1)).foldl
    (fun s a => xorBytes s ((a.2.drop (offset p S (topBytes p) x.2 a.1)).take (topBytes p x.1))) (.replicate (topBytes p x.1) 0)
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => bytes s.val = (blocks p S).zipIdx.flatMap (G k) ∧
    ∀ x ∈ (blocks p S).zipIdx, (G k x).length = topBytes p x.1) _ _ _ _ (by simp) ⟨?_, by simp [G]⟩ ?_ ?_
  · have (l : List (Part × ℕ)) : l.flatMap (G 0) = List.replicate ((l.map (·.1)).map (topBytes p)).sum 0 := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.flatMap_cons, ih]; simp [G]
    rw [show (0#usize : Usize).val = 0 from rfl, this, List.zipIdx_map_fst, hv, hn]; simp [bytes, byte, replyBytes]
  · rintro k it it' s hk e ⟨h1, h2⟩
    obtain ⟨k1, k2, k3, k4⟩ := ha.at (k := k.val) (by simpa using hk)
    have hk : k.val < answers.val.length := by simpa using hk
    simp only [coordinator.tops_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨j, hj⟩
    step as ⟨a, ea⟩
    subst hj ea
    refine spec_bind (add_top_spec W s.slice L parts _ _ (G k.val) h hL hp k2 (by rw [deref_val, k3]) h1 h2) fun r hr => (spec_ok _).2 ?_
    have step (x : Part × ℕ) : G (k.val + 1) x = if x.1.2.2.testBit signers.val[k.val].val then xorBytes (G k.val x)
        (((bytes answers.val[k.val].val).drop (offset p S (topBytes p) x.2 signers.val[k.val].val)).take (topBytes p x.1)) else G k.val x := by
      simp only [G, k4, List.filter_append, List.foldl_append]
      split <;> simp [*]
    refine ⟨_, rfl, by rw [funext step]; simpa using hr, fun x m => ?_⟩
    obtain ⟨hb, ex⟩ := List.mem_zipIdx' m
    rw [step]
    split
    · rename_i c
      have b1 := before_succ (topBytes p) signers.val[k.val].val hb
      have b2 := before_le (topBytes p) (blocks p S) (x.2 + 1) signers.val[k.val].val
      rw [← ex, if_pos c] at b1
      simp only [bare, if_true] at k3
      simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, bytes_length, h2 x m]
      show min _ (min _ (_ - before ..)) = _
      omega
    · exact h2 x m
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.tops_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [h1]; simp only [G, heard_all]; rfl, ?_⟩
    rw [← bytes_length, h1, flat_length _ h2, List.zipIdx_map_fst]
    have := (tops_le (S := S) h).2
    omega

/-! ## A stage -/
theorem add_spec (s t : Slice U32) (h : s.val.length = t.val.length) (hs : ∀ x ∈ nats s.val, x < q) (ht : ∀ x ∈ nats t.val, x < q) :
    coordinator.add s t ⦃ r => nats r.val = (List.range s.val.length).map fun l => ((nats s.val)[l]! + (nats t.val)[l]!) % q ⦄ := by
  unfold coordinator.add coordinator.add_loop
  refine spec_mono (map_loop (·.val) _ (fun j (x : U32) => x.val = ((nats s.val)[j]! + (nats t.val)[j]!) % q) _ s (by simp) ?_ ?_) ?_
  · intro i it it' x hi e h0 h1
    have hi : i.val < s.val.length := by simpa using hi
    have h0 : x.val.length = s.val.length := by simpa using h0
    simp only [coordinator.add_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    have ea : a.val = (nats s.val)[i.val]! := by rw [nats_get, ← h1, ha, getElem!_pos x.val _ (by omega)]
    have ec : c.val = (nats t.val)[i.val]! := by rw [nats_get, hc, getElem!_pos t.val _ (by omega)]
    have la : a.val < q := by rw [ea, getElem!_pos _ _ (by simpa)]; exact hs _ (List.getElem_mem _)
    have lc : c.val < q := by rw [hc]; exact get_lt ht _
    step with Mldsa.add_spec a c la lc as ⟨y, y1, y2⟩
    step as ⟨z, hz⟩
    refine ⟨_, y, rfl, by rw [hz]; simp, ?_⟩
    rw [← ea, ← ec, ← Nat.mod_eq_of_lt y1]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact y2)
  · intro it it' x e; simp [coordinator.add_loop.body, e]
  · rintro r ⟨h1, h2⟩
    exact ext_nats (by simpa using h1) fun j hj => h2 j (by simpa using hj)

/-- The runs after the values v of signer j are added. -/
def plus (p : Profile) (S j : ℕ) (v : List ℕ) (F : Part × ℕ → List ℕ) (x : Part × ℕ) : List ℕ :=
  if x.1.2.2.testBit j then (List.range x.1.2.1).map fun l => ((F x)[l]! + v[offset p S (·.2.1) x.2 j + l]!) % q else F x
theorem add_blocks_spec (W : Words64) (sums : Slice U32) (parts : Parts) (j : Usize) (a : Slice U8) (F : Part × ℕ → List ℕ)
    (h : Row p) (hp : parts.val.map part = blocks p S) (hj : j.val < 32) (ha : stageEnd p S j.val ≤ a.val.length)
    (h0 : nats sums.val = (blocks p S).zipIdx.flatMap F) (hF : ∀ x ∈ (blocks p S).zipIdx, (F x).length = x.1.2.1 ∧ ∀ y ∈ F x, y < q) :
    coordinator.add_blocks sums parts j a ⦃ r s => match unpackQ (opened (blocks p S) j.val) ((bytes a.val).take (stageEnd p S j.val)) with
      | some v => r = .Ok () ∧ nats s.val = (blocks p S).zipIdx.flatMap (plus p S j.val v F)
      | none => r = .Err .Malformed ∧ s = sums ⦄ := by
  unfold coordinator.add_blocks
  have hlen : parts.val.length = (blocks p S).length := by simpa using congrArg List.length hp
  have := h.cores.block_eq
  have := opened_le (S := S) h j.val
  refine spec_bind (opens_spec parts j h hp hj) fun n hn => spec_bind (bytes_spec W n _ (by omega) (by simp)) fun m hm => ?_
  have hm : m.val = stageEnd p S j.val := by rw [hm, hn]; rfl
  step as ⟨b, eb⟩
  step with take_residues_spec W as ⟨r, hr⟩
  rw [hn, eb, hm, List.slice, List.drop_zero, Nat.sub_zero, bytes_take] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e]
  have hv : nats v.val = l := hv
  have vl : v.val.length = opened (blocks p S) j.val := by rw [← Take.unpackQ_length e, ← hv, nats_length]
  unfold coordinator.add_blocks_loop
  refine spec_bind (walk_loop (fun x : U32 => x.val) _ (blocks p S) (·.2.1) j.val F (plus p S j.val l F) _ sums (by simpa using hlen) h0
    (fun x m => (hF x m).1) (fun x m => ?_) ?_ ?_) fun s hs => (spec_ok _).2 ⟨rfl, hs⟩
  · unfold plus; split
    · simp
    · exact (hF x m).1
  · intro b it it' t i o hb A B e' hi ho hA hM ht
    have hb' : b.val < parts.val.length := hlen ▸ hb
    have eb : (blocks p S)[b.val] = part parts.val[b.val] := by simp [← hp]
    obtain ⟨m1, m2, m3⟩ := mid_slice (fun x : U32 => x.val) ht hA hM
    have := t.property
    have := v.property
    simp only [coordinator.add_blocks_loop.body, e', bind_tc_ok]
    step as ⟨x', n', u', hx'⟩
    step as ⟨x, y, u, hx⟩
    have hn' : n'.val = (blocks p S)[b.val].2.1 := by rw [eb, ← hx']; rfl
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have bit : i3 = 1#u32 ↔ (blocks p S)[b.val].2.2.testBit j.val = true := by rw [eb, ← hx]; exact bit_iff hi2 hi3
    split <;> rename_i c
    · have c' := bit.1 c
      have b1 := before_succ (·.2.1) j.val hb
      have b2 : _ ≤ opened (blocks p S) j.val := before_le (·.2.1) (blocks p S) (b.val + 1) j.val
      rw [if_pos c'] at b1
      step as ⟨i4, hi4⟩
      step as ⟨s, s1, s2, s3⟩
      obtain ⟨s, back⟩ := s
      dsimp only at s1 s2 s3 ⊢
      step as ⟨i5, hi5⟩
      step as ⟨w, w1, w2⟩
      have es : nats s.val = F ((blocks p S)[b.val], b.val) := by rw [s1, hi4, hn']; exact m2
      have ew : nats w.val = (l.drop i.val).take n'.val := by
        rw [w1, hi5, ← hv]; simp [List.slice, nats, List.map_take, List.map_drop]
      have ls : s.val.length = n'.val := by simp only [Slice.length] at s2; omega
      step with add_spec s w (by simp only [Slice.length] at w2; omega) (es ▸ (hF _ (List.mem_zipIdx_iff_getElem?.2 (by simp [hb]))).2)
        (fun y hy => unpackQ_lt e y (List.mem_of_mem_drop (List.mem_of_mem_take (ew ▸ hy)))) as ⟨r, r1⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      refine ⟨_, _, _, rfl, by rw [if_pos c']; omega, by omega, ?_⟩
      rw [s3, Slice.setSlice!_val, m3 r.val (by rw [← nats_length, r1]; simp; omega), plus, if_pos c']
      show _ ++ nats r.val ++ _ = _
      rw [r1, es, ew, ls, hn']
      congr 2
      refine List.map_congr_left fun z hz => ?_
      have hz := List.mem_range.1 hz
      rw [show offset p S (·.2.1) b.val j.val = i.val from hi.symm]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hz]
    · have c' := mt bit.2 c
      step as ⟨i7, hi7⟩
      exact ⟨_, _, _, rfl, by rw [if_neg c']; rfl, by omega, by rw [plus, if_neg c']; exact ht⟩
  · intro it it' t i o e; simp [coordinator.add_blocks_loop.body, e]

theorem blocks_spec (W : Words64) (parts : Parts) (signers : Slice Usize) (answers : Messages) (n : Usize) (g : ℕ → ℕ) (h : Row p)
    (hp : parts.val.map part = blocks p S) (ha : Heard S g signers answers) (hg : ∀ j, stageEnd p S j ≤ g j) (hn : n.val = block p.cores) :
    coordinator.blocks parts signers answers n ⦃ r => Matches (fun v b => bytes v.val = b ∧ v.val.length ≤ 4416) r
      (orElse .Malformed (stageReply p S (strings answers.val))) ⦄ := by
  unfold coordinator.blocks coordinator.blocks_loop
  have := h.cores.block_eq
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl as ⟨v, hv, _⟩
  let H (all : List (ℕ × List ℕ)) (x : Part × ℕ) : List ℕ := (List.range x.1.2.1).map fun l =>
    ((all.filter (x.1.2.2.testBit ·.1)).map fun a => a.2[offset p S (·.2.1) x.2 a.1 + l]!).sum % q
  let rd (a : ℕ × Bytes) := (unpackQ (opened (blocks p S) a.1) (a.2.take (stageEnd p S a.1))).map (a.1, ·)
  let I (k : ℕ) (s : alloc.vec.Vec U32 × Bool) : Prop := ∃ F : Part × ℕ → List ℕ, nats s.1.val = (blocks p S).zipIdx.flatMap F ∧
    (∀ x ∈ (blocks p S).zipIdx, (F x).length = x.1.2.1 ∧ ∀ y ∈ F x, y < q) ∧
    match (((listed S).zip (strings answers.val)).take k).mapM rd with
    | some all => s.2 = true ∧ F = H all
    | none => s.2 = false
  refine spec_bind (index_loop _ I (I answers.len.val) _ _ _ (by simp) ⟨H [], ?_, ?_, by simp⟩ ?_ ?_) ?_
  · have (l : List (Part × ℕ)) : l.flatMap (H []) = List.replicate ((l.map (·.1)).map (·.2.1)).sum 0 := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.flatMap_cons, ih]; simp [H]
    rw [this, List.zipIdx_map_fst, blocks_sum h, hv, hn]; simp [nats]
  · simp [H]
  · rintro k it it' ⟨s, good⟩ hk e ⟨F, h1, h2, h3⟩
    obtain ⟨k1, k2, k3, k4⟩ := ha.at (k := k.val) (by simpa using hk)
    have hk : k.val < answers.val.length := by simpa using hk
    simp only [coordinator.blocks_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨j, hj⟩
    step as ⟨a, ea⟩
    subst hj ea
    refine spec_bind (add_blocks_spec W s.slice parts _ _ F h hp k2 (by rw [deref_val, k3]; exact hg _) h1 h2) ?_
    rintro ⟨r, s'⟩ hr
    step with is_ok_spec as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    simp only [deref_val] at hr
    simp only [I, k4, List.mapM_append, List.mapM_cons, List.mapM_nil, rd] at h3 ⊢
    split at hr <;> rename_i er <;> obtain ⟨rfl, hr⟩ := hr
    · rename_i l
      refine ⟨_, hr, fun x m => ?_, ?_⟩
      · unfold plus; split
        · refine ⟨by simp, fun y hy => ?_⟩
          obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
          exact Nat.mod_lt _ (by norm_num)
        · exact h2 x m
      · rw [er, hc.2 rfl]
        split at h3 <;> rename_i e3 <;> rw [e3]
        · obtain ⟨rfl, rfl⟩ := h3
          refine ⟨rfl, funext fun x => ?_⟩
          simp only [plus, H, List.filter_append]
          split <;> rename_i d
          · refine List.map_congr_left fun z hz => ?_
            simp [d, List.mem_range.1 hz]
          · simp [d]
        · simp [h3]
    · have : c = false := by cases c <;> simp_all
      subst hr
      refine ⟨F, h1, h2, ?_⟩
      rw [er, this]
      split at h3 <;> rename_i e3 <;> simp [e3]
  · rintro it it' ⟨s, good⟩ e hI
    simp only [coordinator.blocks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨s, good⟩ ⟨F, h1, h2, h3⟩
    dsimp only at h1 h3 ⊢
    have sl : s.val.length = block p.cores := by
      rw [← nats_length, h1, flat_length (size := (·.2.1)) _ fun x m => (h2 x m).1, List.zipIdx_map_fst, blocks_sum h]
    step with put_values_spec W (alloc.vec.Vec.new U8) s.deref 23#usize (by simp) (by rw [deref_val]; omega) (by simp) (fun y hy => by
      have : y.val ∈ nats s.val := List.mem_map.2 ⟨y, deref_val s ▸ hy, rfl⟩
      obtain ⟨x, m, z⟩ := List.mem_flatMap.1 (h1 ▸ this)
      exact ((h2 x m).2 _ z).trans (by show _ < 2 ^ 23; norm_num)) as ⟨o, ho⟩
    have ho : bytes o.val = pack 23 (nats s.val) := by rw [ho, deref_val]; simp
    rw [heard_all] at h3
    unfold stageReply
    split at h3 <;> rename_i e3
    · obtain ⟨rfl, rfl⟩ := h3
      refine (spec_ok _).2 (Take.accept (congrArg (Option.map _) e3) ⟨ho.trans (congrArg _ h1), ?_⟩)
      rw [← bytes_length, ho]; simp [pack, sl]; omega
    · subst h3
      exact (spec_ok _).2 (Take.refuse (congrArg (Option.map _) e3))

end Refine.Serac.Proof.Coord
