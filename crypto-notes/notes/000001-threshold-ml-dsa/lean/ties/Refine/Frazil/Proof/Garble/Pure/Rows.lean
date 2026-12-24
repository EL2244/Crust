import Refine.Frazil.Proof.Garble.Send
/-! # Pads and covers come off -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
variable {p : Profile}

/-- Byte k as an element of K, where sums of bytes are sums. -/
def byteK (b : Bytes) (k : ℕ) : K := digits gen (b[k]!).val
def tapeK (t : Tape) (k : ℕ) : K := digits gen (t k).val
theorem byteK_ext {a b : Bytes} (h : a.length = b.length) (e : ∀ k < a.length, byteK a k = byteK b k) : a = b :=
  List.ext_getElem h fun k h1 h2 => Fin.ext (digits_gen_inj (a[k].isLt.trans (by norm_num)) (b[k].isLt.trans (by norm_num)) (by
    simpa [byteK, h1, h2] using e k h1))
theorem byteK_xor {a b : Bytes} {k : ℕ} (ha : k < a.length) (hb : k < b.length) : byteK (xorBytes a b) k = byteK a k + byteK b k := by
  rw [byteK, byteK, byteK, ← digits_xor, getElem!_pos _ k (by simp [ha, hb]), getElem!_pos a k ha, getElem!_pos b k hb]
  simp only [xorBytes, List.getElem_zipWith, xor_byte]
theorem byteK_under (t : Tape) {a : Bytes} {k : ℕ} (h : k < a.length) : byteK (under t a) k = byteK a k + tapeK t k := by
  rw [under, byteK_xor h (by simpa)]
  simp [byteK, tapeK, Refine.Mldsa.read, h]
theorem byteK_chunk {n i k : ℕ} (b : Bytes) (h : k < n) : byteK (chunk n b i) k = byteK b (n * i + k) := by
  simp [byteK, chunk, List.getElem!_eq_getElem?_getD, h]
theorem fold_under {α : Type} (t : α → Tape) (l : List α) (a : Bytes) : (l.foldl (fun r y => under (t y) r) a).length = a.length ∧
    ∀ k < a.length, byteK (l.foldl (fun r y => under (t y) r) a) k = byteK a k + (l.map fun y => tapeK (t y) k).sum := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (under (t y) a)
    exact ⟨by simpa using h1, fun k hk => by rw [List.foldl_cons, h2 k (by simpa), byteK_under _ hk, List.map_cons, List.sum_cons, add_assoc]⟩
theorem fold_xor {α : Type} (f : α → Bytes) (l : List α) (a : Bytes) (h : ∀ y ∈ l, (f y).length = a.length) :
    (l.foldl (fun r y => xorBytes r (f y)) a).length = a.length ∧
    ∀ k < a.length, byteK (l.foldl (fun r y => xorBytes r (f y)) a) k = byteK a k + (l.map fun y => byteK (f y) k).sum := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    have := h y (by simp)
    obtain ⟨h1, h2⟩ := ih (xorBytes a (f y)) fun z hz => by simp [this, h z (by simp [hz])]
    exact ⟨by simpa [this] using h1, fun k hk => by
      rw [List.foldl_cons, h2 k (by simpa [this]), byteK_xor hk (by omega), List.map_cons, List.sum_cons, add_assoc]⟩
theorem sum_rising (U : ℕ) (f : ℕ → K) : ((rising U).map f).sum = ∑ j ∈ members U, f j := by
  rw [← rising_toFinset, List.sum_toFinset _ (rising_nodup U)]
/-- Pads that both ends add drop out. -/
theorem pairs_cancel (s : Finset ℕ) (f : ℕ → ℕ → K) (h : ∀ j ∈ s, ∀ l ∈ s, f j l = f l j) : ∑ j ∈ s, ∑ l ∈ s.erase j, f j l = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun y _ => ⟨y.2, y.1⟩) (fun y hy => ?_) (fun y hy _ e => ?_) (fun y hy => ?_) fun _ _ => rfl <;>
    simp only [Finset.mem_sigma, Finset.mem_erase] at hy ⊢
  · rw [h _ hy.1 _ hy.2.2]; exact CharTwo.add_self_eq_zero _
  · exact hy.2.1 (congrArg Sigma.fst e)
  · exact ⟨hy.2.2, hy.2.1.symm, hy.1⟩

theorem rowsOpen_holds : RowsOpen := by
  intro p h x parts keys τ a nm L i hi hx e hk
  unfold keepParts at e
  dsimp only at e
  split at e
  case isFalse => cases e
  rename_i c
  obtain rfl := Except.ok.inj e
  obtain ⟨g1, g2, g3, g4⟩ := h.garblers τ a
  have := h.sizes
  set n := 32 * (late p + 1) with hn
  have wide : n * (i + 1) ≤ rowBytes p := by rw [rowBytes, Nat.mul_right_comm 32 (cells p)]; exact Nat.mul_le_mul_left _ hi
  have wide' : n * (i + 1) = n * i + n := Nat.mul_succ ..
  let key (g : ℕ) : Bytes := (((x g).ownTables a).getD default).2[i]!
  have ek : keys = (rising (garblers p τ a)).map key := by
    dsimp only at hk
    generalize rising (garblers p τ a) = l at hk
    induction hk with
    | nil => rfl
    | cons a _ ih => obtain ⟨T, e, t⟩ := a; simp [key, Option.mem_def.1 e, t, ih]
  let pad (j l k : ℕ) : K := tapeK (prf (x j).layer[l]! "frazil/rows" (nm ++ le 1 (min j l) ++ le 1 (max j l))) k
  let cov (g k : ℕ) : K := tapeK (hashOn nm "frazil/cover" g i 0 (key g)) k
  have each : ∀ j ∈ rising (rowPanel p τ a), let y := parts[j]!.drop (if (garblers p τ a).testBit j then garbledBytes p else 0)
      y.length = rowBytes p ∧ ((x j).terms a).length = rowBytes p ∧ ∀ k < n, byteK y (n * i + k) = byteK ((x j).terms a) (n * i + k) +
        ∑ l ∈ (members (rowPanel p τ a)).erase j, pad j l (n * i + k) + if (garblers p τ a).testBit j then cov j k else 0 := fun j hj => by
    have jn := rising_lt g3 hj
    obtain ⟨e1, e2, e3, e4, e5, -, e6, e7⟩ := hx j jn
    have lr : ((x j).rows a).length = rowBytes p := e1 ▸ rows_length (x j) (e1 ▸ h) (by rw [e1, e2]; exact e6) e7
    obtain ⟨f1, f2⟩ := fold_under (fun l => prf (x j).layer[l]! "frazil/rows" (nm ++ le 1 (min j l) ++ le 1 (max j l)))
      ((rising (rowPanel p τ a)).erase j) ((x j).terms a)
    have er : (x j).rows a = ((rising (rowPanel p τ a)).erase j).foldl (fun r l =>
        under (prf (x j).layer[l]! "frazil/rows" (nm ++ le 1 (min j l) ++ le 1 (max j l))) r) ((x j).terms a) := by
      rw [Garbling.rows, Garbling.panel, e1, e2, e3, e4]
    rw [← er] at f1 f2
    have f3 : ∀ k < n, byteK ((x j).rows a) (n * i + k) =
        byteK ((x j).terms a) (n * i + k) + ∑ l ∈ (members (rowPanel p τ a)).erase j, pad j l (n * i + k) := fun k hk => by
      rw [f2 _ (by omega), ← rising_toFinset, ← List.sum_toFinset _ ((rising_nodup _).erase j)]
      congr 2
      ext l; simp [(rising_nodup _).mem_erase_iff]
    have lj := c.2 j jn
    rw [garbleBytes, if_pos (mem_rising.1 hj).2] at lj
    refine ⟨by rw [List.length_drop, lj, Nat.add_sub_cancel_left], by omega, fun k hk => ?_⟩
    rw [List.getElem?_eq_getElem (by omega), ← getElem!_pos parts j (by omega), Garbling.sent, Garbling.garblers, Garbling.panel, e1, e2, e3, e4] at e5
    split at e5 <;> rename_i d
    · obtain ⟨⟨T, ks⟩, t1, t2⟩ := Option.map_eq_some_iff.1 e5
      obtain ⟨s1, s2, -⟩ := tables_sizes (e1 ▸ h) t1
      have l0 := bundle_len (x j) a 0 (by rw [e1, e2]; exact jn)
      have l1 := bundle_len (x j) a 1 (by rw [e1, e2]; exact jn)
      rw [e1] at s1 s2 l0 l1
      have cf := chunk_flatMap (n := n) (fun k : Bytes × ℕ => coverRow nm j k.2 k.1 (chunk n ((x j).rows a) k.2)) [] ks.zipIdx i (by simp; omega)
        fun z hz => by
          have := (List.mem_zipIdx hz).2.1
          rw [coverRow, under_len, chunk_len]
          rw [lr, rowBytes, Nat.mul_right_comm 32 (cells p)]
          exact Nat.mul_le_mul_left _ (by omega)
      rw [if_pos d, if_pos d, ← t2, List.drop_left' (by simp only [List.length_append, s1, l0, l1, garbledBytes]; omega), ← byteK_chunk _ hk,
        ← List.append_nil (List.flatMap _ _), cf, coverRow, byteK_under _ (by rw [chunk_len (by simp; omega)]; exact hk), List.getElem_zipIdx,
        byteK_chunk _ hk, Nat.zero_add, f3 k hk]
      simp [cov, key, t1, show i < ks.length by omega]
    · rw [if_pos (mem_rising.1 hj).2] at e5
      rw [if_neg d, if_neg d, List.drop_zero, ← Option.some.inj e5, f3 k hk, add_zero]
  obtain ⟨r1, r2⟩ := fold_xor (fun j => parts[j]!.drop (if (garblers p τ a).testBit j then garbledBytes p else 0)) (rising (rowPanel p τ a))
    (List.replicate (rowBytes p) 0) fun j hj => by rw [List.length_replicate]; exact (each j hj).1
  obtain ⟨t1, t2⟩ := fold_xor (fun j => chunk n ((x j).terms a) i) (rising (rowPanel p τ a)) (List.replicate n 0) fun j hj => by
    rw [chunk_len (by rw [(each j hj).2.1]; exact wide)]; simp
  rw [List.length_replicate] at r1 r2 t1 t2
  unfold uncovered coverRow
  dsimp only
  rw [g2, ← hn, ek, List.zip_map_right, List.foldl_map]
  obtain ⟨u1, u2⟩ := fold_under (fun y : ℕ × ℕ => hashOn nm "frazil/cover" y.1 i 0 (key y.2))
    ((rising (garblers p τ a)).zip (rising (garblers p τ a))) (chunk n ((rising (rowPanel p τ a)).foldl (fun r j =>
      xorBytes r (parts[j]!.drop (if (garblers p τ a).testBit j then garbledBytes p else 0))) (List.replicate (rowBytes p) 0)) i)
  rw [chunk_len (wide.trans r1.ge)] at u1 u2
  refine byteK_ext (u1.trans t1.symm) fun k hk => ?_
  have hk : k < n := u1 ▸ hk
  have zero : ∀ m k, byteK (List.replicate m 0) k = 0 := fun m k => by
    by_cases c : k < m <;> simp [byteK, c]
  refine (u2 k hk).trans ?_
  rw [t2 k hk, byteK_chunk _ hk, r2 _ (by omega), zero, zero, zero_add, zero_add,
    List.map_congr_left fun j hj => (each j hj).2.2 k hk, List.zip_eq_zipWith, List.zipWith_self, List.map_map, sum_rising, sum_rising, sum_rising,
    Finset.sum_add_distrib, Finset.sum_add_distrib, pairs_cancel, add_zero, ← Finset.sum_filter]
  · have : (members (rowPanel p τ a)).filter (fun j => (garblers p τ a).testBit j) = members (garblers p τ a) := by
      ext j; simp only [Finset.mem_filter, mem_members]; exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, g4 _ a.2⟩, a.2⟩⟩
    rw [this, add_assoc]
    simp only [byteK_chunk _ hk]
    exact add_eq_left.2 (CharTwo.add_self_eq_zero _)
  · intro j hj l hl
    have jn := rising_lt g3 (mem_rising.2 (mem_members.1 hj))
    have ln := rising_lt g3 (mem_rising.2 (mem_members.1 hl))
    simp only [pad, (hx j jn).2.2.2.2.2.1 l ln, min_comm, max_comm]

end Refine.Frazil.Proof
