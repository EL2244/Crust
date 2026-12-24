import NistP.Edge.Sponge.State
set_option linter.deprecated false
namespace NistP.Edge.Shake
open Sponge Words NistP.Hash
variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat} {m : Mem} {s : Ptr}

/-- The block and the place in it after `K` bytes of output. -/
def jj (K : Nat) : Nat := if K = 0 then 0 else (K - 1) / 136
def pp (K : Nat) : Nat := K - 136 * jj K

theorem length_perms {A : Keccak.State} (h : A.length = 25) : ∀ j, (perms j A).length = 25
  | 0 => h
  | j + 1 => length_perms (length_permute A) j

theorem place_get {x : Nat} (h : x < 17) : (((List.range 17).map UInt8.ofNat).getD x 0).toNat = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp; omega

theorem room_past {p q : Ptr} {c : List Cell} {n al : Nat} (h : m.room p n al = true) : (m.write q c).room p n al = true := by
  rw [Mem.room_iff, Mem.ok_iff] at h ⊢; simpa using h

theorem slice_W_word {X' : Keccak.State} (hX : X'.length = 25) (x : List Cell) {w : Nat} (hw : w < 30) :
    slice (W X' ++ x) (8 * w) 8 = bytes (Edge.le 8 ((X' ++ .replicate 5 0).getD w 0).toNat) := by
  rw [slice_left (by rw [length_W hX]; omega), W, slice_bytes, slice_words (by omega) (by simp [hX]; omega),
    Nat.mul_div_cancel_left _ (by decide)]

theorem jp {K : Nat} (h : pp K < 136) : jj K = K / 136 ∧ pp K = K % 136 := by
  by_cases hK : K = 0 <;> simp [pp, jj, hK] at * <;> omega

theorem jj_next {K t : Nat} (h : pp K + t ≤ 136) (ht : 0 < t) : jj (K + t) = jj K ∧ pp (K + t) = pp K + t := by
  have ht0 : t ≠ 0 := by omega
  have hKt : K + t ≠ 0 := by omega
  simp only [pp, jj, if_neg hKt] at *
  by_cases hK : K = 0
  · simp only [if_pos hK] at *; omega
  · simp only [if_neg hK] at *; omega

theorem jj_after {K t : Nat} (h : pp K = 136) (ht : 0 < t ∧ t ≤ 136) : jj (K + t) = jj K + 1 ∧ pp (K + t) = t := by
  have ht0 : t ≠ 0 := by omega
  have hKt : K + t ≠ 0 := by omega
  simp only [pp, jj, if_neg hKt] at *
  by_cases hK : K = 0
  · simp only [if_pos hK] at *; omega
  · simp only [if_neg hK] at *; omega

theorem jj_mono {k K : Nat} (h : k ≤ K) : jj k ≤ jj K := by
  by_cases hk : k = 0 <;> by_cases hK : K = 0 <;> simp [jj, hk, hK] <;> omega

theorem pp_le (K : Nat) : pp K ≤ 136 := by unfold pp jj; split <;> omega

/-- Byte `i` of the output. -/
def stream (A : Keccak.State) (i : Nat) : UInt8 := (words (perms (i / 136) A)).getD (i % 136) 0

theorem stream_eq {A0 : Keccak.State} (hA : A0.length = 25) {K b a : Nat} (hK : K = 136 * b + a) (ha : a < 136) :
    stream A0 K = UInt8.ofNat (((perms b A0 ++ .replicate 5 0).getD (a / 8) 0).toNat >>> (8 * (a % 8))) := by
  have l := length_perms hA b
  rw [stream, show K / 136 = b by omega, show K % 136 = 8 * (a / 8) + a % 8 by omega, getD_words _ _ _ (Nat.mod_lt _ (by decide)), byte,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [l]; omega)]

theorem range8 {α : Type} (f : Nat → α) (i : Nat) :
    (List.range (i + 8)).map f = (List.range i).map f ++ [f i, f (i + 1), f (i + 2), f (i + 3), f (i + 4), f (i + 5), f (i + 6), f (i + 7)] := by
  rw [List.range_add, List.map_append, List.map_map, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; rfl

theorem stream_word {A0 : Keccak.State} (hA : A0.length = 25) {K b a t sh : Nat} (hK : K = 136 * b + a) (ha : a % 8 = 0) (ha' : a + 8 ≤ 136)
    (ht : t < 8) (hsh : sh = 8 * t) :
    stream A0 (K + t) = UInt8.ofNat (((perms b A0 ++ .replicate 5 0).getD (a / 8) 0).toNat >>> (8 * (a % 8)) >>> sh) := by
  rw [stream_eq hA (b := b) (a := a + t) (by omega) (by omega), show (a + t) / 8 = a / 8 by omega, show (a + t) % 8 = t by omega, ha,
    Nat.mul_zero, Nat.shiftRight_zero, hsh]

theorem stream_word0 {A0 : Keccak.State} (hA : A0.length = 25) {K b a : Nat} (hK : K = 136 * b + a) (ha : a < 136) :
    stream A0 K = UInt8.ofNat (((perms b A0 ++ .replicate 5 0).getD (a / 8) 0).toNat >>> (8 * (a % 8))) := stream_eq hA hK ha

theorem perms_succ (a : Keccak.State) : ∀ j, perms (j + 1) a = Keccak.permute (perms j a)
  | 0 => rfl
  | j + 1 => by rw [perms, perms_succ (Keccak.permute a) j]; rfl

theorem soak_zeros {X' : Keccak.State} (h : X'.length = 25) : soak X' (.replicate 136 0) 1 = Keccak.permute X' := by
  have hz : Keccak.lanes (List.replicate 136 0) = List.replicate 25 0 := by decide
  simp only [soak, pieces, List.foldl_cons, List.foldl_nil, List.take_replicate, Nat.min_self, hz]
  congr 1
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  rw [List.getElem_zipWith, List.getElem_replicate, UInt64.xor_zero]

/-- The unused cells of the block after the output up to `K`, from `k` on. -/
def stale (J : List Cell) (k K : Nat) : List Cell := if jj K = jj k then J else bytes (.replicate 136 0)

theorem squeeze_run (hP : P.Has common ρ γ) (hl : P.Loaded m) {A0 : Keccak.State} {J : List Cell} {k : Nat} {o : Ptr} {n : Nat}
    (hA : A0.length = 25) (hJ : J.length = 136) (hs : m.room s 384 8 = true)
    (hh : m.read s 384 = W (perms (jj k) A0) ++ J ++ bytes (Edge.le 8 (pp k)))
    (ho : m.room o n 1 = true) (hao : o.apart n s 384 = true) (hn : n < 2 ^ 62) :
    Ran P X (ρ "shake256_squeeze") [.ptr s, .ptr o, .int n] m .unset
      ((m.write s (W (perms (jj (k + n)) A0) ++ stale J k (k + n) ++ bytes (Edge.le 8 (pp (k + n))))).write o
        (bytes ((List.range n).map fun i => stream A0 (k + i)))) := by
  have e : m.write s _ = m := hh ▸ Mem.write_read m s 384
  have hc := constants' (m := m) hP hl
  have hd : m.Data (γ 1) 1 (bytes ((List.range 17).map UInt8.ofNat)) := hP.block hl 1 (by decide +kernel)
  have hao' := Ly.apart_iff.1 hao
  refine St.ran_of ?_
  rw [← e]
  edge_enter hP
  edge [length_W (length_perms hA _)]
  edge_loop (fun i : Nat => [(1, .ptr { o with off := o.off + i }), (2, .int (n - i)), (3, .int (pp (k + i)))])
    (fun i : Nat => (m.write s (W (perms (jj (k + i)) A0) ++ stale J k (k + i) ++ bytes (Edge.le 8 (pp k)))).write o
      (bytes ((List.range i).map fun t => stream A0 (k + t)))) (fun i => i ≤ n) (fun i => n - i)
  · edge_again 0
    · simp [stale, bytes, Mem.write_nil]
    · have := pp_le k; simp; omega
  edge_turn i hi
  have hW := length_W (length_perms hA (jj (k + i)))
  have hst : (stale J k (k + i)).length = 136 := by unfold stale; split <;> simp [hJ]
  have hpl := pp_le (k + i)
  edge [hW, hst]
  edge_split h0
  · edge [hW, hst]
    edge_split h1
    · edge [hW, hst]
      rw [Mem.write_comm m o s _ _ (by simp [hW]; omega)]
      have hs' := room_past (q := o) (c := bytes ((List.range i).map fun t => stream A0 (k + t))) hs
      have hc' := data_write (p := o) (c := bytes ((List.range i).map fun t => stream A0 (k + t))) hc (Ly.room_opened ho)
      rw [show bytes (List.replicate 136 0 ++ Edge.le 8 (pp k)) = bytes (List.replicate 136 0) ++ bytes (Edge.le 8 (pp k)) by simp [bytes],
        ← List.append_assoc]
      edge [hW, hst] calls [blocks_block hP hc' hs' (length_perms hA (jj (k + i))) (B := List.replicate 136 0) (L := bytes (Edge.le 8 (pp k)))
        (by simp) (by rw [length_bytes, length_le])]
      have p0 : (((List.range 17).map UInt8.ofNat).getD 0 0).toNat = 0 := rfl
      have h1' := length_soak (length_perms hA (jj (k + i))) (List.replicate 136 0) 1
      have w0 := slice_W_word h1' (bytes (List.replicate 136 0 ++ Edge.le 8 (pp k))) (w := 0) (by decide)
      rw [Nat.mul_zero] at w0
      edge [hW, p0, w0, length_W h1']
      have hk' := jj_mono (k := k) (K := k + i) (by omega)
      have hK : k + i = 136 * (jj (k + i) + 1) := by unfold pp at h1; omega
      have e0 : ∀ t, t < 8 → stream A0 (k + (i + t)) =
          UInt8.ofNat (((soak (perms (jj (k + i)) A0) (List.replicate 136 0) 1 ++ List.replicate 5 0).getD 0 0).toNat >>> (8 * t)) := fun t ht => by
        rw [← Nat.add_assoc, stream_word hA (b := jj (k + i) + 1) (a := 0) (t := t) (sh := 8 * t) (by omega) rfl (by omega) ht rfl,
          soak_zeros (length_perms hA _), ← perms_succ]
        simp
      have e00 := e0 0 (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at e00
      edge_split h2
      · edge [length_W h1']
        have j8 := jj_after (K := k + i) (t := 8) h1 (by omega)
        rw [Nat.add_assoc] at j8
        have hW2 := length_W (length_perms hA (jj (k + (i + 8))))
        edge_again (i + 8)
        · have hC : (W (soak (perms (jj (k + i)) A0) (List.replicate 136 0) 1) ++ bytes (List.replicate 136 0 ++ Edge.le 8 (pp k))).length = 384 := by
            rw [List.length_append, length_W h1']; simp
          rw [Mem.write_comm m s o _ _ (by rw [hC]; simp only [length_bytes, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega), soak_zeros (length_perms hA _), ← perms_succ, ← j8.1]
          rw [soak_zeros (length_perms hA _), ← perms_succ, ← j8.1] at e0 e00
          rw [stale, if_neg (by omega), show bytes (List.replicate 136 0 ++ Edge.le 8 (pp k)) =
            bytes (List.replicate 136 0) ++ bytes (Edge.le 8 (pp k)) by simp [bytes], ← List.append_assoc]
          congr 1
          rw [range8]
          simp only [bytes, List.map_append, List.map_cons, List.map_nil, e00, e0 1 (by decide), e0 2 (by decide), e0 3 (by decide),
            e0 4 (by decide), e0 5 (by decide), e0 6 (by decide), e0 7 (by decide)]
          simp
        all_goals try rw [j8.2]
      · edge [length_W h1']
        have j1 := jj_after (K := k + i) (t := 1) h1 (by omega)
        rw [Nat.add_assoc] at j1
        edge_again (i + 1)
        · have hC : (W (soak (perms (jj (k + i)) A0) (List.replicate 136 0) 1) ++ bytes (List.replicate 136 0 ++ Edge.le 8 (pp k))).length = 384 := by
            rw [List.length_append, length_W h1']; simp
          rw [Mem.write_comm m s o _ _ (by rw [hC]; simp only [length_bytes, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega), soak_zeros (length_perms hA _), ← perms_succ, ← j1.1]
          rw [soak_zeros (length_perms hA _), ← perms_succ, ← j1.1] at e00
          rw [stale, if_neg (by omega), show bytes (List.replicate 136 0 ++ Edge.le 8 (pp k)) =
            bytes (List.replicate 136 0) ++ bytes (Edge.le 8 (pp k)) by simp [bytes], ← List.append_assoc]
          congr 1
          simp [List.range_succ, bytes, e00]
        all_goals try rw [j1.2]
    · have pg : (((List.range 17).map UInt8.ofNat).getD (pp (k + i) / 8) 0).toNat = pp (k + i) / 8 := place_get (by omega)
      have wk := slice_W_word (length_perms hA (jj (k + i))) [] (w := pp (k + i) / 8) (by omega)
      rw [List.append_nil] at wk
      edge [hW, hst, pg, wk, Nat.zero_shiftRight, Nat.zero_and, Nat.sub_self, Nat.xor_zero]
      have jK := jp (K := k + i) (by omega)
      have hK : k + i = 136 * jj (k + i) + pp (k + i) := by omega
      edge_split h2
      · edge [hW, hst]
        have j8 := jj_next (K := k + i) (t := 8) (by omega) (by omega)
        rw [Nat.add_assoc] at j8
        edge_again (i + 8)
        · rw [j8.1, show stale J k (k + (i + 8)) = stale J k (k + i) by simp [stale, j8.1]]
        · rw [range8]
          have e0 := stream_word0 hA hK (by omega)
          have e8 : ∀ t, t < 8 → stream A0 (k + (i + t)) = UInt8.ofNat (((perms (jj (k + i)) A0 ++ List.replicate 5 0).getD (pp (k + i) / 8) 0).toNat
              >>> (8 * (pp (k + i) % 8)) >>> (8 * t)) := fun t ht => by
            rw [← Nat.add_assoc]; exact stream_word hA hK h2.1 (by omega) ht rfl
          simp only [bytes, List.map_append, List.map_cons, List.map_nil, e0, e8 1 (by decide), e8 2 (by decide), e8 3 (by decide),
            e8 4 (by decide), e8 5 (by decide), e8 6 (by decide), e8 7 (by decide)]
          simp
        all_goals try rw [j8.2]
      · edge [hW, hst]
        have j1 := jj_next (K := k + i) (t := 1) (by omega) (by omega)
        rw [Nat.add_assoc] at j1
        edge_again (i + 1)
        · rw [j1.1, show stale J k (k + (i + 1)) = stale J k (k + i) by simp [stale, j1.1]]
        · have e0 := stream_word0 hA hK (by omega)
          simp [List.range_succ, bytes, e0]
        all_goals try rw [j1.2]
  · edge
    obtain rfl : i = n := by omega
    rw [Ly.write_over (q := s) (p := s) ⟨rfl, Nat.le_refl _, by simp [hW, hst, hJ, length_W (length_perms hA _)]⟩ rfl]
    simp [stale]


theorem squeeze_get {A : Keccak.State} (hA : A.length = 25) : ∀ (c i : Nat), i < 136 * c →
    (Keccak.squeeze 136 c A)[i]? = some (stream A i)
  | 0, i, h => by omega
  | c + 1, i, h => by
    rw [Keccak.squeeze]
    have lb : ((Keccak.bytes A).take 136).length = 136 := by
      rw [List.length_take, ← words_eq, length_words, hA]; rfl
    by_cases hi : i < 136
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi, ← words_eq, stream,
        show i / 136 = 0 by omega, show i % 136 = i by omega, perms, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_words, hA]; omega)]; rfl
    · rw [List.getElem?_append_right (by omega), lb, squeeze_get (length_permute A) c (i - 136) (by omega), stream, stream,
        show i / 136 = (i - 136) / 136 + 1 by omega, show i % 136 = (i - 136) % 136 by omega, perms]

theorem length_squeeze' {A : Keccak.State} (hA : A.length = 25) : ∀ c, (Keccak.squeeze 136 c A).length = 136 * c
  | 0 => rfl
  | c + 1 => by
    rw [Keccak.squeeze, List.length_append, length_squeeze' (length_permute A) c, List.length_take, ← words_eq, length_words, hA]
    omega

theorem shake_stream (msg : Bytes) (N : Nat) :
    shake256 msg N = (List.range N).map (stream (Keccak.absorb 136 (Keccak.pad 136 0x1f msg))) := by
  have hA := length_absorb (Keccak.pad 136 0x1f msg)
  apply List.ext_getElem?
  intro i
  rw [shake256]
  by_cases h : i < N
  · rw [List.getElem?_take_of_lt h, List.getElem?_map, List.getElem?_range h, squeeze_get hA _ _ (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem gives_eq {msg : Bytes} {k : Nat} {c : List Cell} (h : Gives msg k c) :
    ∃ J : List Cell, J.length = 136 ∧ c = W (perms (jj k) (Keccak.absorb 136 (Keccak.pad 136 0x1f msg))) ++ J ++ bytes (Edge.le 8 (pp k)) := h

theorem squeeze (hP : P.Has common ρ γ) (hl : P.Loaded m) {msg : Bytes} {k : Nat} {c : List Cell} {o : Ptr} {n : Nat}
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = c) (hc : Gives msg k c) (ho : m.room o n 1 = true)
    (hao : o.apart n s 384 = true) (hn : n < 2 ^ 62) :
    ∃ c', Gives msg (k + n) c' ∧ Ran P X (ρ "shake256_squeeze") [.ptr s, .ptr o, .int n] m .unset
      ((m.write s c').write o (bytes ((shake256 msg (k + n)).drop k))) := by
  obtain ⟨J, hJ, rfl⟩ := gives_eq hc
  have := squeeze_run (X := X) hP hl (length_absorb _) hJ hs hh ho hao hn
  refine ⟨_, ⟨stale J k (k + n), by unfold stale; split <;> simp [hJ], rfl⟩, ?_⟩
  rw [shake_stream, ← List.map_drop, List.range_add, List.drop_left' (by simp), List.map_map]
  exact this

theorem length_gives {msg : Bytes} {k : Nat} {c : List Cell} (h : Gives msg k c) : c.length = 384 := by
  obtain ⟨J, hJ, rfl⟩ := gives_eq h
  simp [length_W (length_perms (length_absorb _) _), hJ]

theorem length_takes' {msg : Bytes} {c : List Cell} (h : Takes msg c) : c.length = 384 := by
  obtain ⟨J, hJ, rfl⟩ := h
  have : (Keccak.absorb 136 msg).length = 25 := length_absorb msg
  have h2 : (msg.drop (136 * (msg.length / 136))).length = msg.length % 136 := by simp; omega
  rw [show bytes (words (Keccak.absorb 136 msg ++ List.replicate 5 0)) = W (Keccak.absorb 136 msg) from rfl]
  simp only [List.length_append, length_W this, length_bytes, h2, hJ, length_le]
  omega

theorem absorb_buf (hP : P.Has common ρ γ) (hl : P.Loaded m) {msg : Bytes} {c : List Cell} {v : Val} {l : Bytes}
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = c) (hc : Takes msg c) (hv : m.Buf v l) (ha : v.clear l.length s 384)
    (hn : l.length < 2 ^ 62) :
    ∃ c', Takes (msg ++ l) c' ∧ Ran P X (ρ "shake256_absorb") [.ptr s, v, .int l.length] m .unset (m.write s c') := by
  rcases hv with ⟨h1, rfl⟩ | ⟨p, rfl, hp⟩
  · have hv' : v ≠ .unset := by first | (rw [h1]; nofun) | (obtain ⟨n, rfl⟩ := h1; nofun)
    refine ⟨c, by rw [List.append_nil]; exact hc, ?_⟩
    rw [← hh, Mem.write_read]
    exact absorb_nothing hP hv' hs hh hc
  · exact absorb hP hl hs hh hc hp (ha p rfl) hn

end NistP.Edge.Shake
