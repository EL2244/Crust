import NistP.Edge.Sponge.Blocks
set_option linter.deprecated false
/-! # shake256_init, shake256_absorb, shake256_finish and shake256_squeeze of shake256.h -/
namespace NistP.Edge.Shake
open Sponge Words NistP.Hash
variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat} {m : Mem} {s : Ptr}

/-- The 384 bytes of a state while the message `msg` goes in: the state after its whole blocks, five zero words, the rest of it
and cells of no use in the block, and the length of the rest. -/
def Takes (msg : Bytes) (c : List Cell) : Prop :=
  ∃ junk : List Cell, junk.length = 136 - msg.length % 136 ∧
    c = bytes (words (Keccak.absorb 136 msg ++ .replicate 5 0)) ++ bytes (msg.drop (136 * (msg.length / 136))) ++ junk ++
      bytes (Edge.le 8 (msg.length % 136))

theorem soak_zero (p : Bytes) : soak (.replicate 25 0) p (p.length / 136) = Keccak.absorb 136 p := rfl

theorem zeros_words : bytes (words (.replicate 30 0)) = bytes (.replicate 240 0) := by
  rw [words_replicate, show 8 * 30 = 240 from rfl]

/-- Three writes side by side, of which the middle one puts back what was there. -/
theorem three {p : Ptr} {z l : List Cell} {w : Nat} (hz : z.length = w) :
    (m.write { p with lo := p.off, hi := p.off + w } z).write { p with off := p.off + w + 136 } l =
      m.write p (z ++ m.read { p with off := p.off + w } 136 ++ l) := by
  rw [Mem.write_ptr m z (p := { p with lo := p.off, hi := p.off + w }) (q := p) rfl rfl]
  have e : (m.write p z).read { p with off := p.off + w } 136 = m.read { p with off := p.off + w } 136 :=
    Mem.read_write_apart _ _ _ _ _ (.inr (.inr (by simp [hz])))
  rw [← Ly.write_after (q := p) (p := { p with off := p.off + w + 136 }) ⟨rfl, by simp [hz]; omega⟩,
    ← Ly.write_after (q := p) (p := { p with off := p.off + w }) ⟨rfl, by simp [hz]⟩, ← e, Mem.write_read]

theorem init {S : Program} (hS : S ∈ readings) (hP : P.Has S ρ γ) (hl : P.Loaded m) (hs : m.room s 384 8 = true) :
    Ran P X (ρ "shake256_init") [.ptr s] m .unset
      (m.write s (bytes (.replicate 240 0) ++ m.read { s with off := s.off + 240 } 136 ++ bytes (Edge.le 8 0))) := by
  have hd : m.Data (γ 2) 8 (bytes (words (.replicate 30 0))) := (has_common hS hP).block hl 2 (by decide +kernel)
  have hp := probe (X := X) (m := m) ((has_common hS hP).part (R := prober) (.of_check (by decide +kernel))) 64 (by decide)
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  all_goals
    edge_enter hP
    edge [zeros_words] calls [hp]
    exact three (w := 240) (by rw [length_bytes, List.length_replicate])

theorem takes_init (J : List Cell) (hJ : J.length = 136) : Takes [] (bytes (.replicate 240 0) ++ J ++ bytes (Edge.le 8 0)) :=
  ⟨J, by rw [hJ]; rfl, by
    rw [show Keccak.absorb 136 [] = List.replicate 25 0 from rfl, List.replicate_append_replicate, zeros_words]
    simp only [List.drop_nil, bytes_nil, List.append_nil, List.length_nil, Nat.zero_mod]⟩

def W (A : Keccak.State) : List Cell := bytes (words (A ++ .replicate 5 0))

theorem length_W {A : Keccak.State} (h : A.length = 25) : (W A).length = 240 := by simp [W, length_words, h]

theorem W_eq (A : Keccak.State) : W A = bytes (words A) ++ bytes (.replicate 40 0) := by
  rw [W, words_append, bytes_append, words_replicate]

theorem slice_W0 {A : Keccak.State} (h : A.length = 25) (x : List Cell) : slice (W A ++ x) 0 200 = bytes (words A) := by
  rw [W_eq, List.append_assoc, slice_left (by simp [length_words, h]), slice_all rfl (by simp [length_words, h])]

theorem slice_W240 {A : Keccak.State} (h : A.length = 25) (x : List Cell) (o k : Nat) : slice (W A ++ x) (240 + o) k = slice x o k := by
  rw [slice_right (by rw [length_W h]; omega), length_W h, Nat.add_sub_cancel_left]

theorem splice_W {A A' : Keccak.State} (h : A.length = 25) (h' : A'.length = 25) (x : List Cell) :
    Edge.splice (W A ++ x) 0 (bytes (words A')) = W A' ++ x := by
  rw [W_eq, W_eq, List.append_assoc, List.append_assoc, splice_left (by simp [length_words, h']; omega),
    splice_all rfl (by simp [length_words, h, h'])]

/-- What shake256_absorb leaves. -/
def absorbed (A : Keccak.State) (R : Bytes) (J : List Cell) (l : Bytes) : List Cell :=
  if l.length < 136 - R.length then W A ++ bytes (R ++ l) ++ J.drop l.length ++ bytes (Edge.le 8 (R.length + l.length)) else
    let n := 136 - R.length
    let A2 := soak (soak A (R ++ l.take n) 1) (l.drop n) ((l.length - n) / 136)
    let rest := l.drop (n + 136 * ((l.length - n) / 136))
    W A2 ++ bytes rest ++ (bytes (R ++ l.take n)).drop rest.length ++ bytes (Edge.le 8 rest.length)

theorem sub_room {c : List Cell} {lo hi o k : Nat} (hs : m.room s 384 8 = true) (hk : o + k ≤ 384) (ho : o % 8 = 0)
    (h1 : lo ≤ s.off + o) (h2 : s.off + o + k ≤ hi) (h3 : hi ≤ s.hi) :
    (m.write s c).room ⟨s.blk, lo, hi, s.off + o⟩ k 8 = true := by
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts (Ly.room_ok hs)
  refine Ly.room_intro (Ly.ok_intro (by simpa using a1) (by simp; exact Nat.le_refl _) ⟨h1, h2, by omega⟩ ?_) (by simpa using Ly.room_opened hs)
  exact Ly.aligned_write (Ly.aligned_at (Ly.ok_aligned (Ly.room_ok hs)) ⟨rfl, rfl, by omega⟩)

theorem sub_read {c : List Cell} {lo hi o k : Nat} (hs : m.room s 384 8 = true) (hc : c.length = 384) (hk : o + k ≤ 384) :
    (m.write s c).read ⟨s.blk, lo, hi, s.off + o⟩ k = slice c o k := by
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts (Ly.room_ok hs)
  rw [Ly.read_within (p := ⟨s.blk, lo, hi, s.off + o⟩) (q := s) ⟨rfl, by simp, by simp [hc]; omega⟩ (by simp [hc]; omega),
    show s.off + o - s.off = o by omega]

theorem sub_ok {c : List Cell} {lo hi o k : Nat} (hs : m.room s 384 8 = true) (hk : o + k ≤ 384)
    (h1 : lo ≤ s.off + o) (h2 : s.off + o + k ≤ hi) (h3 : hi ≤ s.hi) : (m.write s c).ok ⟨s.blk, lo, hi, s.off + o⟩ k 1 = true := by
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts (Ly.room_ok hs)
  exact Ly.ok_intro (by simpa using a1) (by simp; exact Nat.le_refl _) ⟨h1, h2, by omega⟩ (Mem.aligned_one _ _ _ (by simpa using a1))


set_option maxRecDepth 20000 in
theorem blocks_block (hP : P.Has common ρ γ) (hc : m.Data (γ 0) 8 (bytes (words Keccak.roundConstants))) (hs : m.room s 384 8 = true)
    {A : Keccak.State} {B : Bytes} {L : List Cell} (hA : A.length = 25) (hB : B.length = 136) (hL : L.length = 8) :
    Ran P X (ρ "shake256_blocks") [.ptr ⟨s.blk, s.off, s.off + 240, s.off⟩, .ptr ⟨s.blk, s.off + 240, s.off + 376, s.off + 240⟩, .int 1]
      (m.write s (W A ++ bytes B ++ L)) .unset (m.write s (W (soak A B 1) ++ bytes B ++ L)) := by
  have lc : (W A ++ bytes B ++ L).length = 384 := by simp only [List.length_append, length_W hA, length_bytes, hB, hL]
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts (Ly.room_ok hs)
  have h1 := length_soak hA B 1
  have l1 : (bytes (words (soak A B 1))).length = 200 := by simp only [length_bytes, length_words, h1]
  have := blocks (X := X) hP (data_write (p := s) (c := W A ++ bytes B ++ L) hc (Ly.room_opened hs)) (a := ⟨s.blk, s.off, s.off + 240, s.off⟩)
    (b := ⟨s.blk, s.off + 240, s.off + 376, s.off + 240⟩) (n := 1) hA (sub_room (o := 0) hs (by omega) rfl (by omega) (by omega) (by omega))
    (by rw [show s.off = s.off + 0 from rfl, sub_read hs lc (by omega), List.append_assoc, slice_W0 hA])
    ⟨sub_ok (k := B.length) (o := 240) hs (by omega) (by omega) (by omega) (by omega),
      by rw [sub_read (o := 240) (k := B.length) hs lc (by omega), show (240 : Nat) = 240 + 0 from rfl, List.append_assoc, slice_W240 hA,
        slice_left (by simp only [length_bytes]; omega), slice_all rfl (by simp only [length_bytes])]; rfl⟩
    (by omega) (by decide) (Ly.apart_of (.inr (.inl (by dsimp only; omega))))
  rw [Ly.write_within (p := ⟨s.blk, s.off, s.off + 240, s.off⟩) (q := s) ⟨rfl, by dsimp only; omega, by rw [l1, lc]; dsimp only; omega⟩
    (by rw [lc]; omega) rfl] at this
  rw [Nat.sub_self, List.append_assoc, splice_W hA h1, ← List.append_assoc] at this
  exact this

set_option maxRecDepth 20000 in
theorem blocks_ext (hP : P.Has common ρ γ) (hc : m.Data (γ 0) 8 (bytes (words Keccak.roundConstants))) (hs : m.room s 384 8 = true)
    {A : Keccak.State} {Y : List Cell} {q : Ptr} {d : Bytes} {k : Nat} (hA : A.length = 25) (hY : Y.length = 144) (hq : m.Holds q d)
    (hqs : q.apart d.length s 384 = true) (hd : 136 * k ≤ d.length) (hk : 0 < k ∧ k < 2 ^ 63) :
    Ran P X (ρ "shake256_blocks") [.ptr ⟨s.blk, s.off, s.off + 240, s.off⟩, .ptr q, .int k]
      (m.write s (W A ++ Y)) .unset (m.write s (W (soak A d k) ++ Y)) := by
  have lc : (W A ++ Y).length = 384 := by simp only [List.length_append, length_W hA, hY]
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts (Ly.room_ok hs)
  have h1 := length_soak hA d k
  have l1 : (bytes (words (soak A d k))).length = 200 := by simp only [length_bytes, length_words, h1]
  have := blocks (X := X) hP (data_write (p := s) (c := W A ++ Y) hc (Ly.room_opened hs)) (a := ⟨s.blk, s.off, s.off + 240, s.off⟩)
    (b := q) (n := k) hA (sub_room (o := 0) hs (by omega) rfl (by omega) (by omega) (by omega))
    (by rw [show s.off = s.off + 0 from rfl, sub_read hs lc (by omega), slice_W0 hA])
    (Ly.holds_write hq (by rw [lc]; exact hqs)) hd hk
    (Ly.apart_of (by have := Ly.apart_iff.1 hqs; dsimp only; omega))
  rw [Ly.write_within (p := ⟨s.blk, s.off, s.off + 240, s.off⟩) (q := s) ⟨rfl, by dsimp only; omega, by rw [l1, lc]; dsimp only; omega⟩
    (by rw [lc]; omega) rfl] at this
  rw [Nat.sub_self, splice_W hA h1] at this
  exact this

theorem holds_slice {p : Ptr} {l : Bytes} (h : m.Holds p l) (o k : Nat) (hk : o + k ≤ l.length) :
    m.Holds { p with off := p.off + o } (slice l o k) := by
  have ⟨a1, a2, a3, a4⟩ := Ly.ok_facts h.1
  refine ⟨?_, ?_⟩
  · rw [length_slice_le hk]
    exact Ly.ok_intro a1 (Nat.le_refl _) ⟨by omega, by omega, a4⟩ (Mem.aligned_one _ _ _ a1)
  · rw [length_slice_le hk, ← slice_read m p (k := l.length) hk, Ly.holds_read h, slice_bytes]; rfl

theorem block_copy {X' : Keccak.State} {B r : Bytes} {L : Bytes} (hX : X'.length = 25) (hr : r.length ≤ B.length) :
    Edge.splice (W X' ++ bytes B ++ bytes L) 240 (bytes r) = W X' ++ bytes (r ++ B.drop r.length) ++ bytes L := by
  rw [List.append_assoc, splice_right (by rw [length_W hX]; exact Nat.le_refl _), length_W hX, Nat.sub_self, splice_left (by simp; omega),
    splice_open, slice_none rfl, List.nil_append]
  simp [bytes, slice, List.drop_take, hr]
  rw [List.take_of_length_le (by simp)]

theorem at_store {X' : Keccak.State} {Z : List Cell} {L L' : Bytes} (hX : X'.length = 25) (hZ : Z.length = 136) (hL : L.length = 8)
    (hL' : L'.length = 8) : Edge.splice (W X' ++ Z ++ bytes L) 376 (bytes L') = W X' ++ Z ++ bytes L' := by
  rw [splice_right (by simp [length_W hX, hZ]), show 376 - (W X' ++ Z).length = 0 by simp [length_W hX, hZ],
    splice_all rfl (by simp [hL, hL'])]

theorem slice_at {X' : Keccak.State} {B L : Bytes} (hX : X'.length = 25) (hB : B.length = 136) (hL : L.length = 8) :
    slice (W X' ++ bytes (B ++ L)) 376 8 = bytes L := by
  rw [show (376 : Nat) = 240 + 136 from rfl, slice_W240 hX, bytes_append, slice_right (by simp [hB]), length_bytes, hB, Nat.sub_self,
    slice_all rfl (by simp [hL])]

theorem slice_at' {X' : Keccak.State} {R S L : Bytes} (hX : X'.length = 25) (hB : R.length + S.length = 136) (hL : L.length = 8) :
    slice (W X' ++ bytes (R ++ (S ++ L))) 376 8 = bytes L := by
  rw [← List.append_assoc]; exact slice_at hX (by simp [hB]) hL

theorem splice_front {α : Type} (x y : List α) (h : x.length ≤ y.length) : Edge.splice y 0 x = x ++ y.drop x.length := by
  rw [splice_open, slice_none rfl, List.nil_append, Nat.zero_add]
  congr 1
  simp [slice, List.take_of_length_le]

theorem splice_back {α : Type} (z l l' : List α) (h : l.length = l'.length) : Edge.splice (z ++ l) z.length l' = z ++ l' := by
  rw [splice_right (Nat.le_refl _), Nat.sub_self, splice_all rfl h.symm]

theorem slice_drop {α : Type} (l : List α) (o k : Nat) (h : l.length ≤ o + k) : slice l o k = l.drop o := by
  simp only [slice]; exact List.take_of_length_le (by simp; omega)

theorem fin_block {α : Type} {R S T L L' : List α} (hRS : R.length + S.length = 136) (hT : T.length < 136) (hL : L.length = L'.length) :
    Edge.splice (Edge.splice (R ++ (S ++ L)) 0 T) 136 L' = T ++ (R ++ S).drop T.length ++ L' := by
  rw [splice_front _ _ (by simp; omega), ← List.append_assoc, List.drop_append_of_le_length (by simp; omega), ← List.append_assoc]
  have : (T ++ List.drop T.length (R ++ S)).length = 136 := by simp; omega
  rw [← this, splice_back _ _ _ hL]

theorem soak_zero' (A : Keccak.State) (d : Bytes) : soak A d 0 = A := rfl

theorem length_absorbed {A : Keccak.State} {R : Bytes} {J : List Cell} {l : Bytes} (hA : A.length = 25) (hR : R.length < 136)
    (hJ : J.length = 136 - R.length) : (absorbed A R J l).length = 384 := by
  unfold absorbed
  split
  · simp [length_W hA, hJ]; omega
  · have h1 := length_soak hA (R ++ l.take (136 - R.length)) 1
    have h2 := length_soak h1 (l.drop (136 - R.length)) ((l.length - (136 - R.length)) / 136)
    simp only [List.length_append, length_W h2, length_bytes, List.length_drop, List.length_take, length_le]
    omega

theorem take_eq_slice {α : Type} (l : List α) (n : Nat) : slice l 0 n = l.take n := by simp [slice]

theorem copy (hP : P.Has common ρ γ) {d s : Ptr} {l : Bytes} {n : Nat} (hd : m.room d n 1 = true) (hs : m.Holds s l) (ln : l.length = n) (hn : n < 2 ^ 63)
    (ha : d.apart n s n = true) : Ran P X (ρ "shake256_copy") [.ptr d, .ptr s, .int n] m .unset (m.write d (bytes l)) := by
  subst ln
  have ha := Ly.apart_iff.1 ha
  edge_enter hP
  edge
  edge_loop (fun i : Nat => [(3, .int i)]) (fun i : Nat => m.write d (bytes (l.take i))) (fun i => i ≤ l.length) (fun i => l.length - i)
  · edge_again 0
    exact (Mem.write_nil ..).symm
  edge_turn i hi
  edge
  edge_split h0
  · edge
    edge_again (i + 8)
    exact (List.take_add ..).symm
  · edge
    edge_loop (fun i : Nat => [(3, .int i)]) (fun i : Nat => m.write d (bytes (l.take i))) (fun i => i ≤ l.length) (fun i => l.length - i)
    · edge_again i
    edge_turn k hk
    edge
    edge_split h1
    · edge
      edge_again (k + 1)
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    · edge
      exact List.take_of_length_le (by omega)

theorem absorb_run (hP : P.Has common ρ γ) (hl : P.Loaded m) {A : Keccak.State} {R : Bytes} {J : List Cell} {p : Ptr} {l : Bytes}
    (hA : A.length = 25) (hR : R.length < 136) (hJ : J.length = 136 - R.length)
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = W A ++ bytes R ++ J ++ bytes (Edge.le 8 R.length)) (hp : m.Holds p l)
    (ha : p.apart l.length s 384 = true) (hn : l.length < 2 ^ 62) :
    Ran P X (ρ "shake256_absorb") [.ptr s, .ptr p, .int l.length] m .unset (m.write s (absorbed A R J l)) := by
  have e : m.write s _ = m := hh ▸ Mem.write_read m s 384
  have hW := length_W hA
  have hc := constants' (m := m) hP hl
  rw [← e]
  edge_enter hP
  edge [length_W hA]
  edge_split h
  · have ls : (slice l 0 (136 - R.length)).length = 136 - R.length := length_slice_le (by omega)
    edge [length_W hA] calls [copy hP]
    rw [show bytes (R ++ (slice l 0 (136 - R.length) ++ Edge.le 8 0)) = bytes (R ++ slice l 0 (136 - R.length)) ++ bytes (Edge.le 8 0) by
      simp [bytes], ← List.append_assoc]
    edge calls [blocks_block hP hc hs hA (B := R ++ slice l 0 (136 - R.length)) (L := bytes (Edge.le 8 0))
      (by simp [ls]; omega) (by rw [length_bytes, length_le])]
    have h1 := length_soak hA (R ++ slice l 0 (136 - R.length)) 1
    generalize hA1 : soak A (R ++ slice l 0 (136 - R.length)) 1 = A1 at h1
    have hY : (bytes (R ++ (slice l 0 (136 - R.length) ++ Edge.le 8 0))).length = 144 := by simp [ls]; omega
    have hq := holds_slice hp (136 - R.length) (l.length - (136 - R.length)) (by omega)
    have hqs : ({ p with off := p.off + (136 - R.length) } : Ptr).apart (slice l (136 - R.length) (l.length - (136 - R.length))).length s 384 = true :=
      Ly.apart_of (by have := Ly.apart_iff.1 ha; rw [length_slice_le (by omega)]; dsimp only; omega)
    edge_split h2
    · edge calls [blocks_ext hP hc hs h1 hY hq hqs (k := (l.length - (136 - R.length)) / 136) (by rw [length_slice_le (by omega)]; omega)
        (by omega)]
      have hA2 := length_soak h1 (slice l (136 - R.length) (l.length - (136 - R.length))) ((l.length - (136 - R.length)) / 136)
      edge_split h3
      · edge [length_W hA2, slice_at' hA2 (R := R) (S := slice l 0 (136 - R.length)) (L := Edge.le 8 0) (by simp [ls]; omega) (by simp)] calls [copy hP]
        rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
        congr 1
        unfold absorbed
        rw [if_neg (by omega)]
        dsimp only
        have hT : (slice l (136 - R.length + (l.length - (136 - R.length)) / 136 * 136)
            (l.length - (136 - R.length) - (l.length - (136 - R.length)) / 136 * 136)).length =
            l.length - (136 - R.length) - (l.length - (136 - R.length)) / 136 * 136 := length_slice_le (by omega)
        rw [fin_block (by simp [ls]; omega) (by rw [hT]; omega) (by rw [length_le, length_le]), slice_drop _ _ _ (by omega),
          slice_drop _ _ _ (by omega), ← hA1, ← take_eq_slice, show 136 - R.length + (l.length - (136 - R.length)) / 136 * 136 =
          136 - R.length + 136 * ((l.length - (136 - R.length)) / 136) by omega]
        rw [show l.length - (136 - R.length) - (l.length - (136 - R.length)) / 136 * 136 = l.length - (136 - R.length + 136 * ((l.length - (136 - R.length)) / 136)) by omega]
        simp only [bytes, List.map_append, List.map_drop, List.length_drop, List.length_map, List.append_assoc]
      · edge
        rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
        congr 1
        unfold absorbed
        rw [if_neg (by omega)]
        dsimp only
        rw [slice_drop _ _ _ (by omega), ← hA1, ← take_eq_slice, List.drop_of_length_le (l := l) (i := 136 - R.length + 136 * ((l.length - (136 - R.length)) / 136)) (by omega)]
        simp only [bytes, List.map_append, List.map_drop, List.length_drop, List.length_map, List.append_assoc, List.map_nil, List.nil_append,
          List.drop_zero, List.length_nil]
    · edge
      edge_split h3
      · edge [length_W h1, slice_at' h1 (R := R) (S := slice l 0 (136 - R.length)) (L := Edge.le 8 0) (by simp [ls]; omega) (by simp)] calls [copy hP]
        rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
        congr 1
        unfold absorbed
        rw [if_neg (by omega)]
        dsimp only
        have hT : (slice l (136 - R.length) (l.length - (136 - R.length))).length = l.length - (136 - R.length) := length_slice_le (by omega)
        rw [fin_block (by simp [ls]; omega) (by rw [hT]; omega) (by rw [length_le, length_le]), slice_drop _ _ _ (by omega), ← hA1,
          ← take_eq_slice, show (l.length - (136 - R.length)) / 136 = 0 by omega, Nat.mul_zero, Nat.add_zero, soak_zero']
        simp only [bytes, List.map_append, List.map_drop, List.length_drop, List.length_map, List.append_assoc, List.map_nil, List.nil_append,
          List.drop_zero, List.length_nil]
      · edge
        rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
        congr 1
        unfold absorbed
        rw [if_neg (by omega)]
        dsimp only
        rw [← hA1, ← take_eq_slice, show (l.length - (136 - R.length)) / 136 = 0 by omega, Nat.mul_zero, Nat.add_zero, soak_zero',
          List.drop_of_length_le (l := l) (i := 136 - R.length) (by omega)]
        simp only [bytes, List.map_append, List.map_drop, List.length_drop, List.length_map, List.append_assoc, List.map_nil, List.nil_append,
          List.drop_zero, List.length_nil]
  · edge
    edge_split h3
    · edge calls [copy hP]
      rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
      congr 1
      unfold absorbed
      rw [if_pos (by omega), splice_front _ _ (by simp; omega)]
      simp only [bytes, List.map_append, List.map_drop, List.length_drop, List.length_map, List.append_assoc, List.map_nil, List.nil_append,
          List.drop_zero, List.length_nil]
    · edge
      rw [Ly.write_over ⟨rfl, Nat.le_refl _, by rw [length_absorbed hA hR hJ]; simp [length_W hA, hJ]; omega⟩ rfl]
      congr 1
      unfold absorbed
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [if_pos (by simp; omega)]
      simp


theorem pieces_add (n : Nat) : ∀ (a b : Nat) (s : Bytes), pieces n (a + b) s = pieces n a s ++ pieces n b (s.drop (n * a))
  | 0, b, s => by simp [pieces]
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega, pieces, pieces, pieces_add n a b, List.drop_drop, List.cons_append]
    congr 3; rw [Nat.mul_succ, Nat.add_comm]

theorem soak_add (A : Keccak.State) (d : Bytes) (a b : Nat) : soak A d (a + b) = soak (soak A d a) (d.drop (136 * a)) b := by
  rw [soak, pieces_add, List.foldl_append]; rfl

theorem soak_prefix (A : Keccak.State) (d e : Bytes) (k : Nat) (h : 136 * k ≤ d.length) : soak A (d ++ e) k = soak A d k := by
  rw [soak, pieces_append _ _ _ _ h]; rfl

theorem soak_one (A : Keccak.State) (d : Bytes) : soak A d 1 = soak A (d.take 136) 1 := by
  simp [soak, pieces, List.take_take]

theorem takes_absorbed {msg l : Bytes} {J : List Cell} (hJ : J.length = 136 - msg.length % 136) :
    Takes (msg ++ l) (absorbed (Keccak.absorb 136 msg) (msg.drop (136 * (msg.length / 136))) J l) := by
  have hR : (msg.drop (136 * (msg.length / 136))).length = msg.length % 136 := by simp; omega
  unfold absorbed
  rw [hR]
  split
  · rename_i h
    refine ⟨J.drop l.length, by simp [hJ]; omega, ?_⟩
    have e1 : (msg ++ l).length / 136 = msg.length / 136 := by simp; omega
    have e2 : (msg ++ l).length % 136 = msg.length % 136 + l.length := by simp; omega
    rw [e1, e2, Keccak.absorb, Keccak.absorb, e1, pieces_append _ _ _ _ (by omega), List.drop_append_of_le_length (by omega)]
    rfl
  · rename_i h
    dsimp only
    have e1 : (msg ++ l).length / 136 = msg.length / 136 + 1 + (l.length - (136 - msg.length % 136)) / 136 := by simp; omega
    have hd1 : (msg ++ l).drop (136 * (msg.length / 136)) = msg.drop (136 * (msg.length / 136)) ++ l :=
      List.drop_append_of_le_length (by omega)
    have hd2 : (msg ++ l).drop (136 * (msg.length / 136 + 1)) = l.drop (136 - msg.length % 136) := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]; congr 1; omega
    have ht : (msg.drop (136 * (msg.length / 136)) ++ l).take 136 = msg.drop (136 * (msg.length / 136)) ++ l.take (136 - msg.length % 136) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]; congr 2; simp; omega
    have ht' : (msg.drop (136 * (msg.length / 136)) ++ l.take (136 - msg.length % 136)).take 136 =
        msg.drop (136 * (msg.length / 136)) ++ l.take (136 - msg.length % 136) := List.take_of_length_le (by simp; omega)
    have eA : soak (soak (Keccak.absorb 136 msg) (msg.drop (136 * (msg.length / 136)) ++ l.take (136 - msg.length % 136)) 1)
        (l.drop (136 - msg.length % 136)) ((l.length - (136 - msg.length % 136)) / 136) = Keccak.absorb 136 (msg ++ l) := by
      symm
      rw [← soak_zero (msg ++ l), e1, soak_add, soak_add, soak_prefix _ _ _ _ (by omega), soak_zero, hd1, hd2, soak_one, ht]
    have eB : l.drop (136 - msg.length % 136 + 136 * ((l.length - (136 - msg.length % 136)) / 136)) =
        (msg ++ l).drop (136 * ((msg ++ l).length / 136)) := by
      rw [List.drop_append, List.drop_of_length_le (l := msg) (by rw [e1]; omega), List.nil_append]; congr 1; rw [e1]; omega
    have e2 : (msg ++ l).length % 136 = (l.drop (136 - msg.length % 136 + 136 * ((l.length - (136 - msg.length % 136)) / 136))).length := by
      simp; omega
    refine ⟨List.drop (l.drop (136 - msg.length % 136 + 136 * ((l.length - (136 - msg.length % 136)) / 136))).length
      (bytes (msg.drop (136 * (msg.length / 136)) ++ l.take (136 - msg.length % 136))), ?_, ?_⟩
    · simp; omega
    · rw [e2, eA, ← eB]; rfl

theorem absorb (hP : P.Has common ρ γ) (hl : P.Loaded m) {msg : Bytes} {c : List Cell} {p : Ptr} {l : Bytes}
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = c) (hc : Takes msg c) (hp : m.Holds p l) (ha : p.apart l.length s 384 = true)
    (hn : l.length < 2 ^ 62) :
    ∃ c', Takes (msg ++ l) c' ∧ Ran P X (ρ "shake256_absorb") [.ptr s, .ptr p, .int l.length] m .unset (m.write s c') := by
  obtain ⟨J, hJ, rfl⟩ := hc
  have hR : (msg.drop (136 * (msg.length / 136))).length = msg.length % 136 := by simp; omega
  refine ⟨_, takes_absorbed hJ, absorb_run hP hl (length_absorb msg) (by omega) (by rw [hR]; exact hJ) hs ?_ hp ha hn⟩
  rw [hh, hR]; rfl


def perms : Nat → Keccak.State → Keccak.State
  | 0, a => a
  | j + 1, a => perms j (Keccak.permute a)

/-- The 384 bytes of a state after `k` bytes of the output of `msg`: the state of Keccak whose bytes give the next ones, five
zero words, cells of no use, and the place in the state. -/
def Gives (msg : Bytes) (k : Nat) (c : List Cell) : Prop :=
  let j := if k = 0 then 0 else (k - 1) / 136
  ∃ junk : List Cell, junk.length = 136 ∧
    c = W (perms j (Keccak.absorb 136 (Keccak.pad 136 0x1f msg))) ++ junk ++ bytes (Edge.le 8 (k - 136 * j))

/-- What Keccak.pad puts behind a message whose last block has `136 - t` bytes. -/
def tail (t : Nat) : Bytes := if t - 1 = 0 then [31 ||| 128] else [31] ++ zeros (t - 1 - 1) ++ [128]

theorem pad_tail' (msg : Bytes) : Keccak.pad 136 0x1f msg = msg ++ tail (136 - msg.length % 136) := by
  unfold Keccak.pad tail; dsimp only
  rw [show 136 - 1 - msg.length % 136 = 136 - msg.length % 136 - 1 by omega]
  split <;> simp [List.append_assoc]

theorem length_tail {t : Nat} (h : 0 < t) : (tail t).length = t := by
  unfold tail; split <;> simp [zeros] <;> omega

theorem splice_tail {t : Nat} {L : Bytes} (h1 : 0 < t) :
    Edge.splice ([31] ++ (List.replicate (t - 1) 0 ++ L)) (t - 1)
      [UInt8.ofNat ((([31] ++ (List.replicate (t - 1) 0 ++ L)).getD (t - 1) 0).toNat ||| 128)] = tail t ++ L := by
  unfold tail
  generalize t - 1 = u
  rcases u with _ | u
  · simp [Edge.splice, List.getD_eq_getElem?_getD]; rfl
  · simp only [show u + 1 - 1 = u by omega, Nat.add_one_ne_zero, if_false]
    rw [List.replicate_succ']
    simp [Edge.splice, zeros, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.take_append, List.drop_append]

theorem finish_run (hP : P.Has common ρ γ) (hl : P.Loaded m) {A : Keccak.State} {R : Bytes} {J : List Cell}
    (hA : A.length = 25) (hR : R.length < 136) (hJ : J.length = 136 - R.length)
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = W A ++ bytes R ++ J ++ bytes (Edge.le 8 R.length)) :
    Ran P X (ρ "shake256_finish") [.ptr s] m .unset
      (m.write s (W (soak A (R ++ tail (136 - R.length)) 1) ++ bytes (R ++ tail (136 - R.length)) ++ bytes (Edge.le 8 0))) := by
  have e : m.write s _ = m := hh ▸ Mem.write_read m s 384
  have hW := length_W hA
  have hc := constants' (m := m) hP hl
  rw [← e]
  edge_enter hP
  edge [length_W hA]
  rw [show 135 - R.length = 136 - R.length - 1 by omega, splice_tail (by omega),
    show bytes (R ++ (tail (136 - R.length) ++ Edge.le 8 R.length)) = bytes (R ++ tail (136 - R.length)) ++ bytes (Edge.le 8 R.length) by
      simp [bytes], ← List.append_assoc]
  have lt := length_tail (t := 136 - R.length) (by omega)
  edge [length_W hA] calls [blocks_block hP hc hs hA (B := R ++ tail (136 - R.length)) (L := bytes (Edge.le 8 R.length))
    (by simp [lt]; omega) (by rw [length_bytes, length_le])]
  have h1 := length_soak hA (R ++ tail (136 - R.length)) 1
  edge [length_W h1]

theorem absorb_pad (msg : Bytes) :
    Keccak.absorb 136 (Keccak.pad 136 0x1f msg) =
      soak (Keccak.absorb 136 msg) (msg.drop (136 * (msg.length / 136)) ++ tail (136 - msg.length % 136)) 1 := by
  have lt := length_tail (t := 136 - msg.length % 136) (by omega)
  rw [← soak_zero (Keccak.pad 136 0x1f msg), pad_tail', show (msg ++ tail (136 - msg.length % 136)).length / 136 = msg.length / 136 + 1 by
    simp [lt]; omega, soak_add, soak_prefix _ _ _ _ (by omega), soak_zero, List.drop_append_of_le_length (by omega)]

theorem finish (hP : P.Has common ρ γ) (hl : P.Loaded m) {msg : Bytes} {c : List Cell}
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = c) (hc : Takes msg c) :
    ∃ c', Gives msg 0 c' ∧ Ran P X (ρ "shake256_finish") [.ptr s] m .unset (m.write s c') := by
  obtain ⟨J, hJ, rfl⟩ := hc
  have hR : (msg.drop (136 * (msg.length / 136))).length = msg.length % 136 := by simp; omega
  have := finish_run (X := X) (R := msg.drop (136 * (msg.length / 136))) (J := J) hP hl (length_absorb msg) (by omega) (by rw [hR]; exact hJ) hs (by rw [hh, hR]; rfl)
  rw [hR, ← absorb_pad] at this
  have lt := length_tail (t := 136 - msg.length % 136) (by omega)
  exact ⟨_, ⟨bytes (msg.drop (136 * (msg.length / 136)) ++ tail (136 - msg.length % 136)), by simp [lt]; omega, rfl⟩, this⟩

theorem absorb_nothing (hP : P.Has common ρ γ) {msg : Bytes} {c : List Cell} {v : Val} (hv : v ≠ .unset)
    (hs : m.room s 384 8 = true) (hh : m.read s 384 = c) (hc : Takes msg c) :
    Ran P X (ρ "shake256_absorb") [.ptr s, v, .int 0] m .unset m := by
  obtain ⟨J, hJ, rfl⟩ := hc
  have hA := length_absorb msg
  have e : m.write s _ = m := hh ▸ Mem.write_read m s 384
  have hW := length_W hA
  have hR : (msg.drop (136 * (msg.length / 136))).length = msg.length % 136 := by simp; omega
  rw [show bytes (words (Keccak.absorb 136 msg ++ List.replicate 5 0)) = W (Keccak.absorb 136 msg) from rfl] at e
  conv => enter [5]; rw [← e]
  rw [← e]
  edge_enter hP
  edge [length_W hA]

end NistP.Edge.Shake
