import NistP.GoSmall.Asm.Frames
import NistP.GoSmall.Asm.RunsBase
/-! # A turn on runs of elements -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace Trace.Trios
set_option maxHeartbeats 400000

variable {env : Env} {p : Program} {S : Seg} {F : Calls} {z : Where} {s s' : State} {P : Pass} {L : ℕ}

def elem (L : ℕ) (m : Mem) (w : W) (i : ℕ) : List W := (List.range L).map fun k => word m w (192 + 680 * k + i)
theorem elem_el (m w i c) : (el L i c).cells.map (word m w) = elem L m w i := by simp [el, inPlanes, elem]
/-- A word of the elements from x − 2 on. -/
def InEl (L x n c : ℕ) : Prop := ∃ k < L, 190 + 680 * k + x ≤ c ∧ c < 190 + 680 * k + x + n
def addr (w : W) (i : ℕ) : W := w + .ofNat 64 (8 * (192 + i))

theorem addr_plus (w : W) {i a b : ℕ} (h : 8 * (192 + i) = 8 * a + b) : addr w i = w + .ofNat 64 (8 * a) + .ofNat 64 b := by rw [plus, ← h]; rfl

theorem Rule.spec {R : Rule} {k c} (h : R.ok k c = true) {r} (a : R.lo ≤ r) (b : r ≤ R.hi) {x : List W} (e : x.getD 0 0 = .ofNat 64 r - .ofNat 64 R.shift) :
    (∀ y ∈ ((total c).fn 0 x).drop k, y ≠ 0) ∧ (k ≠ 0 → ((total c).fn 0 x).getD 0 0 = .ofNat 64 r - .ofNat 64 R.less) ∧ R.picked.map (((total c).fn 0 x).getD · 0) = (total R.g).fn 0 x := by
  simp only [Rule.ok, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨w, n⟩, g⟩, h⟩ := h
  obtain ⟨h1, h2⟩ := h r (List.mem_range'_1.2 ⟨a, by omega⟩)
  refine ⟨fun y hy => ?_, fun k0 => (holdsAt_sound (h2.resolve_left k0) w n _ e).2 0 (by simp), (pick_eval ..).symm.trans (sameFn_sound (Inlines.nil _) g x)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have l : ((total c).fn 0 x).length = c.outs.length := List.length_map ..
  have := (holdsAt_sound h1 w n ⟨fun _ _ => [], fun _ _ => True⟩ e).2 i (by simpa [l] using hi)
  simp only [List.getElem_drop, List.getElem_replicate] at this ⊢
  rw [List.length_drop] at hi
  have : ((total c).fn 0 x).getD (k + i) 0 = 1 := this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  exact fun z => absurd (z.symm.trans this) (by decide)

theorem take_one (l : List W) : (l.take 1).getD 0 0 = l.getD 0 0 := by cases l <;> rfl
theorem minus_zero (a : W) : a - 0 = a := BitVec.sub_zero a
theorem sub_ofNat {r k : ℕ} (h : k ≤ r) : BitVec.ofNat 64 r - .ofNat 64 k = .ofNat 64 (r - k) := by
  rw [show r = r - k + k by omega, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

/-- Where base b lies: y 0 is d. -/
def place (y : ℕ → ℕ) (b : ℕ) : ℕ := if b = 3 then 868 else 190 + y b
def sideOf (P : Pass) (d y : ℕ) : Option ℕ := if y + P.lo + P.len ≤ d + 2 ∨ d + 2 + P.r ≤ y + P.lo then none else some (y + 2 - d)

structure Pass.Good (P : Pass) (y : ℕ → ℕ) : Prop where
  r : 1 ≤ P.r ∧ y 0 + P.r ≤ 676 ∧ 0 < P.len ∧ P.spare ≤ 2
  sides : ∀ s ∈ P.sides.zipIdx 1, s.2 ≤ 2 ∧ y s.2 + P.lo + P.len ≤ (if P.spare = 0 then 680 else 678) ∧ s.1 = sideOf P (y 0) (y s.2) ∧ (s.1 ≠ none → y 0 ≤ y s.2 + P.lo ∧ y 0 ≤ y s.2 + 2)

variable {y : ℕ → ℕ}
theorem Pass.Good.win (g : P.Good y) {v} (h : v ∈ P.wins) : v = ⟨0, 2, 2 + P.r, true⟩ ∨ (P.spare ≠ 0 ∧ v = ⟨3, 0, P.spare, true⟩) ∨
    v.w = false ∧ ∃ s ∈ P.sides.zipIdx 1, place y v.b + v.lo = 190 + y s.2 + P.lo ∧ place y v.b + v.hi = 190 + y s.2 + P.lo + P.len ∧
      (v.b ≠ 0 → y s.2 + P.lo + P.len ≤ y 0 + 2 ∨ y 0 + 2 + P.r ≤ y s.2 + P.lo) := by
  simp only [Pass.wins, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨s, hs, rfl⟩ | h
  · exact .inl h
  · obtain ⟨a, -, b, c⟩ := g.sides s hs
    have one := (List.mem_zipIdx hs).1
    refine .inr (.inr ?_)
    obtain ⟨_ | e, k⟩ := s <;> simp only [sideOf] at b <;> split at b <;> try cases b
    · have k3 : k ≠ 3 := by dsimp only at a; omega
      exact ⟨rfl, _, hs, by simp [sideWin, place, k3], by simp [sideWin, place, k3]; omega, fun _ => ‹_›⟩
    · have := c nofun
      exact ⟨rfl, _, hs, by simp [sideWin, place] at *; omega, by simp [sideWin, place] at *; omega, fun h => absurd rfl h⟩
  · split at h
    · cases h
    · exact .inr (.inl ⟨‹_›, List.mem_singleton.1 h⟩)

theorem Pass.Good.fits (g : P.Good y) (w : S.wins = P.wins) (e : S.stride = 680 ∧ S.limbs ≤ 9) (f : ∀ r ∈ S.flats, r.2.1 ≤ 190 ∧ r.1 < r.2.1) : S.Fits (place y) 190 6312 := by
  have r := g.r
  refine ⟨by rw [e.1]; omega, f, fun v hv => ?_, fun v hv t v' hv' ne => ?_⟩
  · rw [e.1]
    rcases g.win (w ▸ hv) with rfl | ⟨n, rfl⟩ | ⟨-, s, hs, a, b, -⟩
    · simp only [place]; simp; omega
    · simp only [place]; simp; omega
    · have := (g.sides s hs).2.1; split at this <;> omega
  · rcases g.win (w ▸ hv) with rfl | ⟨n, rfl⟩ | ⟨a, -⟩
    · rcases g.win (w ▸ hv') with rfl | ⟨n, rfl⟩ | ⟨-, s, hs, a, b, c⟩
      · cases ne rfl
      · simp only [place]; simp; omega
      · have := c ne.symm; rw [a, b]; simp only [place]; simp; omega
    · rcases g.win (w ▸ hv') with rfl | ⟨n, rfl⟩ | ⟨-, s, hs, a, b, c⟩
      · simp only [place]; simp; omega
      · cases ne rfl
      · have := (g.sides s hs).2.1; rw [if_neg n] at this; rw [a, b]; simp only [place]; simp; omega
    · simp [a] at t

theorem Pass.Good.sees (g : P.Good y) (w : S.wins = P.wins) (e : S.stride = 680) {st c} (h : S.Sees (place y) st c) :
    (∃ r ∈ S.flats, (st → r.2.2) ∧ r.1 ≤ c ∧ c < r.2.1) ∨ InEl S.limbs (y 0 + 2) P.r c ∨ InEl S.limbs 678 P.spare c ∨ st = false ∧ ∃ s ∈ P.sides.zipIdx 1, InEl S.limbs (y s.2 + P.lo) P.len c := by
  rcases h with h | ⟨v, hv, t, k, hk, a, b⟩
  · exact .inl h
  rw [e] at a b
  rcases g.win (w ▸ hv) with rfl | ⟨n, rfl⟩ | ⟨n, s, hs, c, d, -⟩
  · exact .inr (.inl ⟨k, hk, by simp [place] at a; omega, by simp [place] at b; omega⟩)
  · exact .inr (.inr (.inl ⟨k, hk, by simp [place] at a; omega, by simp [place] at b; omega⟩))
  · exact .inr (.inr (.inr ⟨by simpa [n] using t, s, hs, k, hk, by omega, by omega⟩))

theorem places_elem {b j i} (a : S.stride = 680) (e : z.o b + j = 192 + i) : (S.places (.plane b j)).map (z.get s) = elem S.limbs s.mem z.w i := by
  simp only [Seg.places, elem, List.map_map, a]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, Nat.add_comm 2, Where.get]; congr 1; omega

theorem places_lane {r j} : (S.places (.lane r j)).map (z.get s) = (List.range S.limbs).map fun k => s.reg (Loc.v (r + k) j) := by simp only [Seg.places, List.map_map]; rfl

theorem Pass.Good.source (g : P.Good y) (o : z.o = place y) (a : S.stride = 680) {t} (ht : t ∈ P.sides.zipIdx 1) (j) : (S.places (sideEl j t)).map (z.get s) = elem S.limbs s.mem z.w (y t.2 + j) := by
  obtain ⟨b, -, c, d⟩ := g.sides t ht
  obtain ⟨_ | e, k⟩ := t <;> refine places_elem a ?_ <;> simp only [o, place]
  · split <;> omega
  · have := d nofun
    simp only [sideOf] at c; split at c <;> cases c; simp at *; omega

theorem Pass.Good.pointer (g : P.Good y) (o : z.o = place y) {t} (ht : t ∈ P.sides.zipIdx 1) (back x) : z.Is env x (sidePtr back t) (addr z.w (y t.2) - back) := by
  obtain ⟨b, -, c, d⟩ := g.sides t ht
  have f (a b u : W) : a + (b - u) = a + b - u := by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  obtain ⟨_ | e, k⟩ := t
  · rw [sidePtr, Nat.add_comm]
    refine .trans (congrArg (· - back) (addr_plus (b := 16) (a := z.o k) _ ?_)) (f ..).symm
    have k3 : k ≠ 3 := by dsimp only at b; omega
    simp [o, place, k3]; omega
  · have := d nofun
    simp only [sideOf] at c; split at c <;> cases c
    refine .trans (congrArg (· - back) (addr_plus (a := z.o 0) _ ?_)) (f ..).symm
    simp [o, place] at this ⊢; omega

theorem is_eq {x x' v a b} (h : z.Is env x v a) (k : z.Is env x' v b) (c : closed v) : a = b := by
  cases v <;> first | exact h.trans k.symm | (rename_i b _; match b with | 0 | 1 | _ + 2 => exact h.trans k.symm) | cases c

/-- An element that the piece does not write. -/
theorem elem_keep (ok : z.room.Ok env p s.mem) (f : S.Fits z.o 190 z.size) (A : S.After env F z s s') (sz : z.size = 6312) (l : L ≤ 9) {e} (he : e < 680)
    (n : ∀ k < L, ¬ S.Sees z.o true (192 + 680 * k + e)) : elem L s'.mem z.w e = elem L s.mem z.w e :=
  List.map_congr_left fun k hk => word_spared ok f A (by have := List.mem_range.1 hk; omega) (n k (List.mem_range.1 hk))

theorem Pass.Good.keep (g : P.Good y) (w : S.wins = P.wins) (a : S.stride = 680 ∧ S.limbs ≤ 9) (o : z.o = place y) (ok : z.room.Ok env p s.mem) (f : S.Fits z.o 190 z.size) (A : S.After env F z s s') (sz : z.size = 6312)
    {e} (he : e < if P.spare = 0 then 678 else 676) (n : e < y 0 ∨ y 0 + P.r ≤ e) : elem S.limbs s'.mem z.w e = elem S.limbs s.mem z.w e := by
  have r := g.r
  refine elem_keep ok f A sz a.2 (by split at he <;> omega) fun k hk h => ?_
  rcases g.sees w a.1 (o ▸ h) with ⟨r, hr, -, -, b⟩ | ⟨j, -, b, c⟩ | ⟨j, -, b, c⟩ | ⟨h, -⟩
  · have := f.2.1 r hr; omega
  · split at he <;> omega
  · split at he <;> omega
  · cases h

theorem copy_fn {t : Trie Fn} (h : t.get 7 = some (copy L)) {x : List W} (l : x.length = L) : (List.range L).map (((meaning t).fn 7 x).getD · 0) = x := by
  refine List.ext_getElem (by simp [l]) fun i a b => ?_
  simp [meaning, h, total, copy, Fn.eval, Fn.nodes, Atom.eval, l ▸ b, b]

theorem Maps.two {V : Vector} {m f a b c d g} {u v : List W × ZMod m} (h : Maps V m f [a, b] c g) (x : V.Holds m a u.1 u.2) (y : V.Holds m b v.1 v.2) (e : d = (List.range V.planes).map ((f (u.1 ++ (v.1 ++ []))).getD · 0)) : V.Holds m c d (g [u.2, v.2]) :=
  e ▸ h [(u.1, a, u.2), (v.1, b, v.2)] rfl (List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2 y⟩)

theorem lanes_mem {t : Task} {d n c} {cl : ℕ → ℕ} {E : ℕ → Elem} {more} (e : t.lanes = (List.range n).map (fun i => (el L (d + i) (cl i), E i)) ++ more) (h : InEl L (d + 2) n c) : c ∈ t.written := by
  obtain ⟨k, hk, a, b⟩ := h
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, e ▸ List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (show c - (192 + 680 * k + d) < n by omega))), List.mem_map.2 ⟨k, List.mem_range.2 hk, ?_⟩⟩)
  omega
theorem around_mem {a n c} (h : InEl L a (n + 4) c) : ∃ r ∈ around L a n, r.1 ≤ c ∧ c < r.1 + r.2 :=
  let ⟨k, hk, u, v⟩ := h; ⟨_, List.mem_map_of_mem (List.mem_range.2 hk), u, v⟩
theorem InEl.mono {x n x' n' c} (h : InEl L x n c) (a : x' ≤ x) (b : x + n ≤ x' + n') : InEl L x' n' c :=
  let ⟨k, hk, u, v⟩ := h; ⟨k, hk, by omega, by omega⟩

theorem pointers_at (w : W) (i : ℕ) : w + 1536 + Op.eval .shl (.ofNat 64 i) 3 0 = addr w i := by
  rw [shl3, show (1536 : W) = .ofNat 64 1536 from rfl, plus, addr, show 1536 + 8 * i = 8 * (192 + i) by omega]

end NistP.GoSmall.Asm.Arm
