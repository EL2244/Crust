import NistP.GoSmall.Asm.Space
import NistP.GoSmall.Asm.Served
import Isa.RealizableSound
/-! # The premises of Performs and Looks can be met, for all contents of the space, the table and the digits -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Witness

def lay (m : Mem) (a : W) (n : ℕ) (f : ℕ → Byte) : Mem := fun x => if (x - a).toNat < n then f (x - a).toNat else m x
def bytesOf (f : ℕ → W) (o : ℕ) : Byte := byteOf [f (o / 8)] (o % 8)

theorem lay_in {m a n f o} (h : o < n) (nw : a.toNat + n ≤ 2 ^ 64) : lay m a n f (a + .ofNat 64 o) = f o := by
  have : (a + .ofNat 64 o - a).toNat = o := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [lay, this, if_pos h]
theorem lay_out {m a n f b k o} (h : Apart a n b k) (ho : o < k) (nb : b.toNat + k ≤ 2 ^ 64) (na : a.toNat + n ≤ 2 ^ 64) : lay m a n f (b + .ofNat 64 o) = m (b + .ofNat 64 o) := by
  have := a.isLt
  rw [lay, if_neg]
  rw [BitVec.toNat_sub, toNat_plus (by omega)]; unfold Apart at h; omega
theorem word_of {m : Mem} {a f i} (h : ∀ j < 8, m (a + .ofNat 64 (8 * i + j)) = bytesOf f (8 * i + j)) : word m a i = f i :=
  Abi.eq_of_bytes _ _ fun j hj => by rw [byte_word _ _ _ _ hj, h j hj, bytesOf, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

def Abi.world (A : Abi) (nD size n len bytes : ℕ) : Contract :=
  ⟨0, [⟨nD, 0, 16 * A.below + 8 * (n + 2), true⟩, ⟨nD + 1, 0, 8 * size, true⟩, ⟨nD + 2, 0, 8 * len, true⟩, ⟨nD + 3, 0, bytes, true⟩], [(nD, 16, 0), (nD + 1, 8, 0), (nD + 2, 8, 0)],
    [(.reg A.sp, .ptr nD (.ofNat 64 (16 * A.below))), (.reg Loc.mxcsr, .c 0x1f80)], [], .any, []⟩

/-- Up to n arguments, a table of len words, and digits in so many bytes. -/
def Abi.Met (A : Abi) (p : Program) (size n len bytes : ℕ) : Prop :=
  ∃ env w sp τ δ, Loaded env p ∧ τ.toNat + 8 * len ≤ 2 ^ 64 ∧ δ.toNat + bytes ≤ 2 ^ 64 ∧ τ.toNat % 8 = 0 ∧
    (∀ x ∈ [(τ, 8 * len), (δ, bytes)], Apart x.1 x.2 (sp - .ofNat 64 A.below) A.below ∧ Apart x.1 x.2 w (8 * size)) ∧
    ∀ entry (args : List W) (m t : ℕ → W) (digits : ℕ → ℕ), args.length ≤ n → (∀ e ∈ A.fixed, e.1 < size ∧ m e.1 = e.2) →
      ∃ s, s.reg A.sp = sp ∧ A.Entry env p entry size w args s ∧ (∀ i < size, word s.mem w i = m i) ∧ (∀ i < len, word s.mem τ i = t i) ∧
        ∀ j, 2 * j + 2 ≤ bytes → digitAt s.mem δ j = digits j % 2 ^ 16

theorem Abi.met {A : Abi} {p size n len bytes} (h : realizable p (A.world p.data.length size n len bytes) = true) : A.Met p size n len bytes := by
  obtain ⟨env, β, hl, L, h⟩ := realizable_met h
  obtain ⟨s, P⟩ := h []
  generalize hD : p.data.length = nD at L P
  have m (r) (h : r ∈ (A.world nD size n len bytes).regions) : r ∈ (A.world nD size n len bytes).all p := List.mem_append_right _ h
  have m0 := m _ (.head _); have m1 := m _ (.tail _ (.head _)); have m2 := m _ (.tail _ (.tail _ (.head _))); have m3 := m _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n0 := L.nowrap _ m0; have n1 := L.nowrap _ m1; have n2 := L.nowrap _ m2; have n3 := L.nowrap _ m3
  have s01 := L.sep _ m0 _ m1 rfl (by simp); have s02 := L.sep _ m0 _ m2 rfl (by simp); have s03 := L.sep _ m0 _ m3 rfl (by simp)
  have s12 := L.sep _ m1 _ m2 rfl (by simp); have s13 := L.sep _ m1 _ m3 rfl (by simp); have s23 := L.sep _ m2 _ m3 rfl (by simp)
  have a0 := L.align _ (.head _); have a1 := L.align _ (.tail _ (.head _)); have a2 := L.align _ (.tail _ (.tail _ (.head _)))
  have sp : s.reg A.sp = β nD + .ofNat 64 (16 * A.below) := P.places _ (.head _)
  have mx : s.reg Loc.mxcsr = 0x1f80 := P.places _ (.tail _ (.head _))
  dsimp only at n0 n1 n2 n3 s01 s02 s03 s12 s13 s23 a0 a1 a2
  have e0 : (s.reg A.sp).toNat = (β nD).toNat + 16 * A.below := by rw [sp, toNat_plus (by omega)]
  have e1 : (s.reg A.sp - .ofNat 64 A.below).toNat = (β nD).toNat + 15 * A.below := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e0]; omega
  refine ⟨env, β (nD + 1), s.reg A.sp, β (nD + 2), β (nD + 3), hl, n2, n3, a2, ?_, fun entry args c t dg hn fx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simp only [Apart, e1] <;> omega
  let M := lay (lay (lay (lay s.mem (s.reg A.sp) (8 * (n + 2)) (bytesOf ((0 :: β (nD + 1) :: args).getD · 0))) (β (nD + 1)) (8 * size) (bytesOf c)) (β (nD + 2)) (8 * len) (bytesOf t))
    (β (nD + 3)) bytes fun o => .ofNat 8 (dg (o / 2) >>> (8 * (o % 2)))
  have space (i) (hi : i < size) : word M (β (nD + 1)) i = c i := word_of fun j hj => by
    simp only [M]
    rw [lay_out (k := 8 * size) (by unfold Apart; omega) (by omega) n1 n3, lay_out (k := 8 * size) (by unfold Apart; omega) (by omega) n1 n2, lay_in (by omega) n1]
  refine ⟨⟨s.reg, M, env.sym (.code entry)⟩, rfl, ⟨rfl, ?_, fun _ => by rw [show _ = _ from mx]; rfl, fun e he => (space _ (fx e he).1).trans (fx e he).2, fun j x e => ?_,
    by dsimp only; omega, by simp only [Apart, e1]; omega, fun _ => by dsimp only; omega, a1⟩, space, fun i hi => word_of fun j hj => ?_, fun j hj => ?_⟩
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_cons] at h2
    rw [List.getElem_map, List.getElem_range, word_of (f := ((0 :: β (nD + 1) :: args).getD · 0)) fun j hj => ?_]
    · simp [h2]
    · simp only [M]
      have nw : (s.reg A.sp).toNat + 8 * (n + 2) ≤ 2 ^ 64 := by omega
      rw [lay_out (k := 8 * (n + 2)) (by unfold Apart; omega) (by omega) nw n3, lay_out (k := 8 * (n + 2)) (by unfold Apart; omega) (by omega) nw n2,
        lay_out (k := 8 * (n + 2)) (by unfold Apart; omega) (by omega) nw n1, lay_in (by omega) nw]
  · have md : _ ∈ (A.world nD size n len bytes).all p := List.mem_append_left _ (Abi.dataRegions_mem (k := 0) e)
    have lt := hD ▸ (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨e2, al⟩ := L.data j x e
    have nw := L.nowrap _ md
    have d0 := L.sep _ m0 _ md rfl (by dsimp only; omega); have d1 := L.sep _ m1 _ md rfl (by dsimp only; omega)
    have d2 := L.sep _ m2 _ md rfl (by dsimp only; omega); have d3 := L.sep _ m3 _ md rfl (by dsimp only; omega)
    simp only [Nat.zero_add, Nat.add_zero, e2] at nw d0 d1 d2 d3 al
    refine ⟨al, nw, fun o ho => ?_, ?_⟩
    · simp only [M]
      rw [lay_out d3 ho nw n3, lay_out d2 ho nw n2, lay_out d1 ho nw n1, lay_out (by unfold Apart; omega) ho nw (by omega), ← e2]
      exact P.data j x e o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact d1
      · simp only [Apart, e1]; omega
  · simp only [M]
    rw [lay_out (k := 8 * len) (by unfold Apart; omega) (by omega) n2 n3, lay_in (by omega) n2]
  · have b0 : M (β (nD + 3) + .ofNat 64 (2 * j)) = _ := lay_in (by omega) n3
    have b1 : M (β (nD + 3) + .ofNat 64 (2 * j) + 1) = .ofNat 8 (dg ((2 * j + 1) / 2) >>> (8 * ((2 * j + 1) % 2))) := by
      rw [show (1 : W) = .ofNat 64 1 from rfl, plus]; exact lay_in (by omega) n3
    simp only [digitAt, Mem.word, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, show min 8 2 = 2 from rfl, Mem.readNat, b0, b1, BitVec.toNat_ofNat,
      show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, Nat.shiftRight_eq_div_pow]
    omega

theorem given_met {p size n len bytes} (h : realizable p (framedArm.world p.data.length size n len bytes) = true) : ∃ env w, Loaded env p ∧ ∀ entry (args : List W) (m : ℕ → W), args.length ≤ n →
    ∃ s, Given env p entry size w args s ∧ ∀ i < size, word s.mem w i = m i := by
  obtain ⟨env, β, hl, L, h⟩ := realizable_met h
  obtain ⟨s, P⟩ := h []
  generalize hD : p.data.length = nD at L P
  have m0 : _ ∈ (framedArm.world nD size n len bytes).all p := List.mem_append_right _ (.head _)
  have m1 : _ ∈ (framedArm.world nD size n len bytes).all p := List.mem_append_right _ (.tail _ (.head _))
  have n0 := L.nowrap _ m0; have n1 := L.nowrap _ m1; have s01 := L.sep _ m0 _ m1 rfl (by simp); have a0 := L.align _ (.head _)
  have sp : s.reg A64.spLoc = β nD + .ofNat 64 (16 * 32) := P.places _ (.head _)
  simp only [framedArm] at n0 n1 s01 a0
  have e0 : (s.reg A64.spLoc).toNat = (β nD).toNat + 16 * 32 := by rw [sp, toNat_plus (by omega)]
  have e1 : (s.reg A64.spLoc - 32).toNat = (β nD).toNat + 15 * 32 := by rw [BitVec.toNat_sub, e0]; simp; omega
  have nw : (s.reg A64.spLoc).toNat + 8 * (n + 2) ≤ 2 ^ 64 := by omega
  refine ⟨env, β (nD + 1), hl, fun entry args c hn => ⟨⟨s.reg, lay (lay s.mem (s.reg A64.spLoc) (8 * (n + 2)) (bytesOf ((0 :: args).getD · 0))) (β (nD + 1)) (8 * size) (bytesOf c), env.sym (.code entry)⟩,
    ⟨rfl, ?_, fun j x e => ?_, by dsimp only; omega, by simp only [Apart, e1]; omega, by dsimp only; omega⟩, fun i hi => word_of fun j hj => lay_in (by omega) n1⟩⟩
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, word_of (f := ((0 :: args).getD · 0)) fun j hj => ?_]
    · simp [h2]
    · dsimp only; rw [lay_out (k := 8 * (n + 2)) (by unfold Apart; omega) (by omega) nw n1, lay_in (by omega) nw]
  · have md : _ ∈ (framedArm.world nD size n len bytes).all p := List.mem_append_left _ (Abi.dataRegions_mem (k := 0) e)
    have lt := hD ▸ (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨e2, al⟩ := L.data j x e
    have nd := L.nowrap _ md
    have d0 := L.sep _ m0 _ md rfl (by dsimp only; omega); have d1 := L.sep _ m1 _ md rfl (by dsimp only; omega)
    simp only [Nat.zero_add, Nat.add_zero, e2, framedArm] at nd d0 d1 al
    refine ⟨al, nd, fun o ho => ?_, ?_⟩
    · dsimp only; rw [lay_out d1 ho nd n1, lay_out (by unfold Apart; omega) ho nd nw, ← e2]
      exact P.data j x e o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact d1
      · simp only [Apart, e1]; omega

variable {p : Program} {label : String} {A : Abi} {V : Trace.Vector} {q n len bytes : ℕ}

/-- What a unit does can be done from all contents of its sources. -/
theorem Performs.total {u} (h : ∀ env, Loaded env p → Performs env p label A V q u) (M : A.Met p V.size n len bytes) (fx : ∀ e ∈ A.fixed, e.1 < V.size ∧ A.fixed.lookup e.1 = some e.2)
    {l t} (e : V.task u (fun _ => 0) l = some t) (hn : l.length ≤ n) (src : ∀ i ∈ t.sources, i < V.size ∧ A.fixed.lookup i = none) (mem : ℕ → W) :
    ∃ m0 m', t.sources.map mem = t.sources.map m0 ∧ V.Does q u l m0 m' := by
  obtain ⟨env, w, sp, τ, δ, hl, -, -, -, -, M⟩ := M
  obtain ⟨entry, -, T, h⟩ := h env hl
  obtain ⟨s, -, E, c, -⟩ := M entry (l.map (.ofNat 64)) (fun i => (A.fixed.lookup i).getD (mem i)) mem id (by simpa using hn) fun x hx => ⟨(fx x hx).1, by rw [(fx x hx).2]; rfl⟩
  obtain ⟨_, s', -, -, d, -⟩ := h l t w s (fun _ _ => 0) e E
  exact ⟨_, _, List.map_congr_left fun i hi => by rw [c i (src i hi).1, (src i hi).2]; rfl, d⟩

/-- The same for a lookup, with all tables and digits. -/
theorem Looks.total (h : ∀ env, Loaded env p → Looks env p label A V q) (M : A.Met p V.size n len bytes) (fx : ∀ e ∈ A.fixed, e.1 < V.size ∧ A.fixed.lookup e.1 = some e.2)
    {k off count nums c} (e : V.scan k off count nums = some c) (hn : c.slots.length ≤ n) (hk : k ≤ len) (hb : 2 * count + c.over ≤ bytes)
    (near : ∀ i, Trace.Task.Near ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩ i → i < V.size) (js : ∀ x ∈ c.lanes, x.2.1 < count) (t : List W) (ht : t.length = k) (digits : ℕ → ℕ) :
    ∃ m' : ℕ → W, ∀ x ∈ c.lanes, let d := digits x.2.1 % 2 ^ 15; d / 2 < k / (2 * V.planes) → ∀ v, V.Holds q V.stored (V.entry t 1 (d / 2) x.2.2) v →
      V.Holds q x.1.cls (x.1.cells.map m') (if x.2.2 = 1 ∧ d % 2 = 1 then -v else v) := by
  obtain ⟨env, w, sp, τ, δ, hl, n1, n2, al, ap, M⟩ := M
  obtain ⟨entry, -, T, h⟩ := h env hl
  obtain ⟨s, rfl, E, -, tb, dg⟩ := M entry (c.slots.map fun | .num n => .ofNat 64 n | .table o => τ + .ofNat 64 (8 * o) | .digits => δ | .unused => 0)
    (fun i => (A.fixed.lookup i).getD 0) (t.getD · 0) digits (by simpa using hn) fun x hx => ⟨(fx x hx).1, by rw [(fx x hx).2]; rfl⟩
  have nw := E.nowrap.2.2
  simp only [List.forall_mem_cons, Apart] at ap
  obtain ⟨_, s', -, -, -, d, -⟩ := h k off count nums c w τ δ _ s (fun _ _ => 0) e (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x _ => by cases x <;> trivial)) E (by omega) (by omega) al (by
    simp only [List.forall_mem_cons, Apart]
    refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩, nofun⟩ <;> have := near i hi <;> rw [toNat_plus (by omega)] <;> omega)
  refine ⟨word s'.mem w, fun x hx => ?_⟩
  have := d x hx
  rwa [dg _ (by have := js x hx; omega), Nat.mod_mod_of_dvd _ (by decide), show (List.range k).map (word s.mem τ) = t from
    List.ext_getElem (by simp [ht]) fun i a b => by simp [tb i (by omega), b]] at this

end NistP.GoSmall.Asm
