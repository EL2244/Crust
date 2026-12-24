import NistP.GoSmall.Asm.Seek
import NistP.GoSmall.Check.VectorPlanes
import NistP.GoSmall.Asm.Runs.Scan384Parts
import NistP.GoSmall.Asm.Runs.Scan521Parts
import NistP.GoSmall.Asm.Runs.Scan384x0
import NistP.GoSmall.Asm.Runs.Scan384x1
import NistP.GoSmall.Asm.Runs.Scan384x2
import NistP.GoSmall.Asm.Runs.Scan384x3
import NistP.GoSmall.Asm.Runs.Scan384x4
import NistP.GoSmall.Asm.Runs.Scan384x5
import NistP.GoSmall.Asm.Runs.Scan521x0
import NistP.GoSmall.Asm.Runs.Scan521x1
import NistP.GoSmall.Asm.Runs.Scan521x2
import NistP.GoSmall.Asm.Runs.Scan521x3
import NistP.GoSmall.Asm.Runs.Scan521x4
import NistP.GoSmall.Asm.Runs.Scan521x5
import NistP.Spec.Params
/-! # scan384 and scan521 -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace

set_option Elab.async false
set_option maxRecDepth 100000

theorem sub_limbs {p : ℕ} : ∀ (x b : List W) (a : List ℕ) (f l : List ℤ), List.Forall₂ (fun (w : ℤ) r => r.1 ≤ w ∧ w ≤ r.2) (x.map (·.toNat)) (f.map ((0 : ℤ), ·)) →
    List.Forall₂ (fun (b : W) (r : ℤ × ℤ) => r.1 ≤ b.toNat ∧ b.toNat ≤ r.2) b (f.zip l) → f.length = l.length →
    List.Forall₂ (fun (w : ℤ) r => r.1 ≤ w ∧ w ≤ r.2) (x.map (·.toNat)) (l.map ((0 : ℤ), ·)) ∧
    List.Forall₂ (fun (w : ℤ) r => r.1 ≤ w ∧ w ≤ r.2) ((List.zipWith (· - ·) b x).map (·.toNat)) (l.map ((0 : ℤ), ·)) ∧
    ((a.zip ((List.zipWith (· - ·) b x).map fun w => (w.toNat : ℤ))).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum =
      ((a.zip (b.map fun w => (w.toNat : ℤ))).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum - ((a.zip (x.map fun w => (w.toNat : ℤ))).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum
  | [], _, _, [], [], _, .nil, _ => by simp
  | _ :: _, _, _, [], _, h, _, _ | [], _, _, _ :: _, _, h, _, _ => by cases h
  | w :: x, _, a, _ :: f, _ :: l, .cons h1 h, .cons (a := v) (l₁ := b) k1 k, e => by
    have s : (v - w).toNat = v.toNat - w.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; dsimp only at *; omega)
    have ih (a) := sub_limbs (p := p) x b a f l h k (by simpa using e)
    refine ⟨.cons (by dsimp only at *; omega) (ih []).1, .cons (by dsimp only at *; omega) (ih []).2.1, ?_⟩
    cases a with
    | nil => simp
    | cons n a =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, List.sum_cons, (ih a).2.2, s]
      rw [Nat.cast_sub (by dsimp only at *; omega)]; push_cast; ring

theorem less_each {b : List W} {n} (h : b.length = n) (f : ℕ → W) : (List.range n).map (fun k => b.getD k 0 - f k) = List.zipWith (· - ·) b ((List.range n).map f) :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by
    have : i < b.length := by simpa [h] using h1
    simp [List.getD_eq_getElem?_getD, this]

def scanAbi : Abi := { a64 := false, cleared := [Loc.k 1, Loc.k 2] }

theorem looks {env p label big m} {U : Scanner} (hl : Loaded env p) (at' : p.labels.lookup label = some U.entry) (ok : U.fnsOk p = true)
    (counts : ∀ i < 6, U.countsOk p (1 + 16 * i) 16 = true) (L : U.limbs = (planes big).planes) (len : U.bias.length = U.limbs)
    (fit : List.Forall₂ (fun (b : W) (r : ℤ × ℤ) => r.1 ≤ b.toNat ∧ b.toNat ≤ r.2) U.bias ((Planes.most big 17).zip (Planes.most big 16)))
    (zero : (((planes big).bits.zip (U.bias.map fun w => (w.toNat : ℤ))).map fun e => (2 : ZMod m) ^ e.1 * e.2).sum = 0) : Looks env p label scanAbi (planes big) m := by
  choose T h using Seek.sound hl ok fun x a b => by
    simpa using List.all_eq_true.1 (counts ((x - 1) / 16) (by omega)) x (List.mem_range'_1.2 (by omega))
  let of (shown : List W) (w : W) (args : List W) : Seek :=
    ⟨shown.headD 0, w, args.getD 5 0, args.getD 2 0, (args.getD 0 0).toNat, (args.getD 1 0).toNat, (args.getD 3 0).toNat, (args.getD 6 0).toNat / (16 * U.limbs)⟩
  refine ⟨_, at', fun a w l => T (of a w l), fun len off n nums c w τ δ args s u e => ?_⟩
  intro t low slots E n1 n2 _ ap
  have l11 : 0 < U.limbs ∧ U.limbs ≤ 11 := by rw [L]; cases big <;> decide
  replace e : Planes.scan U.limbs len off n nums = some c := L ▸ e
  unfold Planes.scan at e
  split at e; swap; · cases e
  rename_i d a
  obtain ⟨cs, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; clear e
  simp only [Planes.room, Planes.apart, List.mem_map, List.mem_range'_1, decide_eq_true_eq, Bool.or_eq_true] at cs
  obtain ⟨rfl, c1, c2, c3, c4, c5, G, c6, rfl⟩ := cs
  obtain _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨-, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨-, ⟨⟩⟩⟩⟩⟩⟩⟩⟩⟩ := slots
  rename_i δ z1 z2
  have big' : 16 * U.limbs * G ≤ 16 * 11 * 33 := Nat.mul_le_mul (by omega) (by omega)
  have eg : of (scanAbi.shown s) w [.ofNat 64 d, .ofNat 64 a, δ, .ofNat 64 n, z1, τ + .ofNat 64 (8 * 0), .ofNat 64 (16 * U.limbs * G), z2] = ⟨s.reg 4, w, τ, δ, d, a, n, G⟩ := by
    simp only [of, List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat, Seek.mk.injEq, true_and]
    refine ⟨rfl, by simp, by omega, by omega, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by omega)]
  simp only [eg]
  have lo : s.reg scanAbi.sp - .ofNat 64 scanAbi.below = s.reg 4 := BitVec.sub_zero _
  have rm : scanAbi.room (planes big).size w (s.reg scanAbi.sp) 8 = Seek.room ⟨s.reg 4, w, τ, δ, d, a, n, G⟩ := by rw [Abi.room, lo]; rfl
  have wr (i) : i ∈ t.written ↔ Seek.Run ⟨s.reg 4, w, τ, δ, d, a, n, G⟩ U.limbs n i := by
    simp only [t, Task.written, Seek.Run, Planes.el, inPlanes, List.nil_append, List.flatMap_nil, List.append_nil, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl | rfl⟩, m⟩ <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m <;> exact ⟨k, List.mem_range.1 hk, j, hj, by omega⟩
    · rintro ⟨k, hk, j, hj, rfl | rfl⟩
      exacts [⟨_, ⟨j, hj, .inl rfl⟩, List.mem_map.2 ⟨k, List.mem_range.2 hk, by omega⟩⟩, ⟨_, ⟨j, hj, .inr rfl⟩, List.mem_map.2 ⟨k, List.mem_range.2 hk, by omega⟩⟩]
  have ar := E.given
  simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, Nat.reduceAdd] at ar
  obtain ⟨k, s', r, ⟨back, k1, k2, M⟩, S⟩ := h ⟨s.reg 4, w, τ, δ, d, a, n, G⟩ s u ⟨E.rip, rfl, by
      simp only [List.map, show s.reg 4 = s.reg scanAbi.sp from rfl, ar]; simp, rm ▸ E.ok.1, by dsimp only; omega, ⟨n1, n2⟩,
    fun i hi => ⟨(ap _ (.head _)).2 i (.inl ((wr i).2 hi)), (ap _ (.tail _ (.head _))).2 i (.inl ((wr i).2 hi))⟩⟩
  refine ⟨k, s', r, back, by simp [scanAbi, k1, k2], fun x hx => ?_, fun x => (M.rest x).imp_right (Or.imp (fun ⟨_, c, _⟩ => nomatch c) fun ⟨i, q, y⟩ => ⟨i, (wr i).2 q, y⟩), fun e he => ?_⟩
  · have mx := M.x; have my := M.y
    let g : Seek := ⟨s.reg 4, w, τ, δ, d, a, n, G⟩
    have few {e} (lt : e < 16 * U.limbs * G / (2 * (planes big).planes)) : e < 8 * G := by
      rwa [← L, show 16 * U.limbs * G = 2 * U.limbs * (8 * G) by ring, Nat.mul_div_cancel_left _ (by omega)] at lt
    have en (j y) (hy : y ≤ 1) (lt : g.digit s j / 2 < 8 * G) : (planes big).entry ((List.range (16 * U.limbs * G)).map (word s.mem τ)) 1 (g.digit s j / 2) y =
        (List.range U.limbs).map fun k => g.entry U.limbs s j (y * U.limbs + k) := by
      show (Planes.place (planes big).planes 1 0 _ y).map _ = _
      rw [← L, Planes.place, List.map_map]
      refine List.map_congr_left fun k hk => getD_range_map _ _ _ _ ?_
      have := List.mem_range.1 hk
      have : (g.digit s j / 2 / 8 + 1) * (16 * U.limbs) ≤ G * (16 * U.limbs) := Nat.mul_le_mul_right _ (by omega)
      have : y * U.limbs ≤ 1 * U.limbs := Nat.mul_le_mul_right _ hy
      beta_reduce; rw [if_pos rfl, Nat.mul_assoc _ 16, Nat.mul_comm _ G]; rw [Nat.add_mul] at *; omega
    have cells (i c) : (Planes.el U.limbs i c).cells.map (word s'.mem w) = (List.range U.limbs).map fun k => word s'.mem w (0 + 1032 * k + i) := List.map_map
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨j, hj, rfl | rfl⟩ := hx <;> intro lt v hv <;> replace lt : g.digit s j / 2 < 8 * G := few lt
    · replace hv : (planes big).Holds m 17 _ v := (congrArg ((planes big).Holds m 17 · v) (en j 0 (by decide) lt)).mp hv
      show (planes big).Holds m 17 ((Planes.el U.limbs (d + j) 17).cells.map _) v
      rw [cells, List.map_congr_left (g := fun k => g.entry U.limbs s j (0 * U.limbs + k)) fun k hk => by
        rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, ← Nat.add_assoc]; exact mx j hj hj lt k (List.mem_range.1 hk)]
      exact hv
    · replace hv : (planes big).Holds m 17 _ v := (congrArg ((planes big).Holds m 17 · v) (en j 1 (by decide) lt)).mp hv
      refine (congrArg ((planes big).Holds m 16 ((Planes.el U.limbs (a + j) 16).cells.map (word s'.mem w))) (if_congr (Q := g.digit s j % 2 = 1) (and_iff_right rfl) rfl rfl)).mpr ?_
      have q := sub_limbs (p := m) _ _ (planes big).bits _ _ hv.2.1 fit (by cases big <;> rfl)
      rw [cells, List.map_congr_left (g := fun k => if g.digit s j % 2 = 1 then U.bias.getD k 0 - g.entry U.limbs s j (1 * U.limbs + k) else g.entry U.limbs s j (1 * U.limbs + k)) fun k hk => by
        rw [Nat.one_mul, Nat.zero_add, ← Nat.add_assoc]; exact my j hj hj lt k (List.mem_range.1 hk)]
      by_cases odd : g.digit s j % 2 = 1
      · rw [if_pos odd, List.map_congr_left fun _ _ => if_pos odd, less_each len]
        refine ⟨by simp [len, ← L], q.2.1, ?_⟩
        exact (congrArg _ q.2.2).trans (by rw [zero, ← hv.2.2]; exact (mul_sub ..).trans (by rw [mul_zero, zero_sub]; rfl))
      · rw [if_neg odd, List.map_congr_left fun _ _ => if_neg odd]
        exact ⟨hv.1, q.1, hv.2.2⟩
  · have := S e he
    by_cases o : Seek.Other ⟨s.reg 4, w, τ, δ, d, a, n, G⟩ U.limbs e
    · exact .inr o
    · refine .inl (Room.Sees.touches (size := (planes big).size) (rm ▸ this.mono (fun i ⟨k, hk, j, hj, c⟩ => .inr (.inr ?_)) o))
      simp only [t, Planes.run, List.mem_append, List.mem_map, List.mem_range]
      rcases c with rfl | rfl
      exacts [⟨_, .inl ⟨k, hk, rfl⟩, by dsimp only at *; omega⟩, ⟨_, .inr ⟨k, hk, rfl⟩, by dsimp only at *; omega⟩]

variable {env : Env} (hl : Loaded env ifma)
include hl

/-- STATUS: scan384, as Go linked it, looks up 1 to 96 digits in tables of 8 to 256 entries in constant time, and clears the masks that it makes of them. -/
theorem scan384_ok : Looks env ifma "Lgo_scan384" scanAbi (planes false) params384.p :=
  looks hl (by kernel_decide) Runs.parts384 (fun i h => by
    interval_cases i; exacts [Runs.counts384x0, Runs.counts384x1, Runs.counts384x2, Runs.counts384x3, Runs.counts384x4, Runs.counts384x5]) rfl rfl (by decide +kernel) (by decide +kernel)

/-- STATUS: scan521, as Go linked it, looks entries up in constant time, as scan384 does. -/
theorem scan521_ok : Looks env ifma "Lgo_scan521" scanAbi (planes true) params521.p :=
  looks hl (by kernel_decide) Runs.parts521 (fun i h => by
    interval_cases i; exacts [Runs.counts521x0, Runs.counts521x1, Runs.counts521x2, Runs.counts521x3, Runs.counts521x4, Runs.counts521x5]) rfl rfl (by decide +kernel) (by decide +kernel)

end NistP.GoSmall.Asm
