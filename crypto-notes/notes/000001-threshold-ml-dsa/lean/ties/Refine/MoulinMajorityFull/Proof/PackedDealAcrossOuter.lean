import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PackedDealAcross
open Moulin
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Finset
open moulin_majority_full.program (Program)

theorem paley_val : PALEY.val = 44 := by unfold PALEY; rfl

theorem across_outer {pts : Bool → ℕ → Fp} {c : Program} {m : Prog} (_h : Is c m) (_hf : m.Fine pts) {x : program.Wires}
    {vx : Wv} (hw : IsW c x vx) {n : ℕ} {f : Ys → ℕ → Fp} (hh : m.Has vx (44 * n) f) (cc : Usize) (hcc : cc.val = n)
    (hn0 : 0 < n) (hn1 : n ≤ 128) (hfit : m.Fits (45 * 44 * n)) (hk : m.kept.length + 44 * 44 * n < 2 ^ 31 - 1)
    (it : core.ops.range.Range Usize) (c0 : Program) (ins : alloc.vec.Vec (program.Wires × program.By))
    (h1 : it.start.val ≤ 44) (he : it.end.val = 44) (hinv : AcrossInv pts c m vx n it.start.val c0 ins)
    (hil : ins.val.length = it.start.val) :
    packed.blocks.across_units_loop0 it c0 x cc ins ⦃ r => AcrossInv pts c m vx n 44 r.1 r.2 ⦄ := by
  have hmade : m.Made vx := fun i hi => (hh.val i (by rw [hh.len] at hi; exact hi)).1
  have hx32 : vx.len < 2 ^ 32 := by rw [hw.1]; simp only [wv]; scalar_tac
  unfold packed.blocks.across_units_loop0
  refine loop.spec_decr_nat (fun z => 44 - z.1.start.val)
    (fun z => z.1.start.val ≤ 44 ∧ z.1.end = it.end ∧ AcrossInv pts c m vx n z.1.start.val z.2.1 z.2.2 ∧
      z.2.2.val.length = z.1.start.val) _ _ _ ?_ ⟨h1, rfl, hinv, hil⟩
  rintro ⟨it', c', ins'⟩ ⟨a1, a2, ⟨m', hA, hl, hkp, hins⟩, a4⟩
  unfold packed.blocks.across_units_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨b, it'', hq, hs, he'⟩
    subst hq
    simp only []
    set B := it'.start.val with hB
    have hb44 : B < 44 := by rw [a2, he] at hlt; exact hlt
    have g := hA.adds.grows
    have hw' : IsW c' x vx := hw.ext hA.ext
    have hh' := hh.grows g
    have hmade' : m'.Made vx := fun i hi => (hh'.val i (by rw [hh'.len] at hi; exact hi)).1
    have hpal := paley_val
    have hlen : vx.len = 44 * cc.val := by rw [hh.len, hcc]
    have z0 : ({ start := 0#usize, «end» := PALEY } : core.ops.range.Range Usize).start.val = 0 := rfl
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step with across_middle hA.is hw' hmade' cc it'.start (by omega) hb44 hlen hx32
      { start := 0#usize, «end» := PALEY } (alloc.vec.Vec.with_capacity U32 i0) (alloc.vec.Vec.with_capacity _ i1)
      (Nat.zero_le _) hpal (by rw [z0, Nat.zero_mul]; rfl) ⟨by simp [alloc.vec.Vec.with_capacity], by rw [z0, Nat.zero_mul]; rfl⟩
      as ⟨ws, fs, hws, hfs1, hfs2⟩
    have hget : ∀ p < 44 * n, vx.get m'.lists (n * B + p % n) = vx.get m.lists (n * B + p % n) := by
      intro p hp
      have : n * B + p % n < 44 * n := by
        have := Nat.mod_lt p hn0; have : n * B + n ≤ 44 * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb44
        omega
      exact hh.get_grows g this
    have hwsl : (alloc.vec.Vec.deref ws).val.map (·.val) = lb m vx n B := by
      have hdv : (alloc.vec.Vec.deref ws).val = ws.val := by simp [alloc.vec.Vec.deref]
      rw [hdv, hws, lb, hcc]
      apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp; exact hget p hp
    have hlenl : m'.lists.length = m.lists.length + 44 * n * B := by rw [hl, List.length_append, flat_length]
    have hlenk : m'.kept.length = m.kept.length + if m.follows then 0 else 44 * n * B := by
      rw [hkp]; split_ifs with hfo
      · simp
      · rw [List.length_append, flatk_length]
    have hpre : m'.PreList ((alloc.vec.Vec.deref ws).val.map (·.val)) := by
      unfold Prog.PreList; rw [hwsl, lb_length, hlenl]; have := hfit.2
      have : 44 * n * B + 44 * n ≤ 45 * 44 * n := by nlinarith
      omega
    step with list_spec hA.is (alloc.vec.Vec.deref ws) hpre as ⟨w2, c2, hc2, hw2, he2⟩
    set L := (alloc.vec.Vec.deref ws).val.map (·.val) with hL
    have hfsd : (alloc.vec.Vec.deref fs).val = fs.val := by simp [alloc.vec.Vec.deref]
    have hK : (alloc.vec.Vec.deref fs).val.map fpOf = kb n B := by rw [hfsd, hfs2, kb, hcc]
    have hfol : m'.follows = m.follows := g.same.1
    have hpk : (m'.list L).2.PreKeep ((alloc.vec.Vec.deref fs).val.map fpOf) := by
      unfold Prog.PreKeep; rw [hK, kb_length]; simp only [Prog.list]
      have : 44 * n * B + 44 * n ≤ 44 * 44 * n := by nlinarith
      split_ifs at hlenk <;> omega
    step with keep_spec hc2 (alloc.vec.Vec.deref fs) (by rw [hfsd]; exact hfs1) hpk as ⟨k2, c3, hc3, hk2, he3⟩
    have hk2v : k2.val = m.kept.length + if m.follows then 0 else 44 * n * B := by
      rw [hk2]; simp only [Prog.keep, Prog.list]; exact hlenk
    have hk2b : k2.val + 1 < 2 ^ 31 := by
      rw [hk2v]; have : 44 * n * B ≤ 44 * 44 * n := by nlinarith
      split_ifs <;> omega
    step with kept_spec field.Fp.ONE 1 k2 one_fp hk2b as ⟨b1, hb1⟩
    step as ⟨ins2, hins2⟩
    refine ⟨by omega, by rw [he', a2], ?_, ?_, by omega⟩
    · refine ⟨((m'.list L).2.keep (kb n B)).2, ?_, ?_, ?_, ?_⟩
      · have a1' : Added pts c' m' c2 (m'.list L).2 L.length := ⟨hc2, he2, list_adds hA.adds.fine L⟩
        have a2' : Added pts c2 (m'.list L).2 c3 ((m'.list L).2.keep (kb n B)).2 0 :=
          ⟨by rw [← hK]; exact hc3, he3, keep_adds (list_adds hA.adds.fine L).fine _⟩
        refine (hA.trans (a1'.trans a2')).mono ?_
        exact le_of_eq (by rw [hwsl, lb_length, Nat.add_zero, hs, Nat.mul_succ])
      · have e : ((m'.list L).2.keep (kb n B)).2.lists = m'.lists ++ L := by
          unfold Prog.keep Prog.list; by_cases h0 : m'.follows = true <;> simp [h0]
        rw [e, hl, hwsl, hs, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      · rw [hs, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [Prog.keep, Prog.list, hfol]
        split_ifs with hf0
        · rw [hkp, if_pos hf0]
        · rw [hkp, if_neg hf0, List.append_assoc]
      · rw [hins2, hs, insModel, List.range_succ, List.map_append]
        apply List.rel_append
        · exact hins.imp fun z y hz => ⟨hz.1.ext (he2.trans he3), hz.2⟩
        · simp only [List.map_singleton]
          refine .cons ⟨?_, ?_⟩ .nil
          · have := hw2.ext he3
            simp only [Prog.list] at this ⊢
            rw [hlenl, hwsl, lb_length] at this
            exact this
          · rw [hk2v] at hb1; exact hb1
    · rw [hins2, hs]; simp [a4]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨q, it'', hq, hr'⟩
    subst hq
    simp only [spec_ok]
    have : it'.start.val = 44 := by rw [a2, he] at hlt; omega
    rw [this] at hA hl hkp hins
    exact ⟨m', hA, hl, hkp, hins⟩

theorem flat_len {α : Type} (g : ℕ → List α) (len : ℕ) (hg : ∀ b, (g b).length = len) (B : ℕ) :
    ((List.range B).flatMap g).length = len * B := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hg]; ring

theorem flat_getD {α : Type} (g : ℕ → List α) (len B b i : ℕ) (hg : ∀ b, (g b).length = len) (hb : b < B) (hi : i < len)
    (d : α) : ((List.range B).flatMap g).getD (len * b + i) d = (g b).getD i d := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge b B with h | h
    · have : len * b + i < len * B := by
        calc len * b + i < len * b + len := by omega
          _ = len * (b + 1) := by ring
          _ ≤ len * B := Nat.mul_le_mul_left _ h
      rw [List.getD_append _ _ _ _ (by rw [flat_len g len hg]; exact this), ih h]
    · have hbB : b = B := by omega
      subst hbB
      rw [List.getD_append_right _ _ _ _ (by rw [flat_len g len hg]; omega), flat_len g len hg, Nat.add_sub_cancel_left]
end Refine.MoulinMajorityFull.Packed
