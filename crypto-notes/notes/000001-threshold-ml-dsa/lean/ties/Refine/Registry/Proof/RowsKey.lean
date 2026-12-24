import Aggregate.Built.Proof.Fips
import Refine.Registry.Proof.RowsParts
import Refine.Registry.Statement
open Aggregate.Circuit Aggregate.Iop.Fidelity

/-! # The 37 rows of a key in half 0 -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result aggregate_registry ControlFlow Rust
open Fips204 (real expandA ml65 pkDecode)

/-- ExpandA gives the same matrix at each bound at which it ends. -/
theorem expand_eq {rho : Common.Bytes} {A} (h : expandA ml65 real Refine.Digest.used rho = some A) (k : Fin 6) (m : Fin 5)
    (i : Fin 256) : _root_.Aggregate.Built.expand rho k m i = A[k][m][i] := by
  have key : ∀ b (hb : (expandA ml65 real b rho).isSome), (expandA ml65 real b rho).get hb = A := by
    intro b hb
    have hB : expandA ml65 real b rho = some ((expandA ml65 real b rho).get hb) := (Option.some_get hb).symm
    · let c : Fips204.Bound := ⟨max Refine.Digest.used.ball b.ball, max Refine.Digest.used.bounded b.bounded,
        max Refine.Digest.used.ntt b.ntt, max Refine.Digest.used.tries b.tries⟩
      have k1 := Fips204.expandA_keeps (p := ml65) (X := real) rho _ c
        ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ _ h
      have k2 := Fips204.expandA_keeps (p := ml65) (X := real) rho _ c
        ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ _ hB
      exact Option.some.inj (k2.symm.trans k1)
  have ex : ∃ b, (expandA ml65 real b rho).isSome := ⟨Refine.Digest.used, by rw [h]; rfl⟩
  unfold _root_.Aggregate.Built.expand
  rw [dif_pos ex, key]

/-- Row c of a key in half 0, as rowsOf gives it. -/
def keyRow (pk : Common.Bytes) (c u : ℕ) : ℤ := Built.rowsOf _root_.Aggregate.Built.expand ⟨1, fun _ => pk, [], 0, 0⟩ 0 0 c u

theorem keyRow_a (pk : Common.Bytes) {A} (hA : expandA ml65 real Refine.Digest.used (Fips204.pkDecode ml65 pk).1 = some A)
    (c u : ℕ) (hc : c < 30) (hu : u < 256) :
    ((keyRow pk c u : ℤ) : ZMod q0) = (Fips204.intt A[c / 5][c % 5])[u] := by
  have hA' : expandA ml65 real Refine.Digest.used (Aggregate.Circuit.pkDecode pk).1 = some A := by
    rw [← _root_.Aggregate.Built.Std.pkDecode_fst]; exact hA
  have e : (fun i => _root_.Aggregate.Built.expand (Aggregate.Circuit.pkDecode pk).1 (Fin.ofNat 6 (c / 5)) (Fin.ofNat 5 c) i) =
      (A[c / 5][c % 5]).get := by
    funext i
    rw [expand_eq hA', Vector.get_eq_getElem]
    have h1 : (Fin.ofNat 6 (c / 5)).val = c / 5 := Nat.mod_eq_of_lt (by omega)
    have h2 : (Fin.ofNat 5 c).val = c % 5 := rfl
    simp only [Fin.getElem_fin, h1, h2]
  simp only [keyRow, Built.rowsOf, if_neg (show ¬ 53 ≤ c by omega), if_neg (show ¬ 37 ≤ c by omega),
    ne_eq, not_true_eq_false, if_false, if_neg (show c ≠ 36 by omega), if_neg (show ¬ 30 ≤ c by omega),
    Aggregate.Iop.Decode.coef, dif_pos hu, show (0 < 1) = True from propext ⟨fun _ => trivial, fun _ => Nat.one_pos⟩, if_true]
  rw [Ring.rep, show (_root_.Aggregate.Built.expand (Aggregate.Circuit.pkDecode pk).1 (Fin.ofNat 6 (c / 5)) (Fin.ofNat 5 c)) =
    (A[c / 5][c % 5]).get from e, _root_.Aggregate.Built.Std.intt_eq, ← Fips204.intt_get]
  simp only [Vector.get_eq_getElem]
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val _

theorem keyRow_t (pk : Common.Bytes) (c u : ℕ) (hc : 30 ≤ c ∧ c < 36) (hu : u < 256) :
    ((keyRow pk c u : ℤ) : ZMod q0) = -(2 ^ 13 * (((Fips204.pkDecode ml65 pk).2[c - 30]!)[u]! : ZMod q0)) := by
  have e := _root_.Aggregate.Built.Std.pkDecode_snd pk ⟨c - 30, by omega⟩ ⟨u, hu⟩
  have h1 : (Fin.ofNat 6 (c - 30) : Fin 6) = ⟨c - 30, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [keyRow, Built.rowsOf, if_neg (show ¬ 53 ≤ c by omega), if_neg (show ¬ 37 ≤ c by omega),
    ne_eq, not_true_eq_false, if_false, if_neg (show c ≠ 36 by omega), if_pos hc.1,
    Aggregate.Iop.Decode.coef, dif_pos hu, show (0 < 1) = True from propext ⟨fun _ => trivial, fun _ => Nat.one_pos⟩, if_true, h1]
  rw [show q = ((q0 : ℕ) : ℤ) from rfl, ZMod.intCast_mod]
  have g : ((Fips204.pkDecode ml65 pk).2[c - 30]!)[u]! = (Fips204.pkDecode ml65 pk).2[(⟨c - 30, by omega⟩ : Fin 6)][(⟨u, hu⟩ : Fin 256)] := by
    rw [getElem!_pos (Fips204.pkDecode ml65 pk).2 (c - 30) (by simp; omega), getElem!_pos _ u (by simpa using hu)]
    rfl
  rw [g, e]
  push_cast
  ring

open Refine.Mldsa (Red rq IsMatrix AllUnder vi)

theorem push_matrix_row_spec (out : alloc.vec.Vec Row32) (row : Array Row32 7#usize) (hr : ∀ s < 5, Red row.val[s]!)
    (ho : out.val.length + 5 ≤ Usize.max) :
    rows.push_matrix_row out row ⦃ o => ∃ L, o.val = out.val ++ L ∧ L.length = 5 ∧
      ∀ s < 5, Red L[s]! ∧ rq L[s]! = Fips204.intt (rq row.val[s]!) ⦄ := by
  unfold rows.push_matrix_row rows.push_matrix_row_loop
  refine Base.range_loop _ 5#usize (fun k (o : alloc.vec.Vec Row32) => ∃ L, o.val = out.val ++ L ∧ L.length = k ∧
      ∀ s < k, Red L[s]! ∧ rq L[s]! = Fips204.intt (rq row.val[s]!)) _ ?_ ?_ 0#usize _ (by scalar_tac)
    ⟨[], by simp, rfl, fun s h => by simp at h⟩
  · intro k it it' o hk ⟨L, h1, h2, h3⟩ hx
    simp only [rows.push_matrix_row_loop.body, hx, bind_tc_ok]
    step as ⟨a, ha⟩
    have hra : Red a := by rw [ha, ← getElem!_pos row.val _ (by scalar_tac)]; exact hr k.val (by scalar_tac)
    step with Refine.Mldsa.intt_spec a hra as ⟨b, hb1, hb2⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, L ++ [b], by rw [ho', h1]; simp, by simp [h2], fun s hs => ?_⟩
    by_cases e : s = k.val
    · subst e
      rw [getElem!_pos _ _ (by simp [h2]), List.getElem_append_right (by simp [h2])]
      simp only [h2, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hb1, by rw [hb2, ha, getElem!_pos row.val _ (by scalar_tac)]⟩
    · have hs' : s < k.val := by omega
      rw [getElem!_pos _ _ (by simp [h2]; omega), List.getElem_append_left (by omega), ← getElem!_pos L s (by omega)]
      exact h3 s hs'
  · intro it it' o hI hx
    simp only [rows.push_matrix_row_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem key_loop0_spec (out : alloc.vec.Vec Row32) (m : mldsa.ring.Matrix) (hr : ∀ r < 6, ∀ s < 5, Red (m.rows.val[r]!).val[s]!)
    (ho : out.val.length + 30 ≤ Usize.max) :
    rows.push_key_loop0 ⟨0#usize, 6#usize⟩ out m ⦃ o => ∃ L, o.val = out.val ++ L ∧ L.length = 30 ∧
      ∀ c < 30, Red L[c]! ∧ rq L[c]! = Fips204.intt (rq (m.rows.val[c / 5]!).val[c % 5]!) ⦄ := by
  unfold rows.push_key_loop0
  refine Base.range_loop _ 6#usize (fun k (o : alloc.vec.Vec Row32) => ∃ L, o.val = out.val ++ L ∧ L.length = 5 * k ∧
      ∀ c < 5 * k, Red L[c]! ∧ rq L[c]! = Fips204.intt (rq (m.rows.val[c / 5]!).val[c % 5]!)) _ ?_ ?_ 0#usize _
    (by scalar_tac) ⟨[], by simp, rfl, fun s h => by simp at h⟩
  · intro k it it' o hk ⟨L, h1, h2, h3⟩ hx
    simp only [rows.push_key_loop0.body, hx, bind_tc_ok]
    step as ⟨a, ha⟩
    have hra : ∀ s < 5, Red a.val[s]! := by
      intro s hs; rw [ha, ← getElem!_pos m.rows.val _ (by scalar_tac)]; exact hr k.val (by scalar_tac) s hs
    step with push_matrix_row_spec o a hra (by rw [h1]; simp; scalar_tac) as ⟨L', v, e1, e2, e3⟩
    refine ⟨_, rfl, L ++ L', by rw [e1, h1]; simp, by simp [h2, e2]; ring, fun c hc => ?_⟩
    by_cases e : c < 5 * k.val
    · rw [getElem!_pos _ _ (by simp [h2, e2]; omega), List.getElem_append_left (by omega), ← getElem!_pos L c (by omega)]
      exact h3 c e
    · have hc' : c - 5 * k.val < 5 := by omega
      rw [getElem!_pos _ _ (by simp [h2, e2]; omega), List.getElem_append_right (by omega),
        ← getElem!_pos L' _ (by omega), h2]
      have hq : c / 5 = k.val := by omega
      have hm : c % 5 = c - 5 * k.val := by omega
      have ha' : m.rows.val[k.val]! = a := by rw [ha, getElem!_pos m.rows.val k.val (by scalar_tac)]
      rw [hq, hm, ha']
      exact e3 _ hc'
  · intro it it' o hI hx
    simp only [rows.push_key_loop0.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem key_loop1_spec (out : alloc.vec.Vec Row32) (t1 : Array Row32 6#usize)
    (ht : ∀ r < 6, ∀ u < 256, (t1.val[r]!).val[u]!.val < 1024) (ho : out.val.length + 6 ≤ Usize.max) :
    rows.push_key_loop1 ⟨0#usize, 6#usize⟩ out t1 ⦃ o => ∃ L, o.val = out.val ++ L ∧ L.length = 6 ∧
      ∀ r < 6, ∀ u < 256, (L[r]!).val[u]!.val < q0 ∧
        ((L[r]!).val[u]!.val : ZMod q0) = -(2 ^ 13 * ((t1.val[r]!).val[u]!.val : ZMod q0)) ⦄ := by
  unfold rows.push_key_loop1
  refine Base.range_loop _ 6#usize (fun k (o : alloc.vec.Vec Row32) => ∃ L, o.val = out.val ++ L ∧ L.length = k ∧
      ∀ r < k, ∀ u < 256, (L[r]!).val[u]!.val < q0 ∧
        ((L[r]!).val[u]!.val : ZMod q0) = -(2 ^ 13 * ((t1.val[r]!).val[u]!.val : ZMod q0))) _ ?_ ?_ 0#usize _
    (by scalar_tac) ⟨[], by simp, rfl, fun s h => by simp at h⟩
  · intro k it it' o hk ⟨L, h1, h2, h3⟩ hx
    simp only [rows.push_key_loop1.body, hx, bind_tc_ok]
    step as ⟨a, ha⟩
    have ha' : t1.val[k.val]! = a := by rw [ha, getElem!_pos t1.val k.val (by scalar_tac)]
    step with negated_spec a (fun u hu => by rw [← ha']; exact ht k.val (by scalar_tac) u hu) as ⟨b, hb⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, L ++ [b], by rw [hv, h1]; simp, by simp [h2], fun r hr u hu => ?_⟩
    by_cases e : r = k.val
    · subst e
      rw [getElem!_pos (L ++ [b]) k.val (by simp [h2]), List.getElem_append_right (by simp [h2]), ha']
      simp only [h2, Nat.sub_self, List.getElem_cons_zero]
      exact hb u hu
    · rw [getElem!_pos (L ++ [b]) r (by simp [h2]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos L r (by omega)]
      exact h3 r (by omega) u hu
  · intro it it' o hI hx
    simp only [rows.push_key_loop1.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem push_key_spec (out : alloc.vec.Vec Row32) (key : Slice U8) (hk : key.val.length = 1952) (last : Row32)
    (ho : out.val.length + 37 ≤ Usize.max) :
    rows.push_key out key last ⦃ r => (r.1 = true ↔ Expands (bytes key.val)) ∧ ∃ L, r.2.val = out.val ++ L ∧
      L.length = 37 ∧ L[36]! = last ∧ (∀ c < 36, ∀ u < 256, (L[c]!).val[u]!.val < q0) ∧
      (r.1 = true → ∀ c < 36, ∀ u < 256, ((L[c]!).val[u]!.val : ZMod q0) = (keyRow (bytes key.val) c u : ZMod q0)) ⦄ := by
  unfold rows.push_key
  have hk6 : (Refine.Mldsa.par mldsa.params.Set.MlDsa65).k = 6 := rfl
  have hl5 : (Refine.Mldsa.par mldsa.params.Set.MlDsa65).l = 5 := rfl
  have hpar : Refine.Mldsa.par mldsa.params.Set.MlDsa65 = ml65 := rfl
  have hused : Refine.Mldsa.used = Refine.Digest.used := rfl
  step*
  case hp => rw [hk]; decide
  have hA0 := a1_post
  have red : ∀ r < 6, ∀ s < 5, Red (a1.rows.val[r]!).val[s]! := by
    intro r hr s hs
    have := (hA0.2.2.2.2 ⟨r, by rw [hk6]; exact hr⟩).1
    exact this.2 s (by rw [hl5]; exact hs)
  step with key_loop0_spec out a1 red (by omega) as ⟨L0, o1, e0, l0, p0⟩
  have hs1 : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [rho_post2.1, s_post]; simp)]
  have ht : ∀ r < 6, ∀ u < 256, ((to_slice_mut_back s1).val[r]!).val[u]!.val < 1024 := by
    intro r hr u hu; rw [hs1]; exact rho_post.2 r (by rw [hk6]; exact hr) u hu
  step with key_loop1_spec o1 (to_slice_mut_back s1) ht (by rw [e0]; simp [l0]; omega) as ⟨L1, o2, e1, l1, p1⟩
  step as ⟨o3, e3⟩
  have hrho : (Fips204.pkDecode ml65 (bytes key.val)).1 = bytes rho.val := (congrArg Prod.fst rho_post1).symm
  have hvi : (Fips204.pkDecode ml65 (bytes key.val)).2 = vi s1.val 6 := (congrArg Prod.snd rho_post1).symm
  have get : ∀ c < 37, (L0 ++ L1 ++ [last])[c]! = if c < 30 then L0[c]! else if c < 36 then L1[c - 30]! else last := by
    intro c hc
    rw [getElem!_pos _ c (by simp [l0, l1]; omega)]
    split_ifs with a
    · rw [List.getElem_append_left (by simp [l0, l1]; omega), List.getElem_append_left (by omega),
        getElem!_pos L0 c (by omega)]
    · rw [List.getElem_append_left (by simp [l0, l1]; omega), List.getElem_append_right (by omega),
        getElem!_pos L1 _ (by omega)]
      simp [l0]
    · rw [List.getElem_append_right (by simp [l0, l1]; omega)]
      simp [l0, l1, show c = 36 by omega]
  refine ⟨?_, L0 ++ L1 ++ [last], by rw [e3, e1, e0]; simp, by simp [l0, l1], by rw [get 36 (by omega)]; rfl, ?_, ?_⟩
  · show whole = true ↔ _
    rw [a1_post1, Expands, hrho, hpar, hused]
  · intro c hc u hu
    rw [get c (by omega)]
    split_ifs with a
    · exact (p0 c a).1 u hu
    · exact (p1 (c - 30) (by omega) u hu).1
  · intro hw c hc u hu
    rw [get c (by omega)]
    have hsome := a1_post1.1 hw
    rw [hpar, hused] at hsome
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hsome
    split_ifs with a
    · rw [keyRow_a (bytes key.val) (by rw [hrho]; exact hA) c u a hu]
      have hm := a1_post2 A hA
      have hrow := (hm.2.2.2.2 ⟨c / 5, by rw [hk6]; omega⟩).2
      have hrow' : Refine.Mldsa.vq (a1.rows.val[c / 5]!).val 5 = A[c / 5] := hrow
      have e : A[c / 5][c % 5] = rq (a1.rows.val[c / 5]!).val[c % 5]! := by
        rw [← hrow']; simp [Refine.Mldsa.vq]
      rw [e, ← (p0 c a).2, Refine.Mldsa.rq, Vector.getElem_ofFn]
    · rw [keyRow_t (bytes key.val) c u ⟨by omega, hc⟩ hu, (p1 (c - 30) (by omega) u hu).2, hs1, hvi]
      have hv : (((vi s1.val 6)[c - 30]!)[u]! : ℤ) = ((s1.val[c - 30]!).val[u]!.val : ℤ) := by
        rw [getElem!_pos (vi s1.val 6) (c - 30) (by omega), Refine.Mldsa.vi, Vector.getElem_ofFn,
          getElem!_pos _ u (by simpa using hu), Refine.Mldsa.ri, Vector.getElem_ofFn]
      rw [hv]
      push_cast
      rfl

end Refine.Registry
