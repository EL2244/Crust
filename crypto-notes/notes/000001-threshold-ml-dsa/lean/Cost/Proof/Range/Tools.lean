import Cost.Proof.Range.Plan
/-! # Range keys on the machine: shared tools -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (secret_made plainDigest_made pass_eq ex_first pass_made sigOut_made ex_lib ok_row)
variable {F : Form}
theorem signCode : SignCode := fun L hL => by
  have s : L.size ≤ 16 := Nat.size_le.2 hL
  have : Sized (.num L) 17 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun g W k msg hk hW => ?_, ?_⟩
  · let O := bare g
    let v := pair (code k) (code msg)
    have a := evAfter (v := v) (c' := .fst) (secret_made.spec O.library k hk) rfl
    have one : Ex O.library 0 O.port v (Stock.sign O.hash 55 L k.1 k.2 msg) asCode _ _ :=
      Ex.from (Short.ev_both a (ev_snd (r := sized (code msg).size) ⟨rfl, le_rfl⟩)) fun z zk =>
        Short.ex_bind ((plainDigest_made.spec O _ (k.1, Common.image k.1.2 k.2) msg (pair z.fst.fst z.snd) ⟨zk.1.1, zk.2⟩).after
          (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl) fun mu => by
          rw [pass_eq]
          have p := ex_first (Gyre.ev_upto _ _ L) ((pass_made.spec O k.1.2 k.2 _ mu.a (pair z.fst.fst.fst.snd (pair z.fst.snd (pair z.fst.fst.snd mu.w)))
            ⟨zk.1.1.1.2, zk.1.2, zk.1.1.2, mu.ok⟩).after (v := pair z mu.w) (c' := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))
              (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) .snd))) (k := 25) rfl)
          have p' := Ex.mapBy (f := id) p fun y => evAfter (c' := .snd) (sigOut_made.spec _ y.a y.w y.ok) rfl
          rwa [id_map] at p'
    have t1 := toll_ge g 7100; have t2 := toll_ge g (code msg).size; have t3 := toll_ge g 16200
    have m1 := toll_mono g (show 7100 + 1088 ≤ 2 ^ 13 by decide)
    have m2 := toll_mono g (show 16200 + 1088 ≤ W + 2 ^ 15 by omega)
    have m3 := toll_mono g (show (code msg).size + 1088 ≤ W + 2 ^ 15 by omega)
    have := Nat.mul_le_mul_left L (show 686000000 + 2 * O.fix + 7100 * O.slope + 25 + 1 + 12 + L.size + 23 ≤ 2 ^ 30 + 4 * toll g (2 ^ 13) by
      have := toll_ge g 0; have := toll_mono g (show 0 + 1088 ≤ 2 ^ 13 by decide); simp only [O]; omega)
    exact (ex_lib O).1 ⟨(one.out.leaves (Gyre.sign_short O.hash L k.1 k.2 msg)).mono fun a y j u => ⟨⟨u.1.1, u.1.1 ▸ u.2⟩, le_trans u.1.2 (by
      unfold signFee; simp only [O] at *; omega)⟩⟩
  · exact Sized.out.trans (by decide +kernel)
variable [h : Roomy F]
theorem small : 0 < F.r.b ∧ F.r.b ≤ 16 ∧ |F.r.R| < 2 ^ 18 ∧ F.r.B ≤ 2 ^ 20 ∧ F.n ≤ 4640 ∧ F.G.f ≤ 42 := by
  obtain ⟨hr, -, hN, -, hn, -⟩ := h.out
  have := Short.rows_small _ hr; have := (ok_row hr (Nat.zero_le _)).b.1
  exact ⟨this, by omega, by tauto, by tauto, by omega, by change (F.N - 1) / 3 ≤ 42; omega⟩
theorem share_made : Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample F.r.share) (pairOf 24) c (2 ^ 30) :=
  (ok_row h.out.1 (Nat.zero_le _)).share
theorem nonce_made : Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample F.r.nonce) (pairOf 24) c (2 ^ 30) :=
  (ok_row h.out.1 (Nat.zero_le _)).nonce
end Cost.Range
