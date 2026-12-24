import Refine.Mqom.Proof.Evaluate
/-! Verification: the loop over the trees -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem digest_eq_spec (a b : Digest) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r = (dig a == dig b) ⦄ := by
  have := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    fun x y => by simp [liftFun2]
  simp only [core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice, Slice.length] at this
  refine spec_mono this fun r hr => ?_
  rw [Bool.eq_iff_iff, hr, beq_iff_eq]
  exact ⟨fun h => by rw [Std.Array.ext a b (by simpa using congrArg (·.val) h)], fun h => by rw [dig_injective h]⟩

/-- Block `j` of tree `e`, if the blocks after the counter are `B 0, B 1, …`. -/
def blockOf (P : Params) (B : Nat → K) (e j : Nat) : K := B ((P.ell + 4) * e + j)

theorem verify_loop_spec (h : Set P p) (salt : K) {c : challenge.Challenge} {I : Nat → Nat}
    (hc : c.hidden.val.map (·.val) = tab P.tau I) (hI : ∀ e < P.tau, I e < 2 ^ P.ell) {o : alloc.vec.Vec K} {B : Nat → K}
    (ho : o.val = tab ((P.ell + 4) * P.tau) B) {size : Usize} (hn : size.val = P.ell + 4) :
    keys.PublicKey.verify_loop ⟨0#usize, p.tau⟩ p.tau p.depth p.field p.grinding salt c o
      (.new _) (.new _) (.new _) (.new _) (.new _) (.new _) size ⦃ out =>
      let t e := shown D P salt e (I e) (blockOf P B e)
      bits out.1.val = ((List.range P.tau).flatMap fun e => ((t e).map (·.com)).toList.flatMap pairBits) ∧
      out.2.1.val = (tab P.tau fun e => blockOf P B e (P.ell + 2)) ∧
      out.2.2.1.val = (tab P.tau fun e => blockOf P B e (P.ell + 3)) ∧
      Words out.2.2.2.1.val P.tau (fun e => omega (P := P) (I e)) ∧ out.2.2.2.2.1.val.length = P.tau ∧
      (∀ e (he : e < out.2.2.2.2.1.val.length), Words out.2.2.2.2.1.val[e].val 64
        ((xAt (omega (I e)) (t e) (blockOf P B e (P.ell + 2))).getD · 0)) ∧
      out.2.2.2.2.2.val = tab P.tau fun e => ⟨pack (uAt (omega (I e)) (t e)) 128⟩ ⦄ := by
  have hs := h.sizes
  have hτ := h.tau
  have hd := h.depth
  have := usize_big
  unfold keys.PublicKey.verify_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec K × alloc.vec.Vec U8 × alloc.vec.Vec K × alloc.vec.Vec K ×
      alloc.vec.Vec U16 × alloc.vec.Vec (Std.Array U16 64#usize) × alloc.vec.Vec K) =>
      let t e := shown D P salt e (I e) (blockOf P B e)
      bits out.2.1.val = ((List.range k).flatMap fun e => ((t e).map (·.com)).toList.flatMap pairBits) ∧
      out.2.2.1.val = (tab k fun e => blockOf P B e (P.ell + 2)) ∧
      out.2.2.2.1.val = (tab k fun e => blockOf P B e (P.ell + 3)) ∧
      Words out.2.2.2.2.1.val k (fun e => omega (P := P) (I e)) ∧ out.2.2.2.2.2.1.val.length = k ∧
      (∀ e (he : e < out.2.2.2.2.2.1.val.length), Words out.2.2.2.2.2.1.val[e].val 64
        ((xAt (omega (I e)) (t e) (blockOf P B e (P.ell + 2))).getD · 0)) ∧
      (out.2.2.2.2.2.2.val = tab k fun e => ⟨pack (uAt (omega (I e)) (t e)) 128⟩) ∧
      out.1.val = o.val ∧ out.2.1.val.length = k * (32 * 2 ^ P.ell)) _ _ _ _ (by simp) (by simp [Words]) ?_ ?_
  · rintro i it it' ⟨op, lv, co, al, r, x, u⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l2 : co.val.length = i.val := by simp [h2]
    have l3 : al.val.length = i.val := by simp [h3]
    have l4 := h4.length
    have l7 : u.val.length = i.val := by simp [h7]
    have l8 : op.val.length = (P.ell + 4) * P.tau := by simp [h8, ho]
    have l9 : c.hidden.val.length = P.tau := by simpa using congrArg List.length hc
    have hp : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have b1 : (P.ell + 4) * (i.val + 1) ≤ (P.ell + 4) * P.tau := Nat.mul_le_mul_left _ (by omega)
    have b2 : (P.ell + 4) * P.tau ≤ 15 * 17 := Nat.mul_le_mul (by omega) (by omega)
    have b3 : (P.ell + 4) * (i.val + 1) = (P.ell + 4) * i.val + (P.ell + 4) := rfl
    have b4 : i.val * (32 * 2 ^ P.ell) ≤ 17 * (32 * 2 ^ 11) := Nat.mul_le_mul (by omega) (by omega)
    simp only [keys.PublicKey.verify_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj : j.val = I i.val := by
      have := congrArg (·[i.val]?) hc
      simpa [hj, tab, show i.val < P.tau by omega, show i.val < c.hidden.val.length by omega] using this
    have hj' : j.val < 2 ^ P.ell := hj ▸ hI _ (by omega)
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [hn, Nat.mul_comm] at e2
    rw [hn, e3, Nat.mul_comm] at e4
    step as ⟨ch, back, hch, _, hback⟩
    have hch' : ch.val = tab (P.ell + 4) (blockOf P B i.val) := by
      rw [hch, h8, ho, e2, e4]
      refine List.ext_getElem (by simp [List.slice]; omega) fun n _ _ => by simp [List.slice, tab, blockOf]
    refine spec_bind (evaluate_spec (D := D) h salt (show i.val < P.tau by omega) hj' hch' lv (by omega)) ?_
    rintro ⟨⟨xv, uv⟩, ch1, lv1⟩ ⟨hx, hu, hch1, hlv, hlv'⟩
    dsimp only at hx hu hch1 hlv hlv' ⊢
    have hcl : ch1.val.length = P.ell + 4 := by simp [hch1, hch']
    step as ⟨i5, e5⟩
    step as ⟨g, hg⟩
    step as ⟨co1, hco⟩
    step as ⟨i6, e6⟩
    step as ⟨g1, hg1⟩
    step as ⟨al1, hal⟩
    step with point_spec h as ⟨pt, hpt⟩
    step as ⟨r1, hr1⟩
    step as ⟨x1, hx1⟩
    step as ⟨u1, hu1⟩
    rw [hj] at hx hu hlv hpt
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · simp [hlv, h1, List.range_succ]
    · rw [hco, h2, tab_succ, hg]; simp [hch1, hch', tab, e5, hd]
    · rw [hal, h3, tab_succ, hg1]; simp [hch1, hch', tab, e6, hd]
    · rw [hr1, h4, hpt, Words, tab_succ]
    · simp [hx1, h5]
    · intro e he
      simp only [hx1, List.getElem_append]
      split
      · exact h6 _ _
      · obtain rfl : e = i.val := by simp [hx1] at he; omega
        simpa using hx
    · rw [hu1, h7, hu, tab_succ]
    · rw [hback, ← h8, hch1, hch]
      exact (Slice.setSlice!_val ..).trans (setSlice_slice ..)
    · rw [hlv', h9, Nat.succ_mul i.val]
  · rintro it it' ⟨op, lv, co, al, r, x, u⟩ e ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    simp only [keys.PublicKey.verify_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hτ ▸ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

end Refine.Mqom
