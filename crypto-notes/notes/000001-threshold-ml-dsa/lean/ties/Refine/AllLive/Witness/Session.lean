import Refine.AllLive.Witness.Zeros
/-! # A session of the coordinator passes all its steps and gives a signature -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row head₀ signer₀ committed₀ session₀ pick₀ flagged₀ seedOf seedOf_injective)
open Rime (B Key)
open AllLive.Witness (fine_filter cells_zero choose_zero shift_small hint_zero)
open Rime.Live (fine)
open Fips204 (ml65 toVec toMat toPK)
attribute [local irreducible] Rime.cells Row.choose w1Encode Common.sampleInBall fine

/-- The pick on the opened sum of zero cells. -/
def picked₀ (mu : Bytes) : Picked := pickedAt O₀.fips (Rime.cells 0 row.hid (row.opened 0)) mu 0
theorem pick_zero (d : Desk row) (h : d.sum = 0) (k) : pickOf φ₀ O₀ record₀ d k = some (picked₀ d.mu) := by
  have w : openedAt φ₀ O₀ d k = row.opened 0 := by
    simp only [openedAt, run, at_commitPad, Finset.sum_const_zero, sub_zero, h, Pi.zero_apply]
  have c : (fun j => (pickedAt O₀.fips (Rime.cells 0 row.hid (row.opened 0)) d.mu j).c) = fun _ => sampleInBall fine := rfl
  rw [pickOf, w, tOf₀, steerAt, show O₀.mat record₀.rho = 0 from rfl, c, choose_zero (ρ := row) (by decide) cells_zero.2 fine_filter]
  rfl
theorem vec_ext {n : ℕ} {α : Type} {v w : Vector (Vector α 256) n} (h : toVec v = toVec w) : v = w := by
  ext l hl i hi
  have := congrFun h (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩))
  simpa [toVec, finProdFinEquiv, Fin.divNat, Fin.modNat, Nat.add_mul_div_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] using this
theorem combined (mu : Bytes) : (signatureOf O₀ record₀ (picked₀ mu) 0).isSome := by
  have w : (picked₀ mu).C.w1 (picked₀ mu).j = 0 := cells_zero.1
  unfold signatureOf Refine.Mldsa.assembleOn
  rw [w, zero_add]
  generalize (picked₀ mu).C.shift = κ
  generalize Vector.ofFn (picked₀ mu).c = c
  generalize (picked₀ mu).ct = ct
  have v : toVec (Fips204.approximation ml65 (hat (O₀.mat record₀.rho)) (Fips204.centre (polys (Rime.shiftOf κ))) c
      (Fips204.pkDecode ml65 (pkBytes record₀)).2) = 0 := by
    refine (Fips204.toVec_sub _ _).trans ?_
    rw [← Fips204.app_toMat, ← Fips204.scale_toPK (hat (O₀.mat record₀.rho)), toPK_pkBytes, toMat_hat]
    funext i; simp [O₀, pkOf, record₀, head₀, Mat.app, scale, ringMul]
  generalize Fips204.approximation ml65 _ _ _ _ = x at v
  have h : toVec (Fips204.hintFor ml65 (polys fun i => (((0 : Vec 6 (ZMod 16)) i).val : ℤ)) x) = fun _ => false := by
    funext i
    have e : x[i.divNat.val][i.modNat.val] = 0 := congrFun v i
    have p := congrFun (toVec_polys fun i => (((0 : Vec 6 (ZMod 16)) i).val : ℤ)) i
    simp only [toVec, Fin.getElem_fin] at p
    simp only [toVec, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith, e, p]
    exact (by decide +kernel : decide (Fips204.highBits ml65 0 ≠ ((0 : ZMod 16).val : ℤ)) = false)
  dsimp only
  generalize Fips204.hintFor ml65 _ x = y at h
  refine Option.isSome_iff_exists.2 ⟨_, if_pos ⟨vec_ext ?_, ?_, ?_⟩⟩
  · funext i
    have e : x[i.divNat.val][i.modNat.val] = 0 := congrFun v i
    have f : y[i.divNat.val][i.modNat.val] = false := congrFun h i
    rw [toVec_polys]
    simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, e, f, Pi.zero_apply]
    decide +kernel
  · rw [Fips204.norm_eq_size, Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys]; exact shift_small κ
  · rw [← Fips204.weight_toVec, h]; simp [weight]

set_option linter.constructorNameAsVariable false in
theorem sessionRun : SessionRun := by
  let _ := calls φ₀ O₀
  have M := claims computes₀
  have D := desk_claims computes₀
  have fit {n : ℕ} {s : Slice (alloc.vec.Vec U8)} {b : Bytes} (h : owned s.val = List.ofFn fun _ : Fin 5 => b) (hb : b.length = n) :
      (∀ j < 5, (owned s.val).getD j [] = b) ∧ firstOff (owned s.val) n = none := by
    have e (j : ℕ) (hj : j < 5) : (owned s.val).getD j [] = b := by
      rw [h, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]
    refine ⟨e, List.find?_eq_none.2 fun j hj k => of_decide_eq_true k ?_⟩
    rw [h, List.length_ofFn, List.mem_range] at hj
    rw [e j hj, hb]
  obtain ⟨record, hr⟩ := holds_slice (recordBytes row record₀) (by
    simp only [recordBytes, headBytes_form, rowName, List.length_append, bitPack_length, each_length, List.length_ofFn]; decide)
  obtain ⟨y, e0, -, h⟩ := spec_imp_exists (M.read record)
  obtain ⟨g, rfl, hg, -⟩ := h row row_mem record₀ fits₀ hr
  obtain ⟨commits, l1, h1⟩ := holds_each (fun _ => List.replicate (64 + 192 * row.bits * row.K) 0) fun _ => by
    rw [List.length_replicate]; decide
  obtain ⟨a1, f1⟩ := fit h1 List.length_replicate
  obtain ⟨y, e1, h⟩ := spec_imp_exists (D.committed row row_mem g _ hg commits)
  rw [if_neg (not_not.2 (show commits.length = row.N from l1)), f1] at h
  obtain ⟨s₁, rfl, d1⟩ := h
  have c0 : (committedDesk φ₀ O₀ record₀ (owned commits.val)).cms = 0 := funext fun j => by
    show part _ 0 64 = _; rw [a1 j.val j.isLt, part_zeros]; rfl
  have s0 : (committedDesk φ₀ O₀ record₀ (owned commits.val)).sum = 0 := by
    show ∑ j : row.Party, wrapsAt row ((owned commits.val).getD j.val []) 64 = 0
    exact Finset.sum_eq_zero fun j _ => by rw [a1 j.val j.isLt, wrapsAt_zeros]
  have t1 : (committedDesk φ₀ O₀ record₀ (owned commits.val)).stage = 1 := rfl
  generalize committedDesk φ₀ O₀ record₀ (owned commits.val) = d at d1 c0 s0 t1
  obtain ⟨empty, he⟩ := holds_slice [] (by decide)
  obtain ⟨⟨y, s₂⟩, e2, h⟩ := spec_imp_exists (D.reveal row row_mem s₁ _ d g d1 hg empty empty)
  rw [if_neg (not_or.2 ⟨not_not.2 t1, by rw [Slice.length, ← bytes_length, he]; decide⟩)] at h
  obtain ⟨⟨a, ea, -⟩, d2⟩ := h
  obtain rfl : y = .Ok a := ea
  generalize muOf φ₀ O₀ record₀ _ _ = mu at d2
  obtain ⟨seeds, l2, h2⟩ := holds_each (fun _ => List.replicate 48 0) fun _ => by rw [List.length_replicate]; decide
  obtain ⟨-, f2⟩ := fit h2 List.length_replicate
  obtain ⟨⟨y, s₃⟩, e3, h⟩ := spec_imp_exists (D.revealed row row_mem s₂ _ _ g d2 hg seeds)
  have true_seeds (sds) : firstFalseSeed φ₀ O₀ d.gid sds d.cms = none :=
    List.find?_eq_none.2 fun j _ h => of_decide_eq_true h (c0 ▸ at_commit _ j _)
  rw [if_neg (fun k => k.elim (· rfl) (· l2)), f2] at h
  simp only [true_seeds] at h
  obtain ⟨⟨b, eb, -⟩, d3⟩ := h
  obtain rfl : y = .Ok b := eb
  generalize (fun j : row.Party => part ((owned seeds.val).getD j.val []) 0 48) = sds at d3
  obtain ⟨bits, l3, h3⟩ := holds_each (fun _ => bitsBytes fun _ : Fin row.K => true) fun _ => by rw [bitsBytes_length]; decide
  obtain ⟨a3, -⟩ := fit h3 rfl
  have f3 : firstBadBits (owned bits.val) row.K = none := List.find?_eq_none.2 fun j hj k => of_decide_eq_true k ⟨_, a3 j (by
    rwa [h3, List.length_ofFn, List.mem_range] at hj)⟩
  have all : (fun k : Fin row.K => (List.range row.N).all fun j => bitsOf row.K ((owned bits.val).getD j []) k) = fun _ => true :=
    funext fun k => List.all_eq_true.2 fun j hj => by rw [a3 j (List.mem_range.1 hj), bitsOf_bitsBytes]
  obtain ⟨⟨y, s₄⟩, e4, h⟩ := spec_imp_exists (D.flagged row row_mem s₃ _ _ g d3 hg bits)
  rw [if_neg (fun k => k.elim (· rfl) (· l3)), f3] at h
  simp only [all] at h
  have asked : askedOf φ₀ O₀ record₀ { d with stage := 3, mu := mu, sds := sds } (fun _ => true) = (List.finRange row.K).take 2 := by
    rw [askedOf, List.filter_eq_self.2 fun k _ => by rw [pick_zero { d with stage := 3, mu := mu, sds := sds } s0]; rfl]
  rw [asked, if_neg (by decide)] at h
  obtain ⟨⟨o, eo, ho⟩, d4⟩ := h
  obtain rfl : y = .Ok o := eo
  obtain ⟨want, rfl, -⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨zs, l4, h4⟩ := holds_each (fun _ => List.replicate (3680 * 2) 0) fun _ => by rw [List.length_replicate]; decide
  obtain ⟨a4, f4⟩ := fit h4 List.length_replicate
  have z0 (j : ℕ) (hj : j < 5) (m i) : responseOf ((owned zs.val).getD j []) m i = 0 := by rw [a4 j hj, responseOf, unpackAt_zeros]
  have f5 : firstWideAll (owned zs.val) 2 = none := List.findSome?_eq_none_iff.2 fun m _ => List.find?_eq_none.2 fun j hj k => by
    rw [h4, List.length_ofFn, List.mem_range] at hj
    obtain ⟨i, hi⟩ := of_decide_eq_true k
    rw [z0 j hj] at hi; exact absurd hi (by decide)
  have s4 : (flaggedDesk { d with stage := 3, mu := mu, sds := sds } ((List.finRange row.K).take 2) fun _ => true).sum = 0 := s0
  have t4 : (flaggedDesk { d with stage := 3, mu := mu, sds := sds } ((List.finRange row.K).take 2) fun _ => true).stage = 4 := rfl
  have k4 : (flaggedDesk { d with stage := 3, mu := mu, sds := sds } ((List.finRange row.K).take 2) fun _ => true).asked.length = 2 := rfl
  generalize flaggedDesk _ _ _ = e at d4 s4 t4 k4
  obtain ⟨⟨y, s₅⟩, e5, h⟩ := spec_imp_exists (D.responded row row_mem s₄ _ _ g d4 hg zs)
  rw [if_neg (fun k => k.elim (· t4) (· l4)), k4, f4, f5] at h
  obtain ⟨⟨o, eo, ho⟩, -⟩ := h
  obtain rfl : y = .Ok o := eo
  have some : (firstSignature φ₀ O₀ record₀ e (owned zs.val)).isSome := by
    refine List.findSome?_isSome_iff.2 ⟨0, List.mem_range.2 (by omega), ?_⟩
    have sum : (∑ j : row.Party, fun i => ((responseOf ((owned zs.val).getD j.val []) 0 i : ℕ) : Fq)) = 0 :=
      Finset.sum_eq_zero fun j _ => funext fun i => by rw [z0 j.val j.isLt]; rfl
    rw [List.getElem?_eq_getElem (by omega), Option.bind_some, pick_zero _ s4, Option.bind_some, sum]
    exact combined _
  rw [← ho, Option.isSome_map] at some
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 some
  exact ⟨φ₀, O₀, _, computes₀, row, row_mem, record₀, fits₀, record, _, _, hr, g, s₄, zs, σ, s₅, e0,
    .flagged (.revealed (.reveal (.committed e1) e2) e3) e4, e5, rfl⟩
theorem countsMet : CountsMet := ⟨φ₀, 20 * 2 ^ 64, le_rfl, by norm_num, by norm_num, by simp [Kem.fails, φ₀]⟩
end AllLive.Tie.Witness
