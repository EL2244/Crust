import Refine.AllLive.Witness.Session
import Refine.AllLive.Main
import Common.Regularity.Proof.MeanAdj
/-! # An honest run from the seeds to a signature, and a coordinator that drops the responses -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row head₀ group₀ signer₀ committed₀ session₀ pick₀ flagged₀ seedOf seedOf_injective cell_zero
  shift_zero shift_small choose_zero fine_filter)
open Rime (B Key)
open Rime.Live (fine)
attribute [local irreducible] Row.choose w1Encode Common.sampleInBall fine

def keyOfParty (i : Fin 5) : B 1568 := φ₀.ek (seedOf (r := row) i)
theorem keyOfParty_injective : Function.Injective keyOfParty := fun i j e =>
  seedOf_injective (r := row) (by decide) (funext fun _ => congrFun e 0)

theorem keys_at {l : List Bytes} (hk : l = List.ofFn fun i => bs (keyOfParty i)) (j : ℕ) (hj : j < 5) :
    l.getD j [] = bs (keyOfParty ⟨j, hj⟩) := by
  rw [hk, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]
theorem keys_good {l : List Bytes} (hk : l = List.ofFn fun i => bs (keyOfParty i)) : firstBad φ₀ l = none := by
  refine List.find?_eq_none.2 fun j hj => ?_
  rw [hk, List.length_ofFn, List.mem_range] at hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_exists, not_and, Bool.not_eq_false, Bool.and_eq_true]
  refine ⟨⟨by rw [keys_at hk j hj, List.length_ofFn], rfl⟩, fun m hm e => ?_⟩
  rw [keys_at hk j hj, keys_at hk m (by omega), bs_inj] at e
  exact absurd (congrArg Fin.val (keyOfParty_injective e)) hm.ne

/-! ## The whole run -/
theorem each_some {α : Type} : ∀ {n : ℕ} (v : Fin n → α), Common.each n (fun i => some (v i)) = some v
  | 0, _ => congrArg some (Subsingleton.elim ..)
  | n + 1, v => by
    show (Common.each n fun i => some (v i.succ)) >>= _ = _
    rw [each_some]; exact congrArg some (Fin.cons_self_tail v)
theorem first_asked {O : Oracles} {v : Drawn row} (h : ∀ i, v.bits i ⟨0, by decide⟩) (p : (v.pick O ⟨0, by decide⟩).isSome) :
    ⟨0, by decide⟩ ∈ v.asked O := by
  rw [Drawn.asked, show List.finRange row.K = ⟨0, by decide⟩ :: (List.finRange row.K).tail from rfl,
    List.filter_cons_of_pos (by exact decide_eq_true ⟨h, p⟩)]
  exact List.mem_cons_self
def drawn₀ : Drawn row := ⟨record₀, muOf φ₀ O₀ record₀ [] [], 0, 0, fun _ _ => true⟩
theorem drawn_zero : plainRun φ₀ O₀ row seedOf 0 0 [] [] = some drawn₀ := by
  have g : value g₀ (groupOf record₀) = group₀ := by
    simp only [groupOf, value_bind, value_pure, at_group, at_expandA]
    exact congrArg (AllLive.Group.mk 0 ⟨0, 0, 0⟩) tOf₀
  have d (s) : value g₀ (deal (dealt φ₀ row s) (encapsulate (dealt φ₀ row s) fun i : row.Party => φ₀.ek (seedOf i))
      fun i : row.Party => φ₀.ek (seedOf i)) = some dealt₀ := deal₀ s keyOfParty_injective
  have c (i) : value g₀ (commit (⟨group₀, i, 0, 0⟩ : Signer row) 0) = some (committed₀, 0) := commit₀ i 0
  have r (i) : value g₀ (reveal (⟨group₀, i, 0, 0⟩ : Signer row) committed₀ [] [] (fun _ => committed₀.cm) 0) = some session₀ := reveal₀ i
  have f (i) : value g₀ (flag (⟨group₀, i, 0, 0⟩ : Signer row) committed₀ session₀ fun _ => committed₀.sd) = some flagged₀ := flag₀ i
  simp only [plainRun, run, d, dealt₀, Option.bind_eq_bind, Option.bind_some, g, Pi.zero_apply, c, each_some, sum_const_zero, r, f]
  rfl
theorem wholeRun : WholeRun := by
  let _ := calls φ₀ O₀
  obtain ⟨empty, he⟩ := holds_slice [] (by decide)
  have h := (correct.1 φ₀ O₀ computes₀ row row_mem seedOf 0 0 empty empty fun _ => rfl).1
  have p (k) : drawn₀.pick O₀ k = some (picked₀ drawn₀.mu) := by
    rw [← pick_zero ⟨0, 0, 0, 0, drawn₀.mu, 0, [], 0⟩ rfl k]
    simp only [Drawn.pick, Drawn.opened, drawn₀, Pi.zero_apply, Common.image_zero, cell_zero, sum_const_zero, pickOf, openedAt, run,
      at_commitPad, sub_zero]
  have s : (drawn₀.signature O₀).isSome := by
    rw [Drawn.signature, List.findSome?_isSome_iff]
    refine ⟨_, first_asked (fun _ => rfl) (by rw [p]; rfl), ?_⟩
    rw [p, Option.bind_some, show modq (drawn₀.sum _ (picked₀ drawn₀.mu)).1 = 0 by
      simp only [Drawn.sum, drawn₀, Pi.zero_apply, sum_const_zero, shift_zero, add_zero, Prod.fst_zero, modq_zero]]
    exact combined _
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 s
  rw [he, drawn_zero, Option.map_some, hσ] at h
  exact ⟨φ₀, O₀, _, computes₀, row, row_mem, _, _, _, _, _, _, σ, h⟩

/-! ## The control -/
/-- A matrix with the one entry 2^21, in its third column. -/
def A₁ : Mat := fun l s k => if l = 0 ∧ s = 2 ∧ k = 0 then 2 ^ 21 else 0
def O₁ : Oracles := { O₀ with mat := fun _ => A₁ }
/-- The first party's nonce is 1 in the place that this entry reads. -/
def drawn₁ : Drawn row :=
  ⟨record₀, [], 0, fun i _ => if i.val = 0 then (Pi.single (finProdFinEquiv (2, 0)) 1, 0) else 0, fun _ _ => true⟩
theorem image₁ (k i p) : image A₁ (drawn₁.y i k) p = if i.val = 0 ∧ p = 0 then 2 ^ 21 else 0 := by
  unfold drawn₁
  by_cases c : i.val = 0
  · have e : modq (Pi.single (finProdFinEquiv ((2 : Fin 5), (0 : Fin 256))) (1 : ℤ) : Vec 5 ℤ) = Pi.single (finProdFinEquiv (2, 0)) 1 := by
      funext j; simp only [modq, Pi.single_apply]; split <;> simp
    obtain ⟨⟨l, m⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [c, if_true, Common.image, e, modq_zero, add_zero, Regularity.Slots.app_single, Fin.zero_le, sub_zero, A₁, true_and]
    exact if_congr ⟨fun h => by rw [h.1, h.2]; rfl, fun h => Prod.mk.inj (finProdFinEquiv.injective (a₂ := (0, 0)) h)⟩ rfl rfl
  · simp only [c, if_false, Common.image_zero, false_and, Pi.zero_apply]
theorem opened₁ (k p) : drawn₁.opened O₁ k p = if p = 0 then 2115564 else 20460 := by
  have e : (∑ i, row.cell (image A₁ (drawn₁.y i k))) p = if p = 0 then 256 else 0 := by
    rw [Finset.sum_apply]
    simp only [Row.cell, image₁]
    by_cases c : p = 0 <;> simp only [c] <;> decide +kernel
  show (((2 * ((∑ i, row.cell (image A₁ (drawn₁.y i k))) p).val + row.N) * q / 2 ^ (row.bits + 1) : ℕ) : Fq) = _
  rw [e]
  split <;> decide +kernel
theorem cells₁ (k) : let C := Rime.cells A₁ row.hid (drawn₁.opened O₁ k)
    C.w1 0 0 = 4 ∧ C.o 0 = fun _ => 256 * ((5 : ℕ) : ℤ) := by
  have z (s : Fin 5) (h : s ≠ 2) : (fun p : Fin (6 * 256) => A₁ p.divNat s p.modNat) = fun _ => 0 := funext fun _ => if_neg fun c => h c.2.1
  have v (κ p) : ((Rime.phases A₁ (drawn₁.opened O₁ k)).a κ p + (Rime.phases A₁ (drawn₁.opened O₁ k)).b κ p + 2048).val =
      if p = 0 then 18592 else 2208 := by
    simp only [Rime.Phases.a, Rime.Phases.b, Rime.phases, z 0 (by decide), z 1 (by decide), Rime.Witness.phase_zero, Fin.getElem_fin,
      Vector.getElem_ofFn, Rime.Witness.turn_zero, Fin.eta]
    rw [Rime.phase, opened₁]
    split <;> decide +kernel
  have f (n o p) : Rime.flip n o 0 p = 0 := by simp [Rime.flip]
  refine ⟨?_, funext fun p => ?_⟩ <;> simp only [Rime.cells, f, Fin.getElem_fin, Vector.getElem_ofFn, v, Fin.eta]
  · decide
  · split <;> rfl
theorem deaf : Deaf := by
  let k : Fin row.K := ⟨0, by decide⟩
  obtain ⟨w, o⟩ := cells₁ k
  have shift (κ) : A₁.app (Rime.shiftOf κ) = 0 := funext fun p => by simp [Near.app_shift, Near.turned, A₁]
  have e : drawn₁.pick O₁ k = some (pickedAt O₁.fips (Rime.cells A₁ row.hid (drawn₁.opened O₁ k)) [] 0) := by
    have c (C) : (fun j => (pickedAt O₁.fips C [] j).c) = fun _ => sampleInBall fine := rfl
    show steerAt O₁.fips row A₁ (tOf record₀) [] _ = _
    rw [tOf₀, steerAt, c, choose_zero (ρ := row) (by decide) o fine_filter]; rfl
  have round := size_le_iff_abs.1 (correct.2.1 O₁ row row_mem drawn₁ k)
  generalize hp : pickedAt O₁.fips _ [] 0 = p at e
  replace w : p.C.w1 p.j 0 = 4 := hp ▸ w
  replace o : p.C.o p.j = fun _ => 1280 := hp ▸ o
  have sum : drawn₁.sum k p = (Pi.single (finProdFinEquiv (2, 0)) 1, 0) := by
    simp only [Drawn.sum, drawn₁, Pi.zero_apply, sum_const_zero, shift_zero, add_zero]
    refine (Fin.sum_univ_five _).trans ?_
    simp
  have gap (i) : |drawn₁.gap O₁ k p i| + 200 < 261888 := by
    have := abs_le.1 (round i)
    have t : scale p.c drawn₁.record.t0 = 0 := scale_zero _
    rw [show ((row.N * (2 ^ (22 - row.bits) + 8) : ℕ) : ℤ) = 20520 from rfl] at this
    have b : |1280 * 1023 / 64 + drawn₁.rounding O₁ k i - 0 + 0| ≤ 50000 := abs_le.2 (by omega)
    rw [Drawn.gap, o, sum, t]
    exact (add_le_add_left b 200).trans_lt (by norm_num)
  refine ⟨O₁, row, row_mem, drawn₁, k, p, tOf₀.trans ?_, first_asked (fun _ => rfl) (by rw [e]; rfl), e,
    ⟨?_, fun i => (gap i).trans (by norm_num), ?_⟩, ?_⟩
  · simp only [drawn₁, Pi.zero_apply, sum_const_zero, Common.image_zero]
  · refine (size_lt_iff (by decide)).2 fun i => ?_
    simp only [sum, centred, modq, Pi.add_apply, Pi.single_apply, Rime.shiftOf]
    split_ifs <;> decide +kernel
  · rw [filter_false_of_mem fun i _ => not_le.2 (gap i)]; exact Nat.zero_le _
  · as_aux_lemma =>
      refine Option.eq_none_iff_forall_ne_some.2 fun σ h => ?_
      obtain ⟨h, c, -⟩ := assembleOn_some h
      have c := congrFun (congrArg Fips204.toVec c) 0
      have v := congrFun (approximation_eq O₁ drawn₁.record p.c (0 + Rime.shiftOf p.C.shift)) 0
      rw [toVec_polys, w] at c
      generalize Fips204.approximation _ _ _ _ _ = x at c v
      have t : scale p.c (scaleUp drawn₁.record.t1) = 0 := by
        rw [show scaleUp drawn₁.record.t1 = 0 from funext fun _ => by simp [scaleUp, drawn₁, record₀, head₀], scale_zero]
      rw [zero_add, show O₁.mat drawn₁.record.rho = A₁ from rfl, shift, t, sub_zero, Pi.zero_apply] at v
      simp only [Fips204.toVec, Fin.getElem_fin, Vector.getElem_zipWith, Fips204.useHint_eq (p := Fips204.ml65) rfl] at c v
      rw [v] at c
      exact (show ∀ b, ((useHint b 0).val : ℤ) ≠ (4 : ZMod 16).val by decide +kernel) _ c
end AllLive.Tie.Witness
