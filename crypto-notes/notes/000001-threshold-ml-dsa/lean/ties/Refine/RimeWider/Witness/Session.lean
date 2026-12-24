import Refine.RimeWider.Witness.Heads
/-! # A session of the translated calls runs to a signature -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine
open Aeneas.Std.alloc.vec (Vec)

variable {ρ : Row}
theorem enrol₀ (i : ℕ) : enrol (toy ρ) (seedOf i) = enrolled i := by
  have e {l : String} (h : l = "sub-seed" ∨ l = "sub-seed-64") (x : Bytes) (n : ℕ) :
      ((toy ρ).H l [seedOf i, x] (n + 1)).getD 0 0 = .ofNat 256 i := by
    rw [Fns.H, AllLive.Tie.first_getD _ (Nat.succ_pos n), flow_seed ρ h]; rfl
  show List.replicate 2592 ((identitySeed (toy ρ) _).getD 0 0) ++ List.replicate 1568 ((kemSeed (toy ρ) _).getD 0 0) = _
  rw [identitySeed, kemSeed, e (.inl rfl), e (.inr rfl), ← List.replicate_add]; rfl
theorem word16 {n : ℕ} (h : n < 2 ^ 16) : ∃ i : U16, i.val = n := ⟨⟨BitVec.ofNat _ n⟩, Nat.mod_eq_of_lt h⟩
theorem word64 {n : ℕ} (h : n < 2 ^ 64) : ∃ i : U64, i.val = n := ⟨⟨BitVec.ofNat _ n⟩, Nat.mod_eq_of_lt h⟩
theorem word8 {n : ℕ} (h : n < 2 ^ 8) : ∃ i : U8, i.val = n := ⟨⟨BitVec.ofNat _ n⟩, Nat.mod_eq_of_lt h⟩
theorem deref_bytes {v : Vec U8} {b : Bytes} (h : Same v b) : bytes v.deref.val = b := by rw [deref_val]; exact h
theorem enrolments_owned : owned (toVecs enrolments).deref.val = enrolments :=
  toVecs_owned (by decide) fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    rw [enrolled, List.length_replicate]; norm_num
/-- The code finds each row with all holder sets. -/
theorem found [rime_wider.Ext] {φ : Fns} {R : Links} (M : KeyClaims φ R) (h : ρ ∈ nine) (f : ρ.family = 0) : ∃ x, IsRow x ρ := by
  have t := (tame (nine_rows h)).sizes
  obtain ⟨form, e1⟩ := word8 (n := ρ.form) (by have := (tame (nine_rows h)).grid; omega)
  obtain ⟨a, e2⟩ := word16 (n := ρ.T) (by omega)
  obtain ⟨b, e3⟩ := word16 (n := ρ.N) (by omega)
  obtain ⟨o, -, ho⟩ := spec_imp_exists (M.find form a b 0#usize true)
  have k : ∀ ρ ∈ nine, ρ.family = 0 → ∀ ρ' ∈ nine, ρ'.form = ρ.form ∧ ρ'.T = ρ.T ∧ ρ'.N = ρ.N ∧ ρ'.family = 0 → ρ'.title = ρ.title := by
    decide +kernel
  rcases e : nine.find? fun ρ => ρ.form = form.val ∧ ρ.T = a.val ∧ ρ.N = b.val ∧ ρ.family = (0#usize).val ∧ (form.val = 2 ∨ true) with _ | ρ'
  · exact absurd (decide_eq_true ⟨e1.symm, e2.symm, e3.symm, f, .inr rfl⟩) (List.find?_eq_none.1 e ρ h)
  · have p' := List.find?_some e
    have p := of_decide_eq_true p'
    have m := List.mem_of_find?_eq_some e
    have : ρ' = ρ := Option.some.inj ((((tame (nine_rows m)).title.2 m).symm.trans (congrArg Row.named
      (k ρ h f ρ' m ⟨p.1.trans e1, p.2.1.trans e2, p.2.2.1.trans e3, p.2.2.2.1⟩))).trans ((tame (nine_rows h)).title.2 h))
    rw [e, this] at ho
    cases ho with | some h => exact ⟨_, h⟩

theorem taken_done {σ α β : Type} {x : σ} {P : α → β → Prop} {y b} (h : Hears x P y (.done b)) : ∃ a, y = .Done a ∧ P a b := by
  cases y with
  | Done a => exact ⟨a, rfl, h⟩
  | Back => cases h
theorem session_runs (H : Refines) (h : Calm ρ) (h9 : ρ ∈ nine) (f : ρ.family = 0) : SessionRuns ρ.form := by
  let _ := outside (toy ρ)
  have C := computes (sized ρ)
  obtain ⟨R, M, -, -, -, -, N⟩ := H (toy ρ) C
  have t := tame h.listed
  have ⟨t1, t2, t3, _⟩ := t.sizes
  have ⟨n10, t7, b10, k2⟩ := h.sizes
  have hS : ρ.Quorum (Finset.Icc 1 ρ.T) := ⟨by simp, Finset.Icc_subset_Icc_right t2.le⟩
  generalize Finset.Icc 1 ρ.T = S at hS
  have s64 : S ⊆ Finset.Icc 1 64 := hS.2.trans (Finset.Icc_subset_Icc_right t3)
  obtain ⟨set, hset⟩ := word64 (bitset_lt s64)
  replace hset : setOf set.val = S := by rw [hset, setOf_bitset s64]
  obtain ⟨x, hx⟩ := found M h9 f
  obtain ⟨⟨record, parcels⟩, e0, hr, hp⟩ := gives (M.deal x ρ (toVecs enrolments).deref (toArray _ (zeros 64)) hx (fills ρ h.listed))
    (by rw [enrolments_owned]; exact deal₀ h _)
  obtain ⟨g, e1, hg⟩ := gives (M.read record.deref (served ρ _)) (by rw [deref_bytes hr]; exact read₀ h.listed h9)
  have nil : bytes (toVec []).deref.val = [] := deref_bytes (toVec_bytes (by decide))
  have hn : bytes (toArray 16#usize (zeros 16)).val = zeros 16 := toArray_bytes List.length_replicate
  obtain ⟨r, q₁, q₂, q₃, σ, n₁, n₂, n₃, n₄, n₅, len, ⟨w1, w2, w3, w4⟩, c0, c1, c2, c3, c4, each⟩ :=
    headed h hS (zeros 16) (bytes (toArray 48#usize (zeros 48)).val) List.length_replicate
  have ml : (members S).length = ρ.T := by rw [members_length, hS.1]
  have own (k) (hk : k < 4) : owned (toVecs ((members S).map (r k))).deref.val = (members S).map (r k) :=
    toVecs_owned (by rw [List.length_map, ml]; omega) fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact len k hk j
  have back (k) (hk : k < 4) (l) (hl : l < ρ.T) (v) (hv : Same v (r k (members S)[l]!)) : v = (toVecs ((members S).map (r k))).val[l]! := by
    have e := own k hk
    rw [deref_val] at e
    refine same_vec hv ?_
    rw [owned_get e (by rw [List.length_map, ml]; exact hl), getElem!_pos _ l (by rw [List.length_map, ml]; exact hl), List.getElem_map,
      getElem!_pos _ l (ml ▸ hl)]
  have W := N.front g _ hg
  obtain ⟨ask, ea, ha⟩ := spec_imp_exists (W.ask (toArray 16#usize (zeros 16)))
  obtain ⟨d₁, s1, h1⟩ := gives (W.committed set (toArray 16#usize (zeros 16)) _) (by rw [own 0 (by decide), hset, hn]; exact c0)
  obtain ⟨q0, d₂, s2, a0, h2⟩ := moves ((W.steps d₁ _ h1 fun _ => w1).1 (toVec []).deref (toVec []).deref) (by rw [nil]; exact c1)
  obtain ⟨q1, d₃, s3, a1, h3⟩ := moves ((W.steps d₂ _ h2 fun _ => w2).2 _).1 (by rw [own 1 (by decide)]; exact c2)
  obtain ⟨o2, d₄, s4, a2, h4⟩ := moves ((W.steps d₃ _ h3 fun _ => w3).2 _).2.1 (by rw [own 2 (by decide)]; exact c3)
  obtain ⟨o3, d₅, s5, a3, -⟩ := moves ((W.steps d₄ _ h4 fun _ => w4).2 _).2.2 (by rw [own 3 (by decide)]; exact c4)
  cases a2 with | @some q2 _ a2 =>
  cases a3 with | @some sig _ a3 =>
  refine ⟨_, toy ρ, C, x, ρ, _, _, record, parcels, g, set, ask, ([q0, q1, q2][·]!), fun k => toVecs ((members S).map (r k)), sig, _, _,
    hx, rfl, e0, e1, ⟨_, d₁, d₂, d₃, d₄, d₅, ea, s1, s2, s3, s4, s5⟩, fun l hl => ?_⟩
  have hi : (members S)[l]! ∈ S := mem_members.1 (by rw [getElem!_pos _ l (ml ▸ hl)]; exact List.getElem_mem _)
  have back' k hk := back k hk l hl
  rw [hset]
  generalize (members S)[l]! = j at hi back'
  have hj := Finset.mem_Icc.1 (hS.2 hi)
  obtain ⟨i, rfl⟩ := word16 (n := j) (by omega)
  have sd : bytes (toArray 64#usize (seedOf i.val)).val = seedOf i.val := toArray_bytes List.length_replicate
  obtain ⟨v, en, hv⟩ := spec_imp_exists (M.enrol (toArray _ (seedOf i.val)))
  have ev : v = (toVecs enrolments).deref.val[i.val - 1]! := same_vec hv (by
    rw [owned_get enrolments_owned (by show _ < 10; omega), enrolments_get hj.1 (by omega), sd, enrol₀])
  have pc : bytes (parcels.val[i.val - 1]!).deref.val = parcel₀ ρ i.val := by
    rw [deref_val, owned_get hp (by simp [Row.parties]; omega), getElem!_pos _ _ (by simp [Row.parties]; omega), List.getElem_map]
    simp only [Row.parties, List.getElem_range']; congr 1; omega
  obtain ⟨p, ld, hp'⟩ := gives (M.load x ρ (toArray _ (seedOf i.val)) i record.deref (toVecs enrolments).deref
    (parcels.val[i.val - 1]!).deref hx (fills ρ h.listed)) (by rw [deref_bytes hr, enrolments_owned, pc]; exact load₀ h _ (mem_parties.2 hj))
  have A := N.signer p _ hp'
  obtain ⟨c, s, fl, ⟨o1, o2, o3⟩, p0, p1, p2, p3⟩ := each i.val hi
  obtain ⟨⟨u₁, m0⟩, r0, u1, b0⟩ := gives (A.onCommit ask.deref (toArray _ (zeros 48))) (by rw [deref_bytes ha, hn]; exact p0)
  obtain ⟨_, r1, k1⟩ := gives (A.onReveal u₁ _ q0.deref (toVec []).deref (toVec []).deref u1 fun _ => o1).2
    (by rw [deref_bytes a0, nil]; exact p1)
  obtain ⟨⟨u₂, m1⟩, rfl, u2, b1⟩ := taken_done k1
  obtain ⟨_, r2, k2⟩ := gives (A.onFlag u₂ _ q1.deref u2 fun _ => o2).2 (by rw [deref_bytes a1]; exact p2)
  obtain ⟨⟨u₃, m2⟩, rfl, u3, b2⟩ := taken_done k2
  obtain ⟨_, r3, k3⟩ := gives (A.onRespond u₃ _ q2.deref u3 fun _ => o3).2 (by rw [deref_bytes a2]; exact p3)
  obtain ⟨m3, rfl, b3⟩ := taken_done k3
  rw [back' 0 (by decide) m0 b0] at r0; rw [back' 1 (by decide) m1 b1] at r1; rw [back' 2 (by decide) m2 b2] at r2
  rw [back' 3 (by decide) m3 b3] at r3
  exact ⟨_, i, p, _, rfl, ev ▸ en, ld, u₁, u₂, u₃, r0, r1, r2, r3⟩

/-! ## The two rows -/
open Rime.Live (samp_of) in
open Rime.Lemmas.Sampler (ladder) in
theorem zero_at (v : (ℕ × ℕ) × (ℕ × ℕ)) (h : Rime.Live.Even v.1 (ladder v.1.1 v.1.2) ∧ Rime.Live.Even v.2 (ladder v.2.1 v.2.2) ∧
    Rime.Live.Flat (ladder v.1.1 v.1.2) (ladder v.2.1 v.2.2)) : ∃ X, gaussianSample v.1 v.2 X = some 0 := ⟨_, samp_of _ _ _ _ h.1 h.2.1 h.2.2⟩
def seven : Row := ramp 7 10 3 0 3 8738330 347056 28620558 1136706 231694 112516 77813 66500000 207 5000 10 22465 6 20 Table.four
def three : Row := grouped 3 10 5 0 153945 6461 813290 34133 11 159400000 22248 195300000000 568700000 32 (-37083821376) 9
theorem seven_mem : seven ∈ nine := by unfold nine seven; exact List.mem_cons_self
theorem three_mem : three ∈ nine := by
  unfold nine three
  iterate 5 apply List.mem_cons_of_mem
  exact List.mem_cons_self
theorem seven_check : KeyCheck seven 0 := by
  have p (n : ℕ) (l : Fin n) : Common.part (0 : Vec n ℤ) l = 0 := rfl
  have z (j) : Rime.times 0 (Rime.conj 0) j = 0 := by simp [Rime.times]
  simp only [KeyCheck, seven, ramp, Prod.fst_zero, Prod.snd_zero, p, z, size]
  simp [Row.D, Row.L, Row.g, AllLive.V₀]
theorem seven_accepts (c n) : Accepts seven 0 c 0 0 (zeros n) := by
  have w : AllLive.wt 0 0 = 0 := by simp [AllLive.wt]
  simp only [Accepts, seven, ramp, AllLive.Witness.shift_zero, w, num_zeros]
  decide +kernel
theorem seven_piece : ∃ X, gaussianSample seven.piece.1 seven.piece.2 X = some 0 := zero_at _ (by decide +kernel)
theorem seven_noise : ∃ X, gaussianSample seven.noise.1 seven.noise.2 X = some 0 := zero_at _ (by decide +kernel)
theorem seven_nonce : ∃ X, gaussianSample seven.nonce.1 seven.nonce.2 X = some 0 := zero_at _ (by decide +kernel)
theorem calm_seven : Calm seven :=
  ⟨nine_rows seven_mem, ⟨seven_piece, seven_noise, seven_nonce⟩, seven_check, seven_accepts, by decide +kernel⟩
theorem scaled_zero : Rime.scaled 0 = 0 := Prod.ext rfl (funext fun _ => mul_zero _)
theorem three_accepts (c n) : Accepts three 0 c 0 0 (zeros n) := by
  have z (j : Fin 64) : Rime.le (Rust.fix 8 ((zeros n).drop (8 * j.val))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Rust.fix, List.drop_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  have t : ∀ j : Fin 64, Nat.testBit 195300000000 j → (0 : ℤ) < (Rime.powers (64 * three.D ^ 2 * three.V) 64 192).getD j 0 := by
    decide +kernel
  show Rime.accept _ _ 195300000000 c (Rime.scaled 0) 0 _ = true
  simp only [scaled_zero, Rime.accept, Rime.Live.energy_zero, Rime.Live.cross_zero, mul_zero, zero_add, Int.toNat_natCast, z,
    Bool.or_eq_true, decide_eq_true_eq]
  exact .inr t
theorem calm_three : Calm three :=
  ⟨nine_rows three_mem, ⟨zero_at three.piece (by decide +kernel), zero_at three.noise (by decide +kernel), zero_at three.nonce (by decide +kernel)⟩,
    show Rime.keyCheck _ _ _ _ (Rime.scaled 0) = true by rw [scaled_zero]; exact Rime.Live.keyCheck_zero _ _ _ _ (by decide),
    three_accepts, rfl, by decide, rfl, by decide⟩
end Refine.RimeWider.Witness
