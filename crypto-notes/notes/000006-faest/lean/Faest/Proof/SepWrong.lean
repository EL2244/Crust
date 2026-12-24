import Faest.Proof.SepWindow
import Faest.Proof.IdealPrp
/-! A second weak key rarely has the commitment of a hidden leaf. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal Calls
variable {C : Ctx}

theorem cexp_ev {l : Nat} {α : Type} (iv : Block) {p : Prog (Blk l) α} {Q : α → List (BQ l) → Prop} (hp : Tr Q p)
    {T : Tab l 128} (hT : WF T) {g : α → Cipher l 128 → Rat} {c : Rat}
    (h : ∀ a u T', Q a u → WF T' → (∀ e ∈ T', e ∈ T ∨ ∃ q ∈ u, e.k = q.1 ∧ e.x = ivAdd iv q.2.1 q.2.2) →
      T'.length ≤ T.length + u.length → cexp T' (g a) ≤ c) :
    cexp T (fun E => (ev (S := Sig.empty) E.enc iv p).expect fun a => g a E) ≤ c := by
  induction p generalizing Q T with
  | pure a => exact h a [] T hp hT (fun _ h => .inl h) (Nat.le_refl _)
  | unif m k ih =>
    show cexp T (fun E => (Prog.unif m fun i => ev (S := Sig.empty) E.enc iv (k i)).expect _) ≤ c
    simp only [expect_unif, cexp_avg]
    exact avg_le fun i => ih i (hp i) hT h
  | query q k ih =>
    refine Rat.le_trans (Prp.le_of_eq' (cexp_step hT ⟨true, q.1, ivAdd iv q.2.1 q.2.2⟩ fun y E =>
      (ev (S := Sig.empty) E.enc iv (k y)).expect fun a => g a E)) ?_
    refine expect_le_on (all_lazyE hT _) fun r hr => ih _ (hp r.1) hr.1 fun a u T' h1 h2 h3 h4 => ?_
    refine h a (q :: u) T' h1 h2 (fun e he => ?_) ?_
    · rcases h3 e he with h3 | ⟨x, hx, h3⟩
      · rcases hr.2.2 with e' | ⟨-, -, e'⟩ <;> rw [e'] at h3
        · exact .inl h3
        · rcases List.mem_cons.1 h3 with rfl | h3
          · exact .inr ⟨q, .head _, rfl, rfl⟩
          · exact .inl h3
      · exact .inr ⟨x, .tail _ hx, h3⟩
    · rcases hr.2.2 with e' | ⟨-, -, e'⟩ <;> rw [e'] at h4 <;> simp only [List.length_cons] at * <;> omega

def pathB (C : Ctx) (uh : BitVec (3 * C.P.lam)) (z : Seed C.P) (i : Nat) : Prog (Blk C.P.lam) (C.Key × C.Com) :=
  (expandB C (fun _ => false) (List.range (C.P.L - 1)) (C.noKeys.setIfInBounds 0 z.r)).bind fun k =>
    (leafB C uh i (k.getD (C.P.pos i (C.idx z.δ i)) 0)).bind fun x => .pure (k.getD (C.P.pos i (C.idx z.δ i)) 0, x.2)

theorem ev_pathB (E : C.Ciph) (uh z i) : ev (S := Sig.empty) E.enc z.iv (pathB C uh z i) =
    .pure (leafKey (C.withE E) z i, ((C.withE E).leafCommit uh z.iv i (leafKey (C.withE E) z i)).2) := by
  rw [pathB, ev_bind, Sane.ev_expandB, pure_bind', ev_bind, ev_leafB]; rfl

theorem tr_pathB (h : Good C) (uh z i) : Tr (fun a u => u.length ≤ 2 ^ 64 ∧
    ∀ q ∈ u, q.1 = a.1 ∨ q.2.1 < C.P.L - 1) (pathB C uh z i) := by
  have hl := h.lam
  have hL := h.params.L_lt
  refine (tr_expandB ..).bind fun k u0 h0 => (tr_leafB ..).bind fun x u1 h1 => ⟨?_, fun q hq => ?_⟩
  · have a0 : u0.length ≤ (C.P.L - 1) * nblk (2 * C.P.lam) := by
      rw [← List.length_map (·.2), h0, Tree.Sz.length_flatMap_const _ fun _ => prgSet_length ..]
      exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le _ (List.range (C.P.L - 1)))
    have a1 : (C.P.L - 1) * nblk (2 * C.P.lam) ≤ 2 ^ 31 * 4 := Nat.mul_le_mul (by omega) (by unfold nblk; omega)
    have a2 : nblk (leafBits C) ≤ 8 := by unfold nblk leafBits; split <;> omega
    simp only [List.length_append, List.length_nil, h1.2, keyed_length]; omega
  · rw [List.append_nil] at hq
    rcases List.mem_append.1 hq with hq | hq
    · have := h0 ▸ List.mem_map_of_mem (f := fun x : BQ C.P.lam => x.2) hq
      obtain ⟨α, h2, h3⟩ := List.mem_flatMap.1 this
      have := List.mem_range.1 (List.mem_filter.1 h2).1
      exact .inr ((mem_prgSet.1 h3).1 ▸ this)
    · exact .inl (mem_keyed.1 (h1.2 ▸ hq)).1

theorem one_wrong (h : Good C) (uh : BitVec (3 * C.P.lam)) (z : Seed C.P) {i} (hi : i < C.P.tau) (r : C.Key) :
    icm (fun E => ind (r ≠ leafKey (C.withE E) z i ∧ ((C.withE E).leafCommit uh z.iv i r).2 =
      ((C.withE E).leafCommit uh z.iv i (leafKey (C.withE E) z i)).2)) ≤ 2 / 2 ^ (2 * C.P.lam) := by
  have hL := h.params.L_lt
  have := cexp_ev z.iv (tr_pathB h uh z i) WF.nil (c := 2 / 2 ^ (2 * C.P.lam))
    (g := fun a E => ind (r ≠ a.1 ∧ ((C.withE E).leafCommit uh z.iv i r).2 = a.2)) fun a u T ⟨h1, h2⟩ hT h3 h4 => by
    by_cases c : r = a.1
    · refine cexp_le hT fun E _ _ => ?_
      rw [ind_false fun x => x.1 c]
      have := div_le_div_right' (c := 2 ^ (2 * C.P.lam)) (a := 0) (b := 2) (Rat.pow_nonneg (by decide)) (by decide)
      rwa [Rat.div_def 0, Rat.zero_mul] at this
    · refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono (·.2)) ((window h T r uh z.iv i a.2 hT fun e he hk hx => ?_).2 ?_)
      · rcases h3 e he with h3 | ⟨q, hq, e1, e2⟩
        · cases h3
        · have h5 := (h2 q hq).resolve_left fun x => c (by rw [← hk, e1, x])
          obtain ⟨tj, h6, h7⟩ := List.mem_map.1 hx
          have h6 := (mem_prgSet.1 h6).1
          have := (pi_append_inj (pi_append_inj (h7.trans e2)).1).1
          rw [BitVec.add_right_inj] at this
          have := congrArg BitVec.toNat this
          simp only [BitVec.toNat_ofNat] at this
          omega
      · have := List.countP_le_length (p := fun e : Ent C.P.lam 128 => decide (e.k = r)) (l := T)
        simp only [List.length_nil] at h4
        unfold cnt; omega
  simpa only [ev_pathB, expect_pure, cexp_nil] using this

theorem weak_mem {a : Nat} (ha : a ≤ C.P.lam) {r : C.Key} (h : C.weak a r = true) :
    r ∈ (List.range (2 ^ (C.P.lam - a))).map fun j => BitVec.ofNat C.P.lam (j * 2 ^ a) := by
  have h : r.toNat % 2 ^ a = 0 := by simpa [weak] using h
  have e : r.toNat / 2 ^ a * 2 ^ a = r.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  refine List.mem_map.2 ⟨r.toNat / 2 ^ a, List.mem_range.2 ?_, by rw [e]; simp⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.sub_add_cancel ha]
  exact r.isLt

theorem rarelyWrong (h : Good C) (a) (ha : a < C.P.lam) : RarelyWrong C a := fun uh z => by
  let K := (List.range (2 ^ (C.P.lam - a))).map fun j => BitVec.ofNat C.P.lam (j * 2 ^ a)
  refine Rat.le_trans (expect_mono _ (g := fun E => lsum (List.range C.P.tau) fun i => lsum K fun r =>
    ind (r ≠ leafKey (C.withE E) z i ∧ ((C.withE E).leafCommit uh z.iv i r).2 =
      ((C.withE E).leafCommit uh z.iv i (leafKey (C.withE E) z i)).2)) fun E => ?_) ?_
  · refine Rat.le_trans (ind_mono fun ⟨i, hi, r, h1, h2⟩ => ?_)
      (Rat.le_trans (ind_exists_le _ _) (lsum_mono fun i _ => ind_exists_le _ _))
    exact ⟨i, List.mem_range.2 hi, r, weak_mem (C := C) (Nat.le_of_lt ha) h1, h2⟩
  · rw [expect_lsum]
    refine Rat.le_trans (lsum_le_length_mul (c := K.length * (2 / 2 ^ (2 * C.P.lam))) fun i hi => ?_) ?_
    · rw [expect_lsum]
      exact lsum_le_length_mul fun r _ => one_wrong h uh z (List.mem_range.1 hi) r
    · have e : (2 : Rat) ^ (2 * C.P.lam) = 2 ^ (C.P.lam - a) * 2 ^ (C.P.lam + a) := by
        rw [← Swap.pow_add']; congr 1; omega
      have p : (0 : Rat) < 2 ^ (C.P.lam - a) := Rat.pow_pos (by decide)
      have q : (0 : Rat) < 2 ^ (C.P.lam + a) := Rat.pow_pos (by decide)
      simp only [K, List.length_map, List.length_range, Rat.natCast_pow, e]
      refine Prp.le_of_eq' ?_
      show _ * ((2 : Rat) ^ _ * _) = _
      generalize (2 : Rat) ^ (C.P.lam - a) = x at *
      generalize (2 : Rat) ^ (C.P.lam + a) = y at *
      grind

end Faest.Sep
