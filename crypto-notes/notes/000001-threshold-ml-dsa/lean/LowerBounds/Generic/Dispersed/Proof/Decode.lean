import LowerBounds.Generic.Dispersed.Proof.DecodeWords
import LowerBounds.Generic.Proof.Valid
/-! # From the words to the signature -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Common LowerBounds.Exact Polynomial
namespace Params
variable {S : Signer} {F : Type} [Field F] [Fintype F] {ρ : Params S F} {E : ρ.Enc} (φ : Format)

/-- Each place under `np g κ` is the place of one bit of one word. -/
theorem sum_spot {u : ℕ} (hu : u < φ.np * φ.g * φ.κ) (c : ℕ) :
    ∑ ν : Fin φ.np, ∑ j : Fin φ.g, ∑ t ∈ range φ.κ with φ.spot ν.val j.val t = u, c = c := by
  have hκ : 0 < φ.κ := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hu)
  have h1 : u / φ.κ < φ.np * φ.g := (Nat.div_lt_iff_lt_mul hκ).2 hu
  have hg : 0 < φ.g := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h1)
  have parts : ∀ (ν : Fin φ.np) (j : Fin φ.g) t, t < φ.κ → φ.spot ν.val j.val t = u →
      ν.val = u / φ.κ / φ.g ∧ j.val = u / φ.κ % φ.g ∧ t = u % φ.κ := by
    rintro ν j t ht rfl
    have e1 : φ.spot ν j t / φ.κ = ν * φ.g + j := by
      rw [Format.spot, add_comm, Nat.add_mul_div_right _ _ hκ, Nat.div_eq_of_lt ht, zero_add]
    rw [e1, Format.spot, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt j.isLt,
      add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt j.isLt, zero_add]
    exact ⟨rfl, rfl, rfl⟩
  rw [sum_eq_single ⟨u / φ.κ / φ.g, (Nat.div_lt_iff_lt_mul hg).2 h1⟩ (fun ν _ hν => ?_) (by simp),
    sum_eq_single ⟨u / φ.κ % φ.g, Nat.mod_lt _ hg⟩ (fun j _ hj => ?_) (by simp),
    sum_eq_single_of_mem (u % φ.κ) ?_ fun t ht hne => ?_]
  · simp only [mem_filter, mem_range, Format.spot, Nat.div_add_mod', Nat.mod_lt _ hκ, and_self]
  · obtain ⟨h2, h3⟩ := mem_filter.1 ht
    exact absurd (parts _ _ t (mem_range.1 h2) h3).2.2 hne
  · refine sum_eq_zero fun t ht => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 ht
    exact absurd (Fin.ext (parts _ j t (mem_range.1 h2) h3).2.1) hj
  · refine sum_eq_zero fun j _ => sum_eq_zero fun t ht => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 ht
    exact absurd (Fin.ext (parts ν j t (mem_range.1 h2) h3).1) hν

omit [Fintype F] in
theorem byteOf_eq (hbits : ρ.bits ≤ φ.np * φ.g * φ.κ) (o : ρ.Output) {n : ℕ} (hn : n < 3309 + 32 * ρ.extra) :
    ρ.byteOf φ (fun ν j => word φ o ν j) n = (bytes o).getD n 0 := by
  rw [byteOf, Equiv.symm_apply_eq, ← byte_bits (ρ.byte _)]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have hu : 8 * n + s < φ.np * φ.g * φ.κ := by unfold Wrap.bits at hbits; omega
  have hb : ρ.bit o (8 * n + s) = (ρ.byte ((bytes o).getD n 0)).val.testBit s := by
    rw [bit, show (8 * n + s) / 8 = n by omega, show (8 * n + s) % 8 = s by omega]; rfl
  rw [← hb, ← sum_spot φ hu (if ρ.bit o (8 * n + s) then 2 ^ s else 0)]
  refine sum_congr rfl fun ν _ => sum_congr rfl fun j _ => sum_congr rfl fun t ht => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  rw [word, bits_testBit (fun t => ρ.bit o (φ.spot ν j t)) _ _ (mem_range.1 h1), h2]

omit [Fintype F] in
theorem bytes_sig (o : ρ.Output) (u : Fin 3309) : (bytes o).getD u 0 = o.1 u := by
  rw [bytes, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact u.isLt), List.getD_eq_getElem _ _
    (by rw [List.length_ofFn]; exact u.isLt), List.getElem_ofFn]
theorem getD_flatten {α : Type} (z : α) {m : ℕ} (v : Fin m → Fin 32 → α) (e : Fin m) (b : Fin 32) :
    (List.ofFn fun e => List.ofFn (v e)).flatten.getD (32 * e + b) z = v e b := by
  induction m with
  | zero => exact e.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun e => ?_) e
    · rw [Fin.val_zero, mul_zero, zero_add, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact b.isLt),
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact b.isLt), List.getElem_ofFn]
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn, Fin.val_succ]; omega), List.length_ofFn, Fin.val_succ,
        show 32 * (e.val + 1) + b.val - 32 = 32 * e + b by omega]
      exact ih (fun e => v e.succ) e
omit [Fintype F] in
theorem bytes_helper (o : ρ.Output) (e : Fin ρ.extra) (b : Fin 32) : (bytes o).getD (3309 + 32 * e + b) 0 = o.2 e b := by
  rw [bytes, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
    show 3309 + 32 * e.val + b.val - 3309 = 32 * e + b by omega, getD_flatten]

omit [Field F] [Fintype F] in
theorem point_injective (h : ρ.N ≤ 255) : Function.Injective fun i : Fin ρ.N => ρ.point i := fun i j e => by
  have h1 := congrArg Fin.val (ρ.byte.symm.injective e)
  have := i.isLt; have := j.isLt
  simp only [Fin.val_ofNat] at h1
  exact Fin.ext (by omega)

omit [Fintype F] in
theorem unwrap_eq (hs : ρ.Sized) (w : Key F) (tk : Fin ρ.N → Key F) {A : Finset (Fin ρ.N)} (hA : ρ.T ≤ #A) (y : ℕ → Key F)
    (hy : ∀ e : Fin ρ.extra, y e = ρ.helper w tk (if ρ.named then A else ∅) e) : ρ.unwrap A tk y = ρ.wrapKey w tk := by
  have inj := point_injective (ρ := ρ) hs.2.1
  unfold unwrap Wrap.wrapKey
  by_cases hn : ρ.named
  · have := hy ⟨0, by simp [Wrap.extra, hn]⟩
    simp only [Wrap.helper, hn, if_true] at this ⊢
    rw [this, add_sub_cancel_right]
  · simp only [hn]
    funext b
    let Φ := Lagrange.interpolate {i : Fin ρ.N | i.val < ρ.T} (fun i => ρ.point i) fun i => tk i b
    have hcard : #{i : Fin ρ.N | i.val < ρ.T} ≤ ρ.T := by
      refine (card_map Fin.valEmbedding).symm.trans_le ((card_le_card fun x hx => ?_).trans (card_range _).le)
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      exact mem_range.2 (mem_filter.1 hi).2
    have hΦ : Φ.degree < #A := (Lagrange.degree_interpolate_lt _ inj.injOn).trans_le (by exact_mod_cast hcard.trans hA)
    change eval 0 (Lagrange.interpolate _ _ _) = eval 0 Φ
    refine congrArg (eval 0) (Lagrange.eq_interpolate_of_eval_eq _ inj.injOn hΦ fun i _ => ?_).symm
    split_ifs with hi
    · exact Lagrange.eval_interpolate_at_node _ inj.injOn (mem_filter.2 ⟨mem_univ _, hi⟩)
    · have := hy ⟨i - ρ.T, by have := i.isLt; simp only [Wrap.extra, hn]; simp; omega⟩
      simp only [Wrap.helper, hn] at this
      rw [this, if_neg (by simp), sum_eq_single_of_mem i (by simp; omega) fun k hk hne =>
        absurd (Fin.ext (by have := (mem_filter.1 hk).2; omega)) hne]
      simp [Wrap.phi, Φ]
end Params

theorem signs : Signs := by
  intro S F _ _ ρ E φ B' W hs hd d dk sk key good sh hsh msg hm a ha e A hA
  have hbits := hd.2.2.2.2.2.2.2.1
  set nm := if ρ.named then A else ∅ with hnm
  have names : ρ.Names nm := by unfold Wrap.Names; by_cases h : ρ.named <;> simp [hnm, h, hA]
  set o := ρ.circuit (sk, key) d.eta (S.rep d.pk msg) nm with ho
  have hw : (fun ν => ρ.words E φ (a ν) fun t => Params.send φ (Params.value φ d (S.rep d.pk msg) nm (sh (a ν t))) (e (a ν t)) ν) =
      fun (ν : Fin φ.np) (j : Fin φ.g) => Params.word φ o ν j :=
    funext fun ν => funext fun j => Params.words_eq φ hs.2.2 hd (fun s u => good d.eta msg nm s u hm names) hsh (ha ν) e ν j
  simp only [Params.honest, Params.combine, ← hnm, hw]
  have hw' := fun ν j => congrFun (congrFun hw ν) j
  simp only [hw']
  rw [if_pos (show ∀ (ν : Fin φ.np) (j : Fin φ.g), Params.word φ o ν j < 2 ^ φ.κ from fun ν j => bits_lt _ _),
    Params.unwrap_eq hs (ρ.master key (.wrap (S.rep d.pk msg))) _ hA _ fun x => funext fun b => ?_]
  · congr 1
    funext u
    rw [Params.byteOf_eq φ hbits o (by omega), Params.bytes_sig]
    exact add_sub_cancel_right _ _
  · rw [Params.byteOf_eq φ hbits o (by have := x.isLt; omega), Params.bytes_helper]
    rfl

theorem signsValid : SignsValid := by
  intro X b F _ _ ρ E φ B' W henc hs hd k hk hne d dk key hpk good sh hsh msg hm a ha e A hA σ hσ
  have valid : Fips204.verifyInternal Fips204.ml65 X b k.1.1 msg σ = some true := by
    rcases keys_from_seed X b k hk with ⟨h1, -⟩ | ⟨xi, h⟩
    · exact absurd h1 hne
    · have hC := Fips204.Main.correct Fips204.ml65 (Or.inr (Or.inl rfl)) X b k.1.1 k.2
      obtain ⟨-, hl, hP⟩ := hC.1 xi h
      have := (hC.2 hl hP ((standard X b).rep k.1 msg) _ [] [] σ).1 hσ
      simpa [Fips204.verifyInternal, standard, hne] using this
  refine ⟨?_, valid⟩
  have hlen : σ.length = 3309 := by
    by_contra h
    have : σ.length ≠ Fips204.ml65.sigLen := fun e => h (e.trans (by decide +kernel))
    simp [Fips204.verifyInternal, Fips204.verifyMu, this] at valid
  rw [signs _ F ρ E φ B' W hs hd d dk k.2 key good sh hsh msg hm a ha e A hA, hpk, hσ, Option.map_some]
  refine congrArg some <| List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact (congrArg ρ.byte (henc σ _)).trans ((Equiv.apply_symm_apply _ _).trans (List.getD_eq_getElem _ _ h2))

end LowerBounds.Generic.Dispersed
