import Aggregate.Circuit.Proof.BallBase.Floyd4
open Aggregate.Circuit.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout) (z : ℕ → W)

structure Inv (t : ℕ) : Prop where
  le : ∀ e ≤ t, pos L z e ≤ 207 + e
  inj : ∀ e e', e ≤ t → e' ≤ t → pos L z e = pos L z e' → e = e'
  par : xorUpTo (S L z t) (t + 1) = SPb L z t
  val : ∀ e ≤ t, cAfter L z t (Fin.ofNat 256 (pos L z e)) = sgn (S L z t e)
  zero : ∀ n : Fin 256, (∀ e ≤ t, pos L z e ≠ n.val) → cAfter L z t n = 0

theorem ofNat_val {x : ℕ} (hx : x < 256) : (Fin.ofNat 256 x).val = x := by
  rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hx

theorem ofNat_ne {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x ≠ y) : Fin.ofNat 256 x ≠ Fin.ofNat 256 y := by
  intro e; apply h; have := congrArg Fin.val e; rwa [ofNat_val hx, ofNat_val hy] at this

theorem idx_eq {x : ℕ} (hx : x < 256) : idx x = Fin.ofNat 256 x := by
  apply Fin.ext; rw [ofNat_val hx]; simp [idx, Nat.mod_eq_of_lt hx]

section Induction

variable {L z} (h4 : ∀ x ∈ step4 L, x.Ok z) (hc : (linCol L).eval z &&& low 49 = 0)
  (hs : (linSp L).eval z &&& low 49 = 0) (hj : ∀ t < 49, jbyte L z t ≤ 207 + t)
include h4 hc hs hj

theorem inv_zero : Inv L z 0 := by
  have hcol : (z L.col).getLsbD 0 = false := by rw [col_bit L z hc (by norm_num)]; simp
  have hp0 : pos L z 0 = jbyte L z 0 := by rw [pos_eq L z h4 (by norm_num), hcol]; rfl
  have hS : S L z 0 0 = signBit L z 0 := by rw [S_zero L z hs (by norm_num)]; simp
  have hJ := jbyte_lt L z 0
  refine ⟨fun e he => ?_, fun e e' he he' _ => by omega, ?_, fun e he => ?_, fun n hn => ?_⟩
  · obtain rfl : e = 0 := by omega
    rw [hp0]; exact hj 0 (by norm_num)
  · rw [xorUpTo, xorUpTo, hS, sp_bit L z hs (by norm_num)]; simp
  · obtain rfl : e = 0 := by omega
    rw [cAfter_zero, hp0, swapIn_apply, if_pos rfl, hS]
  · rw [cAfter_zero, swapIn_apply]
    have hn' : n ≠ Fin.ofNat 256 (jbyte L z 0) := by
      intro e; apply hn 0 le_rfl; rw [e, ofNat_val hJ, hp0]
    rw [if_neg hn']
    split_ifs <;> rfl

theorem inv_succ {t : ℕ} (ht : t + 1 ≤ 48) (I : Inv L z t) : Inv L z (t + 1) := by
  have hu1 : 1 ≤ t + 1 := by omega
  have hJ := jbyte_lt L z (t + 1)
  have hsp : SPb L z (t + 1) = (SPb L z t ^^ signBit L z (t + 1)) := by
    rw [sp_bit L z hs (by omega)]; simp
  have hself := S_self h4 hu1 ht
  have hcol := col_eq h4 hu1 ht hc
  have hposu := pos_eq L z h4 (t := t + 1) (by omega)
  have hold : ∀ e < t + 1, S L z (t + 1) e =
      if decide (pos L z e = jbyte L z (t + 1)) then signBit L z (t + 1) else S L z t e :=
    fun e he => S_old h4 hu1 ht he
  have hc' := cAfter_succ L z t
  have hI : idx (207 + (t + 1)) = Fin.ofNat 256 (207 + (t + 1)) := idx_eq (by omega)
  rw [hI] at hc'
  by_cases hex : ∃ e0 ≤ t, pos L z e0 = jbyte L z (t + 1)
  · obtain ⟨e0, he0, hpe0⟩ := hex
    have hhit : ∀ e < t + 1, decide (pos L z e = jbyte L z (t + 1)) = decide (e = e0) := by
      intro e he
      by_cases h : e = e0
      · subst h; simp [hpe0]
      · have : pos L z e ≠ jbyte L z (t + 1) := fun h' => h (I.inj e e0 (by omega) he0 (h'.trans hpe0.symm))
        simp [this, h]
    have hcolu : (z L.col).getLsbD (t + 1) = true := by
      rw [hcol]; exact xorUpTo_one (e0 := e0) (by omega) (by simp [hpe0])
        (fun e he hne => by show decide (pos L z e = jbyte L z (t + 1)) = false; rw [hhit e he]; simp [hne])
    have hpu : pos L z (t + 1) = 207 + (t + 1) := by rw [hposu, hcolu]; rfl
    have hSe0 : S L z (t + 1) e0 = signBit L z (t + 1) := by rw [hold e0 (by omega), hhit e0 (by omega)]; simp
    have hSe : ∀ e < t + 1, e ≠ e0 → S L z (t + 1) e = S L z t e := by
      intro e he hne; rw [hold e he, hhit e he]; simp [hne]
    have hxor : xorUpTo (S L z (t + 1)) (t + 1) = (SPb L z t ^^ signBit L z (t + 1) ^^ S L z t e0) := by
      rw [xorUpTo_change (g := S L z t) (e0 := e0) (by omega) hSe, I.par, hSe0]
    have hSu : S L z (t + 1) (t + 1) = S L z t e0 := by
      rw [hself, hxor, hsp]
      cases SPb L z t <;> cases signBit L z (t + 1) <;> cases S L z t e0 <;> rfl
    have hle0 := I.le e0 he0
    have hJv : jbyte L z (t + 1) < 256 := hJ
    refine ⟨fun e he => ?_, fun e e' he he' hee => ?_, ?_, fun e he => ?_, fun n hn => ?_⟩
    · rcases Nat.lt_or_ge e (t + 1) with h | h
      · exact I.le e (by omega)
      · obtain rfl : e = t + 1 := by omega
        rw [hpu]
    · rcases Nat.lt_or_ge e (t + 1) with h | h <;> rcases Nat.lt_or_ge e' (t + 1) with h' | h'
      · exact I.inj e e' (by omega) (by omega) hee
      · obtain rfl : e' = t + 1 := by omega
        have := I.le e (by omega); rw [hpu] at hee; omega
      · obtain rfl : e = t + 1 := by omega
        have := I.le e' (by omega); rw [hpu] at hee; omega
      · omega
    · rw [xorUpTo, hself]
      cases xorUpTo (S L z (t + 1)) (t + 1) <;> cases SPb L z (t + 1) <;> rfl
    · rw [hc', swapIn_apply]
      rcases Nat.lt_or_ge e (t + 1) with h | h
      · have hle := I.le e (by omega)
        by_cases hee : e = e0
        · subst hee
          rw [if_pos (by rw [hpe0]), hSe0]
        · have hne : pos L z e ≠ jbyte L z (t + 1) := fun h' => hee (I.inj e e0 (by omega) he0 (h'.trans hpe0.symm))
          rw [if_neg (ofNat_ne (pos_lt L z e) hJ hne),
            if_neg (ofNat_ne (pos_lt L z e) (by omega) (by omega)), I.val e (by omega), hSe e h hee]
      · obtain rfl : e = t + 1 := by omega
        rw [hpu, if_neg (ofNat_ne (by omega) hJ (by omega)), if_pos rfl, ← hpe0, I.val e0 he0, hSu]
    · rw [hc', swapIn_apply]
      have n1 : n ≠ Fin.ofNat 256 (jbyte L z (t + 1)) := by
        intro e; apply hn e0 (by omega); rw [e, ofNat_val hJ, hpe0]
      have n2 : n ≠ Fin.ofNat 256 (207 + (t + 1)) := by
        intro e; apply hn (t + 1) le_rfl; rw [e, ofNat_val (by omega), hpu]
      rw [if_neg n1, if_neg n2]
      exact I.zero n fun e he => hn e (by omega)
  · push Not at hex
    have hhit : ∀ e < t + 1, decide (pos L z e = jbyte L z (t + 1)) = false := by
      intro e he; simp [hex e (by omega)]
    have hcolu : (z L.col).getLsbD (t + 1) = false := by
      rw [hcol]; exact xorUpTo_false fun e he => hhit e he
    have hpu : pos L z (t + 1) = jbyte L z (t + 1) := by rw [hposu, hcolu]; rfl
    have hSe : ∀ e < t + 1, S L z (t + 1) e = S L z t e := by
      intro e he; rw [hold e he, hhit e he]; rfl
    have hSu : S L z (t + 1) (t + 1) = signBit L z (t + 1) := by
      rw [hself, xorUpTo_congr hSe, I.par, hsp]
      cases SPb L z t <;> cases signBit L z (t + 1) <;> rfl
    refine ⟨fun e he => ?_, fun e e' he he' hee => ?_, ?_, fun e he => ?_, fun n hn => ?_⟩
    · rcases Nat.lt_or_ge e (t + 1) with h | h
      · exact I.le e (by omega)
      · obtain rfl : e = t + 1 := by omega
        rw [hpu]; exact hj _ (by omega)
    · rcases Nat.lt_or_ge e (t + 1) with h | h <;> rcases Nat.lt_or_ge e' (t + 1) with h' | h'
      · exact I.inj e e' (by omega) (by omega) hee
      · obtain rfl : e' = t + 1 := by omega
        exact absurd (hee.trans hpu) (hex e (by omega))
      · obtain rfl : e = t + 1 := by omega
        exact absurd (hee.symm.trans hpu) (hex e' (by omega))
      · omega
    · rw [xorUpTo, hself]
      cases xorUpTo (S L z (t + 1)) (t + 1) <;> cases SPb L z (t + 1) <;> rfl
    · rw [hc', swapIn_apply]
      rcases Nat.lt_or_ge e (t + 1) with h | h
      · have hle := I.le e (by omega)
        rw [if_neg (ofNat_ne (pos_lt L z e) hJ (hex e (by omega))),
          if_neg (ofNat_ne (pos_lt L z e) (by omega) (by omega)), I.val e (by omega), hSe e h]
      · obtain rfl : e = t + 1 := by omega
        rw [hpu, if_pos rfl, hSu]
    · rw [hc', swapIn_apply]
      have n1 : n ≠ Fin.ofNat 256 (jbyte L z (t + 1)) := by
        intro e; apply hn (t + 1) le_rfl; rw [e, ofNat_val hJ, hpu]
      rw [if_neg n1]
      split_ifs
      · exact I.zero _ fun e he h' => hex e he (by rw [h', ofNat_val hJ])
      · exact I.zero n fun e he => hn e (by omega)

theorem inv_all : ∀ t ≤ 48, Inv L z t
  | 0, _ => inv_zero h4 hc hs hj
  | t + 1, ht => inv_succ h4 hc hs hj ht (inv_all t (by omega))

end Induction

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

theorem floydSound : FloydSound := by
  intro L z h4 hc hs hg hj
  have I := inv_all h4 hc hs hj 48 le_rfl
  have hsgn : ∀ e < 49, P L z 8 e = S L z 48 e := fun e he => sign_bit L z hg he
  have hpos : ∀ e : Fin 49, (∑ b : Fin 8, if (z (L.sibOut + b)).getLsbD e then 2 ^ (b : ℕ) else 0) =
      pos L z e := fun e => by rw [pos, bval, Finset.sum_range]; rfl
  show outPairs L z = pairsOf (cAfter L z 48)
  unfold outPairs
  simp only [hpos]
  have hval : ∀ n : Fin 256, ∀ b : Bool, (cAfter L z 48 n = sgn b) ↔
      ∃ e : Fin 49, Fin.ofNat 256 (pos L z e) = n ∧ (z (L.sibOut + 8)).getLsbD e = b := by
    intro n b
    constructor
    · intro h
      by_cases hex : ∃ e ≤ 48, pos L z e = n.val
      · obtain ⟨e, he, hpe⟩ := hex
        have hn : n = Fin.ofNat 256 (pos L z e) := Fin.ext (by rw [ofNat_val (pos_lt L z e), hpe])
        rw [hn, I.val e he] at h
        refine ⟨⟨e, by omega⟩, hn.symm, ?_⟩
        show P L z 8 e = b
        rw [hsgn e (by omega)]
        revert h; cases S L z 48 e <;> cases b <;> simp [sgn]
      · push Not at hex
        rw [I.zero n hex] at h
        exact absurd h.symm (sgn_ne_zero b)
    · rintro ⟨e, hn, hb⟩
      have hb' : P L z 8 e = b := hb
      rw [← hn, I.val e (by omega), ← hsgn e e.isLt, hb']
  apply (Multiset.Nodup.ext ?_ ?_).2
  · rintro ⟨n, b⟩
    rw [Multiset.mem_map]
    have key : (∃ e ∈ (Finset.univ : Finset (Fin 49)).val,
        (Fin.ofNat 256 (pos L z e), (z (L.sibOut + 8)).getLsbD e) = (n, b)) ↔
        ∃ e : Fin 49, Fin.ofNat 256 (pos L z e) = n ∧ (z (L.sibOut + 8)).getLsbD e = b := by
      simp [Prod.ext_iff]
    rw [key, ← hval]
    cases b
    · rw [pairsOf, (mem_pairs _ _ n).1]; simp [sgn]
    · rw [pairsOf, (mem_pairs _ _ n).2]; simp [sgn]
  · refine Multiset.Nodup.map (fun e e' h => ?_) Finset.univ.nodup
    have h1 := congrArg Prod.fst h
    simp only at h1
    have : pos L z e = pos L z e' := by
      have := congrArg Fin.val h1
      rwa [ofNat_val (pos_lt L z e), ofNat_val (pos_lt L z e')] at this
    exact Fin.ext (I.inj e e' (by omega) (by omega) this)
  · unfold pairsOf pairs
    rw [Multiset.nodup_add]
    refine ⟨Multiset.Nodup.map (fun a b h => by simpa using h) (Finset.nodup _),
      Multiset.Nodup.map (fun a b h => by simpa using h) (Finset.nodup _), ?_⟩
    rw [Multiset.disjoint_left]
    intro a ha hb
    rw [Multiset.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, hy⟩ := hb
    simp [Prod.ext_iff] at hy

end Aggregate.Circuit.Rounds.Circ
