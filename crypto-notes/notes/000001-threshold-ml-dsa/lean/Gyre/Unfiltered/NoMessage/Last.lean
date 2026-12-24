import Gyre.Unfiltered.NoMessage.Statement
import Gyre.Unfiltered.Proof.EndLast
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.NoMessage
open Classical Finset Gyre.Unfiltered.Ending
open scoped ENNReal

variable {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {f : Forgery} {s : St} {T : Table} {L : Log} {tr : Bytes}

def limit (f : Forgery) : Forgery := if Stock.hints f.h ≤ 55 then f else { f with z := fun _ => 524092 }
theorem limited_eq (𝒜 : Attacker) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (v : List (List Fq)) :
    limited 𝒜 rho A t v = limit <$> 𝒜 rho A t v := rfl

theorem limit_refused (h : ¬ Stock.hints f.h ≤ 55) : 524288 - 196 ≤ infNorm (limit f).z := by
  rw [limit, if_neg h]
  refine le_trans ?_ (Finset.le_sup (f := fun _ : Fin (5 * 256) => (524092 : Fq).valMinAbs.natAbs) (Finset.mem_univ 0))
  have : (524092 : Fq).valMinAbs = 524092 := ZMod.valMinAbs_natCast_of_le_half (a := 524092) (by norm_num)
  rw [this]; norm_num

theorem prob_zero {p : Coin.P Bool} (h : ¬ Leaf p true) (T : Table) : prob p T = 0 := by
  by_contra e
  have : true ∈ (Coin.law p T).support := e
  rw [law_eq_run, PMF.support_map] at this
  obtain ⟨r, hr, e⟩ := this
  exact h (e ▸ leaf_of_run hr)

theorem verify_eq (H : Bytes → Coin.P Out) : verify H rho A t f =
    H (pkEncode rho t) >>= fun tr => H (take 64 tr ++ f.msg) >>= fun mu => H f.ct >>= fun o =>
    H (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
    .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out)) := by
  simp only [verify, recompute, bind_assoc, pure_bind]; rfl

theorem leaf_verify {H : Bytes → Coin.P Out} (l : Leaf (verify H rho A t f) true) :
    infNorm f.z < 524288 - 196 ∧ f.ct.length = 48 := by
  rw [verify_eq] at l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨out, -, l⟩ := leaf_bind.1 l
  obtain ⟨h1, h2⟩ := of_decide_eq_true (leaf_pure.1 l).symm
  exact ⟨h1, by rw [h2, length_take (by norm_num)]⟩

theorem leaf_and {p : Coin.P Bool} {c : Bool} (l : Leaf (p >>= fun b => pure (b && c)) true) : Leaf p true ∧ c = true := by
  obtain ⟨b, lb, l⟩ := leaf_bind.1 l
  have e := (leaf_pure.1 l).symm
  rw [Bool.and_eq_true] at e
  exact ⟨e.1 ▸ lb, e.2⟩
theorem bind_and_true (p : Coin.P Bool) : (p >>= fun b => pure (b && true)) = p := by
  simp only [Bool.and_true, bind_pure]

theorem call_le (hA : Apart L) (hT : Held T L) (y : Bytes) {f g : Out → Coin.P Bool} {ε : ℝ≥0∞}
    (h : ∀ o T', Apart ((y, o) :: L) → Held T' ((y, o) :: L) → prob (f o) T' ≤ prob (g o) T' + ε) :
    prob (Coin.call y >>= f) T ≤ prob (Coin.call y >>= g) T + (ε + L.length * 2⁻¹ ^ 512) := by
  have := hash_le (s := St.init 0) hA hT (fun x o hx => by cases hx) y h
  rwa [hash_none rfl] at this

theorem wins_le (henc : Encodings) (htr : tr.length = 64) (hpk : tr ≠ (pkEncode rho t).take 64) (hA : Apart L)
    (hT : Held T L) (hP : Points tr s.set s.msgs L) :
    prob (wins A rho t f s) T ≤ prob (verify Coin.call rho A t f) T +
      (0 + (L.length + 1 : ℕ) * 2⁻¹ ^ 512 + L.length * 2⁻¹ ^ 512) := by
  by_cases hw : Leaf (wins A rho t f s) true
  swap
  · rw [prob_zero hw]; exact zero_le
  have hct := (leaf_verify (leaf_and hw).1).2
  have hmsg := (leaf_and hw).2
  have hlen (x : Bytes) (hx : x.length ≠ 832) : s.hash x = Coin.call x := by
    cases hs : s.set x with
    | none => exact hash_none hs
    | some o => exact absurd (hP x o hs).1 hx
  have h64 (o : Out) : (take 64 o).length = 64 := length_take (by norm_num) o
  rw [wins_eq, verify_eq, hlen _ (by rw [henc.2.2]; omega), hlen f.ct (by omega)]
  refine call_le hA hT _ fun tr' T1 hA1 hT1 => ?_
  have h2 : s.set (take 64 tr' ++ f.msg) = none := by
    cases hs : s.set (take 64 tr' ++ f.msg) with
    | none => rfl
    | some out =>
      obtain ⟨-, m, -, o', h1, h2⟩ := hP _ _ hs
      rw [List.take_left' (h64 _)] at h2
      have e := hA1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ h1) (by simp [henc.2.2]) (by simp [htr]) h2
      exact absurd (by rw [show pkEncode rho t = tr ++ m from e, List.take_left' htr]) hpk
  rw [hash_none h2]
  refine call_le hA1 hT1 _ fun mu T2 hA2 _ => ?_
  refine prob_bind_le fun r _ => ?_
  have h4 : s.set (take 64 mu ++ w1Encode (hinted A t f r.1)) = none := by
    cases hs : s.set (take 64 mu ++ w1Encode (hinted A t f r.1)) with
    | none => rfl
    | some out =>
      obtain ⟨-, m, hm, o', h1, h2⟩ := hP _ _ hs
      rw [List.take_left' (h64 _)] at h2
      have e := hA2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)) (by simp [h64])
        (by simp [htr]) h2
      exact absurd ((List.append_inj e ((h64 _).trans htr.symm)).2 ▸ hm) (of_decide_eq_true hmsg)
  rw [hash_none h4, hmsg]
  simp only [Bool.and_true]
  exact le_self_add

theorem last_le (henc : Encodings) (htr : tr.length = 64) (hpk : tr ≠ (pkEncode rho t).take 64) (hA : Apart L)
    (hT : Held T L) (hP : Points tr s.set s.msgs L) :
    prob (wins A rho t (limit f) s) T ≤ prob (Stock.verify rho A t f) T +
      (0 + (L.length + 1 : ℕ) * 2⁻¹ ^ 512 + L.length * 2⁻¹ ^ 512) := by
  by_cases h : Stock.hints f.h ≤ 55
  · rw [limit, if_pos h, Stock.verify, decide_eq_true h, bind_and_true]
    exact wins_le henc htr hpk hA hT hP
  · rw [prob_zero (p := wins A rho t (limit f) s) fun l =>
      absurd (leaf_verify (leaf_and l).1).1 (not_lt.2 (limit_refused h))]
    exact zero_le

end Gyre.Unfiltered.NoMessage
