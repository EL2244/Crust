import Aggregate.Flat.Proof.Fill.Top
import Aggregate.Unregistered.Proof.Key.Fill
import Aggregate.Unregistered.Proof.KeyTable.OkAll
import Aggregate.Unregistered.Proof.Slot
import Aggregate.Unregistered.Statement.Complete
import Fips204.Witness.Run.Verify65
open Fips204.Twin

/-! # Signatures within the two cuts fill a good table -/

noncomputable section
namespace Aggregate.Unregistered
open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Unregistered Aggregate.Circuit.Unregistered.KOk
open Fips204 (real ml65)

theorem rej_back {seed : List Octet} (h : seed.length = 34) {b : Fips204.Bound} (hb : b.ntt ≤ 280) {a : Fips204.Rq}
    (e : Fips204.rejNTTPoly real b seed = some a) :
    ∃ l, ∃ n ≤ 24, RejNTTPoly seed l n ∧ ∀ u : Fin 256, a[u] = (l.getD u 0 : ℕ) := by
  have e' := Fips204.rejNTTPoly_keeps (X := real) seed b { b with ntt := 280 } ⟨le_rfl, le_rfl, hb, le_rfl⟩ _ e
  have len : 256 ≤ (Lp.kept seed 280).length := by
    simp only [Fips204.rejNTTPoly] at e'
    rw [Slot.draws h, ← List.map_filterMap, Fips204.first256_eq_some, List.length_map] at e'
    exact e'.1
  obtain ⟨m, hm, hr, hl⟩ := Lp.rej_of seed len
  have t := Lp.turns seed m
  refine ⟨_, _, by omega, hr, fun u => ?_⟩
  have back : Lp.kept seed m = (List.range 256).map fun i => (Lp.kept seed m).getD i 0 :=
    List.ext_getElem (by simp [hl]) fun i h1 _ => by simp [List.getElem?_eq_getElem h1]
  have := Slot.rej_eq h (n := Lp.rf seed m) (by omega) (back ▸ hr)
  have := Fips204.rejNTTPoly_keeps (X := real) seed ⟨0, 0, 280, 0⟩ { b with ntt := 280 }
    ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _⟩ _ this
  obtain rfl := Option.some.inj (e'.symm.trans this)
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]

theorem vote {e} (h : Signed e) : ∃ σ, VK someA (record e).1 (record e).2 σ := by
  obtain ⟨sig, b, h1, h2, hv⟩ := h
  obtain ⟨pk, M⟩ := e
  simp only [Fips204.verifyInternal, Fips204.verifyMu, bind, pure] at hv
  split_ifs at hv with hl
  · cases hv
  rcases hd : Fips204.sigDecode ml65 sig with ⟨ct, Zv, _ | H⟩ <;> simp only [hd] at hv
  · cases hv
  simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at hv
  obtain ⟨A, hA, a, ha, hn, hct⟩ := hv
  have hpk : pk.length = 1952 := (not_not.1 (not_or.1 hl).1).trans (by decide +kernel)
  have hz := Digest.coefficient_lt_of_norm hn
  have hw : (H.toList.map (·.count true)).sum ≤ 55 :=
    (Fips204.sigEncode_sigDecode (p := ml65) (.inr (.inl rfl)) (by tauto) hd).2
  have each (k : Fin 6) (m : Fin 5) : ∃ l, ∃ n ≤ 24, RejNTTPoly (seedOf (pkDecode pk).1 k m) l n ∧
      ∀ u : Fin 256, A[k][m][u] = (l.getD u 0 : ℕ) := by
    have := (Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 hA k) m
    have s : seedOf (pkDecode pk).1 k m = (Fips204.pkDecode ml65 pk).1 ++ Fips204.integerToBytes m 1 ++
        Fips204.integerToBytes k 1 := by simp [seedOf, Built.Std.pkDecode_fst, integerToBytes, Fips204.integerToBytes]
    exact rej_back (by simp [seedOf, pkDecode, integerToBytes, Circuit.slice, hpk]) h2 (s ▸ this)
  have eA : someA (pkDecode pk).1 = fun k m i => A[k][m][i] := by
    funext k m i
    obtain ⟨l, n, -, h, e⟩ := each k m
    rw [someA_is _ k m l n h i, e i]
  have len : ct.length = 48 := by rw [hct]; exact Fips204.h_length _ _
  have tuple : ValidTuple (ct, (fun m i => Zv[m][i]), fun k n => H[k][n]) :=
    ⟨len, fun m i => by have := hz m i; simp only [γ1]; omega, Built.Std.weight_eq H ▸ hw⟩
  refine ⟨sigEncode ct (fun m i => Zv[m][i]) fun k n => H[k][n], hpk, Fips204.h_length _ _, sigEncode_length _ _ _ len,
    fun k hk m hm => (each ⟨k, hk⟩ ⟨m, hm⟩).imp fun l => .imp fun n h => ⟨h.1, h.2.1⟩, fun k n => H[k][n],
    fun i => a[i], ?_⟩
  rw [sigDecode_sigEncode _ _ _ tuple]
  refine ⟨rfl, Full.cap_of (by norm_num) h1 ha, fun m i => ?_, ?_⟩
  · have := hz m i
    have hb : γ1 - β = 524092 := by decide
    simp only [hb]; rw [abs_lt]; omega
  · dsimp only [record]
    rw [Built.Hash.shake_eq, eA, hct, Built.Std.w1Encode_eq]
    congr 3
    funext k n
    have := Built.Std.line9_eq A Zv a (Fips204.pkDecode ml65 pk).2 k n
    rw [show (fun (k : Fin 6) (i : Fin 256) => (Fips204.pkDecode ml65 pk).2[k][i]) = (pkDecode pk).2 from
      funext₂ (Built.Std.pkDecode_snd _)] at this
    rw [← this, ← Built.Std.useHint_eq]
    simp only [Fin.getElem_fin, Vector.getElem_zipWith]

open Fips204.Witness Fips204.Twin in
theorem some_signed : ∃ e, Signed e := by
  have gen {pk M sig ctx} (h : verifies ml65 pk M sig ctx true = true) : ∃ e, Signed e := by
    rw [verifies, now_eq, forceB_eq, forceB_eq, Bool.and_eq_true, Nat.ble_eq, _root_.Fips204.Twin.hash_eq, _root_.Fips204.Twin.hash_eq] at h
    exact ⟨(pk, _), sig, _root_.Fips204.Twin.bnd, by decide, by decide, verify_spec (.inr (.inl rfl)) h.2⟩
  exact gen verify65_check

theorem Proof.complete : Complete := by
  refine ⟨some_signed, fun c hc a b l h1 h2 hs => ?_⟩
  have all : ∀ j, ∃ σ, j ∈ Ico 16 (16 + l.length) →
      VK someA ((l.map record).getD (j - 16) ([], [])).1 ((l.map record).getD (j - 16) ([], [])).2 σ := fun j => by
    by_cases hj : j - 16 < l.length
    · obtain ⟨σ, h⟩ := vote (hs _ (List.getElem_mem hj))
      exact ⟨σ, fun _ => by rwa [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]⟩
    · exact ⟨[], fun h => absurd (mem_Ico.1 h) (by omega)⟩
  choose σ hσ using all
  obtain ⟨clear, t, s, -, g, f, h⟩ := Iop.Inner.Any.Fill.fill_ext someA someA_is c hc ⟨a, b, l.map record, 0⟩ σ
    ⟨⟨by simpa using h1, by simpa using h2⟩, fun j hj => hσ j (by simpa [KInner.s] using hj)⟩
  exact ⟨clear, t, s, g, f, fun f hf => (h f hf).2⟩

end Aggregate.Unregistered
