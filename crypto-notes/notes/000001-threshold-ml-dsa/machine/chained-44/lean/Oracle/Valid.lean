import Oracle.Verify
import Oracle.Natural
import Calls.Cut
/-! A signature that sigEncode forms passes the verifier, unless a stream runs out. -/
namespace Threshold.Orc
open Skel Threshold.Spec
open E2E (Y Key Mat bytesOf rhoBytes tab)
open Vecs (T48 cut48)
open Sig.Encode Sig.Assemble

theorem coeffs_lt (s : Bytes) : ∀ v ∈ Fips.coeffs s, v < 8380417 := OnLists.coeffs_lt s
/-- The rows that ExpandA gives under O. -/
def rowsOf (O : XQ → Y) (ρ : Bytes) : List (List Nat) :=
  (List.range 16).map fun n => (Fips.coeffs (Lang.stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)).take 256
theorem gives_expandA (O : XQ → Y) (ρ : Bytes) : Gives O (Fips.expandA ρ) (rowsOf O ρ) :=
  gives_mapM _ fun _ _ => (Lang.hash_gives O _ _ _).bind rfl
theorem take_eq_tab {c : List Nat} {n : Nat} {g : Nat → Nat} (l : ¬ (c.take n).length < n)
    (h : ∀ k, k < n → (h1 : k < (c.take n).length) → g k = (c.take n)[k]) : c.take n = tab n g := by
  apply List.ext_getElem
  · simp only [tab, List.length_map, List.length_range, List.length_take] at l ⊢; omega
  · intro k h1 h2
    simp only [tab, List.getElem_map, List.getElem_range]
    exact (h k (by simpa [tab] using h2) h1).symm
attribute [local irreducible] Pm.hat Pm.unhat Fips.coeffs Lang.stream
theorem rows_hats (O : XQ → Y) (ρ : Bytes) (h : ¬ ∃ a ∈ rowsOf O ρ, a.length < 256) :
    rowsOf O ρ = tab 16 (hats (Fips.matrix (rowsOf O ρ))) := by
  refine tab_congr fun n hn => ?_
  have e : (rowsOf O ρ).getD (4 * (n / 4) + n % 4) [] =
      (Fips.coeffs (Lang.stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)).take 256 := by
    rw [show 4 * (n / 4) + n % 4 = n by omega]; exact tab_getD _ _ hn
  have l : ¬ ((Fips.coeffs (Lang.stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)).take 256).length < 256 :=
    fun c => h ⟨_, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, c⟩
  have b := coeffs_lt (Lang.stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)
  rw [hats, Fips.matrix_eq, e]
  refine take_eq_tab l fun k hk h1 => ?_
  rw [Pm.hat_unhat _ hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    Nat.mod_eq_of_lt (b _ (List.mem_of_mem_take (List.getElem_mem h1)))]

attribute [local irreducible] wOf E2E.Key.pk hats tab bytesOf Threshold.hash Fips.expandA Fips.sampleInBall
  useHints rowsOf
theorem valid_encoded (O : XQ → Y) (k : Key) (M : Bytes) (ct : T48) (z w1 : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (c : Sig.NP Int) (hc : Gives O (Fips.challenge ((bytesOf ct).take 32)) c) (hw : weight h ≤ 80) (hr : InRange z) (hs : ShortZ z)
    (hu : ∀ i, i < 4 → ∀ j, j < 256 →
      useHints (Fips.matrix (rowsOf O (rhoBytes k.ρ))) (fun i => ofInts fun j => k.t1 i j) (toq c) z h i j = w1 i j)
    (he : cut48 (O (.shake256, bytesOf (O (.shake256, bytesOf (O (.shake256, k.pk, 0)) ++ M, 0)) ++ w1Encode w1, 0)) = ct) :
    Gives O (Fips.verify k.pk M (sigEncode ((bytesOf ct).take 32) z h)) (some true) ∨
      Gives O (Fips.verify k.pk M (sigEncode ((bytesOf ct).take 32) z h)) none := by
  have lc : ((bytesOf ct).take 32).length = 32 := by rw [List.length_take, E2E.PF.bytesOf_length]; rfl
  obtain ⟨e1, e2, h', e3, e4⟩ := sig_roundtrip ((bytesOf ct).take 32) z h lc
    (fun x m => E2E.bytesOf_isBytes ct x (List.mem_of_mem_take m)) hw
  have ez : ∀ l j, l < 4 → j < 256 → sigZ (sigEncode ((bytesOf ct).take 32) z h) l j = z l j :=
    fun l j hl hj => (e2 l j hl hj).2 (by have := hr l hl j hj; omega)
  obtain ⟨c', g1, g2⟩ := Gives.bind_iff.1 hc
  have ec : c = .ofCoeffs c'.1 := gives_ret g2
  rw [verify_eq, if_neg (fun a => a.elim (fun a => a (pk_facts k).1) fun a => a (length_sigEncode _ z h hw)), e3]
  dsimp only
  simp only [rhoOf_pk, e1, gives_then (gives_expandA O _), gives_then (gives_64 O _), gives_then g1]
  by_cases ho : (∃ a ∈ rowsOf O (rhoBytes k.ρ), a.length < 256) ∨ c'.2 < 256
  · rw [if_pos ho]; exact .inr rfl
  rw [if_neg ho]
  refine .inl ((gives_then (gives_48 O _)).2 (congrArg some (decide_eq_true ⟨(shortZ_congr ez).2 hs, ?_⟩).symm))
  rw [rows_hats O _ fun a => ho (.inl a), w1Encode_congr (b := w1) fun i j hi hj => by
    rw [wOf_eq k _ h' _ c'.1 hi hj, ← hu i hi j hj, ec]
    unfold useHints
    rw [approx_congr _ _ _ ez, e4 i j hi hj], ← he, Vecs.bytes_cut, List.take_take]
  rfl

end Threshold.Orc
