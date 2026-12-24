import Nunatak.Whole.Signed.Late.Main
import Nunatak.Engine.Keygen.Witness.Signed
import Nunatak.Engine.Keygen.Witness.WireCode
/-! # The design's sizes, together

All parameters of `Late.Unforgeable` exist at once at the design's sizes, with ML-DSA-65 on the links, and the terms of its bound that
are numbers are small at `2^64` signatures. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 30000
theorem coordinates (G : Keygen.FieldQ) (n : ℕ) [NeZero n] (h : Fintype.card G.E = n ^ 11) : Nonempty ((Fin 11 → ZMod n) ≃ G.E) :=
  ⟨Fintype.equivOfCardEq (by rw [h, Fintype.card_fun, ZMod.card, Fintype.card_fin])⟩
/-- A writing of the head of a digest with one symbol for the mark of an import and one for each byte of the three keys, which
also names the key's number. -/
def written {T : Type} (sym : Party × Fin 256 → T) (h : Bool × (Party → Bytes)) : List T :=
  sym (0, if h.1 then 1 else 0) :: ([0, 1, 2].flatMap fun j : Party => (h.2 j).map (j, ·)).map sym
theorem written_injective {T : Type} {sym : Party × Fin 256 → T} (hs : Injective sym) : Injective (written sym) := by
  intro ⟨b, k⟩ ⟨b', k'⟩ h
  obtain ⟨h₁, h₂⟩ := List.cons.inj h
  have part (j : Party) (k : Party → Bytes) : ([0, 1, 2].flatMap fun i : Party => (k i).map (i, ·)).filterMap
      (fun x : Party × Fin 256 => if x.1 = j then some x.2 else none) = k j := by
    fin_cases j <;> simp [List.filterMap_map, comp_def]
  refine Prod.ext ?_ (funext fun j => ?_)
  · have := congrArg Prod.snd (hs h₁)
    revert this
    cases b <;> cases b' <;> simp
  · exact (part j k).symm.trans ((congrArg _ (List.map_injective_iff.2 hs h₂)).trans (part j k'))
/-- **The parameters hold together.** For every hash, ExpandA and KEM with at least 768 ciphertexts, which are written one to one in a fixed
length, there are the design's two fields of `2^256` elements, its field of `q^11` elements, codes with pads of 350,053 and 34,529 bytes, and a
layout and a digest that meet the two premises on the scheme at ML-DSA-65. The digest is a random oracle that reads the bytes of the keys,
one symbol for each, and an honest key has the standard's 1,952 bytes. -/
theorem at_design (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ) (κ : Keygen.Kem) (ct : κ.CT → Bytes) (l : ℕ) (inj : Injective ct)
    (len : ∀ x, (ct x).length = l + 1) (sym : Party × Fin 256 → κ.CT) (hs : Injective sym) :
    ∃ (F : Field₂) (M : EtaMac) (_ : B32 ≃ F.E) (_ : B32 ≃ M.F) (_ : Wire.Code F M 350053)
      (_ : Keygen.Wire.Code Keygen.Witness.design 34529) (_ : (Fin 11 → Fq) ≃ Keygen.Witness.design.E)
      (code : Party → Keygen.Signed.Said κ → Bytes) (pt : Bool × (Party → Bytes) → Keygen.Cts κ),
      Fintype.card F.E = 2 ^ 256 ∧ M.blocks = 24 ∧ M.forgery ≤ 1 / 2 ^ 206 ∧ Keygen.Signed.Plain (mldsa H expandA P) code ∧ Injective pt ∧
        (∀ h, (pt h).length = 1 + ∑ j, (h.2 j).length) ∧ Leaves (fun k => k.1.length = 1952) (mldsa H expandA P).keygen ∧
        ∀ ik ρ hs, (Keygen.Signed.byOracle (G := Keygen.Witness.design) (Γ := mldsa H expandA P) pt ik ρ hs).Calls (fun _ => true) 1 := by
  obtain ⟨⟨F, hF⟩, hco⟩ := layoutAtDesign'
  obtain ⟨co⟩ := hco F hF
  obtain ⟨M, hb, hM, hf⟩ := designMac'
  obtain ⟨C, -⟩ := layoutMeets'.2 F M co
  obtain ⟨D, -⟩ := Keygen.Wire.Witness.code_at_design
  have e' : B32 ≃ M.F := Fintype.equivOfCardEq (by rw [hM, ← hF]; exact (Fintype.card_congr co).symm)
  obtain ⟨ι⟩ := coordinates _ q Keygen.Witness.design_card.1
  refine ⟨F, M, co.symm, e', C, D, ι, _, written sym, hF, hb, hf,
    ⟨verify_noDraw H expandA P, (Keygen.Signed.Witness.plainMet _ κ _ D H expandA false P [] ct l inj len).2⟩, written_injective hs,
    fun h => ?_, fun _ _ => PK.length_encode _, fun _ _ _ => Prog.Calls.call_one _⟩
  simp [written, Fin.sum_univ_three]
  omega
/-- **Control: the keys must be bytes.** In the stock game a public key holds its matrix and a whole vector `t`. If the links take such keys,
no writing that reads their encodings is one to one, so `Rare` says nothing of a digest of the standard's bytes. -/
theorem held_matrix (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ) {T : Type} (w : Bool × (Party → Bytes) → T) :
    ¬ Injective fun h : Keygen.Signed.Head ((World.plain H expandA).mldsa false Stock.key P 55) =>
      w (h.1, fun j => (PK.of (h.2 j).1 (h.2 j).2).encode) := fun h => by
  have e := h (a₁ := (false, fun _ => ((0, 0), 0))) (a₂ := (false, fun _ => ((0, 1), 0))) rfl
  exact absurd (congrArg (fun x => (x.2 0).1.2 0 0 0) e) (by decide : ¬ (0 : Fq) = 1)
/-- **The numbers of signing.** At `2^68` requests, which cover `2^64` signatures at 6.6 attempts and two requests an attempt, and 814
passes, the terms of the signing layer that are numbers sum to less than `2^-137`, in the strong form too. -/
theorem signing_numbers (M : EtaMac) (h : M.forgery ≤ 1 / 2 ^ 206) :
    (2 : ℝ) ^ 68 / 2 ^ 299 + 2 ^ 68 * Nunatak.count + 2 ^ 68 * 814 / 2 ^ 25600 + 2 ^ 68 * M.forgery < 1 / 2 ^ 137 := by
  have c : Nunatak.count ≤ 1 / 2 ^ 300 := by
    rw [Nunatak.count, div_le_div_iff₀ (by norm_num [q]) (by norm_num)]
    exact_mod_cast (by decide +kernel : 342 ^ 1280 * 18 ^ 1536 * 2 ^ 300 ≤ 1 * 8380417 ^ 1536)
  have d : (2 : ℝ) ^ 68 * 814 / 2 ^ 25600 ≤ 1 / 2 ^ 300 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by decide +kernel : 2 ^ 68 * 814 * 2 ^ 300 ≤ 1 * 2 ^ 25600)
  have : (2 : ℝ) ^ 68 / 2 ^ 299 + 2 ^ 68 * (1 / 2 ^ 300) + 1 / 2 ^ 300 + 2 ^ 68 * (1 / 2 ^ 206) < 1 / 2 ^ 137 := by norm_num
  nlinarith
/-- **The engine's two terms for keys** at `2^64` signatures in batches of 16 attempts, which take under `3 · 2^63` joins, adoptions and
dealer's answers: at that count and `Q ≥ 2^76` calls they lie between `Q/2^189` and `Q/2^188` (arithmetic alone). -/
theorem key_terms (b : Budget) (h : b.requests = 3 * 2 ^ 63) (hq : 2 ^ 76 ≤ b.keys) :
    (b.keys : ℝ) / 2 ^ 189 ≤ 2 * keyTerm b ∧ 2 * keyTerm b ≤ b.keys / 2 ^ 188 := by
  have hq' : (2 : ℝ) ^ 76 ≤ b.keys := by exact_mod_cast hq
  simp only [keyTerm, h]
  push_cast
  constructor <;> nlinarith
end Nunatak.Whole.Signed.Witness
