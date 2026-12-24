import Refine.Glaze.Proof.Game.Laws.Words
import Refine.Glaze.Statement.GameStreams
/-! # The streams have the laws of the typed oracles -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory
open Common (Bytes each unif)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {α β : Type}

theorem law_string (w : ℕ) : Law (fun f i => some (string w f i, i + w)) (unif (Fin w → Fin 256)) :=
  ((Law.bytes w).map fun b (m : Fin w) => b[m.val]!).congr
    (fun f i => congrArg some (Prod.ext (funext fun m => by simp [string, Mldsa.read]) rfl)) (by
      rw [bytesLaw, PMF.map_comp, show ((fun b (m : Fin w) => b[m.val]!) ∘ List.ofFn) = id from funext fun x => funext fun m => by simp,
        PMF.map_id])
theorem law_strings (n w : ℕ) : Law (fun f i => some (strings n w f i, i + w * n)) (unif (Fin n → Fin w → Fin 256)) := by
  have lt (k : Fin n) (m : Fin w) : w * k.val + m.val < w * n := by
    have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt k.isLt)
    have := m.isLt
    rw [Nat.mul_succ] at *; omega
  let e : (Fin (n * w) → Fin 256) ≃ (Fin n → Fin w → Fin 256) := (Equiv.arrowCongr finProdFinEquiv.symm (.refl _)).trans (Equiv.curry ..)
  refine ((law_string (n * w)).map e).congr (fun f i => congrArg some (Prod.ext (funext₂ fun k m => ?_) (by simp [mul_comm])))
    (Common.unif_map_equiv e).symm
  show f _ = f (i + (m.val + w * k.val))
  congr 1; omega
theorem law_word : Law word normalWord := by
  have n (x : Word 192) : number (le 24 x) = x := number_word (x.isLt.trans_eq (by norm_num))
  refine (Law.first (g := fun x : Word 192 => le 24 x) (bytes_word _ (fun b => Fin.ofNat _ (number b)) (fun x => ?_) (by simp)
    (by rw [Fintype.card_fin]; norm_num)) _ Word.Kept id (fun x => ?_) ⟨opening (le 24 (2 ^ 96)), 0, ?_⟩).congr (fun _ _ => rfl)
    (PMF.map_id _).symm
  · rw [n]; exact Fin.ofNat_val_eq_self x
  · rw [n, Fin.ofNat_val_eq_self]
    by_cases c : x.Kept
    · rw [if_pos c, if_neg (not_lt.2 c)]; rfl
    · rw [if_neg c, if_pos (not_le.1 c)]
  · rw [firstKept_first (v := Fin.ofNat _ (2 ^ 96)) (by
      rw [read_opening _ (by simp), number_word (by norm_num)]; exact if_neg (by norm_num))]
    rfl
/-- n draws, as a function of their number. -/
theorem Law.tuple [Countable α] {S : Sampler α} {p} (h : Law S p) (n : ℕ) (d : α) :
    Law (fun f i => (draws (S f) n i).map fun y => (fun k : Fin n => y.1.getD k d, y.2)) (each n fun _ => p) :=
  ((h.many n).map fun x (k : Fin n) => x.getD k d).congr (fun _ _ => rfl) (by
    rw [PMF.map_comp, show ((fun x (k : Fin n) => List.getD x k d) ∘ List.ofFn) = id from funext fun x => funext fun k => by simp,
      PMF.map_id])
theorem Law.both [Countable α] [Countable β] {S : Sampler α} {T : Sampler β} {p q} (h : Law S p) (h' : Law T q) :
    Law (fun f i => (S f i).bind fun y => (T f y.2).map fun z => ((y.1, z.1), z.2)) (p.bind fun a => q.map (a, ·)) :=
  h.bind (fun a => (h'.map (a, ·)).near) fun a _ => h'.map (a, ·)
theorem law_index : Law (fun f i => some (((number (read f i 8) : ℕ) : ZMod 32), i + 8)) (unif (ZMod 32)) :=
  ((Law.bytes 8).map fun b => ((number b % 32 : ℕ) : ZMod 32)).congr (fun _ _ => by simp) index_law.symm
theorem law_fixing : Law fixing (do pure (← each 257 fun _ => normalWord, ← unif _)) := by
  refine ((law_word.tuple 257 default).both (law_index.both law_index)).congr (fun f i => ?_) ?_
  · unfold fixing
    cases draws (word f) 257 i with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  · rw [← Common.unif_prod]; rfl

theorem typed : Typed := by
  intro ρ Δ rules heavy shape L N
  refine ⟨fun seed pool i B => ?_, fun _ _ _ => (law_string 32).hasLaw id (PMF.map_id _).symm,
    fun _ _ => (law_string L).hasLaw id (PMF.map_id _).symm, fun _ _ => (law_word.many ρ.K).hasLaw _ ?_⟩
  · refine Law.hasLaw (((law_fixing.tuple (B * ρ.K) 0).both ((law_strings B 32).both ((law_strings (B * ρ.K) 24).both
      (law_strings 2 32)))).congr (fun f j => ?_) rfl) id ?_
    · unfold pooled
      cases draws (fixing f) (B * ρ.K) j <;> rfl
    · rw [PMF.map_id]
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rfl
  · rw [PMF.map_comp, show ((fun (x : List (Word 192)) (k : Fin ρ.K) => x.getD k 0) ∘ List.ofFn) = id from funext fun x => funext fun k => by simp,
      PMF.map_id]
    rfl

end Refine.Glaze.Play
